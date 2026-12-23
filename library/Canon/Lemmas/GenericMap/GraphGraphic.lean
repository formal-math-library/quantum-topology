import Canon.Lemmas.GenericMap.ChamberingProduct

/-!
# Graphics with one curve, the graph of a function

For a smooth function `f`, the graphic in the plane with the one fold curve `x = f(y)`, and the
graphic in `ℝ² × I` with the one fold surface `x = f(y)`.  An example of a chambering foam in
`ℝ² × I` whose faces cross the surfaces of the graphic.

* `GenericMap.graphGraphic`, `GenericMap.graphGraphic3`: the two graphics.
* `GenericMap.fderiv_eq_of_isLocalBranchAt_graph`: all branches of the surface at a point have the
  derivative of `f`.
-/

open Set Filter
open scoped Topology ContDiff

namespace GenericMap

variable (f : ℝ → ℝ)

/-- The curve `x = f(y)` in the plane. -/
def graphCurve : Set (Fin 2 → ℝ) := {q | q 0 = f (q 1)}

variable {f} (hf : ContDiff ℝ ∞ f)

include hf in
theorem isClosed_graphCurve : IsClosed (graphCurve f) :=
  isClosed_eq (continuous_apply 0) (hf.continuous.comp (continuous_apply 1))

include hf in
theorem isPreconnected_graphCurve : IsPreconnected (graphCurve f) := by
  have h : graphCurve f = range fun y : ℝ => (![f y, y] : Fin 2 → ℝ) := by
    ext q
    constructor
    · intro hq
      refine ⟨q 1, ?_⟩
      ext i
      fin_cases i
      exacts [(show q 0 = f (q 1) from hq).symm, rfl]
    · rintro ⟨y, rfl⟩
      exact rfl
  rw [h]
  refine isPreconnected_range (continuous_pi fun i => ?_)
  fin_cases i
  exacts [hf.continuous, continuous_id]

/-- The graphic in the plane with one fold curve, `x = f(y)`, and no points. -/
def graphGraphic : Graphic2D univ where
  Curve := Unit
  curve := fun _ => graphCurve f
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := subset_univ _
  isPreconnected := fun _ => isPreconnected_graphCurve hf
  isLocalGraph := fun _ p _ => ⟨f, hf.contDiffAt, univ, univ_mem, by
    simp only [inter_univ]; rfl⟩
  closure_subset := fun _ => by
    rw [(isClosed_graphCurve hf).closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun c c' h => (h (Subsingleton.elim c c')).elim
  no_triple := fun c p _ => by
    have := c.injective (Subsingleton.elim (c 0) (c 1))
    exact absurd this (by decide)
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- A local branch of the surface `x = f(y)` is that surface near the point. -/
theorem eventually_eq_of_isLocalBranchAt_graph (hf : Continuous f) {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt (fun _ : Unit => prism (graphCurve f) (Icc 0 1)) p g) :
    ∀ᶠ b in 𝓝 (p 1, p 2), b.2 ∈ Icc (0 : ℝ) 1 → g b = f b.1 := by
  obtain ⟨hg, hgp, _, hp, U, hU, hUg⟩ := h
  have hF : ContinuousAt (fun b : ℝ × ℝ => (![g b, b.1, b.2] : Fin 3 → ℝ)) (p 1, p 2) := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    exacts [hg.continuousAt, continuousAt_fst, continuousAt_snd]
  have hG : ContinuousAt (fun b : ℝ × ℝ => (![f b.1, b.1, b.2] : Fin 3 → ℝ)) (p 1, p 2) := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    exacts [(hf.comp continuous_fst).continuousAt, continuousAt_fst, continuousAt_snd]
  have hFa : (![g (p 1, p 2), p 1, p 2] : Fin 3 → ℝ) = p := by
    funext i; fin_cases i
    exacts [hgp, rfl, rfl]
  have hGa : (![f (p 1), p 1, p 2] : Fin 3 → ℝ) = p := by
    funext i; fin_cases i
    exacts [(show p 0 = f (p 1) from hp.1).symm, rfl, rfl]
  have h1 : ∀ᶠ b in 𝓝 (p 1, p 2), (![g b, b.1, b.2] : Fin 3 → ℝ) ∈ U :=
    hF.preimage_mem_nhds (by rw [hFa]; exact hU)
  have h2 : ∀ᶠ b in 𝓝 (p 1, p 2), (![f b.1, b.1, b.2] : Fin 3 → ℝ) ∈ U :=
    hG.preimage_mem_nhds (by rw [hGa]; exact hU)
  filter_upwards [h1, h2] with b hb1 hb2 hb
  exact (hUg _ hb1 (![f b.1, b.1, b.2]) ⟨⟨rfl, hb⟩, hb2⟩ rfl rfl rfl).1

/-- All local branches of the surface `x = f(y)` have the derivative of `f`. -/
theorem fderiv_eq_of_isLocalBranchAt_graph (hf : ContDiff ℝ ∞ f) {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt (fun _ : Unit => prism (graphCurve f) (Icc 0 1)) p g) :
    fderiv ℝ g (p 1, p 2) = fderiv ℝ (fun b : ℝ × ℝ => f b.1) (p 1, p 2) := by
  have hev := eventually_eq_of_isLocalBranchAt_graph hf.continuous h
  obtain ⟨hg, hgp, _, hp, -⟩ := h
  have hS : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) (p 1, p 2) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)) _ ⟨mem_univ _, hp.2⟩
  have hd : DifferentiableAt ℝ g (p 1, p 2) := hg.differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun b : ℝ × ℝ => f b.1) (p 1, p 2) :=
    ((hf.differentiable (by simp)).differentiableAt).comp (p 1, p 2) differentiableAt_fst
  have h3 : g =ᶠ[𝓝[univ ×ˢ Icc (0 : ℝ) 1] (p 1, p 2)] fun b => f b.1 :=
    eventually_nhdsWithin_iff.2 (hev.mono fun b hb hbS => hb hbS.2)
  rw [← hd.fderivWithin hS, ← hd'.fderivWithin hS]
  exact h3.fderivWithin_eq (hgp.trans hp.1)

/-- The graphic in `ℝ² × I` with one fold surface, `x = f(y)`, and no arcs or points; both of its
ends are the planar graphic with the fold curve `x = f(y)`. -/
def graphGraphic3 : Graphic3D univ where
  Sheet := Unit
  sheet := fun _ => prism (graphCurve f) (Icc 0 1)
  sheetIndex := fun _ => 1
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := fun _ => graphGraphic hf
  subset := by
    rintro q ((⟨_, ⟨_, rfl⟩, hq⟩ | ⟨_, ⟨a, rfl⟩, -⟩) | hq)
    · exact ⟨mem_univ _, hq.2⟩
    · exact a.elim
    · simp at hq
  sheet_isPreconnected := fun _ =>
    isPreconnected_prism (isPreconnected_graphCurve hf) isPreconnected_Icc
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun _ p _ => ⟨1, fun _ b => f b.1,
    fun _ => hf.contDiffAt.comp (p 1, p 2) contDiffAt_fst,
    fun i j h => (h (Subsingleton.elim i j)).elim, univ, univ_mem, by
      ext q; simp [graphCurve, prism]⟩
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun _ => by
    have hc : IsClosed (prism (graphCurve f) (Icc 0 1)) :=
      ((isClosed_graphCurve hf).preimage (by fun_prop)).inter
        (isClosed_Icc.preimage (continuous_apply 2))
    rw [hc.closure_eq]
    exact inter_subset_left.trans (subset_union_left.trans subset_union_left)
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun s s' h => (h (Subsingleton.elim s s')).elim
  transverse_branch := fun p g g' hg hg' _ => by
    have hπ : ContinuousAt (fun q : Fin 3 → ℝ => (q 1, q 2)) p :=
      (continuous_apply 1).continuousAt.prodMk (continuous_apply 2).continuousAt
    refine ⟨_, hπ.eventually ((eventually_eq_of_isLocalBranchAt_graph hf.continuous hg).and
      (eventually_eq_of_isLocalBranchAt_graph hf.continuous hg')), fun q hq => ?_⟩
    obtain ⟨hq1, _, ⟨_, rfl⟩, hqw⟩ := hq
    rw [hq1.1 hqw.2, hq1.2 hqw.2]
  transverse_arc := fun _ a => a.elim
  no_quadruple := fun p g hg hpw => hpw (show (0 : Fin 4) ≠ 1 by decide) (by
    rw [fderiv_eq_of_isLocalBranchAt_graph hf (hg 0),
      fderiv_eq_of_isLocalBranchAt_graph hf (hg 1)])
  finite_events := finite_empty.subset fun p ⟨g, g', hg, hg', hne, _⟩ => hne (by
    rw [fderiv_eq_of_isLocalBranchAt_graph hf hg, fderiv_eq_of_isLocalBranchAt_graph hf hg'])
  transverse_triple := fun p g hg hpw => absurd (by
    rw [fderiv_eq_of_isLocalBranchAt_graph hf (hg 0),
      fderiv_eq_of_isLocalBranchAt_graph hf (hg 1)]) (hpw (show (0 : Fin 3) ≠ 1 by decide))
  nondegenerate_inversion := fun p g g' hg hg' hne => absurd (by
    rw [fderiv_eq_of_isLocalBranchAt_graph hf hg, fderiv_eq_of_isLocalBranchAt_graph hf hg']) hne
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun j ε => by
    ext y
    fin_cases j <;> simp [Graphic2D.foldLocus, graphGraphic, graphCurve, prism]
  ends_morse := fun _ _ => by simp [Graphic2D.morseLocus, graphGraphic]
  ends_cusp := fun _ _ => by simp [Graphic2D.cuspLocus, graphGraphic]

/-- A tangent vector of the curve `x = f(y)` has the slope of `f`. -/
theorem eq_mul_of_mem_tangentConeAt_graphCurve (hf : ContDiff ℝ ∞ f) {p w : Fin 2 → ℝ}
    (hp : p ∈ graphCurve f) (hw : w ∈ tangentConeAt ℝ (graphCurve f) p) :
    w 0 = deriv f (p 1) * w 1 := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj 0 - deriv f (p 1) • ContinuousLinearMap.proj 1
  have hd : HasFDerivAt (fun q : Fin 2 → ℝ => q 0 - f (q 1)) L p :=
    (hasFDerivAt_apply 0 p).sub ((hf.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := p 1)|>.comp_hasFDerivAt p (hasFDerivAt_apply 1 p))
  have h := HasFDerivWithinAt.mapsTo_tangent_cone (hd.hasFDerivWithinAt (s := graphCurve f)) hw
  have h0 : (fun q : Fin 2 → ℝ => q 0 - f (q 1)) '' graphCurve f ⊆ {0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact sub_eq_zero.2 hq
  have h1 : L w = 0 := tangentConeAt_subset_zero (𝕜 := ℝ) (s := ({0} : Set ℝ)) (x := p 0 - f (p 1))
    (by rw [accPt_iff_frequently, show p 0 - f (p 1) = 0 from sub_eq_zero.2 hp]; simp)
    (tangentConeAt_mono h0 h)
  have h2 : w 0 - deriv f (p 1) * w 1 = 0 := h1
  linarith

/-- A chambering graph is one for every other graphic to which it is in general position. -/
theorem ChamberingGraph.exists_skeleton_eq {X : Set (Fin 2 → ℝ)} {Ψ₀ : Graphic2D X}
    (Γ : ChamberingGraph Ψ₀) (Ψ : Graphic2D X)
    (h0 : Disjoint (Γ.skeleton 0) ((⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp))
    (h1 : Disjoint (Γ.skeleton 1) (↑Ψ.morse ∪ ↑Ψ.cusp))
    (h2 : ∀ c c', c ≠ c' → Disjoint (Γ.skeleton 1) (Ψ.curve c ∩ Ψ.curve c'))
    (h3 : ∀ c, ∀ p ∈ (Γ.skeleton 1 \ Γ.skeleton 0) ∩ Ψ.curve c,
      tangentConeAt ℝ (Γ.skeleton 1 \ Γ.skeleton 0) p ≠ tangentConeAt ℝ (Ψ.curve c) p) :
    ∃ Γ' : ChamberingGraph Ψ, Γ'.skeleton = Γ.skeleton :=
  ⟨{ Γ with
      disjoint_vertex := h0
      disjoint_edge := h1
      disjoint_crossing := h2
      transverse := h3 }, rfl⟩

end GenericMap
