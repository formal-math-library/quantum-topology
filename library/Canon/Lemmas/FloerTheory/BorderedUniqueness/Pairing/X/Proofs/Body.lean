/-
The diagram of a represented manifold capped by the diagonal piece cuts the manifold.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallHandlebody
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallImage
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ProductCutBall
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Data
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.LayerLoops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.OutsideSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.StackedBall
import Canon.Lemmas.FloerTheory.DiagonalPiece.Code

/-!
# The body of the capped diagram

The manifold is pushed off a layer along its boundary. The pushed first body is a handlebody, cut
by the discs of the completed α-curves. The pushed second body with the layer is cut by the
discs of the β-circles and the annuli of the loops into a ball: the cut ball and the box over the
open square meet in the marked disc.

## Main result

* `FloerTheory.BorderedUniqueness.exists_isBorderedDiagram_cap`: the capped diagram.
-/

open scoped Manifold ContDiff Real
open Set Metric Function Topology BorderedFloer BorderedFloer.Gluing BorderedFloer.CurvePairing
  BorderedFloer.PointedMatchedCircle FloerTheory.DiagonalPiece HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rim of the closed disc of the complex line. -/
private def circleRim (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩

private theorem isEmbedding_circleRim : IsEmbedding circleRim := by
  have hc : Continuous fun u : Circle => (u : ℂ) := by fun_prop
  exact (Continuous.isClosedEmbedding (f := circleRim) (hc.subtype_mk _) fun u v h =>
    Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)).isEmbedding

private theorem range_circleRim : range circleRim = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  exact ⟨by rintro ⟨u, rfl⟩; exact Circle.norm_coe u,
    fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩

/-- The discs of a cut ball, read on the disc of the complex line. -/
private theorem exists_curveDiscs {X ι : Type*} [TopologicalSpace X] [T2Space X] {U F : Set X}
    {c : ι → Set X} {G : E3 → X} {d : ι × Bool → E2 → E3} (h : IsBallCut U F c G d) :
    ∃ D : ι → closedBall (0 : ℂ) 1 → X, (∀ i, IsEmbedding (D i) ∧
        range (D i) = G '' (d (i, true) '' closedBall 0 1) ∧ range (D i) ⊆ U ∧
        (∀ z, D i z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧ range (D i ∘ circleRim) = c i) ∧
      Pairwise fun i j => Disjoint (range (D i)) (range (D j)) := by
  let w := Complex.orthonormalBasisOneI.repr
  have hw : ∀ z : closedBall (0 : ℂ) 1, w z ∈ closedBall (0 : E2) 1 := fun z => by
    rw [mem_closedBall_zero_iff, w.norm_map]
    exact mem_closedBall_zero_iff.1 z.2
  let D : ι → closedBall (0 : ℂ) 1 → X := fun i z => G (d (i, true) (w z))
  have hDr : ∀ i, range (D i) = G '' (d (i, true) '' closedBall 0 1) := fun i => by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨_, hw z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨w.symm x, by rwa [mem_closedBall_zero_iff, w.symm.norm_map,
        ← mem_closedBall_zero_iff]⟩, by simp [D]⟩
  have heq : ∀ {i j z z'}, D i z = D j z' → i = j ∧ z = z' := fun {i j z z'} he => by
    rcases h.eq_or_of_apply_eq (h.disc_mem_closedBall _ (hw z)) (h.disc_mem_closedBall _ (hw z')) he
      with he' | ⟨k, b, v, hv, e1, e2⟩
    · obtain ⟨h1, h2⟩ := h.disc_injective (hw z) (hw z') he'
      exact ⟨congrArg Prod.fst h1, Subtype.ext (w.injective h2)⟩
    · obtain ⟨h1, h2⟩ := h.disc_injective (hw z) hv e1
      obtain ⟨h3, h4⟩ := h.disc_injective (hw z') hv e2
      exact ⟨(congrArg Prod.fst h1).trans (congrArg Prod.fst h3).symm,
        Subtype.ext (w.injective (h2.trans h4.symm))⟩
  refine ⟨D, fun i => ⟨((h.continuousOn_map.comp_continuous
      ((h.continuousOn_disc _).comp_continuous (w.continuous.comp continuous_subtype_val) hw)
      fun z => h.disc_mem_closedBall _ (hw z)).isClosedEmbedding fun z z' he =>
        (heq he).2).isEmbedding, hDr i, ?_, fun z => ⟨fun hF => ?_, fun hz => ?_⟩, ?_⟩, ?_⟩
  · exact range_subset_iff.2 fun z => h.image_eq ▸
      mem_image_of_mem G (h.disc_mem_closedBall _ (hw z))
  · rw [← w.norm_map, ← mem_sphere_zero_iff_norm]
    exact h.mem_sphere_of_disc_mem (hw z) hF
  · exact (h.apply_rim_mem _ (mem_sphere_zero_iff_norm.2 (by rw [w.norm_map]; exact hz))).1
  · rw [range_comp, range_circleRim, ← h.rim_eq (i, true), image_image]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨w z, mem_sphere_zero_iff_norm.2 (by rw [w.norm_map]; exact hz), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨w.symm x, ?_⟩, ?_, by simp [D]⟩
      · rw [mem_closedBall_zero_iff, w.symm.norm_map, mem_sphere_zero_iff_norm.1 hx]
      · change ‖w.symm x‖ = 1
        rw [w.symm.norm_map, mem_sphere_zero_iff_norm.1 hx]
  · exact fun i j hij => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨z', hz'⟩ =>
      hij (heq (hz.trans hz'.symm)).1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The β-circles and the loops do not separate** the surface closed outside the marked disc. -/
private theorem isConnected_outsideSurface_sdiff {φ : ℝ × ℝ → M}
    {o : Manifold.Orientation (𝓡∂ 3) M}
    {H : AnalyticBorderedDiagram torusCircle} {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hP : IsPiece H o (torusParametrisation φ) e Hα Hβ turn) :
    IsConnected ((e '' {H.puncture}ᶜ ∪ torusParametrisation φ '' Surface.markedComplement torusCircle) \
      (e '' H.betaSet ∪ ⋃ s, range fun t => φ (shears 0 (axisPoint s t)))) := by
  have hb : H.betaSet ⊆ {H.puncture}ᶜ := iUnion_subset fun j => range_subset_iff.2 fun u hu =>
    beta_notMem H j u ((mem_singleton_iff.1 hu).symm ▸ H.endChart_spec.1)
  have hL : (⋃ s, range fun t => φ (shears 0 (axisPoint s t))) ⊆ range (torusParametrisation φ) :=
    iUnion_subset fun s => range_subset_iff.2 fun t =>
      (range_torusParametrisation hφ).ge (hφ.range_eq.le (mem_range_self _))
  convert hP.isConnected_union H.connected.2 (fun x hx h => hx (.inl h))
    (isPreconnected_markedComplement_sdiff hφ) (fun r hr => (chartPolar_zero_notMem hr).2)
    ⟨(markedCircle_mem 0).2, fun hm => ?_⟩ using 1
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩, hn⟩
      · exact .inl ⟨x, fun h => h.elim hx fun h => hn (.inl ⟨x, h, rfl⟩), rfl⟩
      · exact .inr ⟨z, ⟨hz, fun h => hn (.inr h)⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨z, ⟨hz, hzL⟩, rfl⟩)
      · have hxp : x ≠ H.puncture := fun h => hx (.inl h)
        refine ⟨.inl ⟨x, hxp, rfl⟩, ?_⟩
        rintro (⟨x', hx', he⟩ | h)
        · exact hx (.inr (hP.injOn (hb hx') hxp he ▸ hx'))
        · obtain ⟨z, hz⟩ := hL h
          exact hP.ne_boundary hxp z hz.symm
      · refine ⟨.inr ⟨z, hz, rfl⟩, ?_⟩
        rintro (⟨x', hx', he⟩ | h)
        · exact hP.ne_boundary (hb hx') z he
        · exact hzL h
  · obtain ⟨s, t, hst⟩ := mem_iUnion.1 hm
    exact apply_shears_zero_notMem hφ ((apply_shears_zero_mem_iff hφ (axisPoint s t)).1
      (mem_iUnion.2 ⟨s, t, rfl⟩)) ⟨_, (markedCircle_mem 0).1, hst.symm⟩

variable [CompactSpace M]

set_option maxHeartbeats 1600000 in
-- one statement assembles all the fields of a bordered diagram
/-- **The diagram capped by the diagonal piece cuts the manifold.** -/
theorem exists_isBorderedDiagram_cap {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    {H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle}
    (hH : H.Represents o (torusParametrisation φ)) :
    ∃ (e : H.Surface → M) (Hα Hβ : Set M) (turn : ℝ → ℝ)
      (Κ : AnalyticDiagramTest.torusCircle.Surface × ℝ → M) (push : M → M)
      (a : Fin (H.alphaCount + 1) → Circle → M) (b : Fin (H.alphaCount + 1 + 1) → Circle → M)
      (l : Fin 2 → Circle → M),
      Gluing.IsPiece H o (torusParametrisation φ) e Hα Hβ turn ∧
      IsPush (torusParametrisation φ) Κ push ∧
      (∀ j, range (a j) = push '' (e '' range (H.beta (j.cast (add_comm _ _))))) ∧
      (∀ i, range (b (circleIndex i)) =
        push '' Gluing.alphaCurve H e (torusParametrisation φ) i) ∧
      (∀ (s : Fin 2) (t : ℝ),
        l s (Circle.exp (2 * Real.pi * t)) = push (φ (shears 0 (axisPoint s t)))) ∧
      let C : Set M := push '' Hβ ∪ Κ '' (univ ×ˢ Icc (0 : ℝ) 1)
      let U : Set M := push '' Hα
      C ∩ U = push '' (e '' {H.puncture}ᶜ ∪
        torusParametrisation φ '' PointedMatchedCircle.Surface.markedComplement
          AnalyticDiagramTest.torusCircle) ∧
      (((∃ c, Manifold3.IsCrossingChart (C ∩ U) (range (l 0)) (range (l 1)) (l 0 1) c) ∧
          ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j), y ≠ l 0 1 ∧
            ∃ c, Manifold3.IsCrossingChart (C ∩ U) ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
              (⋃ j, range (b j)) y c) →
        IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ (H.alphaCount + 1) C U a b l) := by
  classical
  set ψ := torusParametrisation φ
  obtain ⟨μ, hμ₁, hμ₂, hμ₃⟩ := Gluing.exists_markedSeamDisc (Z := torusCircle)
  obtain ⟨κ, ed, hκ₁, hκ₂, hκ₃, hκ₄⟩ := Gluing.exists_outsideSeamDisc (Z := torusCircle)
  have hμ : IsMarkedDisc torusCircle μ := ⟨hμ₁, hμ₂, hμ₃⟩
  obtain ⟨e, Hα, Hβ, turn, hP, ⟨Gα, dα, -, hα, -⟩, Gβ, dβ, lβ, hβ, hlβ⟩ :=
    exists_isCutPiece hH (⟨hκ₁, hκ₂, hκ₃, hκ₄⟩ : IsOutsideDisc torusCircle κ ed) hμ
  have hψ : IsEmbedding ψ := isEmbedding_torusParametrisation hφ
  have hbd : range ψ = (𝓡∂ 3).boundary M := range_torusParametrisation hφ
  obtain ⟨Κ, push, hp⟩ := exists_isPush hψ hbd
  obtain ⟨Q, hQc, hQ, hQs⟩ := exists_planeLift hφ
  obtain ⟨G, hGe, hG, hG01⟩ := exists_layerAnnuli hp hQ hφ hQc
  have hpi := hp.isEmbedding.injective
  have hpc := hp.isEmbedding.continuous
  have hα' := hα.map (g := push) hpc.continuousOn hpi.injOn
  have hβ' := hβ.map (g := push) hpc.continuousOn hpi.injOn
  obtain ⟨Dα, hDα, hDαd⟩ := exists_curveDiscs hα'
  obtain ⟨Dβ, hDβ, hDβd⟩ := exists_curveDiscs hβ'
  let r₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let σ : Fin (H.alphaCount + 1 + 1) ≃ Fin H.alphaCount ⊕ Fin (2 * 1) := circleIndex.symm
  let τ : Fin (H.alphaCount + 1) → Fin H.genus ⊕ Empty :=
    fun j => .inl (j.cast (add_comm _ _))
  let a : Fin (H.alphaCount + 1) → Circle → M := fun j => Dβ (τ j) ∘ circleRim
  let b : Fin (H.alphaCount + 1 + 1) → Circle → M := fun j => Dα (σ j) ∘ circleRim
  let l : Fin 2 → Circle → M := fun s u => G s (u, r₀)
  have hl : ∀ (s : Fin 2) (t : ℝ),
      l s (Circle.exp (2 * Real.pi * t)) = push (φ (shears 0 (axisPoint s t))) := fun s t => by
    rw [← layerPoint_one hp hQ]
    simpa [l, r₀] using hG s t r₀
  have har : ∀ j, range (a j) = push '' (e '' range (H.beta (j.cast (add_comm _ _)))) := fun j =>
    (hDβ (τ j)).2.2.2.2
  refine ⟨e, Hα, Hβ, turn, Κ, push, a, b, l, hP, hp, har, fun i => ?_, hl, ?_⟩
  · simp only [b, σ, Equiv.symm_apply_apply]
    exact (hDα i).2.2.2.2
  intro C U
  -- the two pieces
  have hmU : ∀ {y}, push y ∈ U ↔ y ∈ Hα := hpi.mem_set_image
  have hmC : ∀ {y}, push y ∈ C ↔ y ∈ Hβ ∨ y ∈ range ψ := fun {y} => by
    constructor
    · rintro (⟨x, hx, he⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, he⟩)
      · exact .inl (hpi he ▸ hx)
      · exact .inr ⟨z, ((hp.apply_eq_layer_iff ht).1 he.symm).2.symm⟩
    · rintro (hy | ⟨z, rfl⟩)
      · exact .inl (mem_image_of_mem push hy)
      · exact .inr ⟨(z, 1), ⟨mem_univ z, right_mem_Icc.2 zero_le_one⟩, (hp.apply_boundary z).symm⟩
  have hαbd : ∀ {z}, ψ z ∈ Hα ↔ z ∈ Surface.markedComplement torusCircle := fun {z} => by
    rw [← hψ.injective.mem_set_image, ← hP.fst_boundary, Set.mem_inter_iff,
      and_iff_left (mem_range_self z)]
  have hβbd : ∀ {z}, ψ z ∈ Hβ ↔ z ∈ Surface.markedDisc torusCircle := fun {z} => by
    rw [← hψ.injective.mem_set_image, ← hP.snd_boundary, Set.mem_inter_iff,
      and_iff_left (mem_range_self z)]
  have hboth : ∀ {y}, y ∈ Hα → y ∈ Hβ →
      y ∈ e '' {H.puncture}ᶜ ∨ ∃ t, ψ (Surface.markedCircle torusCircle t) = y := fun h1 h2 =>
    hP.inter_eq.le ⟨h1, h2⟩
  have hsurf : ∀ {x}, x ≠ H.puncture → e x ∈ Hα ∧ e x ∈ Hβ := fun hx =>
    hP.inter_eq.ge (.inl (mem_image_of_mem e hx))
  have hCU : C ∩ U = push '' (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle) := by
    ext y
    constructor
    · rintro ⟨hC, x, hx, rfl⟩
      refine mem_image_of_mem push ?_
      rcases hmC.1 hC with h | ⟨z, rfl⟩
      · exact (hboth hx h).imp id fun ⟨t, ht⟩ => ht ▸ mem_image_of_mem ψ (markedCircle_mem t).2
      · exact .inr (mem_image_of_mem ψ (hαbd.1 hx))
    · rintro ⟨x, (⟨v, hv, rfl⟩ | ⟨z, hz, rfl⟩), rfl⟩
      · exact ⟨hmC.2 (.inl (hsurf hv).2), hmU.2 (hsurf hv).1⟩
      · exact ⟨hmC.2 (.inr (mem_range_self z)), hmU.2 (hαbd.2 hz)⟩
  refine ⟨hCU, fun htr => ?_⟩
  have : CompactSpace torusCircle.Surface := Quot.compactSpace
  have hCc : IsClosed C := (hP.isCompact_snd.image hpc).isClosed.union
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn hp.continuousOn_layer).isClosed
  have hUc : IsClosed U := (hP.isCompact_fst.image hpc).isClosed
  have hpbd : ∀ y, push y ∉ (𝓡∂ 3).boundary M := fun y hm => by
    obtain ⟨z, hz⟩ := hbd.ge hm
    exact disjoint_left.1 hp.disjoint (mem_range_self y)
      ⟨(z, 0), ⟨mem_univ z, le_rfl, one_pos⟩, (hp.apply_zero z).trans hz⟩
  -- the curves
  have haS : ∀ j, range (a j) ⊆ C ∩ U := fun j => by
    rw [har, hCU]
    refine image_mono fun y hy => .inl ((image_mono ?_) hy)
    rintro _ ⟨u, rfl⟩ he
    exact beta_notMem H _ u ((mem_singleton_iff.1 he).symm ▸ H.endChart_spec.1)
  have hloop : ∀ {x : ℝ × ℝ}, ((∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n) →
      φ (shears 0 x) ∈ Hα ∧ φ (shears 0 x) ∉ Hβ := fun {x} hx => by
    have hn : Q (shears 0 x) ∉ Surface.markedDisc torusCircle := fun hm =>
      apply_shears_zero_notMem hφ hx ⟨_, hm, hQ _⟩
    rw [← hQ]
    exact ⟨hαbd.2 (mem_markedComplement_of_notMem hn), fun hm => hn (hβbd.1 hm)⟩
  have haxis : ∀ (s : Fin 2) (t : ℝ),
      (∃ n : ℤ, (axisPoint s t).1 = n) ∨ ∃ n : ℤ, (axisPoint s t).2 = n := fun s t => by
    fin_cases s
    exacts [.inl ⟨0, by simp [axisPoint]⟩, .inr ⟨0, by simp [axisPoint]⟩]
  have hGeq : ∀ s (p : Circle × Icc (0 : ℝ) 1), ∃ t,
      G s p = layerPoint Κ Q (axisPoint s t, 1 - p.2) := fun s ⟨u, r⟩ => by
    refine ⟨Complex.arg u / (2 * π), ?_⟩
    conv_lhs => rw [← Circle.exp_arg u, show Complex.arg u = 2 * π * (Complex.arg u / (2 * π)) by
      rw [mul_div_cancel₀ _ (by positivity)]]
    exact hG s _ r
  have hI : ∀ r : Icc (0 : ℝ) 1, (1 - r : ℝ) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
  have hlayC : ∀ {x : ℝ × ℝ} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → layerPoint Κ Q (x, t) ∈ C :=
    fun {x t} ht => .inr ⟨_, ⟨mem_univ _, ht⟩, rfl⟩
  have hGU : ∀ s u r, G s (u, r) ∈ U ↔ (r : ℝ) = 0 := fun s u r => by
    obtain ⟨t, ht⟩ := hGeq s (u, r)
    rw [ht]
    constructor
    · rintro ⟨y, -, he⟩
      linarith [((apply_eq_layerPoint_iff hp hQ (hI r)).1 he).1]
    · intro h0
      rw [h0, sub_zero, layerPoint_one hp hQ]
      exact hmU.2 (hloop (haxis s t)).1
  have hDG : ∀ i s, Disjoint (range (Dβ i)) (range (G s)) := fun i s => by
    rw [disjoint_left]
    rintro y hy ⟨p, rfl⟩
    obtain ⟨t, ht⟩ := hGeq s p
    obtain ⟨x, hx, he⟩ := (hDβ i).2.2.1 hy
    rw [ht] at he
    obtain ⟨-, rfl⟩ := (apply_eq_layerPoint_iff hp hQ (hI p.2)).1 he
    exact (hloop (haxis s t)).2 hx
  have hlS : ∀ s, range (l s) ⊆ C ∩ U := fun s => by
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := hGeq s (u, r₀)
    refine ⟨?_, (hGU s u r₀).2 rfl⟩
    change G s (u, r₀) ∈ C
    rw [ht]
    exact hlayC (hI r₀)
  -- the handlebody
  have hF : IsClosed (push '' (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle)) :=
    hCU ▸ hCc.inter hUc
  have hFt : _root_.Surface.IsOfType
      ↥(push '' (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle))
      (H.alphaCount + 1 + 1) 0 0 := by
    rw [show H.alphaCount + 1 + 1 = H.genus + 1 by
      simp [AnalyticBorderedDiagram.genus]; omega]
    exact (isOfType_outsideSurface hP).of_homeomorph (hp.isEmbedding.homeomorphImage _)
  have hdisjα : Pairwise fun i i' =>
      Disjoint (push '' alphaCurve H e ψ i) (push '' alphaCurve H e ψ i') := fun i i' hne => by
    change Disjoint _ _
    rw [← (hDα i).2.2.2.2, ← (hDα i').2.2.2.2]
    exact (hDαd hne).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  have hsimple : ∀ i, _root_.Surface.IsSimpleClosedCurve
      (Subtype.val ⁻¹' (push '' alphaCurve H e ψ i) :
        Set (push '' (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle))) := fun i => by
    have hm : ∀ u, Dα i (circleRim u) ∈ push '' (e '' {H.puncture}ᶜ ∪
        ψ '' Surface.markedComplement torusCircle) := fun u => ((hDα i).2.2.2.1 _).2 (Circle.norm_coe u)
    refine ⟨_, ((hDα i).1.comp isEmbedding_circleRim).codRestrict _ hm, ?_⟩
    ext ⟨y, hy⟩
    rw [mem_preimage, ← (hDα i).2.2.2.2]
    simp
  obtain ⟨Φ, hΦ⟩ := hα'.exists_homeomorph_handlebody σ hF hFt hsimple hdisjα
    (FarFloer.LensSpace.isConnected_sdiff_curves hα')
  have hUiff : ∀ {y}, y ∈ U →
      (y ∈ C ↔ y ∈ push '' (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle)) :=
    fun {y} hy => ⟨fun h => hCU.le ⟨h, hy⟩, fun h => (hCU.ge h).1⟩
  have hbr : ∀ j, range (b j) = push '' alphaCurve H e ψ (σ j) := fun j => (hDα _).2.2.2.2
  have hbu : (⋃ j, range (b j)) = ⋃ i, push '' alphaCurve H e ψ i := by
    simp_rw [hbr]
    exact σ.surjective.iUnion_comp fun i => push '' alphaCurve H e ψ i
  have hlr : (⋃ s, range (l s)) = push '' ⋃ s, range fun t => φ (shears 0 (axisPoint s t)) := by
    rw [image_iUnion]
    refine iUnion_congr fun s => ?_
    rw [← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun u => ?_) (range_subset_iff.2 fun t => ⟨_, hl s t⟩)
    refine ⟨Complex.arg u / (2 * π), (hl s _).symm.trans (congrArg (l s) ?_)⟩
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  have hau : (⋃ j, range (a j)) = push '' (e '' H.betaSet) := by
    rw [AnalyticBorderedDiagram.betaSet, image_iUnion, image_iUnion]
    simp_rw [har]
    exact (finCongr (add_comm H.alphaCount 1)).surjective.iUnion_comp fun j =>
      push '' (e '' range (H.beta j))
  refine .of_curves hφ (eq_univ_of_forall fun y => ?_) hCc
    ⟨Φ, fun x => (hUiff x.2).trans (hΦ x)⟩ (disjoint_left.2 fun _ ⟨y, _, hy⟩ hm => hpbd y (hy ▸ hm))
    (fun j => ⟨(hDα _).1.comp isEmbedding_circleRim, ?_⟩) (fun j j' hne => ?_) (fun j => ?_) ?_
    ⟨fun i => ⟨(hDβ _).1.comp isEmbedding_circleRim, haS i⟩,
      fun s => ⟨(hGe s).comp (isEmbedding_prodMkLeft r₀), hlS s⟩⟩
    ⟨fun i i' hne => ?_, fun i s => ?_, ?_, ?_⟩ ?_ htr (by
      rw [hCU, hau, hlr, ← image_union, ← image_sdiff hpi]
      exact (isConnected_outsideSurface_sdiff hφ hP).image push hpc.continuousOn)
  · rcases hp.exists_eq y with ⟨x, rfl⟩ | ⟨p, hp', rfl⟩
    · exact ((hP.union_eq.ge (mem_univ x) : x ∈ Hα ∪ Hβ)).elim (fun h => .inr (hmU.2 h))
        fun h => .inl (hmC.2 (.inl h))
    · exact .inl (.inr ⟨p, ⟨hp'.1, Ico_subset_Icc_self hp'.2⟩, rfl⟩)
  · rw [hbr, hCU]
    exact hα'.curve_subset _
  · change Disjoint (range (b j)) (range (b j'))
    rw [hbr, hbr]
    exact hdisjα (σ.injective.ne hne)
  · refine ⟨Dα (σ j), (hDα _).1, (hDα _).2.2.1, fun z => ?_, fun z u hzu => ?_⟩
    · rw [hUiff ((hDα _).2.2.1 (mem_range_self z))]
      exact (hDα _).2.2.2.1 z
    · rw [show z = circleRim u from Subtype.ext hzu]
      rfl
  · rw [hCU, hbu]
    exact FarFloer.LensSpace.isConnected_sdiff_curves hα'
  · exact (hDβd fun h => hne (Fin.cast_injective _ (Sum.inl_injective h))).mono
      (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · exact (hDG (τ i) s).mono (range_comp_subset_range _ _)
      (range_subset_iff.2 fun u => mem_range_self (f := G s) (u, r₀))
  · ext y
    constructor
    · rintro ⟨⟨u, rfl⟩, u', hu⟩
      obtain ⟨h1, -, -⟩ := (hG01 _ _).1 hu.symm
      exact mem_singleton_iff.2 (by simp only [l] at h1 ⊢; rw [h1])
    · rintro rfl
      exact ⟨mem_range_self _, 1, ((hG01 (1, r₀) (1, r₀)).2 ⟨rfl, rfl, rfl⟩).symm⟩
  · exact ((hG01 (1, r₀) (1, r₀)).2 ⟨rfl, rfl, rfl⟩).symm
  -- the discs, the annuli and the ball
  refine ⟨fun i => Dβ (τ i), G, fun i => ⟨(hDβ _).1, ?_, ?_, fun z => ?_, fun z u hzu => ?_⟩,
    fun i i' hne => hDβd fun h => hne (Fin.cast_injective _ (Sum.inl_injective h)),
    fun i s => hDG _ s, fun s => ⟨hGe s, ?_, fun u r => ?_, fun u r => ?_, fun u => rfl,
      fun t => ?_⟩, hG01, ?_⟩
  · exact (hDβ _).2.2.1.trans fun y ⟨x, hx, he⟩ => he ▸ hmC.2 (.inl hx)
  · exact disjoint_left.2 fun y hy hm => by
      obtain ⟨x, -, rfl⟩ := (hDβ (τ i)).2.2.1 hy
      exact hpbd x hm
  · change Dβ (τ i) z ∈ U ↔ _
    refine ⟨fun hz => ((hDβ (τ i)).2.2.2.1 z).1 ?_, fun hz => (haS i ?_).2⟩
    · obtain ⟨x, hx, he⟩ := (hDβ (τ i)).2.2.1 (mem_range_self z)
      rw [← he] at hz ⊢
      exact mem_image_of_mem push ((hboth (hmU.1 hz) hx).imp id fun ⟨t, ht⟩ =>
        ht ▸ mem_image_of_mem ψ (markedCircle_mem t).1)
    · show Dβ (τ i) z ∈ range (a i)
      rw [show a i = Dβ (τ i) ∘ circleRim from rfl, range_comp, range_circleRim]
      exact mem_image_of_mem _ hz
  · rw [show z = circleRim u from Subtype.ext hzu]
    rfl
  · rintro _ ⟨p, rfl⟩
    obtain ⟨t, ht⟩ := hGeq s p
    exact ht ▸ hlayC (hI p.2)
  · exact (hGU s u r).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · obtain ⟨t, ht⟩ := hGeq s (u, r)
    rw [ht, layerPoint_mem_iff hp hQ hφ (hI r), sub_eq_zero]
    exact ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
  · rw [hG s t 1]
    simp [layerPoint_zero hp hQ]
  -- the ball
  obtain ⟨m, hmc, hmi, hms, hmφ⟩ := exists_markedLift hφ hμ
  set B₀ : Set E3 := ball 0 1 ∪ lβ '' ball 0 1
  have hB₀ : B₀ ⊆ closedBall (0 : E3) 1 := union_subset ball_subset_closedBall
    (image_subset_iff.2 fun z hz =>
      sphere_subset_closedBall (hlβ.mapsTo_lift (ball_subset_closedBall hz)))
  have hlift : ∀ z ∈ closedBall (0 : E2) 1, Gβ (lβ z) = ψ (μ z) := hlβ.apply_lift
  have hoff : ∀ y ∈ B₀, ∀ p, ∀ v ∈ closedBall (0 : E2) 1, y ≠ dβ p v := by
    rintro y (hy | ⟨z, hz, rfl⟩) p v hv he
    · exact (mem_ball_zero_iff.1 hy).ne
        (he ▸ mem_sphere_zero_iff_norm.1 (hβ.mapsTo_disc p hv))
    · have hz' := ball_subset_closedBall hz
      have hm : Gβ (dβ p v) = ψ (μ z) := by rw [← he, hlift z hz']
      have hFz : ψ (μ z) ∈ e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc torusCircle :=
        hlβ.mapsTo_disc hz'
      have hc : ψ (μ z) ∈ betaCurve H e p.1 := hm ▸ (hβ.apply_rim_mem p
        (hβ.mem_sphere_of_disc_mem hv (hm ▸ hFz))).2
      obtain ⟨q, -⟩ := hlβ.exists_edge z hz' _ hc
      exact q.1.elim
  have hinside : ∀ y ∈ B₀, Gβ y ∉ Hα := by
    rintro y (hy | ⟨z, hz, rfl⟩) hm
    · refine (mem_ball_zero_iff.1 hy).ne (mem_sphere_zero_iff_norm.1
        ((hβ.mem_iff (ball_subset_closedBall hy)).1 ?_).1)
      exact (hboth hm (hβ.image_eq ▸ mem_image_of_mem Gβ (ball_subset_closedBall hy))).imp id
        fun ⟨t, ht⟩ => ht ▸ mem_image_of_mem ψ (markedCircle_mem t).1
    · have hz' := ball_subset_closedBall hz
      rw [hlift z hz'] at hm
      rcases hboth hm (hβbd.2 (hμ₂ ▸ mem_image_of_mem μ hz')) with ⟨x, hx, he⟩ | ⟨t, ht⟩
      · exact hP.ne_boundary hx _ he
      · obtain ⟨v, hv, hvt⟩ := hμ₃.ge (mem_range_self t)
        rcases hμ₁.eq_or_of_apply_eq (sphere_subset_closedBall hv.1) hz'
          (hvt.trans (hψ.injective ht)) with rfl | ⟨s, -⟩
        · exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hv.1)
        · exact s.elim
  have hdiscs : ∀ {y}, y ∈ closedBall (0 : E3) 1 → push (Gβ y) ∈ ⋃ i, range (Dβ (τ i)) →
      ∃ p, ∃ v ∈ closedBall (0 : E2) 1, y = dβ p v := fun {y} hy hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [(hDβ _).2.1] at hi
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hi
    rcases hβ.eq_or_of_apply_eq hy (hβ.disc_mem_closedBall _ hv) (hpi he).symm with
      rfl | ⟨j, s, v', hv', e1, -⟩
    exacts [⟨_, v, hv, rfl⟩, ⟨_, v', hv', e1⟩]
  have hR : C \ (U ∪ (𝓡∂ 3).boundary M ∪ (⋃ i, range (Dβ (τ i))) ∪ ⋃ s, range (G s)) =
      (push ∘ Gβ) '' B₀ ∪
        layerPoint Κ Q '' ((Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hn⟩
      simp only [mem_union, not_or] at hn
      obtain ⟨⟨⟨hnU, hnbd⟩, hnD⟩, hnG⟩ := hn
      have hupper : ∀ x ∈ Hβ, push x = y → y ∈ (push ∘ Gβ) '' B₀ := fun x hx he => by
        obtain ⟨w, hw, rfl⟩ := hβ.image_eq.ge hx
        refine ⟨w, ?_, he⟩
        by_cases hwb : w ∈ ball (0 : E3) 1
        · exact .inl hwb
        have hws : w ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2
          ((mem_closedBall_zero_iff.1 hw).antisymm (not_lt.1 fun h => hwb (mem_ball_zero_iff.2 h)))
        have hwd : ∀ p, ∀ v ∈ closedBall (0 : E2) 1, w ≠ dβ p v := fun ⟨i, s⟩ v hv hwv => by
          obtain i | i := i
          swap
          · exact i.elim
          refine hnD (mem_iUnion.2 ⟨i.cast (add_comm _ _), ?_⟩)
          rw [show τ (i.cast (add_comm _ _)) = .inl i from rfl, (hDβ _).2.1]
          refine ⟨_, mem_image_of_mem _ hv, ?_⟩
          rw [← he, hwv]
          cases s
          exacts [congrArg push (hβ.apply_disc _ v hv), rfl]
        rcases (hβ.mem_iff hw).2 ⟨hws, fun p ⟨v, hv, hv'⟩ =>
          hwd p v (ball_subset_closedBall hv) hv'.symm⟩ with ⟨x, hx', hxe⟩ | ⟨z, hz, hze⟩
        · exact absurd (he ▸ hmU.2 (hxe ▸ (hsurf hx').1)) hnU
        obtain ⟨v, hv, rfl⟩ := hμ₂.ge hz
        have hv1 : ‖v‖ < 1 := (mem_closedBall_zero_iff.1 hv).lt_of_ne fun hv1 => by
          obtain ⟨t, ht⟩ := hμ₃.le (mem_image_of_mem μ
            (⟨mem_sphere_zero_iff_norm.2 hv1, by simp⟩ : v ∈ freeRim _))
          exact hnU (he ▸ hmU.2 (hze ▸ hαbd.2 (ht ▸ (markedCircle_mem t).2)))
        refine .inr ⟨v, mem_ball_zero_iff.2 hv1, ?_⟩
        rcases hβ.eq_or_of_apply_eq (sphere_subset_closedBall (hlβ.mapsTo_lift hv)) hw
          ((hlift v hv).trans hze) with h | ⟨j, s, v', hv', -, e2⟩
        exacts [h, absurd e2 (hwd _ v' hv')]
      rcases hy with ⟨x, hx, he⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      · exact .inl (hupper x hx he)
      obtain ⟨x', rfl⟩ := hQs z
      obtain ⟨x, rfl⟩ := (shears (1 - t)).surjective x'
      rcases ht.2.eq_or_lt with rfl | ht1
      · by_cases hm : Q (shears (1 - 1) x) ∈ Surface.markedDisc torusCircle
        · exact .inl (hupper _ (hβbd.2 hm) (hp.apply_boundary _))
        · exact absurd ((hp.apply_boundary _) ▸
            hmU.2 (hαbd.2 (mem_markedComplement_of_notMem hm))) hnU
      refine .inr ⟨((Int.fract x.1, Int.fract x.2), t), ⟨?_, lt_of_le_of_ne ht.1 fun h => hnbd
        ((layerPoint_mem_iff hp hQ hφ ht).2 h.symm), ht1⟩, ?_⟩
      · have hgrid : ¬((∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n) := fun hg => hnG (by
          obtain ⟨s, t', hst⟩ := exists_isTranslate_axisPoint hg
          refine mem_iUnion.2 ⟨s, (Circle.exp (2 * π * t'),
            ⟨1 - t, by linarith [ht.2], by linarith [ht.1]⟩), ?_⟩
          rw [hG, sub_sub_cancel]
          exact (layerPoint_eq_iff hp hQ hφ ht ht).2 ⟨rfl, hst.symm⟩)
        refine ⟨⟨(Int.fract_nonneg _).lt_of_ne fun h => hgrid (.inl ⟨⌊x.1⌋, ?_⟩),
          Int.fract_lt_one _⟩, (Int.fract_nonneg _).lt_of_ne fun h => hgrid (.inr ⟨⌊x.2⌋, ?_⟩),
          Int.fract_lt_one _⟩
        · linarith [Int.floor_add_fract x.1]
        · linarith [Int.floor_add_fract x.2]
      · exact (layerPoint_eq_iff hp hQ hφ ht ht).2 ⟨rfl, -⌊x.1⌋, -⌊x.2⌋,
          Prod.ext (by simp [Int.fract, sub_eq_add_neg]) (by simp [Int.fract, sub_eq_add_neg])⟩
    · rintro _ (⟨y, hy, rfl⟩ | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
      · refine ⟨hmC.2 (.inl (hβ.image_eq ▸ mem_image_of_mem Gβ (hB₀ hy))), ?_⟩
        rintro (((hm | hm) | hm) | hm)
        · exact hinside y hy (hmU.1 hm)
        · exact hpbd _ hm
        · obtain ⟨p, v, hv, he⟩ := hdiscs (hB₀ hy) hm
          exact hoff y hy p v hv he
        · obtain ⟨s, p, he⟩ := mem_iUnion.1 hm
          obtain ⟨t, ht⟩ := hGeq s p
          rw [ht] at he
          refine hinside y hy ?_
          rw [((apply_eq_layerPoint_iff hp hQ (hI p.2)).1 he.symm).2]
          exact (hloop (haxis s t)).1
      · have htI := Ioo_subset_Icc_self ht
        refine ⟨hlayC htI, ?_⟩
        rintro (((⟨y, -, he⟩ | hm) | hm) | hm)
        · exact ht.2.ne ((apply_eq_layerPoint_iff hp hQ htI).1 he).1
        · exact ht.1.ne' ((layerPoint_mem_iff hp hQ hφ htI).1 hm)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          obtain ⟨y, -, he⟩ := (hDβ _).2.2.1 hi
          exact ht.2.ne ((apply_eq_layerPoint_iff hp hQ htI).1 he).1
        · obtain ⟨s, p, he⟩ := mem_iUnion.1 hm
          obtain ⟨t', ht'⟩ := hGeq s p
          rw [ht'] at he
          obtain ⟨-, i, j, hij⟩ := (layerPoint_eq_iff hp hQ hφ htI (hI p.2)).1 he.symm
          have key : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 → ∀ n : ℤ, c ≠ n := fun {c} hc n e => by
            have h1 : (0 : ℤ) < n := by exact_mod_cast e ▸ hc.1
            have h2 : n < (1 : ℤ) := by exact_mod_cast e ▸ hc.2
            omega
          rcases haxis s t' with ⟨n, hn⟩ | ⟨n, hn⟩
          · exact key hx.1 (n + i) (by rw [hij]; simp [hn])
          · exact key hx.2 (n + j) (by rw [hij]; simp [hn])
  rw [hR]
  have hL := continuousOn_layerPoint hp hQc
  refine nonempty_homeomorph_stackedBall (B := push ∘ Gβ) (l := lβ) (m := m)
    (hpc.comp_continuousOn hβ.continuousOn_map) (hL.mono fun q hq => ⟨mem_univ _, hq.2⟩)
    hlβ.continuousOn_lift hlβ.injOn_lift hlβ.mapsTo_lift hmc hmi
    (fun z hz => prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hms hz))
    (fun z hz => by rw [layerPoint_one hp hQ, comp_apply, hlift z hz, hmφ z hz]) ?_ ?_ ?_
  · intro y hy y' hy' he
    exact (hβ.eq_or_of_apply_eq (hB₀ hy) (hB₀ hy') (hpi he)).resolve_right
      fun ⟨j, s, v, hv, e1, _⟩ => hoff y hy _ v hv e1
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ he
    obtain ⟨rfl, i, j, hij⟩ := (layerPoint_eq_iff hp hQ hφ (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self ht')).1 he
    have key : ∀ {c c' : ℝ} {n : ℤ}, c ∈ Ioo (0 : ℝ) 1 → c' ∈ Ioo (0 : ℝ) 1 → c = c' + n →
        c = c' := fun {c c' n} hc hc' e => by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith [hc.1, hc'.2] : (-1 : ℝ) < n)
      have h2 : n < (1 : ℤ) := by exact_mod_cast (by linarith [hc.2, hc'.1] : (n : ℝ) < 1)
      rw [e, show n = 0 by omega]
      simp
    exact Prod.ext (Prod.ext (key hx.1 hx'.1 (congrArg Prod.fst hij))
      (key hx.2 hx'.2 (congrArg Prod.snd hij))) rfl
  · rw [disjoint_left]
    rintro _ ⟨y, -, rfl⟩ ⟨⟨x, t⟩, ⟨-, ht⟩, he⟩
    exact ht.2.ne ((apply_eq_layerPoint_iff hp hQ (Ioo_subset_Icc_self ht)).1 he.symm).1

end FloerTheory.BorderedUniqueness

end
