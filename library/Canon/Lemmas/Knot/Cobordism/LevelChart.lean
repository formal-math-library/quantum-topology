/-
Graphs in regular level sets, and the parametrizations of surfaces that they give.
-/
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Parametrizations of regular level sets

Near a zero of a smooth function `H` of three real variables at which the derivative in the first
variable does not vanish, the zero set of `H` is the graph of a smooth function of the other two
variables: `Knot.exists_graph_of_fderiv_ne_zero`.  Placed in a normed space by a linear map with
a linear left inverse, such a graph is a parametrized piece of the image of the zero set:
`Knot.graph_chart`.  These are the parametrizations of the surfaces `x₂ = 0`, `G (x₀, x₁, t) = 0`
of `ℝ³ × ℝ` at their regular points.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot

/-- The inverse of the linear map `v ↦ (D v, v.2)` of `ℝ × ℝ × ℝ`, for a linear form `D` that
does not vanish on `(1, 0, 0)`. -/
def graphInv (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((D (1, 0, 0))⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      D.comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem graphInv_apply (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ × ℝ) :
    graphInv D w = ((D (1, 0, 0))⁻¹ * (w.1 - D (0, w.2)), w.2) := by
  simp [graphInv]

/-- A linear form on `ℝ × ℝ × ℝ` is determined by its values on `(1, 0, 0)` and on the vectors
with vanishing first coordinate. -/
theorem map_eq_fst_mul_add (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ × ℝ) :
    D v = v.1 * D (1, 0, 0) + D (0, v.2) := by
  have h : v = v.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + ((0 : ℝ), v.2) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, smul_eq_mul]

/-- The linear equivalence `v ↦ (D v, v.2)` of `ℝ × ℝ × ℝ`, for a linear form `D` that does not
vanish on `(1, 0, 0)`. -/
def graphEquiv (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (hD : D (1, 0, 0) ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse (D.prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    (graphInv D)
    (fun v => by
      rw [graphInv_apply]
      refine Prod.ext ?_ rfl
      show (D (1, 0, 0))⁻¹ * (D v - D (0, v.2)) = v.1
      rw [map_eq_fst_mul_add D v]
      field_simp
      ring)
    (fun w => by
      rw [graphInv_apply]
      refine Prod.ext ?_ rfl
      show D ((D (1, 0, 0))⁻¹ * (w.1 - D (0, w.2)), w.2) = w.1
      rw [map_eq_fst_mul_add D]
      field_simp
      ring)

theorem coe_graphEquiv (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (hD : D (1, 0, 0) ≠ 0) :
    (graphEquiv D hD : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) =
      D.prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := rfl

/-- **Implicit functions.** Near a zero `P₀` of a smooth function `H` of three real variables at
which the derivative in the first variable does not vanish, the zeros of `H` are the points of
the graph of a smooth function `ψ` of the last two variables: there are an open neighbourhood
`W` of `P₀`, which can be taken in any given neighbourhood `W₀`, and an open set `V` of the
plane such that the points `(ψ bc, bc)`, `bc ∈ V`, are zeros of `H` in `W`, and every zero of
`H` in `W` is one of them. -/
theorem exists_graph_of_fderiv_ne_zero {H : ℝ × ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {P₀ : ℝ × ℝ × ℝ} (h0 : H P₀ = 0) (hd : fderiv ℝ H P₀ (1, 0, 0) ≠ 0)
    {W₀ : Set (ℝ × ℝ × ℝ)} (hW₀ : IsOpen W₀) (hP₀ : P₀ ∈ W₀) :
    ∃ (W : Set (ℝ × ℝ × ℝ)) (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ), IsOpen W ∧ W ⊆ W₀ ∧ IsOpen V ∧
      P₀.2 ∈ V ∧ ψ P₀.2 = P₀.1 ∧ ContDiffOn ℝ ∞ ψ V ∧
      (∀ bc ∈ V, (ψ bc, bc) ∈ W ∧ H (ψ bc, bc) = 0) ∧
      ∀ P ∈ W, H P = 0 → P.2 ∈ V ∧ P.1 = ψ P.2 := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- the map `P ↦ (H P, P.2)` and its derivative
  set Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun P => (H P, P.2) with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := hH.prodMk contDiff_snd
  have hΨd : ∀ P, HasFDerivAt Ψ
      ((fderiv ℝ H P).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) P := fun P =>
    ((hH.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMk hasFDerivAt_snd
  have hΨd' : ∀ P (hP : fderiv ℝ H P (1, 0, 0) ≠ 0), HasFDerivAt Ψ
      (graphEquiv (fderiv ℝ H P) hP : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) P := fun P hP => by
    rw [coe_graphEquiv]
    exact hΨd P
  -- the local inverse
  set e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
    (hΨ.contDiffAt (x := P₀)).toOpenPartialHomeomorph Ψ (hΨd' P₀ hd) (by simp) with hedef
  have hecoe : ∀ P, e P = Ψ P := fun P => rfl
  have hP₀e : P₀ ∈ e.source :=
    (hΨ.contDiffAt (x := P₀)).mem_toOpenPartialHomeomorph_source (hΨd' P₀ hd) (by simp)
  -- the open set where the derivative in the first variable does not vanish
  have hcont : Continuous fun P => fderiv ℝ H P (1, 0, 0) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hNo : IsOpen {P : ℝ × ℝ × ℝ | fderiv ℝ H P (1, 0, 0) ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  set W : Set (ℝ × ℝ × ℝ) := e.source ∩ (W₀ ∩ {P | fderiv ℝ H P (1, 0, 0) ≠ 0}) with hWdef
  have hWo : IsOpen W := e.open_source.inter (hW₀.inter hNo)
  set T : Set (ℝ × ℝ × ℝ) := e.target ∩ e.symm ⁻¹' W with hTdef
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm hWo
  set V : Set (ℝ × ℝ) := (fun bc : ℝ × ℝ => ((0 : ℝ), bc)) ⁻¹' T with hVdef
  have hVo : IsOpen V := hTo.preimage (by fun_prop)
  set ψ : ℝ × ℝ → ℝ := fun bc => (e.symm (0, bc)).1 with hψdef
  -- points of the graph
  have hgraph : ∀ bc ∈ V, e.symm (0, bc) = (ψ bc, bc) ∧ e.symm (0, bc) ∈ W ∧
      H (e.symm (0, bc)) = 0 := by
    intro bc hbc
    have ht : ((0 : ℝ), bc) ∈ e.target := hbc.1
    have hr : Ψ (e.symm (0, bc)) = (0, bc) := e.right_inv ht
    have hr1 : H (e.symm (0, bc)) = 0 := congrArg Prod.fst hr
    have hr2 : (e.symm (0, bc)).2 = bc := congrArg Prod.snd hr
    exact ⟨Prod.ext rfl hr2, hbc.2, hr1⟩
  have hzero : ∀ P ∈ W, H P = 0 → P.2 ∈ V ∧ P.1 = ψ P.2 := by
    intro P hP hHP
    have hs : P ∈ e.source := hP.1
    have heP : e P = (0, P.2) := by
      rw [hecoe, hΨdef]
      exact Prod.ext hHP rfl
    have hl : e.symm (e P) = P := e.left_inv hs
    rw [heP] at hl
    have hmem : ((0 : ℝ), P.2) ∈ T := by
      refine ⟨?_, ?_⟩
      · rw [← heP]
        exact e.map_source hs
      · show e.symm (0, P.2) ∈ W
        rw [hl]
        exact hP
    refine ⟨hmem, ?_⟩
    show P.1 = (e.symm (0, P.2)).1
    rw [hl]
  have hP₀W : P₀ ∈ W := ⟨hP₀e, hP₀, hd⟩
  obtain ⟨hP₀V, hψ₀⟩ := hzero P₀ hP₀W h0
  refine ⟨W, V, ψ, hWo, fun P hP => hP.2.1, hVo, hP₀V, hψ₀.symm, ?_, fun bc hbc => ?_, hzero⟩
  · intro bc hbc
    obtain ⟨hg1, hg2, -⟩ := hgraph bc hbc
    have hne : fderiv ℝ H (e.symm (0, bc)) (1, 0, 0) ≠ 0 := hg2.2.2
    have hsymm : ContDiffAt ℝ ∞ e.symm (0, bc) :=
      e.contDiffAt_symm hbc.1 (hΨd' _ hne) hΨ.contDiffAt
    have hcomp : ContDiffAt ℝ ∞ (fun bc : ℝ × ℝ => (e.symm (0, bc)).1) bc :=
      contDiffAt_fst.comp bc (hsymm.comp bc (by fun_prop))
    exact hcomp.contDiffWithinAt
  · obtain ⟨hg1, hg2, hg3⟩ := hgraph bc hbc
    rw [← hg1]
    exact ⟨hg2, hg3⟩

/-- Along the graph of a function `ψ` in the zero set of `H`, the derivative of `H` vanishes on
the tangent vectors `(ψ' v, v)` of the graph. -/
theorem fderiv_graph_eq_zero {H : ℝ × ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ V)
    (hz : ∀ bc ∈ V, H (ψ bc, bc) = 0) {bc : ℝ × ℝ} (hbc : bc ∈ V) (v : ℝ × ℝ) :
    fderiv ℝ H (ψ bc, bc) (fderiv ℝ ψ bc v, v) = 0 := by
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ bc) bc :=
    ((hψ.differentiableOn (by simp) bc hbc).differentiableAt (hV.mem_nhds hbc)).hasFDerivAt
  have hg : HasFDerivAt (fun bc' : ℝ × ℝ => (ψ bc', bc'))
      ((fderiv ℝ ψ bc).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) bc :=
    hψd.prodMk (hasFDerivAt_id bc)
  have hHd : HasFDerivAt H (fderiv ℝ H (ψ bc, bc)) (ψ bc, bc) :=
    (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun bc' : ℝ × ℝ => H (ψ bc', bc'))
      ((fderiv ℝ H (ψ bc, bc)).comp
        ((fderiv ℝ ψ bc).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) bc :=
    HasFDerivAt.comp (f := fun bc' : ℝ × ℝ => (ψ bc', bc')) bc hHd hg
  have hev : (fun bc' : ℝ × ℝ => H (ψ bc', bc')) =ᶠ[𝓝 bc] fun _ => (0 : ℝ) := by
    filter_upwards [hV.mem_nhds hbc] with bc' hbc'
    exact hz bc' hbc'
  have h0 : HasFDerivAt (fun bc' : ℝ × ℝ => H (ψ bc', bc'))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) bc := (hasFDerivAt_const (0 : ℝ) bc).congr_of_eventuallyEq hev
  have := hcomp.unique h0
  have h2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) this
  simpa using h2

/-- **Graphs are parametrized pieces.** Let `j` be a linear map of `ℝ × ℝ × ℝ` to a normed space
`E` with a linear left inverse `r`, and let `S` be the image under `j` of the zero set of `H`.
A graph `bc ↦ (ψ bc, bc)` over an open set `V` that consists of zeros of `H` and contains every
zero of `H` in an open set `W` through which it passes gives the parametrization
`bc ↦ j (ψ bc, bc)` of a piece of `S`: it is smooth and injective on `V`, it maps the open
subsets of `V` onto the parts of `S` in open sets, and its derivative is
`v ↦ j (ψ' v, v)`. -/
theorem graph_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : (ℝ × ℝ × ℝ) →L[ℝ] E) (r : E →L[ℝ] ℝ × ℝ × ℝ) (hrj : ∀ P, r (j P) = P)
    {H : ℝ × ℝ × ℝ → ℝ} {S : Set E} (hS : ∀ x, x ∈ S ↔ j (r x) = x ∧ H (r x) = 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) {V : Set (ℝ × ℝ)} (hV : IsOpen V) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ V) (hg : ∀ bc ∈ V, (ψ bc, bc) ∈ W ∧ H (ψ bc, bc) = 0)
    (hz : ∀ P ∈ W, H P = 0 → P.2 ∈ V ∧ P.1 = ψ P.2) :
    ContDiffOn ℝ ∞ (fun bc => j (ψ bc, bc)) V ∧ Set.InjOn (fun bc => j (ψ bc, bc)) V ∧
      (∀ V' ⊆ V, IsOpen V' → ∃ U : Set E, IsOpen U ∧ (fun bc => j (ψ bc, bc)) '' V' = S ∩ U) ∧
      ∀ bc ∈ V, ∀ v, fderiv ℝ (fun bc => j (ψ bc, bc)) bc v = j (fderiv ℝ ψ bc v, v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact j.contDiff.comp_contDiffOn (hψ.prodMk contDiffOn_id)
  · intro bc hbc bc' hbc' h
    have h' := congrArg r h
    simp only [hrj] at h'
    exact congrArg Prod.snd h'
  · intro V' hV' hV'o
    refine ⟨r ⁻¹' (W ∩ Prod.snd ⁻¹' V'), (hW.inter (hV'o.preimage continuous_snd)).preimage
      r.continuous, ?_⟩
    ext x
    constructor
    · rintro ⟨bc, hbc, rfl⟩
      obtain ⟨h1, h2⟩ := hg bc (hV' hbc)
      refine ⟨(hS _).2 ⟨by rw [hrj], by rw [hrj]; exact h2⟩, ?_⟩
      show r (j (ψ bc, bc)) ∈ W ∩ Prod.snd ⁻¹' V'
      rw [hrj]
      exact ⟨h1, hbc⟩
    · rintro ⟨hx, hxW, hxV'⟩
      obtain ⟨hx1, hx2⟩ := (hS x).1 hx
      obtain ⟨-, h4⟩ := hz (r x) hxW hx2
      refine ⟨(r x).2, hxV', ?_⟩
      show j (ψ (r x).2, (r x).2) = x
      rw [← h4]
      exact hx1
  · intro bc hbc v
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ bc) bc :=
      ((hψ.differentiableOn (by simp) bc hbc).differentiableAt (hV.mem_nhds hbc)).hasFDerivAt
    have hgd : HasFDerivAt (fun bc' : ℝ × ℝ => (ψ bc', bc'))
        ((fderiv ℝ ψ bc).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) bc :=
      hψd.prodMk (hasFDerivAt_id bc)
    have hjd : HasFDerivAt (fun bc' : ℝ × ℝ => j (ψ bc', bc'))
        (j.comp ((fderiv ℝ ψ bc).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) bc :=
      HasFDerivAt.comp (f := fun bc' : ℝ × ℝ => (ψ bc', bc')) bc j.hasFDerivAt hgd
    rw [hjd.fderiv]
    rfl

end Knot
