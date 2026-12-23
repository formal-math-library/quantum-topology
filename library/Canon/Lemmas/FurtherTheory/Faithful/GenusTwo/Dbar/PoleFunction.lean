/-
Test functions with poles, and their averages over a family of cocompact groups.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Residue
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.SmoothWithin
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.CutPole

/-!
# Averages of test functions with poles

The average of a test function with finitely many poles is an automorphic function with poles.  If
the average of its derivative `∂̄` is zero, then it is holomorphic off the poles.

## Main definitions

* `FurtherTheory.Faithful.poleFunction`, `FurtherTheory.Faithful.poleFunctionBar`
* `FurtherTheory.Faithful.IsPoleFamily`

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.isSmoothWithin_average_poleFunction`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

/-- A holomorphic function integrated against the derivative of a cut-off pole. -/
theorem integral_mul_cutPoleBar {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g upperHalfPlaneSet) {q : ℂ}
    (hq : q ∈ upperHalfPlaneSet) :
    ∫ z in upperHalfPlaneSet, g z * cutPoleBar z q = -g q := by
  obtain ⟨L, hL, hLU, hL'⟩ := exists_isCompact_diagCutoff hq
  have hχ : ContDiff ℝ ∞ fun z => (diagCutoff z q : ℂ) := contDiff_iff_contDiffAt.2 fun z =>
    ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_diagCutoff hq).comp z
      (f := fun z => (z, q)) (by fun_prop))
  have h0 : ∀ z ∉ L, diagCutoff z q = 0 := fun z hz => by_contra fun hn =>
    hz (hL'.self_of_nhds z hn)
  have hgs : ContDiffOn ℝ ∞ g upperHalfPlaneSet :=
    (hg.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  set f : ℂ → ℂ := fun z => (diagCutoff z q : ℂ) * g z with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ L
    · exact hχ.contDiffAt.mul (hgs.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (hLU hz)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hz] with w hw
      rw [hf]
      simp only [h0 w hw, ofReal_zero, zero_mul]
  have hfc : HasCompactSupport f := HasCompactSupport.intro hL fun z hz => by
    simp only [hf, h0 z hz, ofReal_zero, zero_mul]
  have h1 := integral_wirtingerBar_div (φ := fun z => f (z + q))
    ((hfs.of_le (by exact_mod_cast le_top)).comp (contDiff_id.add contDiff_const))
    (hfc.comp_homeomorph (Homeomorph.addRight q))
  have h2 : ∀ z, wirtingerBar (fun z => f (z + q)) z = dzbar f (z + q) := fun z => by
    rw [← dzbar_eq_wirtingerBar, dzbar, dzbar, fderiv_comp_add_right]
  have h3 : diagCutoff q q = 1 := (eventually_diagCutoff_eq_one hq).self_of_nhds
  have h4 : ∀ z ∈ upperHalfPlaneSet, g z * cutPoleBar z q = (π : ℂ)⁻¹ * (dzbar f z / (z - q)) :=
    fun z hz => by
      have hd := hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
      have h5 := dzbar_mul (A := ℂ) hd (hχ.differentiable (by simp) z)
      have h6 : f = fun w => g w * (diagCutoff w q : ℂ) := funext fun w => mul_comm _ _
      rw [h6, h5, cutPoleBar, mul_inv]
      ring
  have h7 : ∀ z ∉ upperHalfPlaneSet, (π : ℂ)⁻¹ * (dzbar f z / (z - q)) = 0 := fun z hz => by
    have hfL : Function.support f ⊆ L := fun w hw => by_contra fun hn =>
      hw (by simp only [hf, h0 w hn, ofReal_zero, zero_mul])
    have : z ∉ tsupport f := fun hm => hz (hLU (closure_minimal hfL hL.isClosed hm))
    rw [(dz_of_notMem_tsupport this).2, zero_div, mul_zero]
  rw [setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet h4,
    setIntegral_eq_integral_of_forall_compl_eq_zero h7, integral_const_mul,
    ← integral_add_right_eq_self _ q]
  have hfq : f q = g q := by simp only [hf, h3, ofReal_one, one_mul]
  simp only [h2, zero_add, hfq] at h1
  simp only [add_sub_cancel_right, h1]
  field_simp

variable {Γ : Type*} [Group Γ] {E A σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [Fintype σ] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {V : E → ℂ → A} {p : σ → E → ℂ} {a : σ → E → A} {y : ℂ}

/-- A test function with cut-off poles. -/
def poleFunction (V : ℂ → A) (p : σ → ℂ) (a : σ → A) (y : ℂ) : A :=
  V y + ∑ i, cutPole y (p i) • a i

/-- The derivative `∂̄` of a test function with poles, off the poles. -/
def poleFunctionBar (V : ℂ → A) (p : σ → ℂ) (a : σ → A) (y : ℂ) : A :=
  dzbar V y + ∑ i, cutPoleBar y (p i) • a i

/-- A smooth family of test functions with poles. -/
structure IsPoleFamily (x₀ : E) (V : E → ℂ → A) (p : σ → E → ℂ) (a : σ → E → A) : Prop where
  contDiffAt : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry V) (x₀, y)
  exists_isCompact : ∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧ ∀ x, ∀ y ∉ L, V x y = 0
  contDiffAt_point : ∀ i, ContDiffAt ℝ ∞ (p i) x₀
  mem : ∀ i, p i x₀ ∈ upperHalfPlaneSet
  contDiffAt_coeff : ∀ i, ContDiffAt ℝ ∞ (a i) x₀

namespace IsPoleFamily

/-- The members of the family near the base point have support in one compact set. -/
theorem exists_support (h : IsPoleFamily x₀ V p a) : ∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧
    ∀ᶠ x in 𝓝 x₀, ∀ y ∉ L, V x y = 0 ∧ (∀ i, cutPole y (p i x) = 0) ∧
      poleFunctionBar (V x) (fun i => p i x) (fun i => a i x) y = 0 := by
  obtain ⟨L₀, hL₀, hLU₀, hV⟩ := h.exists_isCompact
  choose L hL hLU hL' using fun i => exists_isCompact_diagCutoff (h.mem i)
  refine ⟨L₀ ∪ ⋃ i, L i, hL₀.union (isCompact_iUnion hL),
    union_subset hLU₀ (iUnion_subset hLU), ?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ i, p i x ∈ upperHalfPlaneSet ∧
      ∀ u, diagCutoff u (p i x) ≠ 0 → u ∈ L i :=
    eventually_all.2 fun i => (h.contDiffAt_point i).continuousAt.eventually
      ((isOpen_upperHalfPlaneSet.eventually_mem (h.mem i)).and (hL' i))
  filter_upwards [h1] with x hx y hy
  have h2 : ∀ i, cutPole y (p i x) = 0 ∧ cutPoleBar y (p i x) = 0 := fun i =>
    cutPole_eq_zero (hx i).1 (by_contra fun hn => hy (Or.inr (mem_iUnion.2 ⟨i, (hx i).2 y hn⟩)))
  have hs : Function.support (V x) ⊆ L₀ := fun w hw => by_contra fun hn => hw (hV x w hn)
  have h3 : y ∉ tsupport (V x) := fun hm => hy (Or.inl (closure_minimal hs hL₀.isClosed hm))
  exact ⟨image_eq_zero_of_notMem_tsupport h3, fun i => (h2 i).1, by
    simp [poleFunctionBar, (dz_of_notMem_tsupport h3).2, h2]⟩

/-- The derivative `∂̄` off the poles is smooth everywhere. -/
theorem contDiffAt_bar (h : IsPoleFamily x₀ V p a) (y : ℂ) : ContDiffAt ℝ ∞
    (Function.uncurry fun x => poleFunctionBar (V x) (fun i => p i x) fun i => a i x) (x₀, y) := by
  refine (contDiffAt_dz_param (f := V) (h.contDiffAt y)).2.add (ContDiffAt.sum fun i _ => ?_)
  have h1 : ContDiffAt ℝ ∞ (fun q : E × ℂ => cutPoleBar q.2 (p i q.1)) (x₀, y) :=
    ContDiffAt.comp (x₀, y) (f := fun q : E × ℂ => (q.2, p i q.1))
      (contDiffAt_cutPoleBar (h.mem i))
      (contDiffAt_snd.prodMk ((h.contDiffAt_point i).comp (x₀, y) contDiffAt_fst))
  exact h1.smul ((h.contDiffAt_coeff i).comp (x₀, y) contDiffAt_fst)

omit [Fintype σ] in
/-- A cut-off pole in the family is smooth off the pole. -/
theorem contDiffAt_cutPole_smul (h : IsPoleFamily x₀ V p a) {i : σ} (hy : y ≠ p i x₀) :
    ContDiffAt ℝ ∞ (fun q : E × ℂ => cutPole q.2 (p i q.1) • a i q.1) (x₀, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : E × ℂ => cutPole q.2 (p i q.1)) (x₀, y) :=
    ContDiffAt.comp (x₀, y) (f := fun q : E × ℂ => (q.2, p i q.1)) (contDiffAt_cutPole (h.mem i) hy)
      (contDiffAt_snd.prodMk ((h.contDiffAt_point i).comp (x₀, y) contDiffAt_fst))
  exact h1.smul ((h.contDiffAt_coeff i).comp (x₀, y) contDiffAt_fst)

/-- The family is smooth off the poles. -/
theorem contDiffAt_poleFunction (h : IsPoleFamily x₀ V p a) (hy : ∀ i, y ≠ p i x₀) :
    ContDiffAt ℝ ∞ (Function.uncurry fun x => poleFunction (V x) (fun i => p i x) fun i => a i x)
      (x₀, y) :=
  (h.contDiffAt y).add (ContDiffAt.sum fun i _ => h.contDiffAt_cutPole_smul (hy i))

/-- Near a pole the family is smooth up to the pole. -/
theorem contDiffAt_poleFunction_sub [DecidableEq σ] (h : IsPoleFamily x₀ V p a) {i : σ}
    (hi : ∀ k ≠ i, p i x₀ ≠ p k x₀) :
    ContDiffAt ℝ ∞ (fun q : E × ℂ =>
      poleFunction (V q.1) (fun i => p i q.1) (fun i => a i q.1) q.2 -
        (π * (q.2 - p i q.1) : ℂ)⁻¹ • a i q.1) (x₀, p i x₀) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : E × ℂ => V q.1 q.2 +
      ∑ k ∈ Finset.univ.erase i, cutPole q.2 (p k q.1) • a k q.1) (x₀, p i x₀) :=
    (h.contDiffAt _).add (ContDiffAt.sum fun k hk =>
      h.contDiffAt_cutPole_smul (hi k (Finset.ne_of_mem_erase hk)))
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun q : E × ℂ => (q.2, p i q.1)) (x₀, p i x₀) :=
    continuousAt_snd.prodMk ((h.contDiffAt_point i).continuousAt.comp continuousAt_fst)
  filter_upwards [h2.eventually (eventually_cutPole_eq (h.mem i))] with q hq
  rw [poleFunction, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hq]
  abel

end IsPoleFamily

namespace IsFactorFamily

/-- The support condition for averages of a family of test functions with poles. -/
theorem exists_support_poleFunction (hV : IsPoleFamily x₀ V p a) : ∃ L, IsCompact L ∧
    L ⊆ upperHalfPlaneSet ∧ ∀ᶠ x in 𝓝[R] x₀,
      Function.support (poleFunction (V x) (fun i => p i x) fun i => a i x) ⊆ L := by
  obtain ⟨L, hL, hLU, hs⟩ := hV.exists_support
  refine ⟨L, hL, hLU, (hs.filter_mono nhdsWithin_le_nhds).mono fun x hx y hy => ?_⟩
  by_contra hn
  exact hy (by simp [poleFunction, hx y hn])

/-- **The average of a family of test functions with poles** is smooth off the orbits of the
poles. -/
theorem isSmoothWithin_average_poleFunction (h : IsFactorFamily R x₀ ι m j)
    (hV : IsPoleFamily x₀ V p a) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hne : ∀ i γ, moebius (ι x₀ γ) z ≠ p i x₀) :
    IsSmoothWithin (fun q : E × ℂ => average (ι q.1) (fun γ => j γ q.1)
      (poleFunction (V q.1) (fun i => p i q.1) fun i => a i q.1) q.2) (R ×ˢ univ) (x₀, z) := by
  obtain ⟨L, hL, hLU, hs⟩ := exists_support_poleFunction (R := R) hV
  have h1 := h.isSmoothWithin_average_sub hL hLU hs hz (P := 0)
    (fun γ _ => hV.contDiffAt_poleFunction fun i => hne i γ) ?_
  · simpa using h1
  · have h2 := hV.contDiffAt_poleFunction (y := z) fun i hi => hne i 1 (by
      rw [map_one, moebius_one hz, hi])
    simp only [Pi.zero_apply, sub_zero]
    exact h2

/-- **The average near a pole**: up to the pole it is smooth. -/
theorem isSmoothWithin_average_poleFunction_sub [DecidableEq σ] (h : IsFactorFamily R x₀ ι m j)
    (hV : IsPoleFamily x₀ V p a) {i : σ}
    (hne : ∀ k γ, moebius (ι x₀ γ) (p i x₀) = p k x₀ → γ = 1 ∧ k = i) :
    IsSmoothWithin (fun q : E × ℂ => average (ι q.1) (fun γ => j γ q.1)
      (poleFunction (V q.1) (fun i => p i q.1) fun i => a i q.1) q.2 -
        (π * (q.2 - p i q.1) : ℂ)⁻¹ • a i q.1) (R ×ˢ univ) (x₀, p i x₀) := by
  obtain ⟨L, hL, hLU, hs⟩ := exists_support_poleFunction (R := R) hV
  refine h.isSmoothWithin_average_sub hL hLU hs (hV.mem i) (fun γ hγ =>
    hV.contDiffAt_poleFunction fun k hk => hγ (hne k γ hk).1) (hV.contDiffAt_poleFunction_sub
      fun k hk hik => hk (hne k 1 ?_).2)
  rw [map_one, moebius_one (hV.mem i), hik]

end IsFactorFamily

end FurtherTheory.Faithful

end
