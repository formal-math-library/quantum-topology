/-
A closed set of a manifold is moved off a compact set which a field contracts in a chart.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.AvoidCurves

/-!
# Contractions along a field

A compact set of a vector space which the flow of a field carries into itself is moved along the
field by an isotopy with support near the set.  Hence a closed set of a manifold can be moved off
a compact set in a chart, as soon as it misses the set to which the flow contracts the compact set.
If the closed set lies on countably many smooth curves, this set can be chosen generically.

## Main results

* `Published3.Clasper.exists_isotopy_of_field`: the isotopy along a field.
* `Published3.Clasper.exists_isotopy_clear`: the closed set is moved off the compact set.
* `Published3.Clasper.exists_time`: the time at which a contracted set misses the closed set.
* `Published3.Clasper.exists_mem_forall_ne`: the generic choice.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Clasper

open _root_.Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **An isotopy along a field.**  Let `V` be a smooth field on the open set `W` and `R` a compact
subset of `W` which the curves `t ↦ F t p`, `t ≥ 0`, with the velocity `V` do not leave.  Some
isotopy with support in `W` moves the points of `R` along these curves and fixes the zeros of the
field. -/
theorem exists_isotopy_of_field {W : Set E} (hW : IsOpen W) {R : Set E} (hR : IsCompact R)
    (hRW : R ⊆ W) {V : E → E} (hV : ContDiffOn ℝ ∞ V W) {F : ℝ → E → E} (h0 : ∀ p ∈ R, F 0 p = p)
    (hmem : ∀ p ∈ R, ∀ t, 0 ≤ t → F t p ∈ R)
    (hF : ∀ p ∈ R, ∀ t, 0 ≤ t → HasDerivAt (fun t => F t p) (V (F t p)) t) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ W ∧
      (∀ p ∈ R, ∀ t, 0 ≤ t → ψ.toFun t p = F t p) ∧ ∀ t p, V p = 0 → ψ.toFun t p = p := by
  obtain ⟨ρ, C, hρ, hC, hCW, hρ1, hρ0⟩ := Manifold.exists_cutoff_of_isCompact hR hW hRW
  have hv : ContDiff ℝ ∞ fun z => ρ z • V z := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ W
    · exact hρ.contDiffAt.smul (hV.contDiffAt (hW.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hz (hCW h)] with y hy
      rw [hρ0 y hy, zero_smul]
  have hvs : HasCompactSupport fun z => ρ z • V z :=
    HasCompactSupport.intro hC fun z hz => by rw [hρ0 z hz, zero_smul]
  obtain ⟨Θ, hΘ, hΘ0, hΘv, hΘa, hΘf⟩ := SmoothFlow.exists_contDiff_flow hv hvs
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hvs hv (by simp)
  refine ⟨{
    toFun := Θ
    invFun := fun t => Θ (-t)
    support := C
    left_inv := fun t x => by rw [← hΘa, neg_add_cancel, hΘ0]
    right_inv := fun t x => by rw [← hΘa, add_neg_cancel, hΘ0]
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_
    map_zero := hΘ0
    isCompact_support := hC
    support_subset_interior := fun x _ => BoundarylessManifold.isInteriorPoint
    fixed := fun t x hx => hΘf t x (by rw [hρ0 x hx, zero_smul]) }, hCW, fun p hp t ht => ?_,
    fun t p hp => hΘf t p (by rw [hp, smul_zero])⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΘ.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd)).contMDiff
  · refine ODE_solution_unique (v := fun _ z => ρ z • V z) (K := K) (a := 0) (b := t)
      (fun _ => hK) (fun s _ => (hΘv s p).continuousAt.continuousWithinAt)
      (fun s _ => (hΘv s p).hasDerivWithinAt)
      (fun s hs => (hF p hp s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (by rw [hΘ0, h0 p hp]) ⟨ht, le_rfl⟩
    have h := (hF p hp s hs.1).hasDerivWithinAt (s := Ici s)
    rwa [← one_smul ℝ (V (F s p)), ← hρ1 _ (hmem p hp s hs.1)] at h

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- **The time of a contraction.**  Let the maps `F t` carry the compact set `R` into itself and
contract the values of `π` on `R` to the value `w`, which `π` does not take at the points of a
closed set `Γ`.  At some time the image of `R` misses this set. -/
theorem exists_time {Y : Type*} [MetricSpace Y] {R : Set E} (hR : IsCompact R) {F : ℝ → E → E}
    (hmem : ∀ p ∈ R, ∀ t, 0 ≤ t → F t p ∈ R) {π : E → Y} (hπ : ContinuousOn π R) {w : Y} {C : ℝ}
    (hC : ∀ p ∈ R, ∀ t, 0 ≤ t → dist (π (F t p)) w ≤ Real.exp (-t) * C) {χ : E → M}
    (hχ : ContinuousOn χ R) {Γ : Set M} (hΓ : IsClosed Γ) (hw : ∀ p ∈ R, χ p ∈ Γ → π p ≠ w) :
    ∃ T, 0 ≤ T ∧ ∀ p ∈ R, χ (F T p) ∉ Γ := by
  have hS : IsCompact (R ∩ χ ⁻¹' Γ) :=
    hR.of_isClosed_subset (hχ.preimage_isClosed_of_isClosed hR.isClosed hΓ) inter_subset_left
  have hwS : w ∉ π '' (R ∩ χ ⁻¹' Γ) := by
    rintro ⟨p, ⟨hp, hpΓ⟩, hpw⟩
    exact hw p hp hpΓ hpw
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 (((hS.image_of_continuousOn
    (hπ.mono inter_subset_left)).isClosed.isOpen_compl).mem_nhds hwS)
  have hlim : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * C) Filter.atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C)
  obtain ⟨T, hT0, hT⟩ := ((Filter.eventually_ge_atTop 0).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  exact ⟨T, hT0, fun p hp h => hεS (Metric.mem_ball.2 ((hC p hp T hT0).trans_lt hT))
    (mem_image_of_mem π ⟨hmem p hp T hT0, h⟩)⟩

variable [IsManifold I ∞ M]

/-- **Clearing a set in a chart.**  Let `χ` be a chart with the domain `U`, and `V` a field on `U`
which moves the points of the compact set `R` along the curves `t ↦ F t p` in `R`.  If at some time
the image of `R` misses the closed set `Γ`, then an isotopy of the manifold moves `Γ` off `R`, and
also off every set `R'` of zeros of the field that `Γ` misses.  The isotopy rests on a given closed
set `Z` that misses `R`. -/
theorem exists_isotopy_clear [T2Space M] {χ : E → M} {U : Set E} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E) I ∞ χ U) (hinj : InjOn χ U)
    (hbij : ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, E) I χ p)) {R : Set E} (hR : IsCompact R)
    (hRU : R ⊆ U) {V : E → E} (hV : ContDiffOn ℝ ∞ V U) {F : ℝ → E → E} (h0 : ∀ p ∈ R, F 0 p = p)
    (hmem : ∀ p ∈ R, ∀ t, 0 ≤ t → F t p ∈ R)
    (hF : ∀ p ∈ R, ∀ t, 0 ≤ t → HasDerivAt (fun t => F t p) (V (F t p)) t) {Z Γ : Set M}
    (hZ : IsClosed Z) (hRZ : ∀ p ∈ R, χ p ∉ Z) (hT : ∃ T, 0 ≤ T ∧ ∀ p ∈ R, χ (F T p) ∉ Γ)
    {R' : Set E} (hR'U : R' ⊆ U) (hR'V : ∀ p ∈ R', V p = 0) (hR'Γ : ∀ p ∈ R', χ p ∉ Γ) :
    ∃ A : SupportedIsotopy I M, Disjoint A.support Z ∧
      Disjoint (A.toFun 1 '' Γ) (χ '' (R ∪ R')) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨T, hT0, hT⟩ := hT
  obtain ⟨ψ, hs, h1, h2⟩ := exists_isotopy_of_field
    (hχ.continuousOn.isOpen_inter_preimage hU hZ.isOpen_compl) hR (fun p hp => ⟨hRU hp, hRZ p hp⟩)
    (hV.mono inter_subset_left) h0 hmem hF
  obtain ⟨φ, hφs, h3, -⟩ := (ψ.reparam (s := fun t => t * T) (contDiff_id.mul contDiff_const)
    (zero_mul T)).exists_push (I := I) (j := χ) hU (fun x _ => BoundarylessManifold.isInteriorPoint)
    hχ hinj hbij (hs.trans inter_subset_left)
  refine ⟨φ.symm, ?_, ?_⟩
  · rw [SupportedIsotopy.symm_support, hφs]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hs hp).2
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, hpx⟩
    have h4 := h3 1 p (union_subset hRU hR'U hp)
    rw [hpx, SupportedIsotopy.symm_toFun, φ.right_inv, SupportedIsotopy.reparam_toFun,
      one_mul] at h4
    rcases hp with hp | hp
    · exact hT p hp (by rwa [← h1 p hp T hT0, ← h4])
    · exact hR'Γ p hp (by rwa [← h2 T p (hR'V p hp), ← h4])

/-- **A generic value.**  Let a set `Γ` of the manifold be covered by countably many smooth curves.
In every non-empty open set of a space of dimension at least two there is a value which a given
smooth map on the domain of a chart does not take at the points of `Γ`. -/
theorem exists_mem_forall_ne {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hY : 1 < Module.finrank ℝ Y) {χ : E → M} {U : Set E} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E) I ∞ χ U) (hinj : InjOn χ U)
    (hbij : ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, E) I χ p)) {ι : Type*} [Countable ι] {Γ : Set M}
    {c : ι → ℝ → M} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c i) (D i)) (hΓ : Γ ⊆ ⋃ i, c i '' D i) {π : E → Y}
    (hπ : ContDiffOn ℝ ∞ π U) {O : Set Y} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ w ∈ O, ∀ p ∈ U, χ p ∈ Γ → π p ≠ w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hUo := (SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := I) hU
    (fun x _ => BoundarylessManifold.isInteriorPoint) hχ hbij).1
  have h := Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ) (F := Y) (ι := ι)
    (f := fun i s => π (invFunOn χ U (c i s))) (D := fun i => D i ∩ c i ⁻¹' (χ '' U))
    (fun i => (hc i).continuousOn.isOpen_inter_preimage (hD i) hUo)
    (fun i s hs => by
      obtain ⟨hs, p, hp, hps⟩ := hs
      have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (invFunOn χ U) (c i s) := hps ▸
        SupportedIsotopy.contMDiffAt_invFunOn hU
          (fun x _ => BoundarylessManifold.isInteriorPoint) hχ hinj hbij hp
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Y) ∞ π (invFunOn χ U (c i s)) := by
        rw [← hps, hinj.leftInvOn_invFunOn hp]
        exact (hπ.contDiffAt (hU.mem_nhds hp)).contMDiffAt
      have h3 := h2.comp s (h1.comp s ((hc i).contMDiffAt ((hD i).mem_nhds hs)))
      exact (h3.contDiffAt.of_le (by simp)).contDiffWithinAt)
    (by simpa using hY)
  obtain ⟨w, hwO, hw⟩ := h.inter_open_nonempty O hO hne
  refine ⟨w, hwO, fun p hp hpΓ hpw => hw ?_⟩
  obtain ⟨i, s, hs, hsp⟩ := mem_iUnion.1 (hΓ hpΓ)
  refine mem_iUnion.2 ⟨i, s, ⟨hs, p, hp, hsp.symm⟩, ?_⟩
  show π (invFunOn χ U (c i s)) = w
  rw [hsp, hinj.leftInvOn_invFunOn hp, hpw]

end Published3.Clasper

end
