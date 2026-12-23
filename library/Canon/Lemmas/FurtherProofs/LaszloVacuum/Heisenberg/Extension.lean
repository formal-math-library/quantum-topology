/-
Functions on the half-plane with phases and poles at points in general position vanish.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.GeneralPosition
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.PolarTuple

/-!
# Functions with poles at points in general position

A function on the half-plane that the transformations of a closed surface group multiply with
phases is zero, if it is holomorphic but for at most simple poles at points in general position.
The conditions are asked at one point of each orbit only.

## Main results

* `LaszloVacuum.IsGeneral.eq_zero`
-/

open Complex Set Filter Topology Module
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F : Γ →* Circle} {f : ℂ → ℂ} {l : List ℂ}
  {P : Set ℂ} {z : ℂ}

/-- A function that is meromorphic at one point of an orbit, and that the transformations multiply
with phases, is so at the others. -/
theorem meromorphicAt_moebius (hz : z ∈ upperHalfPlaneSet) (hf : MeromorphicAt f z) {γ : Γ}
    (h : ∀ᶠ w in 𝓝[≠] z, f (moebius (ι γ) w) = F γ * f w) :
    MeromorphicAt f (moebius (ι γ) z) ∧
      meromorphicOrderAt f (moebius (ι γ) z) = meromorphicOrderAt f z := by
  have hz' := moebius_mem (ι γ) hz
  have e : moebius (ι γ)⁻¹ (moebius (ι γ) z) = z := moebius_inv_moebius _ hz
  have h1 := tendsto_moebius_nhdsNE (ι γ)⁻¹ hz'
  rw [e] at h1
  have h2 : ∀ᶠ w in 𝓝[≠] moebius (ι γ) z, F γ * f (moebius (ι γ)⁻¹ w) = f w := by
    filter_upwards [h1.eventually h, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz')]
      with w hw hwU
    rw [← hw, moebius_moebius_inv _ hwU]
  have h3 : MeromorphicAt (fun w => F γ * f (moebius (ι γ)⁻¹ w)) (moebius (ι γ) z) :=
    (MeromorphicAt.const _ _).mul (MeromorphicAt.comp_analyticAt (by rwa [e])
      (analyticAt_moebius (ι γ)⁻¹ hz').1)
  have h4 := h3.congr h2
  refine ⟨h4, ?_⟩
  rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius (ι γ) hz).1
    (analyticAt_moebius (ι γ) hz).2, ← meromorphicOrderAt_mul_of_ne_zero (f := f)
      (g := fun _ => (F γ : ℂ)) analyticAt_const (Circle.coe_ne_zero _)]
  exact meromorphicOrderAt_congr h

/-- A function that generators of the group multiply with phases, off the orbits of `P`. -/
theorem forall_apply_moebius {S : Set Γ} (hS : Subgroup.closure S = ⊤) (hP : P ⊆ upperHalfPlaneSet)
    (h : ∀ s ∈ S, ∀ z ∈ offOrbits ι P, f (moebius (ι s) z) = F s * f z) (γ : Γ) :
    ∀ z ∈ offOrbits ι P, f (moebius (ι γ) z) = F γ * f z := by
  have hγ : γ ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one => exact fun z hz => by simp [moebius_one hz.1]
  | mul a b _ _ ha hb =>
    intro z hz
    rw [map_mul, moebius_mul _ _ hz.1, ha _ (moebius_mem_offOrbits hP b hz), hb z hz, map_mul,
      Circle.coe_mul, mul_assoc]
  | inv a _ ha =>
    intro z hz
    have h1 := ha _ (moebius_mem_offOrbits hP a⁻¹ hz)
    rw [map_inv, moebius_moebius_inv _ hz.1] at h1
    rw [map_inv ι, map_inv F, Circle.coe_inv, h1, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

/-- The divisor of points is positive at these points. -/
theorem one_le_listDivisor (hl : z ∈ l) (hz : z ∈ upperHalfPlaneSet) : 1 ≤ listDivisor ι l z := by
  rw [← orbitDivisor_self (ι := ι) hz]
  exact List.single_le_sum (fun n hn => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn
    exact orbitDivisor_nonneg x z) _ (List.mem_map.2 ⟨z, hl, rfl⟩)

/-- **A function with poles at points in general position vanishes.** -/
theorem IsGeneral.eq_zero (hgen : IsGeneral ι F l) (h : IsProperCocompact ι)
    (hl : ∀ q ∈ l, q ∈ upperHalfPlaneSet) (hP : P.Finite) (hPU : P ⊆ upperHalfPlaneSet) {n : ℂ → ℕ}
    (hn : ∀ p ∈ P, (n p : ℤ) ≤ listDivisor ι l p)
    (hf : IsPolarTuple ι P n fun z (_ : Unit) => f z)
    (hF : ∀ γ, ∀ z ∈ offOrbits ι P, f (moebius (ι γ) z) = F γ * f z) (hz : z ∈ offOrbits ι P) :
    f z = 0 := by
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, f (moebius (ι γ) w) = F γ * f w :=
    fun γ z hz => (eventually_mem_offOrbits h hP hPU hz).mono fun w hw => hF γ w hw
  have hmer : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt f z ∧
      ((-listDivisor ι l z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := fun z hz => by
    by_cases hne : ∀ p ∈ P, ∀ γ, moebius (ι γ) p ≠ z
    · have h1 : AnalyticAt ℂ f z := analyticAt_iff_eventually_differentiableAt.2
        ((eventually_nhds_mem_offOrbits h hP hPU ⟨hz, hne⟩).mono fun w hw =>
          hf.differentiableAt w hw ())
      refine ⟨h1.meromorphicAt, le_trans ?_ h1.meromorphicOrderAt_nonneg⟩
      exact_mod_cast neg_nonpos.2 (listDivisor_nonneg l z)
    · push Not at hne
      obtain ⟨p, hp, γ, rfl⟩ := hne
      have hpU := hPU hp
      obtain ⟨b, hb, hfb⟩ := hf.exists_analyticAt p hp ()
      have h0 : f =ᶠ[𝓝[≠] p] (fun w => (w - p) ^ (-n p : ℤ)) * b := by
        filter_upwards [hfb, self_mem_nhdsWithin] with w hw hwp
        rw [Pi.mul_apply, ← hw, zpow_neg, zpow_natCast,
          inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.2 hwp))]
      have h1 : MeromorphicAt (fun w => (w - p) ^ (-n p : ℤ)) p := by fun_prop
      have h2 : ((-listDivisor ι l p : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f p := by
        rw [meromorphicOrderAt_congr h0, meromorphicOrderAt_mul h1 hb.meromorphicAt,
          show meromorphicOrderAt (fun w => (w - p) ^ (-n p : ℤ)) p = (-n p : ℤ) from
            meromorphicOrderAt_zpow_id_sub_const]
        exact le_add_of_le_of_nonneg (by exact_mod_cast neg_le_neg (hn p hp))
          hb.meromorphicOrderAt_nonneg
      have h4 := meromorphicAt_moebius hpU ((h1.mul hb.meromorphicAt).congr h0.symm) (hinv γ p hpU)
      rw [listDivisor_moebius hl γ hpU, h4.2]
      exact ⟨h4.1, h2⟩
  by_cases htop : meromorphicOrderAt f z = ⊤
  · exact tendsto_nhds_unique ((hf.differentiableAt z hz ()).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
        (EventuallyEq.symm (meromorphicOrderAt_eq_top_iff.1 htop)))
  · have hf : MeromorphicOn f upperHalfPlaneSet := fun w hw => (hmer w hw).1
    have h5 : ∀ w ∈ upperHalfPlaneSet,
        (((meromorphicOrderAt f w).untop₀ : ℤ) : WithTop ℤ) = meromorphicOrderAt f w := fun w hw =>
      WithTop.coe_untop₀_of_ne_top (hf.meromorphicOrderAt_ne_top_of_isPreconnected
        (convex_halfSpace_im_gt 0).isPreconnected hz.1 hw htop)
    obtain ⟨w, hw, hlt⟩ := hgen _ f ⟨hf, hinv, fun w hw => (h5 w hw).symm⟩
    have h6 := (hmer w hw).2
    rw [← h5 w hw, WithTop.coe_le_coe] at h6
    omega

end LaszloVacuum

end
