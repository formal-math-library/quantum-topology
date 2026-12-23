/-
Systems of functions that a surface group permutes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Partner

/-!
# Permuted systems of functions

A surface group permutes the members of a finite system of meromorphic functions on the half-plane,
up to phases with product one.  The product of the functions is a function on the surface.  If its
only poles are in the orbit of a point, of order at most two, and some differential has a simple
zero there, it is constant.  So the functions have no zeros off the orbit, and their phases are
among finitely many.

## Main definition

* `LaszloRigidity.IsPermutedSystem`: the systems.

## Main results

* `LaszloRigidity.IsPermutedSystem.order_eq_zero`: there are no zeros off the orbit.
* `LaszloRigidity.IsPermutedSystem.eventually_eq`: without phases the functions are constant.
* `LaszloRigidity.finite_setOf_isPermutedSystem`: the phases are among finitely many.
-/

open Complex Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {Γ κ : Type*} [Group Γ] [Fintype κ] {ι : Γ →* SL(2, ℝ)} {σ : Γ →* Equiv.Perm κ}
  {θ : Γ → κ → ℂ} {q : ℂ} {b : κ → ℤ} {y : κ → ℂ → ℂ}

/-- The transformation `ι γ` carries the function `y r` to `y (σ γ r)`, up to the phase `θ γ r`.
The functions have poles in the orbit of `q` alone, of order at most `-b r` at `q`. -/
structure IsPermutedSystem (ι : Γ →* SL(2, ℝ)) (σ : Γ →* Equiv.Perm κ) (θ : Γ → κ → ℂ) (q : ℂ)
    (b : κ → ℤ) (y : κ → ℂ → ℂ) : Prop where
  meromorphicOn : ∀ r, MeromorphicOn (y r) upperHalfPlaneSet
  apply_moebius : ∀ γ r, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
    y (σ γ r) (moebius (ι γ) w) = θ γ r * y r w
  norm_eq_one : ∀ γ r, ‖θ γ r‖ = 1
  prod_eq_one : ∀ γ, ∏ r, θ γ r = 1
  nonneg : ∀ r, ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) q = z) →
    0 ≤ meromorphicOrderAt (y r) z
  le_order : ∀ r, b r ≤ meromorphicOrderAt (y r) q

namespace IsPermutedSystem

variable (h : IsPermutedSystem ι σ θ q b y)

include h

/-- The orders along an orbit are permuted. -/
theorem order_moebius (γ : Γ) (r : κ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    meromorphicOrderAt (y (σ γ r)) (moebius (ι γ) z) = meromorphicOrderAt (y r) z := by
  have h0 : θ γ r ≠ 0 := fun h0 => by simpa [h0] using h.norm_eq_one γ r
  rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius (ι γ) hz).1
    (analyticAt_moebius (ι γ) hz).2, meromorphicOrderAt_congr (show y (σ γ r) ∘ moebius (ι γ)
      =ᶠ[𝓝[≠] z] fun w => θ γ r * y r w from h.apply_moebius γ r z hz)]
  exact meromorphicOrderAt_mul_of_ne_zero (g := fun _ => θ γ r) analyticAt_const h0

/-- If a function of the system is not zero, none is. -/
theorem order_ne_top (hσ : ∀ r s, ∃ γ, σ γ r = s) {r₀ : κ} {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (h0 : meromorphicOrderAt (y r₀) z₀ ≠ ⊤) (r : κ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    meromorphicOrderAt (y r) z ≠ ⊤ := by
  obtain ⟨γ, rfl⟩ := hσ r₀ r
  have hU : IsConnected upperHalfPlaneSet :=
    ⟨⟨z₀, hz₀⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  refine ((h.meromorphicOn _).exists_meromorphicOrderAt_ne_top_iff_forall_mem hU).1
    ⟨_, moebius_mem (ι γ) hz₀, ?_⟩ z hz
  rwa [h.order_moebius γ r₀ hz₀]

/-- **There are no zeros off the orbit**, and the orders at `q` have the sum zero. -/
theorem order_eq_zero (hι : IsProperCocompact ι) (hσ : ∀ r s, ∃ γ, σ γ r = s)
    (hq : q ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) q = q → γ = 1)
    {ω : differentials ι} (hω : meromorphicOrderAt ω.1 q = 1) {ω' : differentials ι}
    (hω' : ω'.1 q ≠ 0) (hb : -2 ≤ ∑ r, b r) {r₀ : κ} {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (h0 : meromorphicOrderAt (y r₀) z₀ ≠ ⊤) :
    (∀ r, ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) q = z) →
      meromorphicOrderAt (y r) z = 0) ∧
      ∑ r, (meromorphicOrderAt (y r) q).untop₀ = 0 := by
  have htop : ∀ r, ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt (y r) z ≠ ⊤ :=
    fun r z hz => h.order_ne_top hσ hz₀ h0 r hz
  let D : ℂ → ℤ := fun z => ∑ r, (meromorphicOrderAt (y r) z).untop₀
  have hD : ∀ r, ∀ z ∈ upperHalfPlaneSet,
      ((meromorphicOrderAt (y r) z).untop₀ : WithTop ℤ) = meromorphicOrderAt (y r) z :=
    fun r z hz => WithTop.coe_untop₀_of_ne_top (htop r z hz)
  have hf : IsMultiplicative ι 1 D (∏ r, y r) := by
    refine ⟨MeromorphicOn.prod fun r _ => h.meromorphicOn r, fun γ z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [eventually_all.2 fun r => h.apply_moebius γ r z hz] with w hw
      rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (σ γ)]
      simp only [hw, Finset.prod_mul_distrib, h.prod_eq_one]
      simp
    · rw [meromorphicOrderAt_prod fun r _ => h.meromorphicOn r z hz]
      simp only [D]
      push_cast
      exact Finset.sum_congr rfl fun r _ => (hD r z hz).symm
  have h1 : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) q = z) →
      ∀ r, 0 ≤ (meromorphicOrderAt (y r) z).untop₀ := fun z hz hn r => by
    have := h.nonneg r z hz hn
    rw [← hD r z hz] at this
    exact_mod_cast this
  have h2 : -2 ≤ D q := hb.trans (Finset.sum_le_sum fun r _ => by
    have := h.le_order r
    rw [← hD r q hq] at this
    exact_mod_cast this)
  have h3 : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) q = z) → 0 ≤ D z :=
    fun z hz hn => Finset.sum_nonneg fun r _ => h1 z hz hn r
  have h4 : 0 ≤ D q := by
    have h5 := hf.ne_neg_one hι hq hfree hω' h3
    have h6 := hf.ne_neg_two hι hq hfree hω h3
    omega
  have h5 : ∀ z ∈ upperHalfPlaneSet, D z = 0 := (hf.eq_zero_of_nonneg hι fun z hz => by
    by_cases hn : ∃ γ, moebius (ι γ) q = z
    · obtain ⟨γ, rfl⟩ := hn
      rwa [hf.divisor_moebius γ hq]
    · exact h3 z hz hn).2
  refine ⟨fun r z hz hn => ?_, h5 q hq⟩
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => h1 z hz hn r).1 (h5 z hz) r
    (Finset.mem_univ r)
  rw [← hD r z hz, h6]
  rfl

omit h in
/-- **Without phases the functions are constant.** -/
theorem eventually_eq (h : IsPermutedSystem ι σ (fun _ _ => 1) q b y) (hι : IsProperCocompact ι)
    (hσ : ∀ r s, ∃ γ, σ γ r = s) (hq : q ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) q = q → γ = 1) {ω : differentials ι}
    (hω : meromorphicOrderAt ω.1 q = 1) {ω' : differentials ι} (hω' : ω'.1 q ≠ 0)
    (hb : -2 ≤ ∑ r, b r) (hb' : ∀ r, b r ≤ 0) (r : κ) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hn : ¬∃ γ, moebius (ι γ) q = z₀) (ha : AnalyticAt ℂ (y r) z₀) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ∀ᶠ w in 𝓝[≠] z, y r w = y r z₀ := by
  have h1 : IsPermutedSystem ι σ (fun _ _ => 1) q b fun s w => y s w - y r z₀ := by
    refine ⟨fun s => (h.meromorphicOn s).sub (MeromorphicOn.const _), fun γ s z hz => ?_,
      h.norm_eq_one, h.prod_eq_one, fun s z hz hn =>
        meromorphicOrderAt_sub_const_nonneg (h.meromorphicOn s z hz) (h.nonneg s z hz hn) _,
      fun s => ?_⟩
    · filter_upwards [h.apply_moebius γ s z hz] with w hw
      rw [hw, one_mul, one_mul]
    · rcases lt_or_ge (meromorphicOrderAt (y s) q) 0 with h0 | h0
      · rw [meromorphicOrderAt_sub_const_of_neg h0]
        exact h.le_order s
      · exact (WithTop.coe_le_coe.2 (hb' s)).trans
          (meromorphicOrderAt_sub_const_nonneg (h.meromorphicOn s q hq) h0 _)
  by_contra hz'
  have h2 : meromorphicOrderAt (fun w => y r w - y r z₀) z ≠ ⊤ := fun h3 => hz' (by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h3] with w hw using sub_eq_zero.1 hw)
  have h3 := (h1.order_eq_zero hι hσ hq hfree hω hω' hb hz h2).1 r z₀ hz₀ hn
  have h4 := one_le_meromorphicOrderAt_sub_const (h.meromorphicOn r z₀ hz₀)
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [h3] at h4
  exact absurd h4 (by decide)

end IsPermutedSystem

/-- **The phases are among finitely many.** -/
theorem finite_setOf_isPermutedSystem [Finite κ] (hι : IsProperCocompact ι)
    (hσ : ∀ r s, ∃ γ, σ γ r = s) (hq : q ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) q = q → γ = 1) {ω : differentials ι}
    (hω : meromorphicOrderAt ω.1 q = 1) {ω' : differentials ι} (hω' : ω'.1 q ≠ 0)
    (hb : -2 ≤ ∑ r, b r) (r₀ : κ) :
    {F : σ.ker →* Circle | ∃ θ y, IsPermutedSystem ι σ θ q b y ∧ (∀ γ : σ.ker, θ γ r₀ = F γ) ∧
      ∃ z ∈ upperHalfPlaneSet, meromorphicOrderAt (y r₀) z ≠ ⊤}.Finite := by
  classical
  have hfin : {m : κ → ℤ | (∀ r, b r ≤ m r) ∧ ∑ r, m r = 0}.Finite := by
    refine (Set.finite_Icc b fun r => -∑ s ∈ Finset.univ.erase r, b s).subset fun m hm =>
      ⟨hm.1, fun r => ?_⟩
    have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ r)
    have h2 : ∑ s ∈ Finset.univ.erase r, b s ≤ ∑ s ∈ Finset.univ.erase r, m s :=
      Finset.sum_le_sum fun s _ => hm.1 s
    have h3 := hm.2
    change m r ≤ -∑ s ∈ Finset.univ.erase r, b s
    omega
  have := isProperCocompact_comp_subtype hι σ.ker
  let D : (κ → ℤ) → ℂ → ℤ := fun m z => if h : ∃ γ, moebius (ι γ) q = z then
    m (σ h.choose⁻¹ r₀) else 0
  refine (hfin.biUnion (t := fun m => {F | HasMultiplier (ι.comp σ.ker.subtype) (D m) F})
    fun m _ => Set.Subsingleton.finite fun F hF F' hF' => hF.unique this hF').subset ?_
  rintro F ⟨θ, y, h, hF, z₀, hz₀, h0⟩
  obtain ⟨h1, h2⟩ := h.order_eq_zero hι hσ hq hfree hω hω' hb hz₀ h0
  have htop : ∀ r, ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt (y r) z ≠ ⊤ :=
    fun r z hz => h.order_ne_top hσ hz₀ h0 r hz
  refine mem_iUnion₂.2 ⟨fun r => (meromorphicOrderAt (y r) q).untop₀, ⟨fun r => ?_, h2⟩,
    y r₀, h.meromorphicOn r₀, fun γ z hz => ?_, fun z hz => ?_⟩
  · have := h.le_order r
    rw [← WithTop.coe_untop₀_of_ne_top (htop r q hq)] at this
    exact_mod_cast this
  · filter_upwards [h.apply_moebius γ r₀ z hz] with w hw
    rw [← hF, ← hw, MonoidHom.mem_ker.1 γ.2]
    rfl
  · by_cases hn : ∃ γ, moebius (ι γ) q = z
    · have h3 := h.order_moebius hn.choose (σ hn.choose⁻¹ r₀) hq
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
        hn.choose_spec] at h3
      simp only [D, dif_pos hn]
      rw [h3, WithTop.coe_untop₀_of_ne_top (htop _ q hq)]
    · simp only [D, dif_neg hn]
      exact h1 r₀ z hz hn

end LaszloRigidity
