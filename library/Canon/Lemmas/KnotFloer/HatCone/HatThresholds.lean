/-
Where the hat functionals of a knot complex vanish.
-/
import Canon.Lemmas.KnotFloer.HatCone.HatFunctionals

/-!
# The thresholds of `v̂ₛ` and `ĥₛ`

`v̂ₛ` is zero for very negative `s`, bijective for very positive `s`, and stays non-zero as `s`
grows; `ĥₛ` is the same with the labels reversed.  So there are `ν` and `μ` with `v̂ₛ ≠ 0` exactly
for `ν ≤ s` and `ĥₛ ≠ 0` exactly for `s ≤ -μ`.  The bottom of the tower of `A⁺ₛ` gives a class of
the hook, so each of these groups is non-zero.

## Main results

* `KnotFloer.HatCone.exists_thresholds`: `ν` and `μ`.
* `KnotFloer.HatCone.exists_bottom_cycle`: the bottom of the tower.
* `KnotFloer.HatCone.vHat_ne_zero_of_vee`, `hHat_ne_zero_of_vee`: `Vₛ = 0` and `Hₛ = 0`.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G} {s t : ℤ} (hcol : HasSphereColumn C)
  (hC : HasFlipEquivalence C)

/-- Where a functional is not zero it takes the value one. -/
theorem exists_hatClass_eq_one {φ : hatSpace C s →ₗ[ZMod 2] ZMod 2} (h : φ ≠ 0) :
    ∃ x hU hd, φ (hatClass x hU hd) = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h (LinearMap.ext hall)
  obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
  exact ⟨x, hU, hd, (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ha⟩

/-- `v̂ₛ` is zero below every Alexander grading. -/
theorem vHat_eq_zero_of_lt (h : ∀ g, s < C.alexander g) : vHat hcol s = 0 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
  rw [vHat_hatClass, verticalMap_eq_shift, projection_eq_zero_of_killed 0 (fun g hg => ?_) hU,
    map_zero, LinearMap.zero_apply]
  have := h g
  have h0 : (0 : ℤ) ≤ -max 0 (C.alexander g - s) - 0 := hg
  omega

/-- `ĥₛ` is zero above every Alexander grading. -/
theorem hHat_eq_zero_of_lt (h : ∀ g, C.alexander g < s) : hHat hcol hC s = 0 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
  rw [hHat_hatClass, horizontalMap_apply,
    projection_eq_zero_of_killed s (fun g hg => ?_) hU]
  · simp
  have := h g
  have h0 : (0 : ℤ) ≤ -max 0 (C.alexander g - s) - s + C.alexander g := hg
  omega

/-- A translation that is bijective on the basis elements is bijective on chains. -/
theorem bijective_projection_shift {k : ℤ} {P Q : Set (G × ℤ)}
    (hPQ : ∀ p ∈ P, (p.1, p.2 - k) ∈ Q) (hQP : ∀ q ∈ Q, (q.1, q.2 + k) ∈ P) :
    Function.Bijective (projection (infinityShift G k) P Q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => Finsupp.ext fun p => ?_, fun w => ?_⟩
  · rw [← PlusCone.projection_shift_apply k P Q v p (hPQ p.1 p.2), hv]
    rfl
  · induction w using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a + b, map_add _ _ _⟩
    | single q a =>
      refine ⟨single ⟨(q.1.1, q.1.2 + k), hQP q.1 q.2⟩ a, ?_⟩
      rw [← smul_single_one, map_smul, projection_shift_single k P Q _ (by
        simp), smul_single_one]
      congr 1
      ext <;> simp

/-- `v̂ₛ` is bijective above every Alexander grading. -/
theorem bijective_vHat (h : ∀ g, C.alexander g ≤ s) : Function.Bijective (vHat hcol s) := by
  have hbij : Function.Bijective (verticalMap C s).1 := by
    rw [verticalMap_eq_shift]
    refine bijective_projection_shift (fun p hp => ?_) fun q hq => ?_
    · have := h p.1
      have h0 : (0 : ℤ) ≤ max p.2 (p.2 + C.alexander p.1 - s) := hp
      show (0 : ℤ) ≤ p.2 - 0
      omega
    · rw [add_zero]
      exact le_max_of_le_left (show (0 : ℤ) ≤ q.2 from hq)
  have hv := isChainMap_vertical (C := C) (s := s)
  obtain ⟨x, hx⟩ := hbij.2 hcol.choose
  have hxU : (aTower C s).U x = 0 := hbij.1 (by
    rw [hv.map_U, map_zero]
    exact (congrArg _ hx).trans hcol.choose_spec.U_eq)
  have hxd : (aTower C s).d x = 0 := hbij.1 (by
    rw [hv.map_d, map_zero]
    exact (congrArg _ hx).trans hcol.choose_spec.d_eq)
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun a =>
    ⟨a • hatClass x hxU hxd, by
      rw [map_smul, vHat_hatClass, hx, columnValue_choose, smul_eq_mul, mul_one]⟩⟩
  obtain ⟨y, hU, hd, rfl⟩ := exists_hatClass_eq a
  obtain ⟨b, u, huU, hu⟩ := hcol.choose_spec.span ((verticalMap C s).1 y)
    (by rw [← hv.map_U, hU, map_zero]) (by rw [← hv.map_d, hd, map_zero])
  have hb : b = 0 := by
    rw [vHat_hatClass, hu, map_add, map_smul, columnValue_d, columnValue_choose, add_zero,
      smul_eq_mul, mul_one] at ha
    exact ha
  rw [hb, zero_smul, zero_add] at hu
  obtain ⟨u', rfl⟩ := hbij.2 u
  exact hatClass_eq_zero.2 ⟨u', hbij.1 (by rw [hv.map_U, map_zero]; exact huU),
    hbij.1 (by rw [hv.map_d]; exact hu.symm)⟩

/-- `ĥₛ` is bijective below every Alexander grading. -/
theorem bijective_hHat (h : ∀ g, s ≤ C.alexander g) : Function.Bijective (hHat hcol hC s) := by
  have hbij : Function.Bijective
      (projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis) := by
    refine bijective_projection_shift (fun p hp => ?_) fun q hq => ?_
    · have := h p.1
      have h0 : (0 : ℤ) ≤ max p.2 (p.2 + C.alexander p.1 - s) := hp
      show (0 : ℤ) ≤ p.2 - s + C.alexander p.1
      omega
    · have h0 : (0 : ℤ) ≤ q.2 + C.alexander q.1 := hq
      show (0 : ℤ) ≤ max (q.2 + s) (q.2 + s + C.alexander q.1 - s)
      omega
  have hs := isChainMap_shift (C := C) (s := s)
  obtain ⟨he, e', he', ⟨H', -, -, hH'⟩, ⟨H, hHU, -, hH⟩⟩ := (flipEquivalence C hC).2.1
  have hHc : ∀ v, H ((rowTower C).U v) = (rowTower C).U (H v) := fun v =>
    LinearMap.congr_fun hHU v
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨y, hU, hd, rfl⟩ := exists_hatClass_eq a
    set z := projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis y with hz
    have hzU : (rowTower C).U z = 0 := by rw [hz, ← hs.map_U, hU, map_zero]
    have hzd : (rowTower C).d z = 0 := by rw [hz, ← hs.map_d, hd, map_zero]
    obtain ⟨b, w, hwU, hw⟩ := hcol.choose_spec.span ((horizontalMap C s hC).1 y)
      (by rw [← (isChainMap_horizontal hC).map_U, hU, map_zero])
      (by rw [← (isChainMap_horizontal hC).map_d, hd, map_zero])
    have hb : b = 0 := by
      rw [hHat_hatClass, hw, map_add, map_smul, columnValue_d, columnValue_choose, add_zero,
        smul_eq_mul, mul_one] at ha
      exact ha
    rw [hb, zero_smul, zero_add, horizontalMap_apply] at hw
    have h1 : e' ((flipEquivalence C hC).1 z) + z = (rowTower C).d (H z) := by
      have := LinearMap.congr_fun hH z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
      rwa [show (bComplex' C).differential z = 0 from hzd, map_zero, zero_add] at this
    have h2 : e' ((flipEquivalence C hC).1 z) = (rowTower C).d (e' w) :=
      (congrArg e' hw).trans (LinearMap.congr_fun he'.1 w)
    obtain ⟨u, hu⟩ := hbij.2 (e' w + H z)
    refine hatClass_eq_zero.2 ⟨u, hbij.1 ?_, hbij.1 ?_⟩
    · rw [hs.map_U, map_zero, hu, map_add, ← hHc, hzU, map_zero, add_zero]
      exact (LinearMap.congr_fun he'.2.1 w).symm.trans ((congrArg e' hwU).trans (map_zero e'))
    · rw [hs.map_d, hu, map_add, ← h2, ← h1, ← add_assoc, ZModModule.add_self, zero_add, hz]
  · obtain ⟨x, hx⟩ := hbij.2 (e' hcol.choose)
    have hxU : (aTower C s).U x = 0 := hbij.1 (by
      rw [hs.map_U, map_zero]
      exact (congrArg _ hx).trans ((LinearMap.congr_fun he'.2.1 hcol.choose).symm.trans
        ((congrArg e' hcol.choose_spec.U_eq).trans (map_zero e'))))
    have hxd : (aTower C s).d x = 0 := hbij.1 (by
      rw [hs.map_d, map_zero]
      exact (congrArg _ hx).trans ((LinearMap.congr_fun he'.1 hcol.choose).symm.trans
        ((congrArg e' hcol.choose_spec.d_eq).trans (map_zero e'))))
    refine ⟨a • hatClass x hxU hxd, ?_⟩
    rw [map_smul, (hHat_hatClass_eq_iff hcol hC (a := 1)).2, smul_eq_mul, mul_one]
    refine ⟨H' hcol.choose, ?_⟩
    have := LinearMap.congr_fun hH' hcol.choose
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [show (bComplex C).differential hcol.choose = 0 from hcol.choose_spec.d_eq, map_zero,
      zero_add] at this
    rw [show (columnTower C).d (H' hcol.choose) = _ from this.symm, one_smul,
      ZModModule.sub_eq_add, horizontalMap_apply]
    exact congrArg (· + hcol.choose) (congrArg (flipEquivalence C hC).1 hx).symm

/-- `v̂` stays non-zero as the label grows. -/
theorem vHat_ne_zero_mono (hst : s ≤ t) (h : vHat hcol s ≠ 0) : vHat hcol t ≠ 0 := by
  obtain ⟨x, hU, hd, hx⟩ := exists_hatClass_eq_one h
  intro h0
  have := vHat_translate hU hd le_rfl (by omega : s ≤ t + 0) hcol
  rw [h0, LinearMap.zero_apply, ← verticalMap_eq_shift, ← vHat_hatClass hcol x hU hd, hx] at this
  exact zero_ne_one this

/-- `ĥ` stays non-zero as the label falls. -/
theorem hHat_ne_zero_mono (hts : t ≤ s) (h : hHat hcol hC s ≠ 0) : hHat hcol hC t ≠ 0 := by
  obtain ⟨x, hU, hd, hx⟩ := exists_hatClass_eq_one h
  intro h0
  have := hHat_translate hU hd (by omega : (0 : ℤ) ≤ s - t) (by omega : s ≤ t + (s - t)) hcol hC
  rw [h0, LinearMap.zero_apply, add_sub_cancel] at this
  rw [hHat_hatClass, horizontalMap_apply] at hx
  exact zero_ne_one (this.trans hx)

/-- The Alexander gradings of a knot complex are bounded. -/
theorem exists_alexander_bound (C : KnotComplex G) : ∃ B : ℤ, ∀ g, |C.alexander g| < B := by
  have := C.finite_generator
  obtain ⟨B, hB⟩ := (Set.finite_range fun g => |C.alexander g|).bddAbove
  exact ⟨B + 1, fun g => Int.lt_add_one_iff.2 (hB ⟨g, rfl⟩)⟩

include hcol hC in
/-- Far out the hat spaces are lines. -/
theorem exists_finrank_eq_one :
    ∃ B : ℤ, ∀ s, B ≤ |s| → Module.finrank (ZMod 2) (hatSpace C s) = 1 := by
  have hC' : ∃ B : ℤ, ∀ g, |C.alexander g| < B := exists_alexander_bound C
  obtain ⟨B, hB⟩ := hC'
  refine ⟨B, fun s hs => ?_⟩
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [(LinearEquiv.ofBijective _ (bijective_vHat hcol (s := s) fun g => by
      have := abs_lt.1 (hB g); omega)).finrank_eq, Module.finrank_self]
  · rw [abs_of_neg h] at hs
    rw [(LinearEquiv.ofBijective _ (bijective_hHat hcol hC (s := s) fun g => by
      have := abs_lt.1 (hB g); omega)).finrank_eq, Module.finrank_self]

/-- **The thresholds**: `v̂ₛ = 0` exactly for `s < ν` and `ĥₛ = 0` exactly for `-μ < s`. -/
theorem exists_thresholds :
    ∃ ν μ : ℤ, (∀ s, vHat hcol s = 0 ↔ s < ν) ∧ ∀ s, hHat hcol hC s = 0 ↔ -μ < s := by
  obtain ⟨B, hB⟩ := exists_alexander_bound C
  have hne : ∀ {s : ℤ} {φ : hatSpace C s →ₗ[ZMod 2] ZMod 2}, Function.Bijective φ → φ ≠ 0 :=
    fun hφ h0 => by
      obtain ⟨a, ha⟩ := hφ.2 1
      simp [h0] at ha
  obtain ⟨ν, hν, hνmin⟩ := Int.exists_least_of_bdd (P := fun s => vHat hcol s ≠ 0)
    ⟨-B, fun s hs => by
      by_contra hlt
      exact hs (vHat_eq_zero_of_lt hcol fun g => by have := abs_lt.1 (hB g); omega)⟩
    ⟨B, hne (bijective_vHat hcol fun g => by have := abs_lt.1 (hB g); omega)⟩
  obtain ⟨μ, hμ, hμmax⟩ := Int.exists_greatest_of_bdd (P := fun s => hHat hcol hC s ≠ 0)
    ⟨B, fun s hs => by
      by_contra hlt
      exact hs (hHat_eq_zero_of_lt hcol hC fun g => by have := abs_lt.1 (hB g); omega)⟩
    ⟨-B, hne (bijective_hHat hcol hC fun g => by have := abs_lt.1 (hB g); omega)⟩
  refine ⟨ν, -μ, fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hlt
    exact vHat_ne_zero_mono hcol (not_lt.1 hlt) hν h
  · by_contra hne'
    have := hνmin s hne'
    omega
  · by_contra hlt
    exact hHat_ne_zero_mono hcol hC (by omega : s ≤ μ) hμ h
  · by_contra hne'
    have := hμmax s hne'
    omega

section Bottom

variable {b : ℤ → (bComplex C).Chain} {t' : ℤ → (aComplex C s).Chain}

/-- **The bottom of the tower** is the class of a cycle killed by `U`. -/
theorem exists_bottom_cycle (hb : (columnTower C).IsSphereSeq b) (ht : IsTowerLift C s b t') :
    ∃ x ∈ (aTower C s).deg (2 * -vee C s), (aTower C s).U x = 0 ∧ (aTower C s).d x = 0 ∧
      x ∉ LinearMap.range (aTower C s).d ∧
      x - t' (-vee C s) ∈ LinearMap.range (aTower C s).d := by
  have hbot := ht.isLeast_vee hb
  obtain ⟨u, hu, hdu⟩ : ∃ u ∈ (aTower C s).deg (2 * (-vee C s - 1) + 1),
      (aTower C s).d u = t' (-vee C s - 1) := by
    refine (aTower C s).exists_preimage_deg (ht.mem_deg _) ?_
    by_contra hne
    have := hbot.2 hne
    omega
  have hS := apply_mem_supported (aTower C s).S_hom hu
  refine ⟨t' (-vee C s) - (aTower C s).d ((aTower C s).S u), sub_mem (ht.mem_deg _) ?_, ?_, ?_,
    fun h => hbot.1 ?_, ⟨-(aTower C s).S u, by rw [map_neg]; abel⟩⟩
  · convert apply_mem_supported (aTower C s).d_hom hS using 4
    ring
  · rw [map_sub, (aTower C s).U_d, (aTower C s).U_S, hdu, sub_eq_zero]
    conv_rhs => rw [← ht.U_eq (-vee C s - 1)]
    rw [sub_add_cancel]
  · rw [map_sub, ht.d_eq, (aTower C s).d_sq, sub_zero]
  · simpa using add_mem h (LinearMap.mem_range_self (aTower C s).d ((aTower C s).S u))

end Bottom

include hcol in
/-- Each hat space is non-zero. -/
theorem one_le_finrank (s : ℤ) : 1 ≤ Module.finrank (ZMod 2) (hatSpace C s) := by
  obtain ⟨b, hb, -⟩ := hcol.choose_spec.exists_sphereSeq
  obtain ⟨t', ht⟩ := exists_towerLift hb s
  obtain ⟨x, -, hU, hd, hne, -⟩ := exists_bottom_cycle hb ht
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨hatClass x hU hd, fun h0 => by
    obtain ⟨u, -, hu⟩ := hatClass_eq_zero.1 h0
    exact hne ⟨u, hu⟩⟩

/-- `Vₛ = 0` makes `v̂ₛ` non-zero. -/
theorem vHat_ne_zero_of_vee (h : vee C s = 0) : vHat hcol s ≠ 0 := by
  obtain ⟨b, hb, hb0⟩ := hcol.choose_spec.exists_sphereSeq
  obtain ⟨t', ht⟩ := exists_towerLift hb s
  obtain ⟨x, -, hU, hd, -, w, hw⟩ := exists_bottom_cycle hb ht
  intro h0
  have h1 : vHat hcol s (hatClass x hU hd) = 1 := by
    rw [vHat_hatClass_eq_iff, one_smul, ← hb0, ← ht.map_v, ← map_sub]
    rw [h, neg_zero] at hw
    exact ⟨(verticalMap C s).1 w, by rw [← isChainMap_vertical.map_d, hw]⟩
  simp [h0] at h1

/-- `Hₛ = Vₛ + s = 0` makes `ĥₛ` non-zero. -/
theorem hHat_ne_zero_of_vee (h : vee C s + s = 0) : hHat hcol hC s ≠ 0 := by
  obtain ⟨b, hb, hb0⟩ := hcol.choose_spec.exists_sphereSeq
  obtain ⟨t', ht⟩ := exists_towerLift hb s
  obtain ⟨x, -, hU, hd, -, w, hw⟩ := exists_bottom_cycle hb ht
  intro h0
  have h1 : hHat hcol hC s (hatClass x hU hd) = 1 := by
    rw [hHat_hatClass_eq_iff, one_smul, ← hb0]
    have h2 := add_mem
      (show (horizontalMap C s hC).1 (x - t' (-vee C s)) ∈ LinearMap.range (columnTower C).d from
        ⟨(horizontalMap C s hC).1 w, by rw [← (isChainMap_horizontal hC).map_d, hw]⟩)
      (ht.horizontal hb hC (-vee C s))
    rwa [map_sub, sub_add_sub_cancel, show -vee C s - s = 0 by omega] at h2
  simp [h0] at h1

include hcol hC in
/-- With `V₀ = 0` also `Vₛ = 0` for `s ≥ 0` and `Vₛ = -s` for `s ≤ 0`, as for the unknot. -/
theorem vee_eq_of_vee_zero (h : vee C 0 = 0) (s : ℤ) : vee C s = max 0 (-s) := by
  have h1 := vee_nonneg hcol s
  have h2 := vee_add_nonneg hcol hC s
  induction s using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    have := ih (vee_nonneg hcol _) (vee_add_nonneg hcol hC _)
    have := vee_succ_le hcol (k : ℤ)
    omega
  | pred k ih =>
    have := ih (vee_nonneg hcol _) (vee_add_nonneg hcol hC _)
    have h3 := le_vee_succ_add_one hcol (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h3
    omega

end KnotFloer.HatCone

end
