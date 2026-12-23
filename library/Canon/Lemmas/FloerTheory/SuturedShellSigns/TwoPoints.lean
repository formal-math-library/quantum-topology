/-
Lemmas only: complexes with two generators.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Mathlib.Algebra.Module.ZMod

/-!
# Complexes with two generators

When a complex has two generators `x`, `y` and only the coefficient `n` from `x` to `y`, its
homology is `ℤ ⊕ ℤ` for `n = 0` and `ℤ/2` for `n = ± 2`.

## Main results

* `FloerTheory.TwoPoints.nonempty_homology_equiv_prod`: `n = 0`.
* `FloerTheory.TwoPoints.nonempty_homology_equiv_zmod`: `n = ± 2`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerTheory.TwoPoints

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop} {x y : ↥(Tα ∩ Tβ)}

/-- The value of the differential on a generator. -/
theorem signedDifferential_single
    (hzero : ∀ a b : ↥(Tα ∩ Tβ), ¬(a = x ∧ b = y) → o.signedCount J a b (P a b) = 0)
    (c : ↥(univ : Set ↥(Tα ∩ Tβ)) →₀ ℤ) :
    o.signedDifferential J P univ c = Finsupp.single ⟨y, mem_univ y⟩
      (o.signedCount J x y (P x y) * c ⟨x, mem_univ x⟩) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp [hc, hc', mul_add]
  | single a k =>
    have hv : o.signedDifferential J P univ (Finsupp.single a k) =
        k • Finsupp.single ⟨y, mem_univ y⟩ (o.signedCount J a.1 y (P a.1 y)) := by
      rw [CoherentOrientation.signedDifferential, Finsupp.linearCombination_single]
      refine congrArg (k • ·) (finsum_eq_single _ (⟨y, mem_univ y⟩ : ↥(univ : Set ↥(Tα ∩ Tβ)))
        fun b hb => ?_)
      rw [hzero a.1 b.1 fun h => hb (Subtype.ext h.2), Finsupp.single_zero]
    rw [hv, Finsupp.smul_single, smul_eq_mul]
    by_cases ha : a.1 = x
    · obtain rfl : a = ⟨x, mem_univ x⟩ := Subtype.ext ha
      rw [Finsupp.single_eq_same, mul_comm]
    · rw [hzero _ _ fun h => ha h.1, mul_zero, Finsupp.single_zero,
        Finsupp.single_eq_of_ne (fun h => ha (congrArg Subtype.val h).symm), mul_zero,
        Finsupp.single_zero]

/-- Equal counts back and forth give the free group on the two generators. -/
theorem nonempty_homology_equiv_prod (hxy : x ≠ y) (hgen : ∀ z : ↥(Tα ∩ Tβ), z = x ∨ z = y)
    (hzero : ∀ a b : ↥(Tα ∩ Tβ), ¬(a = x ∧ b = y) → o.signedCount J a b (P a b) = 0)
    (hn : o.signedCount J x y (P x y) = 0) :
    Nonempty (o.signedHomology J P univ ≃+ ℤ × ℤ) := by
  classical
  have hd : o.signedDifferential J P univ = 0 := LinearMap.ext fun c => by
    rw [signedDifferential_single hzero, hn, zero_mul, Finsupp.single_zero]
    rfl
  let ev : ↥(LinearMap.ker (o.signedDifferential J P univ)) →ₗ[ℤ] ℤ × ℤ :=
    (LinearMap.prod (Finsupp.lapply ⟨x, mem_univ x⟩) (Finsupp.lapply ⟨y, mem_univ y⟩)).comp
      (Submodule.subtype _)
  have hsurj : Function.Surjective ev := fun p =>
    ⟨⟨Finsupp.single ⟨x, mem_univ x⟩ p.1 + Finsupp.single ⟨y, mem_univ y⟩ p.2, by simp [hd]⟩,
      Prod.ext (by simp [ev, hxy.symm])
        (by simp [ev, hxy])⟩
  have hker : LinearMap.ker ev = (LinearMap.range (o.signedDifferential J P univ)).submoduleOf
      (LinearMap.ker (o.signedDifferential J P univ)) := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, hd,
      LinearMap.range_zero, Submodule.mem_bot, Submodule.subtype_apply]
    constructor
    · intro h
      refine Finsupp.ext fun z => ?_
      rcases hgen z.1 with e | e <;> obtain rfl := Subtype.ext (p := fun z => z ∈ univ) (a1 := z)
          (a2 := ⟨_, mem_univ _⟩) e
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro h
      exact Prod.ext (by simp [ev, h]) (by simp [ev, h])
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (ev.quotKerEquivOfSurjective hsurj)).toAddEquiv⟩

/-- A count of absolute value two gives `ℤ/2`. -/
theorem nonempty_homology_equiv_zmod (hxy : x ≠ y) (hgen : ∀ z : ↥(Tα ∩ Tβ), z = x ∨ z = y)
    (hzero : ∀ a b : ↥(Tα ∩ Tβ), ¬(a = x ∧ b = y) → o.signedCount J a b (P a b) = 0)
    (hn : (o.signedCount J x y (P x y)).natAbs = 2) :
    Nonempty (o.signedHomology J P univ ≃+ ZMod 2) := by
  classical
  set n := o.signedCount J x y (P x y)
  have hne : n ≠ 0 := fun h => by simp [h] at hn
  let ev : ↥(LinearMap.ker (o.signedDifferential J P univ)) →ₗ[ℤ] ZMod 2 :=
    (Int.castAddHom (ZMod 2)).toIntLinearMap.comp
      ((Finsupp.lapply ⟨y, mem_univ y⟩).comp (Submodule.subtype _))
  have hsurj : Function.Surjective ev := fun p => by
    refine ⟨⟨Finsupp.single ⟨y, mem_univ y⟩ (p.val : ℤ), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, signedDifferential_single hzero,
        Finsupp.single_eq_of_ne (by simpa using hxy), mul_zero, Finsupp.single_zero]
    · simp [ev]
  have hker : LinearMap.ker ev = (LinearMap.range (o.signedDifferential J P univ)).submoduleOf
      (LinearMap.ker (o.signedDifferential J P univ)) := by
    ext ⟨c, hc⟩
    rw [LinearMap.mem_ker, signedDifferential_single hzero, Finsupp.single_eq_zero,
      mul_eq_zero] at hc
    have hcx : c ⟨x, mem_univ x⟩ = 0 := hc.resolve_left hne
    simp only [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, LinearMap.mem_range]
    constructor
    · intro h
      obtain ⟨k, hk⟩ : n ∣ c ⟨y, mem_univ y⟩ := by
        rw [← Int.natAbs_dvd, hn]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
      refine ⟨Finsupp.single ⟨x, mem_univ x⟩ k, Finsupp.ext fun z => ?_⟩
      rw [signedDifferential_single hzero, Finsupp.single_eq_same]
      rcases hgen z.1 with e | e <;> obtain rfl := Subtype.ext (p := fun z => z ∈ univ) (a1 := z)
          (a2 := ⟨_, mem_univ _⟩) e
      · rw [Finsupp.single_eq_of_ne (by simpa using hxy), hcx]
      · rw [Finsupp.single_eq_same]
        exact hk.symm
    · rintro ⟨b, rfl⟩
      show ((o.signedDifferential J P univ b ⟨y, mem_univ y⟩ : ℤ) : ZMod 2) = 0
      rw [signedDifferential_single hzero, Finsupp.single_eq_same,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine Dvd.dvd.mul_right ?_ _
      rw [← hn]
      exact Int.natAbs_dvd.2 dvd_rfl
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (ev.quotKerEquivOfSurjective hsurj)).toAddEquiv⟩

end FloerTheory.TwoPoints
