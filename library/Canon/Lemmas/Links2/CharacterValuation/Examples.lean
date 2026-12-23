import Canon.Lemmas.Links2.CharacterValuation.Laurent
import Canon.Lemmas.Links2.CharacterValuation.Valuation
import Mathlib.NumberTheory.Real.Irrational

/-!
# Elements outside a group ring

The valuation of the trivial character, a Laurent series that is no Laurent polynomial, and the
rational numbers in the real numbers as the group ring of the trivial group.
-/

namespace Published2.CharacterValuation

open HughesFree

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D] {f : MonoidAlgebra K G →+* D}

/-- For the trivial character only zero is small. -/
theorem valuation_trivial (hf : IsStronglyHughesFree f) {x : D}
    (hx : x ∈ divisionClosure f ⊤) (hx0 : x ≠ 0) : valuation f 1 x = 0 := by
  obtain ⟨y, z, s, t, hy, hz, h⟩ := exists_hasOrder_mul 1 hx hx0
  have key {y : D} {s : ℝ} (h : HasOrder f 1 y s) : s = 0 := by
    obtain ⟨d, -, -, g, hg, -⟩ := h
    exact (congrArg Multiplicative.toAdd hg).symm
  rw [valuation_eq hf hy hz h, key hy, key hz, sub_zero]
  rfl

/-- The inverse of `1 - t` is no Laurent polynomial. -/
theorem inv_one_sub_notMem_range :
    (1 - laurent (.single (.ofAdd 1) 1))⁻¹ ∉ laurent.range := by
  rintro ⟨p, hp⟩
  have hcoeff (x : MonoidAlgebra ℚ (Multiplicative ℤ)) (g) : (laurent x).coeff g = x.coeff g := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single h k =>
      rw [laurent_single]
      rcases eq_or_ne g h with rfl | hne <;> simp [*]
  have hinj : Function.Injective laurent := fun x y h =>
    MonoidAlgebra.ext (Finsupp.ext fun g => by rw [← hcoeff, h, hcoeff])
  have hne : 1 - laurent (.single (.ofAdd 1) 1) ≠ 0 := fun h => by
    rw [sub_eq_zero, ← map_one laurent] at h
    have := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff (hinj h)) 1
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at this
    exact one_ne_zero this
  have h : (1 - .single (.ofAdd 1) 1) * p = 1 :=
    hinj (by rw [map_mul, map_sub, map_one, hp, mul_inv_cancel₀ hne])
  simpa using congrArg (MonoidAlgebra.lift ℚ ℚ _ 1) h

/-- The rational numbers in the real numbers, as the group ring of the trivial group. -/
noncomputable def rational : MonoidAlgebra ℚ Unit →+* ℝ :=
  (MonoidAlgebra.lift ℚ ℝ Unit 1).toRingHom

theorem isStronglyHughesFree_rational : IsStronglyHughesFree rational := by
  intro H s a _ _ h g hg
  obtain rfl : s = {g} := Finset.eq_singleton_iff_unique_mem.2 ⟨hg, fun _ _ => rfl⟩
  rwa [Finset.sum_singleton, show MonoidAlgebra.single g (1 : ℚ) = 1 from rfl, map_one,
    one_mul] at h

theorem sqrt_two_notMem : √2 ∉ divisionClosure rational ⊤ := by
  have : divisionClosure rational ⊤ ≤ (algebraMap ℚ ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p.coeff (), by simp [rational, MonoidAlgebra.lift_apply, Finsupp.sum_fintype,
      Algebra.smul_def]⟩
  exact fun h => irrational_sqrt_two (this h)

end Published2.CharacterValuation
