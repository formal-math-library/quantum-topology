/-
The sutured annular differential as a part of the Khovanov differential.
-/
import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# The part of the Khovanov differential that keeps the annular grading

The Khovanov differential of a diagram on the annulus is in exactly one way the sum of a map that
keeps the annular grading and a map that lowers it.  The first is the sutured annular differential.
-/

namespace KhovanovB

open Diagram

universe u

variable {R : Type u} [CommRing R] {A : AnnularPD}

/-- **The sutured annular differential is the part of the Khovanov differential that keeps the
annular grading**: it is the only map `d` of the chains that keeps this grading and differs from the
Khovanov differential by a map that lowers it. -/
theorem eq_annularDifferential_iff
    {d : (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R)} :
    d = annularDifferential R A ↔
      (∀ x y, d (Pi.single x 1) y ≠ 0 → kDegree A y = kDegree A x) ∧
        ∀ x y, (differential R A.toPD - d) (Pi.single x 1) y ≠ 0 → kDegree A y < kDegree A x := by
  have h1 (x y : EnhancedState A.toPD) : differential R A.toPD (Pi.single x 1) y =
      (cubeIncidence mulCoeff comulCoeff A.toPD x y : R) := by
    simp [differential, cubeIncidence]
  have h2 (x y : EnhancedState A.toPD) : annularDifferential R A (Pi.single x 1) y =
      if kDegree A y = kDegree A x then
        (cubeIncidence mulCoeff comulCoeff A.toPD x y : R) else 0 := by
    simp [annularDifferential, kComponent]
  have h3 {x y : EnhancedState A.toPD}
      (h : (cubeIncidence mulCoeff comulCoeff A.toPD x y : R) ≠ 0) : kDegree A y ≤ kDegree A x :=
    kDegree_le_of_cubeIncidence_ne_zero A fun h0 => h (by simp [h0])
  refine ⟨?_, fun ⟨ha, hb⟩ => LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)⟩
  · rintro rfl
    refine ⟨fun x y h => by_contra fun hk => h (by rw [h2, if_neg hk]), fun x y h => ?_⟩
    rw [LinearMap.sub_apply, Pi.sub_apply, h1, h2] at h
    split_ifs at h with hk
    · exact absurd (sub_self _) h
    · exact (h3 (by simpa using h)).lt_of_ne hk
  · change d (Pi.single x 1) y = annularDifferential R A (Pi.single x 1) y
    rw [h2]
    split_ifs with hk
    · have := mt (hb x y) hk.not_lt
      rw [not_not, LinearMap.sub_apply, Pi.sub_apply, h1, sub_eq_zero] at this
      exact this.symm
    · exact by_contra fun h => hk (ha x y h)

end KhovanovB
