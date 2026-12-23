/-
The braiding of the semions with spin `i`.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Examples

/-!
# The semion braiding

The semion theory with the exchange phase `i` for two semions and `1` otherwise, written directly
on the basis vectors of its splitting spaces, and sums over these spaces.
-/

namespace FusionTheory

open Matrix Complex

/-- A sum over the basis of a splitting space of the semions has at most one term. -/
theorem sum_V_semion {A : Type*} [AddCommMonoid A] (a b c : ℤˣ) (f : semion.V a b c → A) :
    ∑ i, f i = if h : a * b = c then f ⟨h⟩ else 0 := by
  split_ifs with h
  · exact Fintype.sum_eq_single _ fun i hi =>
      absurd (Subsingleton.elim (α := PLift (a * b = c)) i _) hi
  · exact Finset.sum_eq_zero fun i _ => absurd i.down h

/-- The exchange phases of the semions: `i` for two semions and `1` otherwise. -/
def semionPhase (a b : ℤˣ) : ℂ :=
  if a = -1 ∧ b = -1 then I else 1

/-- The exchange phases have modulus one. -/
theorem semionPhase_mul_star (a b : ℤˣ) : semionPhase a b * star (semionPhase a b) = 1 := by
  unfold semionPhase
  split_ifs <;> simp

/-- The exchange phases satisfy the hexagon equation with the semion cocycle, in both
orientations. -/
theorem semionPhase_hexagon (x y z : ℤˣ) :
    semionPhase x y * semionCocycle y x z * semionPhase x z =
        semionCocycle x y z * semionPhase x (y * z) * semionCocycle y z x ∧
      star (semionPhase y x) * semionCocycle y x z * star (semionPhase z x) =
        semionCocycle x y z * star (semionPhase (y * z) x) * semionCocycle y z x := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;>
    norm_num +decide [semionPhase, semionCocycle]

/-- The braiding of the semions in which two semions are exchanged with the phase `i`. -/
noncomputable def semionBraiding : semion.Braiding where
  R a b _ := Matrix.of fun _ _ => semionPhase a b
  R_mul_conjTranspose a b c := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨h⟩ := i
    obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
    refine Matrix.mul_apply.trans ?_
    rw [sum_V_semion, dif_pos ((mul_comm b a).trans h)]
    exact (semionPhase_mul_star a b).trans (Matrix.one_apply_eq _).symm
  conjTranspose_mul_R a b c := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨h⟩ := i
    obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
    refine Matrix.mul_apply.trans ?_
    rw [sum_V_semion, dif_pos ((mul_comm a b).trans h)]
    exact ((mul_comm _ _).trans (semionPhase_mul_star a b)).trans (Matrix.one_apply_eq _).symm
  hexagon := by
    rintro x y z u p q ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩
    rw [sum_V_semion, dif_pos ((mul_comm y x).trans h1), sum_V_semion,
      dif_pos ((mul_comm x z).trans h4), Fintype.sum_eq_single (y * z) fun r hr => ?_]
    · have hx : x * (y * z) = u := by rw [← mul_assoc, h1, h2]
      rw [sum_V_semion, dif_pos hx, sum_V_semion, dif_pos rfl, sum_V_semion,
        dif_pos ((mul_comm _ x).trans hx)]
      exact (semionPhase_hexagon x y z).1
    · refine Finset.sum_eq_zero fun _ _ => ?_
      rw [sum_V_semion, dif_neg fun h => hr h.symm]
  hexagon_clockwise := by
    rintro x y z u p q ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩
    rw [sum_V_semion, dif_pos ((mul_comm y x).trans h1), sum_V_semion,
      dif_pos ((mul_comm x z).trans h4), Fintype.sum_eq_single (y * z) fun r hr => ?_]
    · have hx : x * (y * z) = u := by rw [← mul_assoc, h1, h2]
      rw [sum_V_semion, dif_pos hx, sum_V_semion, dif_pos rfl, sum_V_semion,
        dif_pos ((mul_comm _ x).trans hx)]
      exact (semionPhase_hexagon x y z).2
    · refine Finset.sum_eq_zero fun _ _ => ?_
      rw [sum_V_semion, dif_neg fun h => hr h.symm]

/-- A semion has spin `i` for this braiding, and the vacuum spin one. -/
theorem topologicalSpin_semionBraiding (a : ℤˣ) :
    semion.topologicalSpin semionBraiding a = semionPhase a a := by
  rw [topologicalSpin, qdim_semion, Fintype.sum_eq_single (a * a) fun c hc => ?_]
  · simp only [qdim_semion, Matrix.trace, sum_V_semion, Complex.ofReal_one, inv_one,
      one_mul]
    rfl
  · rw [Matrix.trace, sum_V_semion, dif_neg fun h => hc h.symm, mul_zero]

end FusionTheory
