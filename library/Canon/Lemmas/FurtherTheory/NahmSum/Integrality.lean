/-
Integrality of the exponents of Nahm sums.
-/
import Canon.ColoredJones.Tail.NahmSum
import Canon.Lemmas.ColoredJones.Tail.NahmLimit
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# The exponents of a Nahm sum are integers

The number `2 Q + 2 L` is even on every labelling of every code.
-/

namespace FurtherTheory

namespace NahmSum

open Diagram Finset

/-- `Q + L` takes integer values: twice its value is even for every labelling. -/
theorem two_dvd_nahmA_add_nahmTwiceB (D : PD)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :
    2 ∣ D.nahmA l + D.nahmTwiceB l := by
  set a := fun e : D.Crossing × Fin 2 => l (Sum.inl (D.incidenceVertex (D.underEquiv e)))
  set f := fun e : D.Crossing × Fin 2 => l (Sum.inr (D.incidenceFace (D.underEquiv e)))
  have hc : ∀ c, (l (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
      l (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2 = (a (c, 0) - a (c, 1)) ^ 2 := by
    intro c
    have hp := D.sym2_dartCircle_opp (fun _ => false) c (D.underEnd (c, 0)).2
    have e1 : D.dartCircle (fun _ => false) (c, (D.underEnd (c, 0)).2 + 2) =
        D.incidenceVertex (D.underEquiv (c, 1)) := by
      show D.dartCircle _ (D.opp (D.underEnd (c, 0))) = D.dartCircle _ (D.underEnd (c, 1))
      rw [← PD.underEnd_other]
      rfl
    rw [show D.dartCircle (fun _ => false) (c, (D.underEnd (c, 0)).2) =
        D.incidenceVertex (D.underEquiv (c, 0)) from rfl, e1] at hp
    rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [a, ← h1, ← h2]
    ring
  have hA : D.nahmA l = ∑ e, (a e + f e) ^ 2 - ∑ c, (a (c, 0) - a (c, 1)) ^ 2 := by
    unfold PD.nahmA
    rw [Fintype.sum_sum_type, PD.sum_degree_inl fun v => l (Sum.inl v) ^ 2,
      PD.sum_degree_inr fun p => l (Sum.inr p) ^ 2, sum_congr rfl fun c _ => hc c]
    simp only [mul_assoc]
    rw [PD.sum_mult fun v p => l (Sum.inl v) * l (Sum.inr p), mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun e _ => by simp only [a, f]; ring
  have hB : D.nahmTwiceB l = ∑ e, f e + 2 * (∑ v, l (Sum.inl v) - ∑ p, l (Sum.inr p)) := by
    unfold PD.nahmTwiceB
    simp only [sub_mul, sum_sub_distrib, f,
      PD.sum_degree_inr fun p => l (Sum.inr p), ← mul_sum]
    ring
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  rw [hA, hB]
  push_cast
  simp only [hsq, h2, zero_mul, add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun c _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linear_combination (f (c, 0) + f (c, 1) + a (c, 1) : ZMod 2) * h2

end NahmSum

end FurtherTheory
