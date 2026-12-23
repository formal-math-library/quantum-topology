/-
The exponential expansion of the free group.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.Basic
import Canon.Lemmas.GoldmanTuraev.Algebra.Field
import Canon.Lemmas.GoldmanTuraev.CyclicWords

/-!
# The exponential expansion

The homomorphism of the free group with `gᵢ ↦ e^{xᵢ}`, its map of conjugacy classes to series of
cyclic words, and what a derivation does on the value of a word.

## Main definitions

* `GoldmanTuraev.thetaExp`, `GoldmanTuraev.expClass`: the homomorphism and the induced map.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The exponential of a letter as a unit. -/
def expUnit (i : Fin n) : (Ass K (Fin n))ˣ where
  val := exp (Ass.gen i)
  inv := exp (-Ass.gen i)
  val_inv := Ass.exp_mul_exp_neg (by simp [Ass.coeff_gen])
  inv_val := Ass.exp_neg_mul_exp (by simp [Ass.coeff_gen])

/-- The homomorphism of the free group to series with `gᵢ ↦ e^{xᵢ}`. -/
def thetaExp : FreeGroup (Fin n) →* Ass K (Fin n) :=
  (Units.coeHom (Ass K (Fin n))).comp (FreeGroup.lift expUnit)

theorem thetaExp_of (i : Fin n) : thetaExp (FreeGroup.of i) = exp (Ass.gen i : Ass K (Fin n)) := by
  simp [thetaExp, expUnit]

/-- The group element of a letter. -/
abbrev letterElt (l : Gap.Letter n) : FreeGroup (Fin n) :=
  FreeGroup.mk [l]

theorem mk_cons (l : Gap.Letter n) (w : List (Gap.Letter n)) :
    FreeGroup.mk (l :: w) = letterElt l * FreeGroup.mk w := by
  rw [letterElt, FreeGroup.mul_mk, List.singleton_append]

theorem thetaExp_letterElt (l : Gap.Letter n) :
    thetaExp (K := K) (letterElt l) =
      if l.2 then exp (Ass.gen l.1) else exp (-Ass.gen l.1 : Ass K (Fin n)) := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [thetaExp, letterElt, FreeGroup.lift_mk, expUnit]

theorem thetaExp_inv_mul (g : FreeGroup (Fin n)) :
    thetaExp (K := K) g⁻¹ * thetaExp g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- The map induced on conjugacy classes. -/
def expClass : ConjClasses (FreeGroup (Fin n)) → CyclicSeries K (Fin n) :=
  Quotient.lift (fun g => Ass.cyclicClass (thetaExp g)) fun g g' h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    simp only [map_mul]
    rw [Ass.cyclicClass_mul_comm (thetaExp c * thetaExp g), ← mul_assoc, thetaExp_inv_mul, one_mul]

theorem expClass_mk (g : FreeGroup (Fin n)) :
    expClass (K := K) (ConjClasses.mk g) = Ass.cyclicClass (thetaExp g) :=
  rfl

/-- A map with the rule of Leibniz on the value of a word. -/
theorem leibniz_thetaExp {d : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1))}
    (hd : ∀ f g, d (f * g) = d f * extend g + extend f * d g) (w : List (Gap.Letter n)) :
    d (thetaExp (FreeGroup.mk w)) = ∑ P : Fin w.length,
      extend (thetaExp (FreeGroup.mk (w.take P))) * d (thetaExp (letterElt w[P.val])) *
        extend (thetaExp (FreeGroup.mk (w.drop (P + 1)))) := by
  induction w with
  | nil =>
    have h := hd 1 1
    simp only [mul_one, extend_one, one_mul] at h
    simpa [← FreeGroup.one_eq_mk] using h.symm
  | cons l w ih =>
    rw [mk_cons, map_mul, hd, ih, Finset.mul_sum]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    congr 1
    · simp [← FreeGroup.one_eq_mk, extend_one]
    · refine Finset.sum_congr rfl fun P _ => ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ]
      rw [mk_cons l (List.take _ w), map_mul, extend_mul]
      simp only [mul_assoc]

theorem extend_exp_gen (i : Fin n) :
    extend (exp (Ass.gen i) : Ass K (Fin n)) = exp (Ass.gen i.castSucc) := by
  rw [extend, (Ass.isFilteredAlgHom_subst _).map_exp (by simp [Ass.coeff_gen])]
  exact congrArg exp (extend_gen i)

end GoldmanTuraev

end
