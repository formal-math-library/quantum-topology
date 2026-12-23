/-
The two forms of the Birman–Wenzl–Murakami algebra over a ring with a square root of -1.
-/
import Canon.BMW.Algebra
import Canon.Lemmas.BMW.Basic
import Canon.Lemmas.BMW.MinusForm

/-!
# The two forms of the Birman–Wenzl–Murakami algebra

Over a ring with a unit `j` whose square is `-1`, the elements `j g i` and `-e i` of the algebra
with the relation `g + g⁻¹ = z (1 + e)` satisfy the relations of the algebra with
`g - g⁻¹ = z (e - 1)`.

## Main results

* `Published2.BMW.relations_smul_g`: these relations.
* `Published2.BMW.bijective_lift`: the map given by them is an isomorphism.
-/

namespace Published2.BMW

variable {R : Type*} [CommRing R] (a z : Rˣ) {j : Rˣ} {n : ℕ}

section Units

variable {A : Type*} [Ring A] [Algebra R A]

private theorem mul_self (hj : j ^ 2 = -1) : (j : R) * j = -1 := by
  rw [← sq, ← Units.val_pow_eq_pow_val, hj, Units.val_neg, Units.val_one]

private theorem inv_eq_neg (hj : j ^ 2 = -1) : j⁻¹ = -j :=
  inv_eq_of_mul_eq_one_left (by rw [neg_mul, ← sq, hj, neg_neg])

private theorem val_smul (j : Rˣ) (u : Aˣ) : ((j • u : Aˣ) : A) = (j : R) • (u : A) := rfl

private theorem val_inv_smul (hj : j ^ 2 = -1) (u : Aˣ) :
    (((j • u)⁻¹ : Aˣ) : A) = -((j : R) • ((u⁻¹ : Aˣ) : A)) :=
  Units.inv_eq_of_mul_eq_one_right (by
    rw [val_smul, mul_neg, smul_mul_smul_comm, mul_self hj, Units.mul_inv, neg_smul, one_smul,
      neg_neg])

end Units

/-- The elements `j g i` and `-e i` satisfy the relations of Goodman and Hauschild. -/
theorem relations_smul_g (hj : j ^ 2 = -1) :
    BWMAlgebra.Relations (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) (n := n)
      (fun i => j • BMWAlgebraB.g a z i) (fun i => -BMWAlgebraB.e a z i) where
  e_mul_e i := by
    rw [neg_mul_neg, BMWAlgebraB.e_mul_e, neg_smul_neg]
  braid i k h := by
    simp only [val_smul, smul_mul_smul_comm]
    rw [BMWAlgebraB.g_braid a z i k h.symm]
  g_comm i k h := by
    simp only [val_smul, smul_mul_smul_comm]
    rw [BMWAlgebraB.g_comm a z i k h]
  g_e_comm i k h := by
    rw [val_smul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
    obtain h | h := BMWAlgebraB.two_le_dist_iff.1 h
    · rw [BMWAlgebraB.g_e_comm a z i k h]
    · rw [BMWAlgebraB.e_g_comm a z k i h]
  e_comm i k h := by
    rw [neg_mul_neg, neg_mul_neg, BMWAlgebraB.e_comm a z i k h]
  e_e_e i k h := by
    rw [neg_mul_neg, mul_neg, BMWAlgebraB.e_e_e a z i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
  g_g_e i k h := by
    rw [val_smul, val_smul, smul_mul_smul_comm, mul_self hj, smul_mul_assoc, mul_neg,
      BMWAlgebraB.g_g_e a z i k (BMWAlgebraB.dist_eq_one_iff.1 h), neg_mul_neg, neg_smul_neg,
      one_smul]
  e_g_g i k h := by
    rw [val_smul, val_smul, mul_assoc, smul_mul_smul_comm, mul_self hj, mul_smul_comm, neg_mul,
      ← mul_assoc, BMWAlgebraB.e_g_g a z i k (BMWAlgebraB.dist_eq_one_iff.1 h), neg_mul_neg,
      neg_smul_neg, one_smul]
  skein i := by
    have h := BMWAlgebraB.skein a z i
    rw [val_inv_smul hj, val_smul, sub_neg_eq_add, ← smul_add, h, smul_smul, inv_eq_neg hj,
      Units.val_mul, Units.val_neg, neg_mul, ← neg_add', smul_neg, neg_smul, neg_neg, add_comm 1]
  g_mul_e i := by
    rw [val_smul, smul_mul_assoc, mul_neg, BMWAlgebraB.g_mul_e, mul_inv, inv_inv, Units.val_mul,
      smul_neg, smul_neg, smul_smul]
  e_mul_g i := by
    rw [val_smul, mul_smul_comm, neg_mul, BMWAlgebraB.e_mul_g, mul_inv, inv_inv, Units.val_mul,
      smul_neg, smul_neg, smul_smul]
  e_g_e i k h := by
    rw [val_smul, mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul, mul_neg, neg_neg,
      BMWAlgebraB.e_g_e a z i k (BMWAlgebraB.dist_eq_one_iff.1 h), inv_eq_neg hj, Units.val_mul,
      Units.val_neg, neg_mul, neg_smul_neg, smul_smul]

/-- The map from the algebra of Goodman and Hauschild to the algebra of Birman and Wenzl with
`g i ↦ j g i` and `e i ↦ -e i` is an isomorphism. -/
theorem bijective_lift (hj : j ^ 2 = -1) :
    Function.Bijective (BWMAlgebra.lift (relations_smul_g a z hj (n := n))) := by
  have hr := BWMAlgebra.relations (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) (n := n)
  have hj' : (j⁻¹) ^ 2 = -1 := by rw [inv_pow, hj, inv_neg, inv_one]
  have hdist : ∀ {i k : Fin (n - 1)}, (k.val = i.val + 1 ∨ i.val = k.val + 1) →
      Nat.dist i.val k.val = 1 := fun h => BMWAlgebraB.dist_eq_one_iff.2 h
  let f := BMWAlgebraB.lift a z (n := n)
    (fun i => j⁻¹ • BWMAlgebra.g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i)
    (fun i => -BWMAlgebra.e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i)
    (fun i => by
      rw [val_inv_smul hj', val_smul, ← sub_eq_add_neg, ← smul_sub, hr.skein, smul_smul,
        ← Units.val_mul, ← mul_assoc, ← sq, hj', neg_mul, one_mul, Units.val_neg, neg_smul,
        ← smul_neg, neg_sub, sub_eq_add_neg])
    (fun i k h => by
      simp only [val_smul, smul_mul_smul_comm]
      rw [hr.braid i k h.symm])
    (fun i k h => by
      simp only [val_smul, smul_mul_smul_comm]
      rw [hr.g_comm i k h])
    (fun i k h => by rw [neg_mul_neg, mul_neg, hr.e_e_e i k (hdist h)])
    (fun i k h => by
      rw [val_smul, val_smul, smul_mul_smul_comm, mul_self hj', smul_mul_assoc, mul_neg,
        hr.g_g_e i k (hdist h), neg_mul_neg, neg_smul_neg, one_smul])
    (fun i k h => by
      rw [val_smul, val_smul, mul_assoc, smul_mul_smul_comm, mul_self hj', mul_smul_comm, neg_mul,
        ← mul_assoc, hr.e_g_g i k (hdist h), neg_mul_neg, neg_smul_neg, one_smul])
    (fun i => by
      rw [val_smul, smul_mul_assoc, mul_neg, hr.g_mul_e, smul_neg, smul_smul, ← Units.val_mul,
        mul_inv, inv_inv, inv_mul_cancel_left, smul_neg])
    (fun i => by
      rw [val_smul, mul_smul_comm, neg_mul, hr.e_mul_g, smul_neg, smul_smul, ← Units.val_mul,
        mul_inv, inv_inv, inv_mul_cancel_left, smul_neg])
    (fun i k h => by
      rw [val_smul, mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul, mul_neg, neg_neg,
        hr.e_g_e i k (hdist h), smul_smul, ← Units.val_mul, ← mul_assoc, ← sq, hj', neg_mul,
        one_mul, Units.val_neg, neg_smul, smul_neg])
  have h1 : f.comp (BWMAlgebra.lift (relations_smul_g a z hj)) = AlgHom.id R _ :=
    BWMAlgebra.algHom_ext
      (fun i => by
        rw [AlgHom.comp_apply, BWMAlgebra.lift_g, val_smul, map_smul]
        exact (congrArg ((j : R) • ·) (BMWAlgebraB.lift_g a z _ _ _ _ _ _ _ _ _ _ _ i)).trans
          (smul_inv_smul j _))
      (fun i => by
        rw [AlgHom.comp_apply, BWMAlgebra.lift_e, map_neg]
        exact (congrArg Neg.neg (BMWAlgebraB.lift_e a z _ _ _ _ _ _ _ _ _ _ _ i)).trans
          (neg_neg _))
  have h2 : (BWMAlgebra.lift (relations_smul_g a z hj)).comp f = AlgHom.id R _ :=
    BMWAlgebraB.algHom_ext a z
      (fun i => by
        refine (congrArg (BWMAlgebra.lift (relations_smul_g a z hj))
          (BMWAlgebraB.lift_g a z _ _ _ _ _ _ _ _ _ _ _ i)).trans ?_
        rw [val_smul, map_smul, BWMAlgebra.lift_g]
        exact inv_smul_smul j _)
      (fun i => by
        refine (congrArg (BWMAlgebra.lift (relations_smul_g a z hj))
          (BMWAlgebraB.lift_e a z _ _ _ _ _ _ _ _ _ _ _ i)).trans ?_
        rw [map_neg, BWMAlgebra.lift_e]
        exact neg_neg _)
  exact Function.bijective_iff_has_inverse.2 ⟨f, DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩

end Published2.BMW
