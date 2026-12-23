import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Canon.Published.Cluster.YSeed
import Canon.StandardForms.ClusterType.SignSkewSymmetric

/-!
# Coefficients and columns as Y-seeds

The proof of the Laurent phenomenon keeps, for every exchangeable label, a coefficient in an abelian
group `P` and an integer column whose rows are the exchangeable and the frozen labels
(`Cluster.LaurentPhenomenon.Data`). The frozen rows are coefficients as well: a column of integers
indexed by the frozen labels is an element of their tropical semifield. So for a semifield `P` the
data with a skew-symmetrizable exchange matrix are the labelled Y-seeds with coefficients in the
product of `P` and the tropical semifield.

The proof asks less of the matrix: the condition `Cluster.LaurentPhenomenon.Data.Valid` says that it
is totally sign-skew-symmetric, that is, sign-skew-symmetric after every sequence of mutations. The
file `TotallySignSkew` has an example that is not skew-symmetrizable.

## Main results

* `Published.Links.LaurentSeed.valid_iff`: the condition of the proof, in official terms.
* `Published.Links.LaurentSeed.dataEquiv`: data with a skew-symmetrizable exchange matrix are
  labelled Y-seeds.
* `Published.Links.LaurentSeed.dataEquiv_mut`: mutation of data is mutation of Y-seeds.
* `Published.Links.LaurentSeed.exists_semifield_iff`: the coefficient rules that come from a
  semifield.
-/

namespace Published.Links.LaurentSeed

open ClusterAlgebra _root_.Cluster _root_.Cluster.LaurentPhenomenon Published.Cluster

/-- The product of two coefficient semifields, with both operations taken in each factor. -/
@[reducible]
def prodSemifield (P Q : Type*) [CoefficientSemifield P] [CoefficientSemifield Q] :
    CoefficientSemifield (P × Q) :=
  { (inferInstance : CommGroup (P × Q)), (inferInstance : AddCommSemigroup (P × Q)) with
    add_mul := fun _ _ _ =>
      Prod.ext (CoefficientSemifield.add_mul _ _ _) (CoefficientSemifield.add_mul _ _ _) }

attribute [local instance] prodSemifield

variable {P n m : Type*}

/-- The exchange matrix of the data, the square matrix with the exchangeable rows. -/
def exchangeMatrix (D : Data n m P) : Matrix n n ℤ :=
  Matrix.of fun i j => D.col j (Sum.inl i)

/-- The exchange matrix is the principal part of the matrix whose rows are all labels. -/
theorem isSkewSymmetrizable_principalPart_iff (D : Data n m P) :
    (principalPart (p := fun l : n ⊕ m => l.isLeft)
      (Matrix.of fun l j => D.col (j.1.getLeft j.2) l)).IsSkewSymmetrizable ↔
        (exchangeMatrix D).IsSkewSymmetrizable := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨fun i => d ⟨Sum.inl i, rfl⟩, fun i => hd _,
      fun i j => h ⟨Sum.inl i, rfl⟩ ⟨Sum.inl j, rfl⟩⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨fun i => d (i.1.getLeft i.2), fun i => hd _, ?_⟩
    rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩
    · exact h i j
    all_goals simp at hi hj

/-- The opposite data satisfy the same condition. -/
theorem isSkewSymmetrizable_op {D : Data n m P} [CommGroup P]
    (hD : (exchangeMatrix D).IsSkewSymmetrizable) : (exchangeMatrix D.op).IsSkewSymmetrizable := by
  obtain ⟨d, hd, hs⟩ := hD
  refine ⟨d, hd, fun i j => ?_⟩
  have := hs i j
  simp only [exchangeMatrix, Matrix.of_apply, Data.op] at this ⊢
  linarith

section Mutation

variable [DecidableEq n] [DecidableEq m]

/-- The square part of the mutated columns is the mutated square part. -/
theorem of_mutCol (col : n → n ⊕ m → ℤ) (k : n) :
    (Matrix.of fun i j => mutCol col k j (Sum.inl i)) =
      matrixMutation id (Matrix.of fun i j => col j (Sum.inl i)) k := by
  ext i j
  simp only [mutCol, matrixMutation, Matrix.of_apply, id_eq, Sum.inl.injEq,
    abs_mul_add_mul_abs_ediv_two_eq]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

/-- A skew-symmetrizable exchange matrix stays so under mutation. -/
theorem isSkewSymmetrizable_mut {A : Type*} [CommGroup P] [CommRing A] (R : CoeffRule P A)
    {D : Data n m P} (hD : (exchangeMatrix D).IsSkewSymmetrizable) (k : n) :
    (exchangeMatrix (D.mut R k)).IsSkewSymmetrizable := by
  rw [exchangeMatrix, Data.mut, of_mutCol]
  exact isSkewSymmetrizable_matrixMutation hD k

/-- **The condition of the proof.** The data satisfy `Cluster.LaurentPhenomenon.Data.Valid` exactly
when their exchange matrix is sign-skew-symmetric after every sequence of mutations. -/
theorem valid_iff (D : Data n m P) : D.Valid ↔ ∀ w : List n,
    StandardForms.ClusterType.IsSignSkewSymmetric
      (w.foldl (matrixMutation id) (exchangeMatrix D)) := by
  have h (w : List n) (col : n → n ⊕ m → ℤ) :
      w.foldl (matrixMutation id) (Matrix.of fun i j => col j (Sum.inl i)) =
        Matrix.of fun i j => w.foldl mutCol col j (Sum.inl i) := by
    induction w generalizing col with
    | nil => rfl
    | cons k w ih => rw [List.foldl_cons, List.foldl_cons, ← of_mutCol, ih]
  refine forall_congr' fun w => ?_
  rw [exchangeMatrix, h]
  refine ⟨fun hs i j => ?_, fun hs => ⟨fun j => ?_, fun i j => ?_⟩⟩
  · have h1 := hs.sign i j
    have h2 := hs.sign j i
    simp only [Matrix.of_apply]
    rcases lt_trichotomy (w.foldl mutCol D.col j (Sum.inl i)) 0 with h0 | h0 | h0
    · exact Or.inr (mul_neg_of_neg_of_pos h0 (h1.1 h0))
    · exact Or.inl ⟨h0, by omega⟩
    · exact Or.inr (mul_neg_of_pos_of_neg h0 (h2.2 h0))
  · exact (hs j j).elim And.left fun h0 => absurd h0 (mul_self_nonneg _).not_gt
  · have h0 := hs i j
    simp only [Matrix.of_apply, mul_neg_iff] at h0
    omega

/-- A skew-symmetrizable exchange matrix satisfies the condition of the proof. -/
theorem valid_of_isSkewSymmetrizable {D : Data n m P}
    (hD : (exchangeMatrix D).IsSkewSymmetrizable) : D.Valid := by
  obtain ⟨d, hd, hs⟩ := hD
  refine Data.valid_of_skewSymmetrizable hd (fun j => ?_) hs
  have h1 := hs j j
  simp only [exchangeMatrix, Matrix.of_apply] at h1
  exact (mul_eq_zero.1 (by linarith : d j * D.col j (Sum.inl j) = 0)).resolve_left (hd j).ne'

end Mutation

/-- A coefficient rule is `p ↦ p ⊕ 1` for some semifield with the given group exactly when it
satisfies the identity that makes `⊕` associative. -/
theorem exists_semifield_iff {A : Type*} [G : CommGroup P] [CommRing A] (R : CoeffRule P A) :
    (∃ s : CoefficientSemifield P, s.toCommGroup = G ∧ ∀ p, R.h p = s.toAdd.add p 1) ↔
      ∀ a b, R.h (R.h a * b) = R.h (a * b * (R.h b)⁻¹) * R.h b := by
  constructor
  · rintro ⟨s, rfl, hs⟩ a b
    have h : ∀ p, R.h p = p + 1 := hs
    rw [h, h, h, h, CoefficientSemifield.add_mul, CoefficientSemifield.add_mul, one_mul, one_mul,
      inv_mul_cancel_right, add_assoc]
  · intro h
    refine ⟨{ G with
      add := fun a b => R.h (a * b⁻¹) * b
      add_assoc := fun a b c => ?_
      add_comm := fun a b => ?_
      add_mul := fun a b c => ?_ }, rfl, fun p => ?_⟩
    · change R.h (R.h (a * b⁻¹) * b * c⁻¹) * c =
        R.h (a * (R.h (b * c⁻¹) * c)⁻¹) * (R.h (b * c⁻¹) * c)
      rw [mul_assoc (R.h _) b, h, mul_assoc]
      congr 2
      group
    · change R.h (a * b⁻¹) * b = R.h (b * a⁻¹) * a
      rw [show b * a⁻¹ = (a * b⁻¹)⁻¹ by group, R.h_inv]
      group
    · change R.h (a * b⁻¹) * b * c = R.h (a * c * (b * c)⁻¹) * (b * c)
      rw [mul_inv_rev, mul_assoc a, mul_inv_cancel_left, mul_assoc]
    · change R.h p = R.h (p * 1⁻¹) * 1
      rw [inv_one, mul_one, mul_one]

section Semifield

variable [CoefficientSemifield P]

/-- The data `Cluster.LaurentPhenomenon.Data` with a skew-symmetrizable exchange matrix are the
labelled Y-seeds `Published.Cluster.YSeed` with coefficients in the product of `P` and the
tropical semifield of the frozen labels: the coefficient of the label `j` in `P` and the frozen
entries of its column are the two components of `y_j`, and the exchange matrix is the principal
part. Every Y-seed over this product comes from exactly one family of data. -/
def dataEquiv : {D : Data n m P // (exchangeMatrix D).IsSkewSymmetrizable} ≃
    YSeed (P × TropicalSemifield m) n where
  toFun D :=
    { y := fun j => (D.1.y j, fun l => Tropical.trop (D.1.col j (Sum.inr l)))
      B := exchangeMatrix D.1
      skewSymmetrizable := D.2 }
  invFun Y :=
    ⟨{ y := fun j => (Y.y j).1
       col := fun j => Sum.elim (fun i => Y.B i j) fun l => Tropical.untrop ((Y.y j).2 l) },
      Y.skewSymmetrizable⟩
  left_inv D := by
    ext j l
    · rfl
    · rcases l with l | l <;> rfl
  right_inv Y := by
    ext <;> rfl

/-- Two forms of the frozen part of the mutation rule. -/
theorem add_max_mul_max (a b c : ℤ) :
    a + (max c 0 * max b 0 - max (-c) 0 * max (-b) 0) = a + max b 0 * c + -(b * min c 0) := by
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc <;>
    simp [hb, hc, mul_comm]

variable [DecidableEq n] [DecidableEq m] {A : Type*} [CommRing A]

/-- The mutation `Cluster.LaurentPhenomenon.Data.mut` by the rule `p ↦ p ⊕ 1` of a semifield is the
Y-seed mutation `Published.Cluster.YSeed.mutate`. -/
theorem dataEquiv_mut (R : CoeffRule P A) (hR : ∀ p, R.h p = p + 1)
    (D : {D : Data n m P // (exchangeMatrix D).IsSkewSymmetrizable}) (k : n) :
    dataEquiv ⟨D.1.mut R k, isSkewSymmetrizable_mut R D.2 k⟩ = (dataEquiv D).mutate k := by
  refine YSeed.ext (funext fun j => Prod.ext ?_ (funext fun l => ?_)) (of_mutCol D.1.col k)
  · change (if j = k then _ else _) = (if j = k then _ else _ : P × TropicalSemifield m).1
    split_ifs with h
    · rfl
    · rw [hR]
      rfl
  · apply Tropical.untrop_injective
    change mutCol D.1.col k j (Sum.inr l) =
      Tropical.untrop ((if j = k then _ else _ : P × TropicalSemifield m).2 l)
    rw [mutCol, if_neg (Sum.inr_ne_inl : Sum.inr l ≠ Sum.inl k)]
    split_ifs with h
    · rfl
    · have hy (i : n) : (dataEquiv D).y i =
          (D.1.y i, fun l => Tropical.trop (D.1.col i (Sum.inr l))) := rfl
      have hB : (dataEquiv D).B k j = D.1.col j (Sum.inl k) := rfl
      rw [hy, hy, hB]
      simp [add_max_mul_max]

end Semifield

end Published.Links.LaurentSeed
