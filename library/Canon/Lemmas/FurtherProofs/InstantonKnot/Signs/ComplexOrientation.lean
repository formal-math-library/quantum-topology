/-
The orientation of operators which are complex linear up to limits of operators of finite rank.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Padded
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.EvenIndex

/-!
# Complex orientations

A family of operators between spaces with complex structures has a canonical orientation if the
operators are complex linear up to limits of operators of finite rank.  The index is even, so the
further unknowns and equations may be taken in pairs.  An invertible operator has the sign `1` if it
is complex linear in the further unknowns and equations as well.

## Main definitions

* `FurtherProofs.InstantonKnot.Tail.I`: the complex structure of the sequences of pairs.
* `FurtherProofs.InstantonKnot.pairI n`: the complex structure of pairs of numbers.
* `FurtherProofs.InstantonKnot.complexOrientation`: the orientation.

## Main results

* `FurtherProofs.InstantonKnot.complexOrientation_sign_eq_one`: complex linear operators.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace Tail

private theorem norm_pair_le (y : Tail) (k : ℕ) :
    ‖if Even k then -y (k + 1) else y (k - 1)‖ ≤ ‖y‖ := by
  split_ifs
  · rw [norm_neg]
    exact y.norm_coe_le_norm _
  · exact y.norm_coe_le_norm _

/-- The complex structure of the sequences, as sequences of pairs. -/
def I : Tail →L[ℝ] Tail :=
  LinearMap.mkContinuous
    { toFun := fun y => .ofNormedAddCommGroupDiscrete _ ‖y‖ (norm_pair_le y)
      map_add' := fun y z => BoundedContinuousFunction.ext fun k => by
        change (if Even k then -(y + z) (k + 1) else (y + z) (k - 1)) =
          (if Even k then -y (k + 1) else y (k - 1)) + if Even k then -z (k + 1) else z (k - 1)
        split_ifs
        · exact neg_add _ _
        · rfl
      map_smul' := fun c y => BoundedContinuousFunction.ext fun k => by
        change (if Even k then -(c • y) (k + 1) else (c • y) (k - 1)) =
          c • if Even k then -y (k + 1) else y (k - 1)
        split_ifs
        · exact (smul_neg c _).symm
        · rfl } 1 fun y => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg y)).2 (norm_pair_le y)

theorem I_apply (y : Tail) (k : ℕ) : I y k = if Even k then -y (k + 1) else y (k - 1) := rfl

theorem I_comp_I : I ∘L I = -.id ℝ Tail := by
  ext y k
  change I (I y) k = -y k
  rw [I_apply, I_apply, I_apply]
  rcases Nat.even_or_odd k with hk | hk
  · rw [if_pos hk, if_neg (by simpa [Nat.even_add_one] using hk), Nat.add_sub_cancel]
  · rw [if_neg (Nat.not_even_iff_odd.2 hk), if_pos (hk.tsub_odd odd_one),
      Nat.sub_add_cancel hk.pos]

private theorem shift_I {m n : ℕ} (hm : Even m) (hn : Even n) :
    shift m n ∘L I = I ∘L shift m n := by
  ext y k
  change shift m n (I y) k = I (shift m n y) k
  rw [I_apply, shift_apply, shift_apply, shift_apply, I_apply]
  rw [Nat.even_iff] at hm hn
  simp only [Nat.even_iff]
  split_ifs <;> try omega
  · exact neg_zero.symm
  · rfl
  · congr 2
    omega
  · congr 1
    omega

/-- A shift by an even number is complex linear, up to an operator of finite rank. -/
theorem isAlmostComplex_shift {m n : ℕ} (h : Even (m + n)) : IsAlmostComplex I I (shift m n) := by
  have h0 {m n : ℕ} (hm : Even m) (hn : Even n) : IsAlmostComplex I I (shift m n) := by
    rw [IsAlmostComplex, shift_I hm hn, sub_self]
    exact zero_mem _
  rcases Nat.even_or_odd m with hm | hm
  · exact h0 hm ((Nat.even_add.1 h).1 hm)
  · have hn : Odd n := by
      rw [← Nat.not_even_iff_odd] at hm ⊢
      exact fun hn => hm ((Nat.even_add.1 h).2 hn)
    exact (h0 hm.add_one hn.add_one).of_sub_mem (shift_sub_mem (by omega))

end Tail

/-- The complex structure of finitely many pairs of numbers. -/
def pairI (n : ℕ) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  .fst ℝ (Fin n → ℝ) Tail ∘L ((Tail.cons n).symm : Tail →L[ℝ] _) ∘L Tail.I ∘L
    (Tail.cons n : _ →L[ℝ] Tail) ∘L .inl ℝ (Fin n → ℝ) Tail

theorem pairI_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    pairI n y i = if Even (i : ℕ) then -(if h : i + 1 < n then y ⟨i + 1, h⟩ else 0)
      else y ⟨i - 1, by omega⟩ := by
  change Tail.I (Tail.cons n (y, 0)) i = _
  rw [Tail.I_apply, Tail.cons_apply, Tail.cons_apply]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

/-- For an even number of numbers the complex structure of the sequences respects `Tail.cons`. -/
theorem Tail.I_cons {n : ℕ} (hn : Even n) (x : (Fin n → ℝ) × Tail) :
    Tail.I (Tail.cons n x) = Tail.cons n (pairI n x.1, Tail.I x.2) := by
  ext k
  rw [Tail.I_apply, Tail.cons_apply, Tail.cons_apply, Tail.cons_apply]
  dsimp only
  rw [Tail.I_apply]
  rw [Nat.even_iff] at hn
  rcases lt_or_ge k n with hk | hk
  · rw [dif_pos hk, pairI_apply]
    dsimp only
    simp only [Nat.even_iff]
    split_ifs <;> first | rfl | omega
  · rw [dif_neg hk.not_gt]
    simp only [Nat.even_iff]
    split_ifs <;> try omega
    · congr 2
      omega
    · congr 1
      omega

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

private theorem padded_comm (hp : Even p) (hq : Even q)
    (h : S ∘L J.prodMap (pairI p) = J'.prodMap (pairI q) ∘L S) :
    padded S ∘L J.prodMap Tail.I = J'.prodMap Tail.I ∘L padded S := by
  have h0 (x : E) (y : (Fin p → ℝ) × Tail) :
      padded S (x, Tail.cons p y) = ((S (x, y.1)).1, Tail.cons q ((S (x, y.1)).2, y.2)) := by
    change ((S (x, ((Tail.cons p).symm (Tail.cons p y)).1)).1, Tail.cons q
      ((S (x, ((Tail.cons p).symm (Tail.cons p y)).1)).2, ((Tail.cons p).symm _).2)) = _
    rw [(Tail.cons p).symm_apply_apply]
  refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
  obtain ⟨y, rfl⟩ := (Tail.cons p).surjective z
  have h1 : S (J x, pairI p y.1) = (J' (S (x, y.1)).1, pairI q (S (x, y.1)).2) :=
    DFunLike.congr_fun h (x, y.1)
  change padded S (J x, Tail.I (Tail.cons p y)) = (J' (padded S (x, Tail.cons p y)).1,
    Tail.I (padded S (x, Tail.cons p y)).2)
  rw [Tail.I_cons hp, h0, h0, Tail.I_cons hq, h1]

variable [CompleteSpace E] [CompleteSpace F]

/-- The index is even, and so is the number of the further unknowns and equations. -/
theorem even_add_of_isAlmostComplex (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hS : S.IsInvertible) (h : IsAlmostComplex J J' (corner S)) : Even (p + q) := by
  have h1 := h.even_index hJ hJ' (isFredholm_of_prod hS).1
  rw [index_corner hS, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  rw [Int.even_sub, Int.even_coe_nat, Int.even_coe_nat] at h1
  exact Nat.even_add.2 h1.symm

/-- The further unknowns and equations are pairs up to finite rank. -/
theorem isAlmostComplex_padded (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hS : S.IsInvertible) (h : IsAlmostComplex J J' (corner S)) :
    IsAlmostComplex (J.prodMap Tail.I) (J'.prodMap Tail.I) (padded S) :=
  (h.prodMap (Tail.isAlmostComplex_shift (even_add_of_isAlmostComplex hJ hJ' hS h))).of_sub_mem
    (padded_sub_prodMap_mem S)

variable {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

/-- **The complex orientation** of a family of operators which are complex linear up to limits of
operators of finite rank. -/
def complexOrientation (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (h : ∀ z, IsAlmostComplex J J' (D z)) : Orientation D where
  sign _ _ _ S := complexSign (J.prodMap Tail.I) (J'.prodMap Tail.I) (padded S)
  sign_eq_one_or hc hS := complexSign_eq_one_or (prodMap_comp_self hJ Tail.I_comp_I)
    (prodMap_comp_self hJ' Tail.I_comp_I) (isInvertible_padded hS)
    (isAlmostComplex_padded hJ hJ' hS (hc ▸ h _))
  sign_eq_mul_relSign hc hc' hS hS' := (complexSign_mul_relSign
    (prodMap_comp_self hJ Tail.I_comp_I) (prodMap_comp_self hJ' Tail.I_comp_I)
    (isInvertible_padded hS) (isInvertible_padded hS') (isAlmostComplex_padded hJ hJ' hS (hc ▸ h _))
    (padded_sub_mem hS hS' (hc.trans hc'.symm))).symm
  eventually_sign_eq {z} {p} {q} {S} hc hS := by
    have h1 := continuous_padded.continuousAt.eventually (eventually_complexSign_eq
      (prodMap_comp_self hJ Tail.I_comp_I) (prodMap_comp_self hJ' Tail.I_comp_I)
      (isInvertible_padded hS) (isAlmostComplex_padded hJ hJ' hS (hc ▸ h z)))
    filter_upwards [(h1.and hS.eventually_nhds).prod_inr_nhds z] with x hx h2
    exact hx.1 (isAlmostComplex_padded hJ hJ' hx.2 (h2 ▸ h x.1))

/-- **Complex linear operators** have the sign `1`. -/
theorem complexOrientation_sign_eq_one (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (h : ∀ z, IsAlmostComplex J J' (D z)) (hp : Even p) (hq : Even q) (hS : S.IsInvertible)
    (hc : S ∘L J.prodMap (pairI p) = J'.prodMap (pairI q) ∘L S) (z : Z) :
    (complexOrientation hJ hJ' h).sign z S = 1 :=
  complexSign_of_isComplexIso (prodMap_comp_self hJ Tail.I_comp_I)
    ⟨isInvertible_padded hS, padded_comm hp hq hc⟩

end FurtherProofs.InstantonKnot
