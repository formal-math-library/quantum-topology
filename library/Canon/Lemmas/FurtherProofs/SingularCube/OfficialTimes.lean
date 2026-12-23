/-
The orientations of the times of the pieces of a cobordism.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.FaceHomology
import Canon.Lemmas.FurtherProofs.SingularCube.SignsOfPairs
import Canon.Lemmas.FurtherProofs.SingularCube.TimesSigns
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The orientations of the times of a cube of resolutions

The pieces of a cobordism between two links of a cube of resolutions are translated in time, and
the translations up to a common one are the times of the changes between both links.  Kronheimer and
Mrowka orient them by the order of the crossings.  With their signs the maps of the cube are a
complex: around three links the product of the signs is the orientation of the face at which the
changes before the second link happen much earlier than those after it.

## Main definitions

* `FurtherProofs.SingularCube.pieceTimes`: the times of the pieces and of the changes.
* `FurtherProofs.SingularCube.directionBasis`,
  `FurtherProofs.SingularCube.timesBasis`: the bases by which they are oriented.

## Main results

* `FurtherProofs.SingularCube.sign_changes`: the orientation of a face in these bases.
* `FurtherProofs.SingularCube.exists_signs`: **the signs of the cube**.
-/

open Module ExteriorAlgebra Finset SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonKnot

variable {n : ℕ}

/-- The exterior product of the coordinates in `A`, in increasing order. -/
private def volume (A : Finset (Fin n)) : ExteriorAlgebra ℝ (Fin n → ℝ) :=
  (A.sort.map fun i => ι ℝ (Pi.single i 1)).prod

private theorem volume_insert {a : Fin n} {B : Finset (Fin n)} (h : ∀ b ∈ B, a < b) :
    volume (insert a B) = ι ℝ (Pi.single a 1) * volume B := by
  rw [volume, sort_insert _ (fun b hb => (h b hb).le) fun ha => (h a ha).false, List.map_cons,
    List.prod_cons, volume]

private theorem volume_eq (A : Finset (Fin n)) :
    volume A = ιMulti ℝ A.card fun k => Pi.single (A.orderEmbOfFin rfl k) 1 := by
  rw [ιMulti_apply, volume, ← listMap_orderEmbOfFin_finRange _ rfl, List.map_map, List.ofFn_eq_map]
  rfl

private theorem volume_ne_zero (A : Finset (Fin n)) : volume A ≠ 0 := by
  have h : (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra A = volume A := by
    rw [volume_eq, ExteriorAlgebra.basis_apply]
    change ιMulti ℝ A.card (fun k => Pi.basisFun ℝ (Fin n) (A.orderEmbOfFin rfl k)) = _
    simp only [Pi.basisFun_apply]
  exact h ▸ Basis.ne_zero _ _

/-- A coordinate moves to its place. -/
private theorem ι_mul_volume {a : Fin n} {B : Finset (Fin n)} : a ∉ B →
    ι ℝ (Pi.single a 1) * volume B = (-1 : ℝ) ^ #{j ∈ B | j < a} • volume (insert a B) := by
  induction B using Finset.induction_on_min with
  | empty => exact fun _ => by simp [volume]
  | insert b B hb ih =>
    intro ha
    rw [mem_insert, not_or] at ha
    rcases lt_or_gt_of_ne ha.1 with h | h
    · have h1 : ∀ j ∈ insert b B, a < j := fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        exacts [h, h.trans (hb j hj)]
      rw [filter_false_of_mem fun j hj => (h1 j hj).not_gt, card_empty, pow_zero, one_smul,
        volume_insert h1]
    · have h1 : ∀ j ∈ insert a B, b < j := fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        exacts [h, hb j hj]
      rw [filter_insert, if_pos h, card_insert_of_notMem fun h' => (hb b (mem_filter.1 h').1).false,
        insert_comm, volume_insert hb, volume_insert h1, ← mul_assoc,
        eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _), neg_mul, mul_assoc, ih ha.2, pow_succ,
        mul_neg_one, neg_smul, mul_smul_comm]

private theorem volume_mul_volume {A B : Finset (Fin n)} : Disjoint A B →
    volume A * volume B = (-1 : ℝ) ^ (∑ i ∈ A, #{j ∈ B | j < i}) • volume (A ∪ B) := by
  induction A using Finset.induction_on_min with
  | empty => exact fun _ => by simp [volume]
  | insert a A ha ih =>
    intro h
    rw [disjoint_insert_left] at h
    have h1 : a ∉ A := fun h' => (ha a h').false
    have h2 : #{j ∈ A ∪ B | j < a} = #{j ∈ B | j < a} := by
      rw [filter_union, filter_false_of_mem fun j hj => (ha j hj).not_gt, empty_union]
    rw [volume_insert ha, mul_assoc, ih h.2, mul_smul_comm,
      ι_mul_volume (by simp [h1, h.1]), h2, smul_smul, ← pow_add, sum_insert h1, insert_union,
      add_comm]

/-- A common summand of the further vectors does not matter. -/
private theorem ι_mul_ιMulti_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (y : V) {n : ℕ}
    (v : Fin n → V) : ι ℝ y * ιMulti ℝ n (fun k => v k - y) = ι ℝ y * ιMulti ℝ n v := by
  induction n with
  | zero => simp
  | succ n hn =>
    have h1 (x : V) (z : ExteriorAlgebra ℝ V) : ι ℝ y * (ι ℝ x * z) = -(ι ℝ x * (ι ℝ y * z)) := by
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap y x), neg_mul, mul_assoc]
    have h2 := hn (Matrix.vecTail v)
    change ι ℝ y * ιMulti ℝ n (Matrix.vecTail fun k => v k - y) = _ at h2
    rw [ιMulti_succ_apply, ιMulti_succ_apply, h1, h1, h2, map_sub, sub_mul, ← mul_assoc (ι ℝ y),
      ι_sq_zero, zero_mul, sub_zero]

/-- The exterior product of the vectors by which the translations of the pieces are oriented. -/
private def directions (A : Finset (Fin n)) (hA : A.Nonempty) : ExteriorAlgebra ℝ (Fin n → ℝ) :=
  ιMulti ℝ _ fun k => (TranslationFamily.direction A hA k).1

/-- The common translation of all pieces comes first. -/
private theorem ι_mul_directions (A : Finset (Fin n)) (hA : A.Nonempty) :
    ι ℝ (∑ i ∈ A, Pi.single i 1) * directions A hA = (A.card : ℝ) • volume A := by
  have h1 : ι ℝ (Pi.single (A.min' hA) 1) * directions A hA = volume A := by
    conv_rhs => rw [← insert_erase (A.min'_mem hA)]
    rw [volume_insert fun b hb => A.min'_lt_of_mem_erase_min' hA hb, volume_eq]
    exact ι_mul_ιMulti_sub _ _
  have h2 : ∀ i ∈ A, ι ℝ (Pi.single i 1) * directions A hA = volume A := fun i hi => by
    by_cases h : i = A.min' hA
    · rw [h, h1]
    · have h3 : i ∈ Set.range ((A.erase (A.min' hA)).orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]
        exact mem_erase.2 ⟨h, hi⟩
      obtain ⟨k, rfl⟩ := h3
      have h4 : Pi.single ((A.erase (A.min' hA)).orderEmbOfFin rfl k) 1 =
          (TranslationFamily.direction A hA k).1 + Pi.single (A.min' hA) 1 :=
        (sub_add_cancel _ _).symm
      rw [h4, map_add, add_mul, h1, directions, ιMulti_apply,
        ι_mul_prod_list fun k => (TranslationFamily.direction A hA k).1, zero_add]
  rw [map_sum, sum_mul, sum_congr rfl h2, sum_const, Nat.cast_smul_eq_nsmul]

private theorem directions_ne_zero (A : Finset (Fin n)) (hA : A.Nonempty) :
    directions A hA ≠ 0 := fun h => by
  have h1 := ι_mul_directions A hA
  rw [h, mul_zero, eq_comm, smul_eq_zero] at h1
  exact h1.elim (fun h => hA.card_pos.ne' (by exact_mod_cast h)) (volume_ne_zero A)

/-- **The basis by which the translations of the pieces are oriented**, up to a common one. -/
def directionBasis (A : Finset (Fin n)) (hA : A.Nonempty) :
    Basis (Fin (A.erase (A.min' hA)).card) ℝ (TranslationFamily.parameterSpace A) :=
  have h : LinearIndependent ℝ (TranslationFamily.direction A hA) := by
    by_contra h
    refine directions_ne_zero A hA ?_
    have h1 := AlternatingMap.map_linearDependent (ιMulti ℝ _) _ h
    have h2 := congrArg (map (TranslationFamily.parameterSpace A).subtype) h1
    rwa [map_apply_ιMulti, map_zero] at h2
  .mk h (h.span_eq_top_of_card_eq_finrank' (by
    have h1 := finrank_times hA
    rw [Fintype.card_fin, card_erase_of_mem (A.min'_mem hA), ← h1]
    rfl)).ge

/-- The changes between two links of the small cube. -/
theorem mem_changes_raise {v u : Fin n → Fin 2} (h : u ≤ v) {x : Fin n × Fin 5} :
    x ∈ changes (embed (raise n v)) (embed (raise n u)) ↔ x.2 = 0 ∧ x.1 ∈ differing v u := by
  have h1 (a b : Fin 2) (j : Fin 5) (hab : b ≤ a) : (b : ℕ) ≤ j ∧ (j : ℕ) < a ↔ j = 0 ∧ a ≠ b := by
    decide +revert
  rw [mem_changes, differing, mem_filter, and_iff_right (mem_univ _)]
  exact h1 (v x.1) (u x.1) x.2 (h x.1)

/-- **The times of the pieces** of a cobordism are those of the changes, up to translation. -/
def pieceTimes {v u : Fin n → Fin 2} (h : u ≤ v) :
    TranslationFamily.parameterSpace (differing v u) ≃L[ℝ]
      Times (changes (embed (raise n v)) (embed (raise n u))) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun τ => ⟨fun x => if x.2 = 0 then τ.1 x.1 else 0, fun x hx => by
          rw [mem_changes_raise h, not_and] at hx
          exact ite_eq_right_iff.2 fun h1 => τ.2.1 _ (hx h1), by
          rw [Fintype.sum_prod_type]
          simpa using τ.2.2⟩
      invFun := fun σ => ⟨fun i => σ.1 (i, 0), fun i hi => σ.2.1 _ fun h' =>
          hi ((mem_changes_raise h).1 h').2, by
          rw [← σ.2.2, Fintype.sum_prod_type]
          exact sum_congr rfl fun i _ => (Fintype.sum_eq_single (0 : Fin 5) fun j hj =>
            σ.2.1 _ fun h' => hj ((mem_changes_raise h).1 h').1).symm⟩
      map_add' := fun τ τ' => Subtype.ext (funext fun x => by
        by_cases hx : x.2 = 0 <;> simp [hx])
      map_smul' := fun c τ => Subtype.ext (funext fun x => by
        by_cases hx : x.2 = 0 <;> simp [hx])
      left_inv := fun τ => rfl
      right_inv := fun σ => Subtype.ext (funext fun x => by
        by_cases hx : x.2 = 0
        · simp [← hx]
        · simp [hx, σ.2.1 x fun h' => hx ((mem_changes_raise h).1 h').1]) }

/-- The exterior products of two bases are proportional. -/
private theorem exists_ιMulti_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ V) : ∃ r : ℝ, ιMulti ℝ m c = r • ιMulti ℝ n b := by
  obtain rfl : n = m := by
    simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)
  refine ⟨b.det c, sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_)⟩
  have h := congrArg (fun f => f c) ((φ.compAlternatingMap (ιMulti ℝ n)).eq_smul_basis_det b)
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul, mul_comm, sub_self]

/-- The directions of two parts and of their distance. -/
private theorem ι_mul_directions_mul {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : Disjoint A B) {x y : ℝ} (hxy : y - x = 1) :
    ι ℝ (∑ i ∈ A ∪ B, Pi.single i 1) * (directions A hA * directions B hB *
      ι ℝ (x • ∑ i ∈ A, Pi.single i 1 + y • ∑ i ∈ B, Pi.single i 1)) =
        ((-1) ^ (B.card - 1 + ∑ i ∈ A, #{j ∈ B | j < i}) * (A.card * B.card) : ℝ) •
          volume (A ∪ B) := by
  set X := ι ℝ (∑ i ∈ A, (Pi.single i 1 : Fin n → ℝ))
  set Y := ι ℝ (∑ i ∈ B, (Pi.single i 1 : Fin n → ℝ))
  set E := ι ℝ (x • ∑ i ∈ A, (Pi.single i 1 : Fin n → ℝ) + y • ∑ i ∈ B, Pi.single i 1)
  have h1 {A : Finset (Fin n)} (hA : A.Nonempty) (z : Fin n → ℝ) : directions A hA * ι ℝ z =
      (-1 : ℝ) ^ (A.card - 1) • (ι ℝ z * directions A hA) := by
    rw [← card_erase_of_mem (A.min'_mem hA)]
    exact ιMulti_mul_ι _ _
  have h4 : ι ℝ (∑ i ∈ A ∪ B, Pi.single i 1) * E = X * Y := by
    have h5 : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    have h6 : E = x • X + y • Y := by simp only [E, X, Y, map_add, map_smul]
    rw [h6, sum_union h, map_add, add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, h5, ι_sq_zero, ι_sq_zero, smul_zero, smul_zero, zero_add,
      add_zero, smul_neg, ← sub_eq_add_neg, ← sub_smul, hxy, one_smul]
  have h5 (k : ℕ) : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h6 : Y * directions A hA = (-1 : ℝ) ^ (A.card - 1) • (directions A hA * Y) := by
    rw [h1, smul_smul, h5, one_smul]
  rw [mul_assoc (directions A hA), h1, mul_smul_comm, ← mul_assoc (directions A hA), h1,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_assoc E, ← mul_assoc _ E, h4, mul_assoc X,
    ← mul_assoc Y, h6, smul_mul_assoc, mul_smul_comm, smul_smul _ (_ ^ _) (X * _), h5, one_smul,
    mul_assoc, ← mul_assoc X, ι_mul_directions, ι_mul_directions, smul_mul_assoc, mul_smul_comm,
    volume_mul_volume h, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- The basis by which the times of the changes between two links are oriented. -/
def timesBasis {v u : Fin n → Fin 2} (h : u < v) :
    Basis (Fin ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card) ℝ
      (Times (changes (embed (raise n v)) (embed (raise n u)))) :=
  (directionBasis _ (differing_nonempty h)).map (pieceTimes h.le).toLinearEquiv

theorem embed_raise_lt {v u : Fin n → Fin 2} :
    embed (raise n u) < embed (raise n v) ↔ u < v := Iff.rfl

/-- The times of the last changes. -/
private def lastTimes {A : Finset (Fin n × Fin 5)} : Times A →ₗ[ℝ] Fin n → ℝ :=
  LinearMap.funLeft ℝ ℝ (fun i => (i, 0)) ∘ₗ (Times A).subtype

private theorem map_ιMulti_timesBasis {v u : Fin n → Fin 2} (h : u < v) :
    map lastTimes (ιMulti ℝ _ (timesBasis h)) = directions _ (differing_nonempty h) := by
  rw [map_apply_ιMulti, directions]
  refine congrArg (ιMulti ℝ _) (funext fun k => ?_)
  change (directionBasis _ (differing_nonempty h) k).1 = _
  rw [directionBasis, Basis.mk_apply]

/-- **The orientation of a face** in the official bases. -/
theorem sign_changes {v w u : Fin n → Fin 2} (h : u < w) (h' : w < v) :
    (isCut_changes (embed_raise_lt.2 h) (embed_raise_lt.2 h')).sign = lastSign Unit *
      (-1) ^ (#(differing w u) - 1 + ∑ i ∈ differing v w, #{j ∈ differing w u | j < i}) *
        (frameSign (timesBasis h') * frameSign (timesBasis h) *
          frameSign (timesBasis (h.trans h'))) := by
  have hc := isCut_changes (embed_raise_lt.2 h) (embed_raise_lt.2 h')
  have hA := hc.union_eq ▸ subset_union_left
  have hB := hc.union_eq ▸ subset_union_right
  obtain ⟨c, h1, h2⟩ := hc.exists_basis (timesBasis h') (timesBasis h) hA hB
  obtain ⟨r, hr⟩ := exists_ιMulti_eq_smul (timesBasis (h.trans h')) c
  obtain ⟨a, h3, h4⟩ := hc.exists_equiv_eq
  have hd : Disjoint (differing v w) (differing w u) := disjoint_left.2 fun i hi hi' =>
    disjoint_left.1 hc.disjoint ((mem_changes_raise (x := (i, 0)) h'.le).2 ⟨rfl, hi⟩)
      ((mem_changes_raise h.le).2 ⟨rfl, hi'⟩)
  have hC : differing v w ∪ differing w u = differing v u := by
    ext i
    have h5 := Finset.ext_iff.1 hc.union_eq (i, 0)
    rwa [mem_union, mem_changes_raise h'.le, mem_changes_raise h.le,
      mem_changes_raise (h.trans h').le, and_iff_right rfl, and_iff_right rfl, and_iff_right rfl,
      ← mem_union] at h5
  have h5 : lastTimes (hc.equiv (0, 1)) = a • ∑ i ∈ differing v w, Pi.single i 1 +
      (a + 1) • ∑ i ∈ differing w u, Pi.single i 1 := by
    funext i
    have h5 (A : Finset (Fin n)) :
        (∑ j ∈ A, Pi.single j 1 : Fin n → ℝ) i = if i ∈ A then 1 else 0 := by
      rw [Finset.sum_apply, sum_pi_single]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h5, h5]
    change (hc.equiv (0, 1)).1 (i, 0) = _
    by_cases h6 : i ∈ differing v w
    · rw [h3 _ ((mem_changes_raise h'.le).2 ⟨rfl, h6⟩), if_pos h6, if_neg (disjoint_left.1 hd h6)]
      simp
    · by_cases h7 : i ∈ differing w u
      · rw [h4 _ ((mem_changes_raise h.le).2 ⟨rfl, h7⟩), if_neg h6, if_pos h7]
        simp
      · rw [(hc.equiv (0, 1)).2.1 _ fun h8 => ?_, if_neg h6, if_neg h7]
        · simp
        · have h9 := ((mem_changes_raise (h.trans h').le).1 h8).2
          rw [← hC] at h9
          exact (mem_union.1 h9).elim h6 h7
  have h6 : (r * #(differing v u)) • volume (differing v u) =
      ((-1) ^ (#(differing w u) - 1 + ∑ i ∈ differing v w, #{j ∈ differing w u | j < i}) *
        (#(differing v w) * #(differing w u)) : ℝ) • volume (differing v u) := by
    have h7 := ι_mul_directions_mul (differing_nonempty h') (differing_nonempty h) hd
      (x := a) (y := a + 1) (add_sub_cancel_left _ _)
    rw [← h5, hC] at h7
    rw [← h7, mul_smul, ← ι_mul_directions _ (differing_nonempty (h.trans h')), ← mul_smul_comm,
      ← map_ιMulti_timesBasis (h.trans h'), ← map_smul, ← hr, h2, map_mul, map_mul, map_apply_ι,
      ← map_ιMulti_timesBasis h', ← map_ιMulti_timesBasis h]
    simp only [map_apply_ιMulti]
    rfl
  have h7 : r * #(differing v u) = _ := smul_left_injective ℝ (volume_ne_zero (differing v u)) h6
  have hp {v u : Fin n → Fin 2} (h : u < v) : (0 : ℝ) < #(differing v u) := by
    exact_mod_cast (differing_nonempty h).card_pos
  have h8 : (SignType.sign r : ℤ) =
      (-1) ^ (#(differing w u) - 1 + ∑ i ∈ differing v w, #{j ∈ differing w u | j < i}) := by
    have h9 := congrArg SignType.sign h7
    rw [sign_mul, sign_pos (hp (h.trans h')), mul_one, sign_mul,
      sign_pos (mul_pos (hp h') (hp h)), mul_one, sign_pow] at h9
    rw [h9]
    simp
  rw [h1, frameSign_eq_sign_mul hr, h8]
  ring

/-- **The signs of the families of a cube**, if their times are oriented by the official bases. -/
theorem exists_signs (n : ℕ) : ∃ σ : (Fin n → Fin 2) → (Fin n → Fin 2) → ℤˣ,
    (∀ ⦃v u⦄ (h : u < v) (d : ℕ), d + 1 = #(differing v u) → (σ v u : ℤ) = pairSign v u *
      (TranslationFamily.quotientSign d * (-1) ^ (d * (d - 1) / 2)) * frameSign (timesBasis h)) ∧
    ∀ ⦃v w u⦄ (h : embed (raise n u) < embed (raise n w))
      (h' : embed (raise n w) < embed (raise n v)), (σ v w * σ w u * σ v u : ℤ) =
        -lastSign Unit * (-1) ^ (∑ k, (u k : ℕ)) * (isCut_changes h h').sign := by
  classical
  let ε (v u : Fin n → Fin 2) : ℤˣ := (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ))
  let σ (v u : Fin n → Fin 2) : ℤˣ := if h : u < v then (-1) ^ (∑ k, (v k : ℕ)) * ε v u *
    .mkOfMulEqOne _ _ (frameSign_mul_self (timesBasis h)) else 1
  have h1 {v u} (h : u < v) : (σ v u : ℤ) =
      (-1) ^ (∑ k, (v k : ℕ)) * ε v u * frameSign (timesBasis h) := by
    simp [σ, h]
  have h2 (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨σ, fun v u h d hd => ?_, fun v w u h h' => ?_⟩
  · have h3 : cubeExponent v u = d * (d - 1) / 2 + d + ∑ k, (v k : ℕ) := by
      rw [cubeExponent, ← hd, Nat.triangle_succ]
    rw [h1 h, pairSign, h3, Units.val_mul, pow_add, pow_add, Units.val_mul, Units.val_mul,
      Units.val_pow_eq_pow_val _ (∑ k, _), Units.val_pow_eq_pow_val _ d,
      Units.val_pow_eq_pow_val _ (_ / _), Units.val_neg, Units.val_one,
      TranslationFamily.quotientSign]
    linear_combination -(-1) ^ (∑ k, (v k : ℕ)) * ε v u * frameSign (timesBasis h) *
      ((-1) ^ d * (-1) ^ d * h2 (d * (d - 1) / 2) + h2 d)
  · rw [embed_raise_lt] at h h'
    have h3 : ∑ k, (w k : ℕ) = ∑ k, (u k : ℕ) + #(differing w u) := by
      have h4 := sum_differing h.le fun _ => 1
      simp only [sum_const, mul_one, sum_sub_distrib, nsmul_eq_mul] at h4
      zify
      linarith
    have h4 : (ε v u : ℤ) = ε v w * ε w u *
        (-1) ^ (∑ i ∈ differing v w, #{j ∈ differing w u | j < i}) := by
      have h5 := isMetricOrientation_sum.2 v w u h' h
      have h6 (i : Fin n) : (Iio i).filter (· ∈ differing w u) = {j ∈ differing w u | j < i} := by
        ext j
        simp [and_comm]
      simp only [h6] at h5
      simpa [ε] using h5
    have h5 : (ε v w * ε w u : ℤ) * (ε v w * ε w u) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (differing_nonempty h).card_pos
    rw [h1 h', h1 h, h1 (h.trans h'), sign_changes h h', h3, h4, hk, Nat.add_sub_cancel, pow_add,
      pow_add, pow_add, pow_one]
    linear_combination (-1) ^ (∑ k, (u k : ℕ)) * (-1) ^ k *
      (-1) ^ (∑ i ∈ differing v w, #{j ∈ differing w u | j < i}) * (frameSign (timesBasis h') *
        frameSign (timesBasis h) * frameSign (timesBasis (h.trans h'))) *
          (lastSign_mul_self Unit - (-1) ^ (∑ k, (v k : ℕ)) * (-1) ^ (∑ k, (v k : ℕ)) * h5 -
            h2 (∑ k, (v k : ℕ)))

end FurtherProofs.SingularCube
