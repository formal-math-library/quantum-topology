import Canon.Lemmas.FurtherTheory.ClusterRealisation.DilogMirror
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRFactorisation

/-!
# The product over the root vectors intertwines two sums

Let `E`, `F` be two commuting families with the quantum Serre relations of type `A`, and let `x`,
`κ`, `κ'` act on the family `F` as the generators `E i`, `K i`, `K' i` of a quantum group act on its
lowering generators.  The product `theta` over the root vectors of `E` and `F` then carries
`x + E i κ'` to `x + E i κ`.  This is the property of the quasi R-matrix for the coproducts of the
generators, in every rank.

## Main results

* `FurtherTheory.ClusterRealisation.sub_mul_dilog`: the case of a single root.
* `FurtherTheory.ClusterRealisation.CanIntertwine.mul_theta`: the general case.
-/

open Finset PowerSeries NoncommutativeDilog QuantumGroup.TypeAStraightening QuasiRFactorisation

namespace FurtherTheory.ClusterRealisation

variable {k : Type*} [Field k] {q : k} {A : Type*} [Ring A] [Algebra k A]

/-- If `[x, v] = (q - q⁻¹) (w + w')` with `v w = q² w v` and `w' v = q² v w'`, then the quantum
dilogarithm of `v` carries `x + w'` to `x - w`. -/
theorem sub_mul_dilog (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (hq0 : q ≠ 0) {x v w w' : A⟦X⟧}
    (hv : constantCoeff v = 0) (hw0 : constantCoeff w = 0) (hw0' : constantCoeff w' = 0)
    (h : x * v - v * x = (q - q⁻¹) • (w + w')) (hw : v * w = q ^ 2 • (w * v))
    (hw' : w' * v = q ^ 2 • (v * w')) :
    (x - w) * dilog q v = dilog q v * (x + w') := by
  have key : ∀ m, x * v ^ (m + 1) = v ^ (m + 1) * x +
      ((q ^ (2 * (m + 1)) - 1) / q) • (w * v ^ m + v ^ m * w') := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, mul_one, pow_one, pow_zero, one_mul, mul_one, show (q ^ 2 - 1) / q = q - q⁻¹ by
        field_simp, ← h]
      abel
    | succ m ih =>
      have h1 : v ^ (m + 1) * w = q ^ (2 * (m + 1)) • (w * v ^ (m + 1)) := by
        clear ih
        induction m with
        | zero => simpa using hw
        | succ m ih =>
          rw [pow_succ' v (m + 1), mul_assoc, ih, mul_smul_comm, ← mul_assoc, hw, smul_mul_assoc,
            smul_smul, mul_assoc, ← pow_succ']
          congr 1
          ring
      rw [pow_succ v (m + 1), ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc, add_mul,
        mul_assoc w, ← pow_succ, mul_assoc (v ^ m), hw', mul_smul_comm, ← mul_assoc (v ^ m),
        ← pow_succ, sub_eq_iff_eq_add'.1 h, mul_add, mul_smul_comm, mul_add, h1, ← mul_assoc]
      match_scalars <;> field_simp <;> ring
  have hpow : ∀ m, dilogCoeff q (m + 1) • (x * v ^ (m + 1)) =
      dilogCoeff q (m + 1) • (v ^ (m + 1) * x) +
        dilogCoeff q m • (w * v ^ m + v ^ m * w') := fun m => by
    rw [key, smul_add, smul_smul]
    congr 2
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (dilogCoeff q (m + 1)), dilogCoeff_succ hq,
      mul_comm q, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  have main : x * dilog q v = dilog q v * x + (w * dilog q v + dilog q v * w') := by
    ext n
    rw [map_add, map_add,
      coeff_mul_congr (f' := x) (fun _ _ => rfl) fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi),
      coeff_mul_congr (g' := x) (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi)) fun _ _ => rfl,
      coeff_mul_congr (f' := w) (fun _ _ => rfl) fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi),
      coeff_mul_congr (g' := w') (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi)) fun _ _ => rfl]
    rw [← map_add, ← map_add]
    conv_lhs => rw [mul_sum, sum_range_succ']
    conv_rhs =>
      rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib]
      rw [sum_range_succ' (fun m => _ * x),
        sum_range_succ (fun m => w * _ + _)]
    simp only [mul_smul_comm, smul_mul_assoc, hpow, sum_add_distrib, pow_zero, mul_one, one_mul,
      dilogCoeff_zero, one_smul, smul_add]
    have hzero : coeff n (w * v ^ n) = 0 := by
      simpa using coeff_pow_mul_pow_eq_zero hw0 hv (a := 1) (b := n) (n := n) (by omega)
    have hzero' : coeff n (v ^ n * w') = 0 := by
      simpa using coeff_pow_mul_pow_eq_zero hv hw0' (a := n) (b := 1) (n := n) (by omega)
    simp only [map_add, LinearMap.map_smul_of_tower, hzero, hzero', smul_zero, add_zero]
    abel
  rw [sub_mul, main, mul_add]
  abel

/-- Elements `x`, `κ`, `κ'` that act on a family `F` as the generators `E i`, `K i`, `K' i` of a
quantum group of type `A` act on its lowering generators. -/
structure IsRaising (q : k) (F : ℕ → A⟦X⟧) (i : ℕ) (x κ κ' : A⟦X⟧) : Prop where
  comm_ne : ∀ j, j ≠ i → Commute x (F j)
  comm_self : x * F i - F i * x = (q - q⁻¹) • (κ - κ')
  letter : IsLetter q F i κ
  constantCoeff_eq : constantCoeff κ' = 0
  mul_comm : ∀ j, F j * κ' = letterScalar q i j • (κ' * F j)

namespace IsRaising

variable {F : ℕ → A⟦X⟧} {i : ℕ} {x κ κ' : A⟦X⟧} (h : IsRaising q F i x κ κ')
include h

/-- `κ'` passes the family at its own node. -/
theorem mul_self (hq0 : q ≠ 0) : κ' * F i = q ^ 2 • (F i * κ') := by
  rw [h.mul_comm i, letterScalar, if_pos rfl, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq0),
    one_smul]

/-- `κ'` passes the family at a neighbouring node. -/
theorem mul_adj (hq0 : q ≠ 0) {j : ℕ} (hj : i + 1 = j ∨ j + 1 = i) :
    κ' * F j = q⁻¹ • (F j * κ') := by
  rw [h.mul_comm j, letterScalar, if_neg (by omega), if_pos hj, smul_smul, inv_mul_cancel₀ hq0,
    one_smul]

/-- `κ'` commutes with the family at distant nodes. -/
theorem commute_far {j : ℕ} (hj : i + 1 < j ∨ j + 1 < i) : Commute κ' (F j) := by
  rw [Commute, SemiconjBy, h.mul_comm j, letterScalar, if_neg (by omega), if_neg (by omega),
    one_smul]

/-- `κ'` commutes with the root vectors of distant intervals. -/
theorem commute_rootVec_far {a d : ℕ} (ha : i + 1 < a ∨ a + d + 1 < i) :
    Commute κ' (rootVec q F a d) := by
  induction d with
  | zero => exact h.commute_far (by omega)
  | succ d ih => exact commute_qComm q (ih (by omega)) (h.commute_far (by omega))

/-- `κ'` passes the root vector of an interval that ends just before its node by `q⁻¹`. -/
theorem mul_rootVec_before (hq0 : q ≠ 0) {a d : ℕ} (hi : a + d + 1 = i) :
    κ' * rootVec q F a d = q⁻¹ • (rootVec q F a d * κ') := by
  cases d with
  | zero => exact h.mul_adj hq0 (Or.inr hi)
  | succ d =>
    rw [rootVec, mul_qComm_of_comm (q := q) (c := 1)
      (by rw [one_smul]; exact h.commute_rootVec_far (by omega))
      (h.mul_adj hq0 (by omega : i + 1 = a + d + 1 ∨ a + d + 1 + 1 = i)), one_mul]

/-- `κ'` passes the root vector of an interval that starts just after its node by `q⁻¹`. -/
theorem mul_rootVec_after (hq0 : q ≠ 0) (d : ℕ) :
    κ' * rootVec q F (i + 1) d = q⁻¹ • (rootVec q F (i + 1) d * κ') := by
  induction d with
  | zero => exact h.mul_adj hq0 (Or.inl rfl)
  | succ d ih =>
    rw [rootVec, mul_qComm_of_comm (q := q) ih
      (d := 1) (by rw [one_smul]; exact h.commute_far (by omega)), mul_one]

/-- `κ'` passes the root vector of a longer interval that starts at its node by `q`. -/
theorem mul_rootVec_start (hq0 : q ≠ 0) (d : ℕ) :
    κ' * rootVec q F i (d + 1) = q • (rootVec q F i (d + 1) * κ') := by
  induction d with
  | zero =>
    rw [rootVec, rootVec, mul_qComm_of_comm (q := q) (h.mul_self hq0) (h.mul_adj hq0 (Or.inl rfl))]
    congr 1
    field_simp
  | succ d ih =>
    rw [rootVec, mul_qComm_of_comm (q := q) ih
      (d := 1) (by rw [one_smul]; exact h.commute_far (by omega)), mul_one]

/-- `x` commutes with the root vectors of the intervals that do not contain its node. -/
theorem commute_rootVec_of_notMem {a d : ℕ} (hi : i < a ∨ a + d < i) :
    Commute x (rootVec q F a d) := by
  induction d with
  | zero => exact h.comm_ne a (by omega)
  | succ d ih => exact commute_qComm q (ih (by omega)) (h.comm_ne _ (by omega))

/-- The commutator of `x` with the root vector of a longer interval that ends at its node. -/
theorem comm_rootVec_end (hq0 : q ≠ 0) {a d : ℕ} (hi : a + d + 1 = i) :
    x * rootVec q F a (d + 1) - rootVec q F a (d + 1) * x =
      ((q - q⁻¹) * (1 - q ^ 2)) • (rootVec q F a d * κ) := by
  have hx := h.commute_rootVec_of_notMem (a := a) (d := d) (by omega)
  have hF := sub_eq_iff_eq_add'.1 h.comm_self
  have h1 := h.letter.mul_rootVector_before hi
  have h2 := h.mul_rootVec_before hq0 hi
  rw [rootVec, hi, qComm]
  set R := rootVec q F a d
  calc x * (R * F i - q • (F i * R)) - (R * F i - q • (F i * R)) * x
      = R * (x * F i) - q • (x * F i * R) - (R * (F i * x) - q • (F i * x * R)) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, ← hx.eq]
        rw [← mul_assoc x R, hx.eq, mul_assoc]
    _ = (q - q⁻¹) • (R * κ - R * κ' - q • (κ * R - κ' * R)) := by
        rw [hF]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
          smul_sub]
        module
    _ = _ := by
        rw [h1, h2]
        match_scalars <;> field_simp
        ring

/-- `x` commutes with the root vectors of the intervals that contain its node in the interior. -/
theorem commute_rootVec_interior (hq0 : q ≠ 0) (hF : IsChainSerre q F) {a : ℕ} (ha : a < i) :
    ∀ {d}, i < a + d → Commute x (rootVec q F a d) := by
  intro d
  induction d with
  | zero => intro hi; omega
  | succ d ih =>
    intro hi
    rcases Nat.lt_or_ge i (a + d) with h1 | h1
    · exact commute_qComm q (ih h1) (h.comm_ne _ (by omega))
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain rfl : i = a + e + 1 := by omega
    have hx := sub_eq_iff_eq_add'.1 (h.comm_rootVec_end hq0 rfl)
    have hn : Commute x (F (a + (e + 1) + 1)) := h.comm_ne _ (by omega)
    have hR : Commute (F (a + (e + 1) + 1)) (rootVec q F a e) :=
      hF.commute_rootVec_outside (Or.inr (by omega))
    have hk : κ * F (a + (e + 1) + 1) = q • (F (a + (e + 1) + 1) * κ) :=
      h.letter.mul_adj (by omega)
    rw [rootVec, qComm]
    set R := rootVec q F a (e + 1)
    set S := rootVec q F a e
    set G := F (a + (e + 1) + 1)
    show x * (R * G - q • (G * R)) = (R * G - q • (G * R)) * x
    have e1 : S * κ * G = q • (G * (S * κ)) := by
      rw [mul_assoc, hk, mul_smul_comm, ← mul_assoc, ← hR.eq, mul_assoc]
    have e2 : x * (R * G) = R * G * x + ((q - q⁻¹) * (1 - q ^ 2)) • (S * κ * G) := by
      rw [← mul_assoc, hx, add_mul, smul_mul_assoc, mul_assoc R x, hn.eq, ← mul_assoc]
    have e3 : x * (G * R) = G * R * x + ((q - q⁻¹) * (1 - q ^ 2)) • (G * (S * κ)) := by
      rw [← mul_assoc, hn.eq, mul_assoc, hx, mul_add, mul_smul_comm, ← mul_assoc]
    rw [mul_sub, mul_smul_comm, e2, e3, e1, sub_mul (R * G), smul_mul_assoc]
    module

/-- `κ` passes the root vector of an interval that starts just after its node by `q`. -/
theorem letter_mul_rootVec_after (d : ℕ) :
    κ * rootVec q F (i + 1) d = q • (rootVec q F (i + 1) d * κ) := by
  induction d with
  | zero => exact h.letter.mul_adj (Or.inl rfl)
  | succ d ih =>
    rw [rootVec, mul_qComm_of_comm (q := q) ih
      (d := 1) (by rw [one_smul]; exact h.letter.commute_far (by omega)), mul_one]

/-- The commutator of `x` with the root vector of a longer interval that starts at its node. -/
theorem comm_rootVec_start (hq0 : q ≠ 0) (hF : IsChainSerre q F) (d : ℕ) :
    x * rootVec q F i (d + 1) - rootVec q F i (d + 1) * x =
      (q - q⁻¹) ^ 2 • (rootVec q F (i + 1) d * κ') := by
  have hx := h.commute_rootVec_of_notMem (a := i + 1) (d := d) (by omega)
  have hs := sub_eq_iff_eq_add'.1 h.comm_self
  have h1 := h.letter_mul_rootVec_after d
  have h2 := h.mul_rootVec_after hq0 d
  rw [hF.rootVec_succ_left, qComm]
  set R := rootVec q F (i + 1) d
  calc x * (F i * R - q • (R * F i)) - (F i * R - q • (R * F i)) * x
      = x * F i * R - q • (R * (x * F i)) - (F i * x * R - q • (R * (F i * x))) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, ← hx.eq]
        rw [← mul_assoc x R, hx.eq, mul_assoc]
    _ = (q - q⁻¹) • (κ * R - κ' * R - q • (R * κ - R * κ')) := by
        rw [hs]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
          smul_sub]
        module
    _ = _ := by
        rw [h1, h2]
        match_scalars <;> field_simp <;> ring

end IsRaising

section RootVectors

variable {R : Type*} [Ring R] [Algebra k R] {E : ℕ → R}

/-- Root vectors of nested intervals with no common end commute. -/
theorem commute_rootVec_nested (hE : IsChainSerre q E) (hq0 : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) (i : ℕ)
    {d e : ℕ} (h : e + 1 < d) : Commute (rootVec q E i d) (rootVec q E (i + 1) e) := by
  induction e with
  | zero => exact (hE.commute_rootVec_inside hq0 hq2 (by omega) (by omega)).symm
  | succ e ih =>
    exact commute_qComm q (ih (by omega))
      (hE.commute_rootVec_inside hq0 hq2 (by omega) (by omega)).symm

/-- Root vectors of two intervals with the same right end `q`-commute. -/
theorem rootVec_mul_rootVec_end (hE : IsChainSerre q E) (hq0 : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0)
    (i d : ℕ) : rootVec q E i (d + 1) * rootVec q E (i + 1) d =
      q⁻¹ • (rootVec q E (i + 1) d * rootVec q E i (d + 1)) := by
  have hr := hE.rootVec_mul_right hq0 i d
  cases d with
  | zero => exact hr
  | succ d =>
    rw [rootVec.eq_2 (i := i + 1), mul_qComm_of_comm (q := q) (c := 1) (d := q⁻¹)
      (by rw [one_smul]; exact commute_rootVec_nested hE hq0 hq2 i (by omega))
      (by rw [show i + 1 + d + 1 = i + (d + 1) + 1 by omega]; exact hr), one_mul]

end RootVectors

/-- The hypotheses of the intertwining at the node `i`. -/
structure CanIntertwine (q : k) (E F : ℕ → A⟦X⟧) (i : ℕ) (x κ κ' : A⟦X⟧) : Prop where
  generic : IsGeneric q
  serre_E : IsChainSerre q E
  serre_F : IsChainSerre q F
  commute_EF : ∀ a b, Commute (E a) (F b)
  commute_x : ∀ a, Commute (E a) x
  commute_left : ∀ a, Commute (E a) κ
  commute_right : ∀ a, Commute (E a) κ'
  constantCoeff_F : ∀ b, constantCoeff (F b) = 0
  raising : IsRaising q F i x κ κ'

namespace CanIntertwine

variable {E F : ℕ → A⟦X⟧} {i : ℕ} {x κ κ' : A⟦X⟧} (h : CanIntertwine q E F i x κ κ')
include h

/-- The root vectors of the two families commute. -/
theorem commute_vectors (a d b e : ℕ) :
    Commute (rootVec q E a d) (lowerRootVector q F b e) :=
  (commute_rootVector (fun j => (commute_rootVector (fun l => (h.commute_EF l j).symm) a d).symm)
    b e).smul_right _

/-- The argument of a root factor has no constant term. -/
theorem constantCoeff_arg (a d : ℕ) :
    constantCoeff (-(rootVec q E a d * lowerRootVector q F a d)) = 0 := by
  rw [map_neg, map_mul, lowerRootVector, ← coeff_zero_eq_constantCoeff_apply (_ • _),
    LinearMap.map_smul_of_tower, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_rootVector h.constantCoeff_F, smul_zero, mul_zero, neg_zero]

/-- The root factors of nested intervals with no common end commute. -/
theorem commute_nested {d e : ℕ} (hde : e + 1 < d) :
    Commute (rootFactor q E F i d) (rootFactor q E F (i + 1) e) := by
  have hq0 := h.generic.ne_zero
  have hq2 := h.generic.add_inv_ne_zero
  refine commute_dilog_dilog (h.constantCoeff_arg _ _) (h.constantCoeff_arg _ _) ?_
  have hE := commute_rootVec_nested h.serre_E hq0 hq2 i hde
  have hF : Commute (lowerRootVector q F i d) (lowerRootVector q F (i + 1) e) :=
    ((commute_rootVec_nested h.serre_F hq0 hq2 i hde).smul_right _).smul_left _
  exact ((hE.mul_right (h.commute_vectors _ _ _ _)).mul_left
    ((h.commute_vectors _ _ _ _).symm.mul_right hF)).neg_left.neg_right

/-- The sum for `κ` passes the factors of the intervals left of the node that do not end next to it
or at it. -/
theorem pass_left {a d : ℕ} (ha : a < i) (hd : a + d + 1 < i ∨ i < a + d) :
    Commute (x + E i * κ) (rootFactor q E F a d) := by
  have hq0 := h.generic.ne_zero
  refine commute_dilog (h.constantCoeff_arg _ _) (Commute.neg_right (Commute.add_left ?_ ?_))
  · refine (commute_rootVector (fun j => (h.commute_x j).symm) a d).mul_right
      (Commute.smul_right ?_ _)
    rcases hd with hd | hd
    · exact h.raising.commute_rootVec_of_notMem (by omega)
    · exact h.raising.commute_rootVec_interior hq0 h.serre_F ha hd
  · have hE : Commute (E i) (rootVec q E a d) := by
      rcases hd with hd | hd
      · exact h.serre_E.commute_rootVec_outside (Or.inr hd)
      · exact h.serre_E.commute_rootVec_inside hq0 h.generic.add_inv_ne_zero ha hd
    have hk : Commute κ (lowerRootVector q F a d) := by
      refine Commute.smul_right ?_ _
      rcases hd with hd | hd
      · exact h.raising.letter.commute_rootVector_far (Or.inr hd)
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        exact h.raising.letter.commute_rootVector_interior hq0 ha (by omega)
    exact (hE.mul_right (commute_rootVector (fun j => h.commute_EF i j) a d |>.smul_right _)).mul_left
      ((commute_rootVector (fun j => (h.commute_left j).symm) a d).mul_right hk)

/-- The sum for `κ'` passes the factors of the intervals to the right of the node that do not start
next to it. -/
theorem pass_right {a : ℕ} (ha : i + 1 < a) (d : ℕ) :
    Commute (x + E i * κ') (rootFactor q E F a d) := by
  refine commute_dilog (h.constantCoeff_arg _ _) (Commute.neg_right (Commute.add_left ?_ ?_))
  · exact (commute_rootVector (fun j => (h.commute_x j).symm) a d).mul_right
      ((h.raising.commute_rootVec_of_notMem (by omega)).smul_right _)
  · exact ((h.serre_E.commute_rootVec_outside (by omega)).mul_right
      (commute_rootVector (fun j => h.commute_EF i j) a d |>.smul_right _)).mul_left
      ((commute_rootVector (fun j => (h.commute_right j).symm) a d).mul_right
        ((h.raising.commute_rootVec_far (by omega)).smul_right _))

/-- The factor of the node carries the sum for `κ'` to that for `κ`. -/
theorem mul_node : (x + E i * κ) * rootFactor q E F i 0 =
    rootFactor q E F i 0 * (x + E i * κ') := by
  have hq0 := h.generic.ne_zero
  have hv : rootFactor q E F i 0 = dilog q (-(E i * F i)) := by
    rw [rootFactor, lowerRootVector, pow_zero, one_smul]
    rfl
  have hEx : x * E i = E i * x := (h.commute_x i).eq.symm
  rw [hv, ← sub_neg_eq_add x]
  refine sub_mul_dilog h.generic.pow_ne_one hq0 ?_ ?_ ?_ ?_ ?_ ?_
  · rw [map_neg, map_mul, h.constantCoeff_F, mul_zero, neg_zero]
  · rw [map_neg, map_mul, h.raising.letter.constantCoeff_eq, mul_zero, neg_zero]
  · rw [map_mul, h.raising.constantCoeff_eq, mul_zero]
  · have e : x * -(E i * F i) - -(E i * F i) * x = -(E i * (x * F i - F i * x)) := by
      rw [mul_neg, neg_mul, ← mul_assoc, hEx, mul_sub, mul_assoc, mul_assoc]
      abel
    rw [e, h.raising.comm_self, mul_smul_comm, ← smul_neg, mul_sub]
    congr 1
    abel
  · rw [neg_mul_neg_of_comm (h.commute_left i) (h.commute_EF i i) (a := 1) (by rw [one_smul])
      (h.raising.letter.mul_self hq0), one_mul]
  · have := neg_mul_neg_of_comm (k := k) (e := E i) (f := κ') (e' := E i) (f' := F i) (a := 1)
      (h.commute_EF i i) (h.commute_right i) (by rw [one_smul]) (h.raising.mul_self hq0)
    rw [one_mul, neg_mul, mul_neg (-(E i * F i)), smul_neg, neg_inj] at this
    exact this

/-- The sum for `κ` passes the two factors of the intervals that end next to the node and at it. -/
theorem pass_end {a d : ℕ} (had : a + d + 1 = i) :
    Commute (x + E i * κ) (rootFactor q E F a d * rootFactor q E F a (d + 1)) := by
  have hq0 := h.generic.ne_zero
  have hq2 := h.generic.add_inv_ne_zero
  have hδ := h.generic.sub_inv_ne_zero
  have hA := h.constantCoeff_arg a d
  have hC := h.constantCoeff_arg a (d + 1)
  rw [rootFactor, rootFactor]
  set Ea := rootVec q E a d with hEa
  set Eb := rootVec q E a (d + 1) with hEb
  set G := lowerRootVector q F a d with hG
  set H := lowerRootVector q F a (d + 1) with hH
  have cEG : Commute Ea G := h.commute_vectors a d a d
  have cEH : Commute Ea H := h.commute_vectors a d a (d + 1)
  have cBG : Commute Eb G := h.commute_vectors a (d + 1) a d
  have cBH : Commute Eb H := h.commute_vectors a (d + 1) a (d + 1)
  have cEx : Commute Ea x := (commute_rootVector (fun j => (h.commute_x j).symm) a d).symm
  have cBx : Commute Eb x := (commute_rootVector (fun j => (h.commute_x j).symm) a (d + 1)).symm
  have cEk : Commute Ea κ := (commute_rootVector (fun j => (h.commute_left j).symm) a d).symm
  have cBk : Commute Eb κ := (commute_rootVector (fun j => (h.commute_left j).symm) a (d + 1)).symm
  have cIG : Commute (E i) G := (commute_rootVector (fun j => h.commute_EF i j) a d).smul_right _
  have cIH : Commute (E i) H :=
    (commute_rootVector (fun j => h.commute_EF i j) a (d + 1)).smul_right _
  have hkG : κ * G = q • (G * κ) := h.raising.letter.mul_lower_before had
  have hHk : H * κ = q • (κ * H) := h.raising.letter.lower_end_mul hq0 had
  have hHG : H * G = q • (G * H) := by
    rw [hH, hG, lowerRootVector, lowerRootVector, smul_mul_smul_comm, smul_mul_smul_comm,
      h.serre_F.rootVec_mul_rootVec hq0 hq2 a (Nat.lt_succ_self d), smul_smul, smul_smul]
    congr 1
    ring
  have hBA : Eb * Ea = q • (Ea * Eb) :=
    h.serre_E.rootVec_mul_rootVec hq0 hq2 a (Nat.lt_succ_self d)
  have hIB : E i * Eb = q • (Eb * E i) := by
    rw [hEb, ← had, h.serre_E.rootVec_mul_right hq0 a d, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  have hxG : Commute x G := (h.raising.commute_rootVec_of_notMem (by omega)).smul_right _
  have hs : -q⁻¹ * ((q - q⁻¹) ^ 2)⁻¹ * ((q - q⁻¹) * (1 - q ^ 2)) = 1 := by
    have e : 1 - q ^ 2 = -(q * (q - q⁻¹)) := by
      rw [mul_sub, mul_inv_cancel₀ hq0]
      ring
    have e' : ∀ δ : k, δ ≠ 0 → -q⁻¹ * (δ ^ 2)⁻¹ * (δ * -(q * δ)) = 1 := fun δ _ => by field_simp
    rw [e, e' _ hδ]
  have hxH : x * H - H * x = G * κ := by
    rw [hH, hG, lowerRootVector, lowerRootVector, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      h.raising.comm_rootVec_end hq0 had, smul_smul, smul_mul_assoc, pow_succ, mul_assoc, hs,
      mul_one]
  have hB : Ea * E i - q • (E i * Ea) = Eb := by rw [hEb, rootVec, had, qComm]
  set f : A⟦X⟧ := (-(q - q⁻¹)⁻¹) • (G * κ) with hf
  have cf : ∀ {e : A⟦X⟧}, Commute e G → Commute e κ → Commute e f := fun h1 h2 =>
    (h1.mul_right h2).smul_right _
  have hfG : f * G = q • (G * f) := by
    rw [hf, smul_mul_assoc, mul_assoc, hkG, mul_smul_comm, mul_smul_comm, smul_comm]
  have hHf : H * f = q ^ 2 • (f * H) := by
    rw [hf, mul_smul_comm, ← mul_assoc, hHG, smul_mul_assoc, mul_assoc, hHk, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
    module
  have hW : -(Eb * f) = (q - q⁻¹)⁻¹ • (Eb * (G * κ)) := by
    rw [hf, mul_smul_comm, neg_smul, neg_neg]
  have hyA : E i * κ * -(Ea * G) - -(Ea * G) * (E i * κ) = (q - q⁻¹) • -(Eb * f) := by
    rw [hW, smul_inv_smul₀ hδ, mul_neg, neg_mul, cEk.symm.mul_mul_mul_comm,
      cIG.symm.mul_mul_mul_comm, hkG, ← hB, sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  have hCx : -(Eb * H) * x - x * -(Eb * H) = (q - q⁻¹) • -(Eb * f) := by
    rw [hW, smul_inv_smul₀ hδ, ← hxH, mul_sub, ← mul_assoc Eb x, cBx.eq]
    simp only [neg_mul, mul_neg, mul_assoc]
    abel
  have hxA : Commute x (-(Ea * G)) := (cEx.symm.mul_right hxG).neg_right
  have hyC : Commute (E i * κ) (-(Eb * H)) := by
    refine Commute.neg_right ?_
    rw [Commute, SemiconjBy, cBk.symm.mul_mul_mul_comm, cIH.symm.mul_mul_mul_comm, hIB, hHk,
      smul_mul_assoc, mul_smul_comm]
  have e1 := mul_dilog_conj h.generic.pow_ne_one hq0 hA hyA (by
    rw [neg_mul_neg_of_comm cBG (cf cEG cEk) hBA hfG, pow_two])
  have e2 := dilog_mul_conj h.generic.pow_ne_one hq0 hC hCx (by
    rw [neg_mul_neg_of_comm (cf cBG cBk) cBH (a := 1) (by rw [one_smul]) hHf, one_mul])
  have e3 := commute_dilog (q := q) hA hxA
  have e4 := commute_dilog (q := q) hC hyC
  show (x + E i * κ) * _ = _ * (x + E i * κ)
  rw [← mul_assoc, add_mul, e1, e3.eq, ← mul_add, mul_assoc, add_comm (E i * κ), ← add_assoc,
    add_mul, e4.eq, ← e2, ← mul_add, mul_assoc]

/-- The sum for `κ'` passes the two factors of the intervals with one right end that start at the
node and next to it. -/
theorem pass_start (d : ℕ) :
    Commute (x + E i * κ') (rootFactor q E F i (d + 1) * rootFactor q E F (i + 1) d) := by
  have hq0 := h.generic.ne_zero
  have hq2 := h.generic.add_inv_ne_zero
  have hδ := h.generic.sub_inv_ne_zero
  have hA := h.constantCoeff_arg i (d + 1)
  have hC := h.constantCoeff_arg (i + 1) d
  rw [rootFactor, rootFactor]
  set Ea := rootVec q E (i + 1) d with hEa
  set Eb := rootVec q E i (d + 1) with hEb
  set G := lowerRootVector q F (i + 1) d with hG
  set H := lowerRootVector q F i (d + 1) with hH
  have cEG : Commute Ea G := h.commute_vectors _ _ _ _
  have cEH : Commute Ea H := h.commute_vectors _ _ _ _
  have cBG : Commute Eb G := h.commute_vectors _ _ _ _
  have cBH : Commute Eb H := h.commute_vectors _ _ _ _
  have cEx : Commute Ea x := (commute_rootVector (fun j => (h.commute_x j).symm) _ _).symm
  have cBx : Commute Eb x := (commute_rootVector (fun j => (h.commute_x j).symm) _ _).symm
  have cEk : Commute Ea κ' := (commute_rootVector (fun j => (h.commute_right j).symm) _ _).symm
  have cBk : Commute Eb κ' := (commute_rootVector (fun j => (h.commute_right j).symm) _ _).symm
  have cIG : Commute (E i) G := (commute_rootVector (fun j => h.commute_EF i j) _ _).smul_right _
  have cIH : Commute (E i) H := (commute_rootVector (fun j => h.commute_EF i j) _ _).smul_right _
  have hkG : κ' * G = q⁻¹ • (G * κ') := by
    rw [hG, lowerRootVector, mul_smul_comm, h.raising.mul_rootVec_after hq0, smul_comm,
      smul_mul_assoc]
  have hkH : κ' * H = q • (H * κ') := by
    rw [hH, lowerRootVector, mul_smul_comm, h.raising.mul_rootVec_start hq0, smul_comm,
      smul_mul_assoc]
  have hGH : G * H = q • (H * G) := by
    rw [hH, hG, lowerRootVector, lowerRootVector, smul_mul_smul_comm, smul_mul_smul_comm,
      rootVec_mul_rootVec_end h.serre_F hq0 hq2, smul_smul, smul_smul]
    congr 1
    field_simp
  have hAB : Ea * Eb = q • (Eb * Ea) := by
    rw [rootVec_mul_rootVec_end h.serre_E hq0 hq2, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  have hBI : Eb * E i = q • (E i * Eb) := h.serre_E.rootVec_mul_left hq0 i d
  have hxG : Commute x G := (h.raising.commute_rootVec_of_notMem (by omega)).smul_right _
  have hs : -q⁻¹ * ((q - q⁻¹) ^ 2)⁻¹ * (q - q⁻¹) ^ 2 = -q⁻¹ :=
    inv_mul_cancel_right₀ (pow_ne_zero 2 hδ) _
  have hxH : x * H - H * x = -(q⁻¹ • (G * κ')) := by
    rw [hH, hG, lowerRootVector, lowerRootVector, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      h.raising.comm_rootVec_start hq0 h.serre_F, smul_smul, smul_mul_assoc, pow_succ, mul_assoc,
      hs, smul_smul, ← neg_smul, mul_neg, mul_comm]
  have hB : E i * Ea - q • (Ea * E i) = Eb := (h.serre_E.rootVec_succ_left i d).symm
  set f : A⟦X⟧ := (-((q - q⁻¹)⁻¹ * q⁻¹)) • (G * κ') with hf
  have cf : ∀ {e : A⟦X⟧}, Commute e G → Commute e κ' → Commute e f := fun h1 h2 =>
    (h1.mul_right h2).smul_right _
  have hGf : G * f = q • (f * G) := by
    rw [hf, smul_mul_assoc, mul_assoc, hkG, mul_smul_comm, mul_smul_comm, smul_comm q, smul_smul q,
      mul_inv_cancel₀ hq0, one_smul]
  have hfH : f * H = q ^ 2 • (H * f) := by
    rw [hf, mul_smul_comm, smul_mul_assoc, mul_assoc, hkH, mul_smul_comm, ← mul_assoc, hGH,
      smul_mul_assoc, smul_smul q, mul_assoc, smul_comm, pow_two]
  have hW : -(Eb * f) = (q - q⁻¹)⁻¹ • (q⁻¹ • (Eb * (G * κ'))) := by
    rw [hf, mul_smul_comm, neg_smul, neg_neg, smul_smul]
  have hxA : x * -(Eb * H) - -(Eb * H) * x = (q - q⁻¹) • -(Eb * f) := by
    have e : x * -(Eb * H) - -(Eb * H) * x = -(Eb * (x * H - H * x)) := by
      rw [mul_neg, neg_mul, ← mul_assoc, ← cBx.eq, mul_sub, mul_assoc, mul_assoc]
      abel
    rw [e, hxH, hW, smul_inv_smul₀ hδ, mul_neg, neg_neg, mul_smul_comm]
  have hCy : -(Ea * G) * (E i * κ') - E i * κ' * -(Ea * G) = (q - q⁻¹) • -(Eb * f) := by
    rw [hW, smul_inv_smul₀ hδ, mul_neg, neg_mul, cEk.symm.mul_mul_mul_comm,
      cIG.symm.mul_mul_mul_comm, hkG, ← hB, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
    abel
  have hxC : Commute x (-(Ea * G)) := (cEx.symm.mul_right hxG).neg_right
  have hyA : Commute (E i * κ') (-(Eb * H)) := by
    refine Commute.neg_right ?_
    rw [Commute, SemiconjBy, cBk.symm.mul_mul_mul_comm, cIH.symm.mul_mul_mul_comm, hBI, hkH,
      smul_mul_assoc, mul_smul_comm]
  have e1 := mul_dilog_conj h.generic.pow_ne_one hq0 hA hxA (by
    rw [neg_mul_neg_of_comm cBH (cf cBG cBk) (a := 1) (by rw [one_smul]) hfH, one_mul])
  have e2 := dilog_mul_conj h.generic.pow_ne_one hq0 hC hCy (by
    rw [neg_mul_neg_of_comm (cf cEG cEk) cBG hAB hGf, pow_two])
  have e3 := commute_dilog (q := q) hA hyA
  have e4 := commute_dilog (q := q) hC hxC
  show (x + E i * κ') * _ = _ * (x + E i * κ')
  rw [← mul_assoc, add_mul, e1, e3.eq, ← mul_add, mul_assoc, add_assoc, add_mul, e4.eq,
    add_comm (-(Eb * f)), ← e2, ← mul_add, mul_assoc]

/-- The sum for `κ` passes a row that starts left of the node and reaches it. -/
theorem pass_row {a : ℕ} (ha : a < i) {m : ℕ} (hm : i < a + m) :
    Commute (x + E i * κ) (rowProd q E F a m) := by
  obtain ⟨e, he⟩ : ∃ e, a + e + 1 = i := ⟨i - a - 1, by omega⟩
  have low : ∀ j ≤ e, Commute (x + E i * κ) (rowProd q E F a j) := by
    intro j
    induction j with
    | zero => exact fun _ => Commute.one_right _
    | succ j ih => exact fun hj => (ih (by omega)).mul_right (h.pass_left ha (Or.inl (by omega)))
  have high : ∀ j, e + 2 ≤ j → Commute (x + E i * κ) (rowProd q E F a j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [rowProd, rowProd, mul_assoc]
      exact (low e le_rfl).mul_right (h.pass_end he)
    | succ j hj ih => exact ih.mul_right (h.pass_left ha (Or.inr (by omega)))
  exact high m (by omega)

/-- The rows of the node and of the next one carry the sum for `κ'` to that for `κ`. -/
theorem mul_rows (m : ℕ) : (x + E i * κ) * (rowProd q E F i (m + 1) * rowProd q E F (i + 1) m) =
    rowProd q E F i (m + 1) * rowProd q E F (i + 1) m * (x + E i * κ') := by
  have key : ∃ P, rowProd q E F i (m + 1) * rowProd q E F (i + 1) m = rootFactor q E F i 0 * P ∧
      Commute (x + E i * κ') P := by
    induction m with
    | zero => exact ⟨1, by simp [rowProd], Commute.one_right _⟩
    | succ m ih =>
      obtain ⟨P, hP, hc⟩ := ih
      have hn : ∀ j ≤ m, Commute (rootFactor q E F i (m + 1)) (rowProd q E F (i + 1) j) := by
        intro j
        induction j with
        | zero => exact fun _ => Commute.one_right _
        | succ j ih => exact fun hj => (ih (by omega)).mul_right (h.commute_nested (by omega))
      refine ⟨P * (rootFactor q E F i (m + 1) * rootFactor q E F (i + 1) m), ?_,
        hc.mul_right (h.pass_start m)⟩
      rw [rowProd, rowProd.eq_2 (a := i + 1), mul_assoc, ← mul_assoc (rootFactor q E F i (m + 1)),
        (hn m le_rfl).eq, mul_assoc, ← mul_assoc, hP, mul_assoc]
  obtain ⟨P, hP, hc⟩ := key
  rw [hP, ← mul_assoc, h.mul_node, mul_assoc, hc.eq, mul_assoc]

/-- **The product over the root vectors carries the sum for `κ'` to that for `κ`.** -/
theorem mul_theta {n : ℕ} (hi : i < n) :
    (x + E i * κ) * theta q E F n = theta q E F n * (x + E i * κ') := by
  have low : ∀ m ≤ i, Commute (x + E i * κ) (thetaUpTo q E F n m) := by
    intro m
    induction m with
    | zero => exact fun _ => Commute.one_right _
    | succ m ih => exact fun hm => (ih (by omega)).mul_right (h.pass_row (by omega) (by omega))
  have high : ∀ m, i + 2 ≤ m → (x + E i * κ) * thetaUpTo q E F n m =
      thetaUpTo q E F n m * (x + E i * κ') := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hr := h.mul_rows (n - (i + 1))
      rw [show n - (i + 1) + 1 = n - i by omega] at hr
      rw [thetaUpTo, thetaUpTo, mul_assoc (thetaUpTo q E F n i), ← mul_assoc, (low i le_rfl).eq,
        mul_assoc, hr]
      simp only [mul_assoc]
    | succ m hm ih =>
      have hrow : ∀ j, Commute (x + E i * κ') (rowProd q E F m j) := by
        intro j
        induction j with
        | zero => exact Commute.one_right _
        | succ j ihj => exact ihj.mul_right (h.pass_right (by omega) j)
      rw [thetaUpTo, ← mul_assoc, ih, mul_assoc, (hrow _).eq, mul_assoc]
  rcases Nat.lt_or_ge (i + 1) n with h1 | h1
  · exact high n h1
  · obtain rfl : n = i + 1 := by omega
    have := high (i + 1 + 1) le_rfl
    rwa [thetaUpTo, Nat.sub_self, rowProd, mul_one] at this

end CanIntertwine

end FurtherTheory.ClusterRealisation
