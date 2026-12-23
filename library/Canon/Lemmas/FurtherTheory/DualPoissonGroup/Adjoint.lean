/-
The dual group of the adjoint group of type `A_n` as the pairs of triangular matrices.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Torus
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Triangular
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The dual group of type `A_n` from `GL_{n+1}`

Conjugation `M ↦ g M g⁻¹` gives an invertible matrix `g` as an endomorphism of the Lie algebra of
type `A_n`. Unipotent triangular matrices give the unipotent elements and diagonal matrices the
torus elements, so the pairs of an upper and a lower triangular matrix with inverse diagonals map
onto the dual group; two pairs have the same image when they differ by `(z, z⁻¹)` for a scalar
`z`. In particular the dual group is a group.

* `FurtherTheory.DualPoissonTypeA.adMap`: the endomorphism of a matrix.
* `mem_dualGroup_iff`, `adPair_eq_iff`: the map of pairs onto the dual group and its fibres.
* `mul_mem_dualGroup`, `exists_inverse_mem_dualGroup`: the dual group is a group.
-/

noncomputable section

open CartanMatrix Matrix

namespace FurtherTheory.DualPoissonTypeA

variable (n : ℕ)

/-- Conjugation by a matrix, as an endomorphism of the Lie algebra of type `A_n`. -/
def adMap (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Module.End ℂ (Sl n) :=
  ofMatrix n ∘ₗ LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulRight ℂ g⁻¹ ∘ₗ toMatrix n

variable {n}
variable {g g' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

/-- The value of `adMap`, in matrices. -/
theorem toMatrix_adMap (hg : IsUnit g.det) (x : Sl n) :
    toMatrix n (adMap n g x) = g * toMatrix n x * g⁻¹ := by
  have h : Matrix.trace (g * (toMatrix n x * g⁻¹)) = 0 := by
    rw [Matrix.trace_mul_comm, mul_assoc, Matrix.nonsing_inv_mul _ hg, mul_one, trace_toMatrix]
  rw [mul_assoc]
  exact toMatrix_ofMatrix n h

/-- An endomorphism that acts by conjugation in matrices is `adMap`. -/
theorem eq_adMap (hg : IsUnit g.det) {f : Module.End ℂ (Sl n)}
    (hf : ∀ x, toMatrix n (f x) = g * toMatrix n x * g⁻¹) : f = adMap n g :=
  LinearMap.ext fun x => toMatrix_injective n (by rw [hf, toMatrix_adMap hg])

/-- `adMap` is multiplicative. -/
theorem adMap_mul (hg : IsUnit g.det) (hg' : IsUnit g'.det) :
    adMap n (g * g') = adMap n g * adMap n g' := by
  refine (eq_adMap (by rw [det_mul]; exact hg.mul hg') fun x => ?_).symm
  rw [Module.End.mul_apply, toMatrix_adMap hg, toMatrix_adMap hg', Matrix.mul_inv_rev]
  simp only [mul_assoc]

/-- `adMap` of the identity matrix. -/
theorem adMap_one : adMap n 1 = 1 :=
  (eq_adMap (by simp) fun x => by simp).symm

/-- The endomorphism of an invertible matrix respects brackets. -/
theorem adMap_lie (hg : IsUnit g.det) (x y : Sl n) :
    adMap n g ⁅x, y⁆ = ⁅adMap n g x, adMap n g y⁆ := by
  apply toMatrix_injective n
  simp only [toMatrix_lie, toMatrix_adMap hg]
  rw [mul_sub, sub_mul]
  congr 1 <;> simp only [mul_assoc, ← mul_assoc g⁻¹ g, Matrix.nonsing_inv_mul _ hg, one_mul]

/-- **Two matrices give one endomorphism exactly when they are proportional.** -/
theorem adMap_eq_iff (hg : IsUnit g.det) (hg' : IsUnit g'.det) :
    adMap n g = adMap n g' ↔ ∃ z : ℂ, z ≠ 0 ∧ g' = z • g := by
  constructor
  · intro h
    have hcomm : ∀ x, Commute (toMatrix n x) (g⁻¹ * g') := fun x => by
      have hx := congrArg (toMatrix n) (LinearMap.congr_fun h x)
      rw [toMatrix_adMap hg, toMatrix_adMap hg'] at hx
      change toMatrix n x * (g⁻¹ * g') = g⁻¹ * g' * toMatrix n x
      calc toMatrix n x * (g⁻¹ * g') = g⁻¹ * (g * toMatrix n x * g⁻¹) * g' := by
            simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hg, one_mul]
        _ = g⁻¹ * g' * toMatrix n x := by
            rw [hx]
            simp only [mul_assoc, Matrix.nonsing_inv_mul _ hg', mul_one]
    obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_of_commute_single (M := g⁻¹ * g') fun i j hij => by
      obtain ⟨x, hx⟩ := exists_toMatrix_eq n (M := Matrix.single i j (1 : ℂ))
        (Matrix.trace_single_eq_of_ne _ _ _ hij)
      rw [← hx]
      exact hcomm x
    have he : g' = z • g := by
      calc g' = g * (g⁻¹ * g') := by rw [← mul_assoc, Matrix.mul_nonsing_inv _ hg, one_mul]
        _ = z • g := by rw [← hz, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
            mul_smul_comm, mul_one]
    refine ⟨z, fun h0 => ?_, he⟩
    rw [he, h0, zero_smul, det_zero] at hg'
    exact not_isUnit_zero hg'
  · rintro ⟨z, hz, rfl⟩
    refine eq_adMap hg' fun x => ?_
    let : Invertible z := invertibleOfNonzero hz
    rw [toMatrix_adMap hg, Matrix.inv_smul g z hg, invOf_eq_inv]
    simp [smul_smul, hz]

/-! ### Unipotent elements -/

/-- In matrices the exponential of `ad x` is the conjugation by `exp`. -/
theorem toMatrix_exp_ad {x : Sl n} (hx : IsNilpotent (toMatrix n x)) :
    letI : Module ℚ (Module.End ℂ (Sl n)) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent (LieAlgebra.ad ℂ (Sl n) x) ∧
      IsNilpotent.exp (LieAlgebra.ad ℂ (Sl n) x) = adMap n (IsNilpotent.exp (toMatrix n x)) := by
  let : Module ℚ (Module.End ℂ (Sl n)) := Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ (Sl n) := Module.compHom _ (algebraMap ℚ ℂ)
  set X := toMatrix n x with hX
  let L : Module.End ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := LinearMap.mulLeft ℂ X
  let R : Module.End ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := LinearMap.mulRight ℂ (-X)
  have hLR : Commute L R := LinearMap.commute_mulLeft_right X (-X)
  obtain ⟨k, hk⟩ := hx
  have hL : L ^ k = 0 := by simp [L, LinearMap.pow_mulLeft, hk]
  have hR : R ^ k = 0 := by rw [LinearMap.pow_mulRight, neg_pow, hk, mul_zero,
    LinearMap.mulRight_zero_eq_zero]
  have hLn : IsNilpotent L := ⟨k, hL⟩
  have hRn : IsNilpotent R := ⟨k, hR⟩
  have hint : ∀ i y, toMatrix n ((LieAlgebra.ad ℂ (Sl n) x ^ i) y) =
      ((L + R) ^ i) (toMatrix n y) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
        toMatrix_lie, ← hX, ih]
      simp [L, R, sub_eq_add_neg]
  obtain ⟨m, hm⟩ := hLR.isNilpotent_add hLn hRn
  have hn : IsNilpotent (LieAlgebra.ad ℂ (Sl n) x) :=
    ⟨m, LinearMap.ext fun y => toMatrix_injective n (by rw [hint, hm]; simp)⟩
  refine ⟨hn, ?_⟩
  have hu : IsUnit (IsNilpotent.exp X).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsNilpotent.isUnit_exp ⟨k, hk⟩)
  have hinv : (IsNilpotent.exp X)⁻¹ = IsNilpotent.exp (-X) :=
    Matrix.inv_eq_right_inv (IsNilpotent.exp_mul_exp_neg_self ⟨k, hk⟩)
  have hcomp := Module.End.commute_exp_left_of_commute (g := toMatrix n) hn
    (hLR.isNilpotent_add hLn hRn) (LinearMap.ext fun y => by simpa using (hint 1 y).symm)
  have hexp : IsNilpotent.exp (L + R) =
      LinearMap.mulLeft ℂ (IsNilpotent.exp X) * LinearMap.mulRight ℂ (IsNilpotent.exp (-X)) := by
    rw [IsNilpotent.exp_add_of_commute hLR hLn hRn]
    congr 1
    · exact (IsNilpotent.map_exp ⟨k, hk⟩ (Algebra.lmul ℂ
        (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))).symm
    · have hk' : (-X) ^ k = 0 := by rw [neg_pow, hk, mul_zero]
      rw [IsNilpotent.exp_eq_sum hR, IsNilpotent.exp_eq_sum hk']
      refine LinearMap.ext fun M => ?_
      simp [R, LinearMap.pow_mulRight, Finset.mul_sum]
  refine eq_adMap hu fun y => ?_
  have hy := (LinearMap.congr_fun hcomp y).symm
  rw [hexp] at hy
  simp only [hinv, mul_assoc]
  refine Eq.trans ?_ hy
  simp only [LinearMap.comp_apply]


/-- A transpose of a nilpotent matrix is nilpotent. -/
theorem isNilpotent_transpose {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : IsNilpotent M) :
    IsNilpotent Mᵀ :=
  h.imp fun k hk => by rw [← transpose_pow, hk, transpose_zero]

/-- **The unipotent elements of `U₊` come from the unipotent upper triangular matrices.** -/
theorem isUnipotentElement_pos_iff {u : Module.End ℂ (Sl n)} :
    IsUnipotentElement (CartanMatrix.A n) (posNilradical (CartanMatrix.A n)) u ↔
      ∃ U, IsUnipotentUpper U ∧ u = adMap n U := by
  constructor
  · rintro ⟨x, hx, -, rfl⟩
    rw [mem_posNilradical_iff] at hx
    exact ⟨_, isUnipotentUpper_exp hx, (toMatrix_exp_ad hx.isNilpotent).2⟩
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨X, hX, rfl⟩ := exists_exp_eq hU
    obtain ⟨x, rfl⟩ := exists_toMatrix_eq n (M := X)
      (Finset.sum_eq_zero fun a _ => hX a a (by omega))
    obtain ⟨h1, h2⟩ := toMatrix_exp_ad hX.isNilpotent
    exact ⟨x, (mem_posNilradical_iff n x).2 hX, h1, h2.symm⟩

/-- **The unipotent elements of `U₋` come from the unipotent lower triangular matrices.** -/
theorem isUnipotentElement_neg_iff {u : Module.End ℂ (Sl n)} :
    IsUnipotentElement (CartanMatrix.A n) (negNilradical (CartanMatrix.A n)) u ↔
      ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsUnipotentUpper Vᵀ ∧ u = adMap n V := by
  constructor
  · rintro ⟨x, hx, -, rfl⟩
    rw [mem_negNilradical_iff] at hx
    have hnil : IsNilpotent (toMatrix n x) := by
      simpa using isNilpotent_transpose hx.isNilpotent
    refine ⟨_, ?_, (toMatrix_exp_ad hnil).2⟩
    rw [← exp_transpose hnil]
    exact isUnipotentUpper_exp hx
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨X, hX, hXV⟩ := exists_exp_eq hV
    obtain ⟨x, hx⟩ := exists_toMatrix_eq n (M := Xᵀ)
      (Finset.sum_eq_zero fun a _ => hX a a (by omega))
    have hnil : IsNilpotent (toMatrix n x) := by rw [hx]; exact isNilpotent_transpose hX.isNilpotent
    obtain ⟨h1, h2⟩ := toMatrix_exp_ad hnil
    refine ⟨x, (mem_negNilradical_iff n x).2 (by rw [hx, transpose_transpose]; exact hX), h1, ?_⟩
    rw [h2, hx, exp_transpose hX.isNilpotent, hXV, transpose_transpose]

/-! ### Torus elements -/

/-- A diagonal matrix gives the torus element with the ratios of neighbouring entries. -/
theorem isTorusElement_diagonal {d : Fin (n + 1) → ℂ} {c : Fin n → ℂˣ} (hd : ∀ a, d a ≠ 0)
    (hc : ∀ i : Fin n, (c i : ℂ) = d i.castSucc / d i.succ) :
    IsTorusElement (CartanMatrix.A n) c (adMap n (diagonal d)) := by
  have hu : IsUnit (diagonal d).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => hd a
  have hinv : (diagonal d)⁻¹ = diagonal fun a => (d a)⁻¹ :=
    Matrix.inv_eq_right_inv (by simp [diagonal_mul_diagonal, hd])
  refine ⟨adMap_lie hu, fun i => ⟨?_, ?_⟩⟩ <;> apply toMatrix_injective n <;>
    rw [toMatrix_adMap hu, map_smul, hinv] <;>
    (first | rw [(toMatrix_gen n i).2.1] | rw [(toMatrix_gen n i).2.2]) <;>
    ext a b <;>
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, unit, Matrix.of_apply]
  · split_ifs with h
    · obtain rfl : a = i.castSucc := Fin.ext (by simpa using h.1)
      obtain rfl : b = i.succ := Fin.ext (by simpa using h.2)
      simp [hc, div_eq_mul_inv]
    · simp
  · split_ifs with h
    · obtain rfl : a = i.succ := Fin.ext (by simpa using h.1)
      obtain rfl : b = i.castSucc := Fin.ext (by simpa using h.2)
      simp [hc, div_eq_mul_inv]
    · simp

/-- Every torus element comes from a diagonal matrix. -/
theorem exists_diagonal {c : Fin n → ℂˣ} {t : Module.End ℂ (Sl n)}
    (ht : IsTorusElement (CartanMatrix.A n) c t) :
    ∃ d : Fin (n + 1) → ℂ, (∀ a, d a ≠ 0) ∧ (∀ i : Fin n, (c i : ℂ) = d i.castSucc / d i.succ) ∧
      t = adMap n (diagonal d) := by
  let e : ℕ → ℂ := fun k => if h : k < n then (c ⟨k, h⟩ : ℂ) else 1
  have he : ∀ k, e k ≠ 0 := fun k => by unfold e; split_ifs <;> simp
  let d : Fin (n + 1) → ℂ := fun a => (∏ k ∈ Finset.range a.val, e k)⁻¹
  have hd : ∀ a, d a ≠ 0 := fun a => inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => he k)
  have hc : ∀ i : Fin n, (c i : ℂ) = d i.castSucc / d i.succ := fun i => by
    have h0 : ∏ k ∈ Finset.range i.val, e k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => he k
    simp only [d, Fin.val_castSucc, Fin.val_succ, Finset.prod_range_succ]
    rw [show e i.val = (c i : ℂ) from dif_pos i.isLt]
    field_simp
  exact ⟨d, hd, hc, DualPoissonTorus.isTorusElement_unique ht (isTorusElement_diagonal hd hc)⟩

/-! ### The map of pairs onto the dual group -/

/-- The endomorphisms of the two members of a pair. -/
abbrev adPair (p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Module.End ℂ (Sl n) × Module.End ℂ (Sl n) :=
  (adMap n p.1, adMap n p.2)

/-- **The pairs with inverse diagonals map onto the dual group.** -/
theorem mem_dualGroup_iff {q : Module.End ℂ (Sl n) × Module.End ℂ (Sl n)} :
    q ∈ dualGroup (CartanMatrix.A n) ↔ ∃ p, IsDualPair p ∧ q = adPair p := by
  constructor
  · rintro ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩
    obtain ⟨U, hU, rfl⟩ := isUnipotentElement_pos_iff.1 hu
    obtain ⟨V, hV, rfl⟩ := isUnipotentElement_neg_iff.1 hv
    obtain ⟨d, hd, hc, rfl⟩ := exists_diagonal ht
    have hd' : ∀ a, (d a)⁻¹ ≠ 0 := fun a => inv_ne_zero (hd a)
    obtain rfl : t' = adMap n (diagonal fun a => (d a)⁻¹) :=
      DualPoissonTorus.isTorusElement_unique ht' (isTorusElement_diagonal hd' fun i => by
        rw [Units.val_inv_eq_inv_val, hc, inv_div, inv_div_inv])
    have hUu := (hU.1.exists_inverse fun a => by simp [hU.2 a]).1
    have hVu := (hV.1.exists_inverse fun a => by rw [hV.2 a]; exact one_ne_zero).1
    rw [det_transpose] at hVu
    refine ⟨(U * diagonal d, V * diagonal fun a => (d a)⁻¹), ⟨hU.1.mul (isUpperBy_diagonal _), ?_,
      fun a => ?_⟩, ?_⟩
    · rw [transpose_mul, diagonal_transpose]
      exact (isUpperBy_diagonal _).mul hV.1
    · have := hV.2 a
      rw [transpose_apply] at this
      change (U * diagonal d : Matrix _ _ ℂ) a a *
        (V * diagonal fun a => (d a)⁻¹ : Matrix _ _ ℂ) a a = 1
      rw [mul_diagonal, mul_diagonal, hU.2, this, one_mul, one_mul, mul_inv_cancel₀ (hd a)]
    · have h1 : IsUnit (diagonal d).det := by simp [Finset.prod_ne_zero_iff, hd]
      have h2 : IsUnit (diagonal fun a => (d a)⁻¹).det := by simp [Finset.prod_ne_zero_iff, hd]
      simp only [adPair]
      rw [adMap_mul hUu h1, adMap_mul hVu h2]
  · rintro ⟨⟨b, c⟩, hp, rfl⟩
    have hd : ∀ a, b a a ≠ 0 := fun a => (hp.diag_ne_zero a).1
    set D := diagonal fun a => b a a with hD
    set D' := diagonal fun a => (b a a)⁻¹ with hD'
    have hu : IsUnit D.det := by simp [hD, Finset.prod_ne_zero_iff, hd]
    have hu' : IsUnit D'.det := by simp [hD', Finset.prod_ne_zero_iff, hd]
    have hU : IsUnipotentUpper (b * D') := ⟨hp.1.mul (isUpperBy_diagonal _), fun a => by
      rw [hD', mul_diagonal, mul_inv_cancel₀ (hd a)]⟩
    have hV : IsUnipotentUpper (c * D)ᵀ := ⟨by
        rw [transpose_mul, hD, diagonal_transpose]
        exact (isUpperBy_diagonal _).mul hp.2.1, fun a => by
        rw [transpose_apply, hD, mul_diagonal, mul_comm]
        exact hp.2.2 a⟩
    refine ⟨fun i => Units.mk0 (b i.castSucc i.castSucc / b i.succ i.succ)
      (div_ne_zero (hd _) (hd _)), adMap n (b * D'), adMap n D, adMap n (c * D), adMap n D',
      isUnipotentElement_pos_iff.2 ⟨_, hU, rfl⟩, isTorusElement_diagonal hd fun i => rfl,
      isUnipotentElement_neg_iff.2 ⟨_, hV, rfl⟩,
      isTorusElement_diagonal (fun a => inv_ne_zero (hd a)) fun i => ?_, ?_⟩
    · rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, inv_div_inv]
    · have hb := hp.isUnit_det
      rw [← adMap_mul (by rw [det_mul]; exact hb.1.mul hu') hu,
        ← adMap_mul (by rw [det_mul]; exact hb.2.mul hu) hu', mul_assoc, mul_assoc, hD, hD',
        diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp [hd]

/-- **Two pairs have the same image exactly when they differ by `(z, z⁻¹)`.** -/
theorem adPair_eq_iff
    {p p' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hp : IsDualPair p) (hp' : IsDualPair p') :
    adPair p = adPair p' ↔ ∃ z : ℂ, z ≠ 0 ∧ p' = (z • p.1, z⁻¹ • p.2) := by
  rw [Prod.mk.injEq, adMap_eq_iff hp.isUnit_det.1 hp'.isUnit_det.1,
    adMap_eq_iff hp.isUnit_det.2 hp'.isUnit_det.2]
  constructor
  · rintro ⟨⟨z, hz, h1⟩, ⟨w, -, h2⟩⟩
    refine ⟨z, hz, Prod.ext h1 ?_⟩
    have h := hp'.2.2 0
    rw [h1, h2] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hzw : z * w = 1 := by linear_combination h - z * w * hp.2.2 0
    rw [h2, eq_inv_of_mul_eq_one_right hzw]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, ⟨z⁻¹, inv_ne_zero hz, rfl⟩⟩

/-- **The dual group of type `A_n` is closed under products.** -/
theorem mul_mem_dualGroup {q q' : Module.End ℂ (Sl n) × Module.End ℂ (Sl n)}
    (hq : q ∈ dualGroup (CartanMatrix.A n)) (hq' : q' ∈ dualGroup (CartanMatrix.A n)) :
    q * q' ∈ dualGroup (CartanMatrix.A n) := by
  obtain ⟨p, hp, rfl⟩ := mem_dualGroup_iff.1 hq
  obtain ⟨p', hp', rfl⟩ := mem_dualGroup_iff.1 hq'
  refine mem_dualGroup_iff.2 ⟨p * p', hp.mul hp', ?_⟩
  simp [adPair, adMap_mul hp.isUnit_det.1 hp'.isUnit_det.1,
    adMap_mul hp.isUnit_det.2 hp'.isUnit_det.2]

/-- **The dual group of type `A_n` has inverses.** -/
theorem exists_inverse_mem_dualGroup {q : Module.End ℂ (Sl n) × Module.End ℂ (Sl n)}
    (hq : q ∈ dualGroup (CartanMatrix.A n)) :
    ∃ q' ∈ dualGroup (CartanMatrix.A n), q * q' = 1 ∧ q' * q = 1 := by
  obtain ⟨p, hp, rfl⟩ := mem_dualGroup_iff.1 hq
  obtain ⟨h1, h2⟩ := hp.isUnit_det
  obtain ⟨h1', h2'⟩ := hp.inv.isUnit_det
  refine ⟨adPair (p.1⁻¹, p.2⁻¹), mem_dualGroup_iff.2 ⟨_, hp.inv, rfl⟩, ?_, ?_⟩ <;>
    refine Prod.ext ?_ ?_ <;> simp only [adPair, Prod.fst_mul, Prod.snd_mul, Prod.fst_one,
      Prod.snd_one]
  · rw [← adMap_mul h1 h1', Matrix.mul_nonsing_inv _ h1, adMap_one]
  · rw [← adMap_mul h2 h2', Matrix.mul_nonsing_inv _ h2, adMap_one]
  · rw [← adMap_mul h1' h1, Matrix.nonsing_inv_mul _ h1, adMap_one]
  · rw [← adMap_mul h2' h2, Matrix.nonsing_inv_mul _ h2, adMap_one]

end FurtherTheory.DualPoissonTypeA

end
