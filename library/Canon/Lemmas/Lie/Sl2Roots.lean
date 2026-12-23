/-
The roots of `sl₂` with respect to its diagonal matrices, and its triangular subalgebras.
-/
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.Lie.SplitModels
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Roots and triangular subalgebras of `sl₂`

Facts on the Lie algebra `sl₂` of `2 × 2` matrices of trace zero over a field `K` of
characteristic zero, with the Chevalley generators `e`, `f`, `h` and the Cartan subalgebra
`cartan K` of `Canon.Lemmas.Lie.Sl2Chevalley`.

* The subalgebras `upper K`, `lower K` of upper and lower triangular matrices and
  `strictUpper K`, `strictLower K` of multiples of `e` and of `f`, and which of them a Lie
  subalgebra containing some of `e`, `f`, `h` must contain.
* `sl₂` has a nondegenerate Killing form, `cartan K` is a splitting Cartan subalgebra, and its
  members are the diagonal matrices (`mem_cartan_iff`).
* A root takes the value `2` or `-2` at `h` (`root_apply_hCartan`), both values occur, the root
  space of a function with the value `2` lies in `strictUpper K` and contains `e` when the
  function is a weight, and likewise for `-2`, `strictLower K` and `f`.
* For every base of the root system the positive roots are those with the value `2` at `h`, or
  those with the value `-2` (`forall_isPos_iff`).
-/

namespace LieAlgebra.Sl2Chevalley

open SpecialLinear LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

section Triangular

variable (K : Type*) [Field K]

/-- The entries of `e`. -/
theorem e_val : (e K).val 0 0 = 0 ∧ (e K).val 0 1 = 1 ∧ (e K).val 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [e, val_single]

/-- The entries of `f`. -/
theorem f_val : (f K).val 0 0 = 0 ∧ (f K).val 0 1 = 0 ∧ (f K).val 1 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [f, val_single]

/-- The entries of `h`. -/
theorem h_val : (h K).val 0 0 = 1 ∧ (h K).val 0 1 = 0 ∧ (h K).val 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [h, val_singleSubSingle]

/-- The upper triangular matrices of trace zero. -/
def upper : LieSubalgebra K (sl (Fin 2) K) where
  carrier := {x | x.val 1 0 = 0}
  add_mem' {x y} hx hy := by
    have hx' : x.val 1 0 = 0 := hx
    have hy' : y.val 1 0 = 0 := hy
    change (x.val + y.val) 1 0 = 0
    rw [Matrix.add_apply, hx', hy', add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    have hx' : x.val 1 0 = 0 := hx
    change (c • x.val) 1 0 = 0
    rw [Matrix.smul_apply, hx', smul_zero]
  lie_mem' {x y} hx hy := by
    have hx' : x.val 1 0 = 0 := hx
    have hy' : y.val 1 0 = 0 := hy
    change (x.val * y.val - y.val * x.val) 1 0 = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hx', hy']
    ring

/-- The lower triangular matrices of trace zero. -/
def lower : LieSubalgebra K (sl (Fin 2) K) where
  carrier := {x | x.val 0 1 = 0}
  add_mem' {x y} hx hy := by
    have hx' : x.val 0 1 = 0 := hx
    have hy' : y.val 0 1 = 0 := hy
    change (x.val + y.val) 0 1 = 0
    rw [Matrix.add_apply, hx', hy', add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    have hx' : x.val 0 1 = 0 := hx
    change (c • x.val) 0 1 = 0
    rw [Matrix.smul_apply, hx', smul_zero]
  lie_mem' {x y} hx hy := by
    have hx' : x.val 0 1 = 0 := hx
    have hy' : y.val 0 1 = 0 := hy
    change (x.val * y.val - y.val * x.val) 0 1 = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hx', hy']
    ring

/-- The strictly upper triangular matrices: the multiples of `e`. -/
def strictUpper : LieSubalgebra K (sl (Fin 2) K) where
  carrier := {x | x.val 1 0 = 0 ∧ x.val 0 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    constructor
    · change (x.val + y.val) 1 0 = 0
      rw [Matrix.add_apply, hx1, hy1, add_zero]
    · change (x.val + y.val) 0 0 = 0
      rw [Matrix.add_apply, hx2, hy2, add_zero]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    constructor
    · change (c • x.val) 1 0 = 0
      rw [Matrix.smul_apply, hx1, smul_zero]
    · change (c • x.val) 0 0 = 0
      rw [Matrix.smul_apply, hx2, smul_zero]
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    constructor
    · change (x.val * y.val - y.val * x.val) 1 0 = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, hx1, hy1]
      ring
    · change (x.val * y.val - y.val * x.val) 0 0 = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, hx1, hy1, hx2, hy2]
      ring

/-- The strictly lower triangular matrices: the multiples of `f`. -/
def strictLower : LieSubalgebra K (sl (Fin 2) K) where
  carrier := {x | x.val 0 1 = 0 ∧ x.val 0 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    constructor
    · change (x.val + y.val) 0 1 = 0
      rw [Matrix.add_apply, hx1, hy1, add_zero]
    · change (x.val + y.val) 0 0 = 0
      rw [Matrix.add_apply, hx2, hy2, add_zero]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    constructor
    · change (c • x.val) 0 1 = 0
      rw [Matrix.smul_apply, hx1, smul_zero]
    · change (c • x.val) 0 0 = 0
      rw [Matrix.smul_apply, hx2, smul_zero]
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    constructor
    · change (x.val * y.val - y.val * x.val) 0 1 = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, hx1, hy1]
      ring
    · change (x.val * y.val - y.val * x.val) 0 0 = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, hx1, hy1, hx2, hy2]
      ring

theorem mem_upper_iff (x : sl (Fin 2) K) : x ∈ upper K ↔ x.val 1 0 = 0 := Iff.rfl

theorem mem_lower_iff (x : sl (Fin 2) K) : x ∈ lower K ↔ x.val 0 1 = 0 := Iff.rfl

theorem mem_strictUpper_iff (x : sl (Fin 2) K) :
    x ∈ strictUpper K ↔ x.val 1 0 = 0 ∧ x.val 0 0 = 0 := Iff.rfl

theorem mem_strictLower_iff (x : sl (Fin 2) K) :
    x ∈ strictLower K ↔ x.val 0 1 = 0 ∧ x.val 0 0 = 0 := Iff.rfl

theorem strictUpper_le_upper : strictUpper K ≤ upper K := fun _ hx => hx.1

theorem strictLower_le_lower : strictLower K ≤ lower K := fun _ hx => hx.1

theorem f_notMem_upper : f K ∉ upper K := fun hf => one_ne_zero ((f_val K).2.2.symm.trans hf)

theorem e_notMem_lower : e K ∉ lower K := fun he => one_ne_zero ((e_val K).2.1.symm.trans he)

theorem h_notMem_strictUpper : h K ∉ strictUpper K := fun hh =>
  one_ne_zero ((h_val K).1.symm.trans hh.2)

theorem h_notMem_strictLower : h K ∉ strictLower K := fun hh =>
  one_ne_zero ((h_val K).1.symm.trans hh.2)

/-- A Lie subalgebra containing `h` and `e` contains the upper triangular matrices. -/
theorem upper_le {S : LieSubalgebra K (sl (Fin 2) K)} (hh : h K ∈ S) (he : e K ∈ S) :
    upper K ≤ S := by
  intro x hx
  have hd := decomp K x
  rw [(mem_upper_iff K x).1 hx, zero_smul, zero_add] at hd
  rw [hd]
  exact add_mem (S.smul_mem _ he) (S.smul_mem _ hh)

/-- A Lie subalgebra containing `h` and `f` contains the lower triangular matrices. -/
theorem lower_le {S : LieSubalgebra K (sl (Fin 2) K)} (hh : h K ∈ S) (hf : f K ∈ S) :
    lower K ≤ S := by
  intro x hx
  have hd := decomp K x
  rw [(mem_lower_iff K x).1 hx, zero_smul, add_zero] at hd
  rw [hd]
  exact add_mem (S.smul_mem _ hf) (S.smul_mem _ hh)

/-- A Lie subalgebra containing `e` and `f` is all of `sl₂`. -/
theorem eq_top_of_mem {S : LieSubalgebra K (sl (Fin 2) K)} (he : e K ∈ S) (hf : f K ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hh : h K ∈ S := by
    rw [← lie_e_f]
    exact S.lie_mem he hf
  rw [decomp K x]
  exact add_mem (add_mem (S.smul_mem _ hf) (S.smul_mem _ he)) (S.smul_mem _ hh)

/-- The bracket of two upper triangular matrices is strictly upper triangular. -/
theorem lie_mem_strictUpper {x y : sl (Fin 2) K} (hx : x ∈ upper K) (hy : y ∈ upper K) :
    ⁅x, y⁆ ∈ strictUpper K := by
  have hx' : x.val 1 0 = 0 := hx
  have hy' : y.val 1 0 = 0 := hy
  constructor
  · exact (upper K).lie_mem hx hy
  · change (x.val * y.val - y.val * x.val) 0 0 = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hx', hy']
    ring

/-- The bracket of two lower triangular matrices is strictly lower triangular. -/
theorem lie_mem_strictLower {x y : sl (Fin 2) K} (hx : x ∈ lower K) (hy : y ∈ lower K) :
    ⁅x, y⁆ ∈ strictLower K := by
  have hx' : x.val 0 1 = 0 := hx
  have hy' : y.val 0 1 = 0 := hy
  constructor
  · exact (lower K).lie_mem hx hy
  · change (x.val * y.val - y.val * x.val) 0 0 = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hx', hy']
    ring

/-- A Lie subalgebra containing `e` contains the strictly upper triangular matrices. -/
theorem strictUpper_le {S : LieSubalgebra K (sl (Fin 2) K)} (he : e K ∈ S) :
    strictUpper K ≤ S := by
  intro x hx
  have hd := decomp K x
  rw [hx.1, hx.2, zero_smul, zero_smul, zero_add, add_zero] at hd
  rw [hd]
  exact S.smul_mem _ he

/-- A Lie subalgebra containing `f` contains the strictly lower triangular matrices. -/
theorem strictLower_le {S : LieSubalgebra K (sl (Fin 2) K)} (hf : f K ∈ S) :
    strictLower K ≤ S := by
  intro x hx
  have hd := decomp K x
  rw [hx.1, hx.2, zero_smul, zero_smul, add_zero, add_zero] at hd
  rw [hd]
  exact S.smul_mem _ hf

end Triangular

section Roots

variable (K : Type*) [Field K] [CharZero K]

/-- `sl₂` is finite-dimensional. -/
instance finite : Module.Finite K (sl (Fin 2) K) :=
  Module.Finite.of_injective (LieSubalgebra.incl (sl (Fin 2) K)).toLinearMap Subtype.val_injective

/-- The Killing form of `sl₂` is nondegenerate. -/
instance isKilling : IsKilling K (sl (Fin 2) K) := inferInstance

/-- The multiples of `h` are a Cartan subalgebra of `sl₂`. -/
instance isCartanSubalgebra : (cartan K).IsCartanSubalgebra := (basis K).isCartanSubalgebra

/-- The members of the Cartan subalgebra are the diagonal matrices. -/
theorem mem_cartan_iff (x : sl (Fin 2) K) : x ∈ cartan K ↔ x.val 0 1 = 0 ∧ x.val 1 0 = 0 := by
  have h1 : (cartan K).toSubmodule = Submodule.span K (Set.range (basis K).h) :=
    (basis K).coe_cartan_eq_span
  rw [← LieSubalgebra.mem_toSubmodule, h1]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      constructor <;> simp [basis, h, val_singleSubSingle]
    | zero => simp
    | add v w _ _ hv hw => exact ⟨by simp [hv.1, hw.1], by simp [hv.2, hw.2]⟩
    | smul t v _ hv => exact ⟨by simp [hv.1], by simp [hv.2]⟩
  · rintro ⟨h01, h10⟩
    have hd := decomp K x
    rw [h01, h10, zero_smul, zero_smul, zero_add, zero_add] at hd
    rw [hd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

/-- The Cartan subalgebra of diagonal matrices is splitting. -/
instance isTriangularizable : IsTriangularizable K (cartan K) (sl (Fin 2) K) :=
  LieSubalgebra.isTriangularizable_of_diag_of_le (sl (Fin 2) K) (cartan K) fun x hx i j hij => by
    have := (mem_cartan_iff K x).1 hx
    fin_cases i <;> fin_cases j <;> simp_all

/-- The element `h` as a member of the Cartan subalgebra. -/
def hCartan : cartan K :=
  ⟨h K, (mem_cartan_iff K _).2 ⟨by simp [h, val_singleSubSingle], by simp [h, val_singleSubSingle]⟩⟩

theorem coe_hCartan : ((hCartan K : cartan K) : sl (Fin 2) K) = h K := rfl

/-- Every member of the Cartan subalgebra is a multiple of `h`. -/
theorem eq_smul_hCartan (x : cartan K) : x = x.1.val 0 0 • hCartan K := by
  apply Subtype.ext
  have hd := decomp K x.1
  rw [((mem_cartan_iff K _).1 x.2).1, ((mem_cartan_iff K _).1 x.2).2, zero_smul, zero_smul,
    zero_add, zero_add] at hd
  exact hd

theorem hCartan_val : (hCartan K).1.val 0 0 = 1 := by
  simp [hCartan, h, val_singleSubSingle]

/-- The entries of `(ad h - c) ^ k` applied to `z`. -/
theorem toEnd_sub_pow_val (c : K) (k : ℕ) (z : sl (Fin 2) K) :
    (((toEnd K (cartan K) (sl (Fin 2) K) (hCartan K) -
        c • (1 : Module.End K (sl (Fin 2) K))) ^ k) z).val 0 0 = (-c) ^ k * z.val 0 0 ∧
    (((toEnd K (cartan K) (sl (Fin 2) K) (hCartan K) -
        c • (1 : Module.End K (sl (Fin 2) K))) ^ k) z).val 0 1 = (2 - c) ^ k * z.val 0 1 ∧
    (((toEnd K (cartan K) (sl (Fin 2) K) (hCartan K) -
        c • (1 : Module.End K (sl (Fin 2) K))) ^ k) z).val 1 0 = (-2 - c) ^ k * z.val 1 0 := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    obtain ⟨h00, h01, h10⟩ := ih ((toEnd K (cartan K) (sl (Fin 2) K) (hCartan K) -
        c • (1 : Module.End K (sl (Fin 2) K))) z)
    have hz : (toEnd K (cartan K) (sl (Fin 2) K) (hCartan K) -
        c • (1 : Module.End K (sl (Fin 2) K))) z = ⁅h K, z⁆ - c • z := rfl
    obtain ⟨l00, l01, l10⟩ := lie_h_val K z
    rw [h00, h01, h10, hz]
    refine ⟨?_, ?_, ?_⟩
    · rw [AddSubgroupClass.coe_sub, Matrix.sub_apply, l00, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul]
      ring
    · rw [AddSubgroupClass.coe_sub, Matrix.sub_apply, l01, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul]
      ring
    · rw [AddSubgroupClass.coe_sub, Matrix.sub_apply, l10, SetLike.val_smul, Matrix.smul_apply,
        smul_eq_mul]
      ring

/-- An element of the root space of `χ` has its entries zero, save the one whose weight is
`χ h`. -/
theorem val_eq_zero_of_mem_rootSpace {χ : cartan K → K} {z : sl (Fin 2) K}
    (hz : z ∈ rootSpace (cartan K) χ) :
    (χ (hCartan K) ≠ 0 → z.val 0 0 = 0) ∧ (χ (hCartan K) ≠ 2 → z.val 0 1 = 0) ∧
      (χ (hCartan K) ≠ -2 → z.val 1 0 = 0) := by
  obtain ⟨k, hk⟩ := (mem_genWeightSpace _ χ z).1 hz (hCartan K)
  obtain ⟨h00, h01, h10⟩ := toEnd_sub_pow_val K (χ (hCartan K)) k z
  rw [hk] at h00 h01 h10
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · exact (mul_eq_zero.1 h00.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hc))
  · exact (mul_eq_zero.1 h01.symm).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hc)))
  · exact (mul_eq_zero.1 h10.symm).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hc)))

/-- `e` lies in the root space of every `χ` with `χ x = 2 x₀₀`. -/
theorem e_mem_rootSpace {χ : cartan K → K} (hχ : ∀ x : cartan K, χ x = 2 * x.1.val 0 0) :
    e K ∈ rootSpace (cartan K) χ := by
  refine (mem_genWeightSpace _ χ _).2 fun x => ⟨1, ?_⟩
  have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K := congrArg Subtype.val (eq_smul_hCartan K x)
  rw [pow_one, LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply,
    Module.End.one_apply, LieSubalgebra.coe_bracket_of_module, hχ]
  generalize x.1.val 0 0 = c at hx
  rw [hx, smul_lie, lie_h_e, smul_smul, mul_comm, sub_self]

/-- `f` lies in the root space of every `χ` with `χ x = -2 x₀₀`. -/
theorem f_mem_rootSpace {χ : cartan K → K} (hχ : ∀ x : cartan K, χ x = -(2 * x.1.val 0 0)) :
    f K ∈ rootSpace (cartan K) χ := by
  refine (mem_genWeightSpace _ χ _).2 fun x => ⟨1, ?_⟩
  have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K := congrArg Subtype.val (eq_smul_hCartan K x)
  rw [pow_one, LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply,
    Module.End.one_apply, LieSubalgebra.coe_bracket_of_module, hχ]
  generalize x.1.val 0 0 = c at hx
  rw [hx, smul_lie, lie_h_f, smul_neg, smul_smul, neg_smul, mul_comm, sub_self]

/-- A weight of the Cartan subalgebra is determined by its value at `h`. -/
theorem weight_apply (χ : Weight K (cartan K) (sl (Fin 2) K)) (x : cartan K) :
    χ x = x.1.val 0 0 * χ (hCartan K) := by
  conv_lhs => rw [eq_smul_hCartan K x]
  exact LinearWeights.map_smul χ χ.genWeightSpace_ne_bot _ _

/-- A root of `sl₂` takes the value `2` or `-2` at `h`. -/
theorem root_apply_hCartan (α : (cartan K).root) :
    α.1 (hCartan K) = 2 ∨ α.1 (hCartan K) = -2 := by
  by_contra hcon
  rw [not_or] at hcon
  have h0 : α.1 (hCartan K) ≠ 0 := by
    intro h0
    have hnz : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
    apply hnz
    funext x
    rw [weight_apply K α.1 x, h0, mul_zero]
    rfl
  apply α.1.genWeightSpace_ne_bot
  rw [LieSubmodule.eq_bot_iff]
  intro z hz
  obtain ⟨h00, h01, h10⟩ := val_eq_zero_of_mem_rootSpace K hz
  rw [ext_iff_val]
  exact ⟨h00 h0, h01 hcon.1, h10 hcon.2⟩

/-- Diagonal matrices are upper triangular. -/
theorem cartan_le_upper : cartan K ≤ upper K := fun x hx => ((mem_cartan_iff K x).1 hx).2

/-- Diagonal matrices are lower triangular. -/
theorem cartan_le_lower : cartan K ≤ lower K := fun x hx => ((mem_cartan_iff K x).1 hx).1

/-- The root space of a function with the value `2` at `h` is strictly upper triangular. -/
theorem rootSpace_subset_strictUpper {χ : cartan K → K} (hχ : χ (hCartan K) = 2) :
    (rootSpace (cartan K) χ : Set (sl (Fin 2) K)) ⊆ strictUpper K := by
  intro z hz
  obtain ⟨h00, -, h10⟩ := val_eq_zero_of_mem_rootSpace K hz
  rw [hχ] at h00 h10
  exact ⟨h10 (by norm_num), h00 two_ne_zero⟩

/-- The root space of a function with the value `-2` at `h` is strictly lower triangular. -/
theorem rootSpace_subset_strictLower {χ : cartan K → K} (hχ : χ (hCartan K) = -2) :
    (rootSpace (cartan K) χ : Set (sl (Fin 2) K)) ⊆ strictLower K := by
  intro z hz
  obtain ⟨h00, h01, -⟩ := val_eq_zero_of_mem_rootSpace K hz
  rw [hχ] at h00 h01
  exact ⟨h01 (by norm_num), h00 (neg_ne_zero.2 two_ne_zero)⟩

/-- `e` spans the root space of a weight with the value `2` at `h`. -/
theorem e_mem_rootSpace_of_apply {α : Weight K (cartan K) (sl (Fin 2) K)}
    (hα : α (hCartan K) = 2) : e K ∈ rootSpace (cartan K) (α : cartan K → K) :=
  e_mem_rootSpace K fun x => by rw [weight_apply K α x, hα, mul_comm]

/-- `e` spans the root space of the negative of a weight with the value `-2` at `h`. -/
theorem e_mem_rootSpace_neg_of_apply {α : Weight K (cartan K) (sl (Fin 2) K)}
    (hα : α (hCartan K) = -2) : e K ∈ rootSpace (cartan K) (-(α : cartan K → K)) :=
  e_mem_rootSpace K fun x => by rw [Pi.neg_apply, weight_apply K α x, hα]; ring

/-- `f` spans the root space of a weight with the value `-2` at `h`. -/
theorem f_mem_rootSpace_of_apply {α : Weight K (cartan K) (sl (Fin 2) K)}
    (hα : α (hCartan K) = -2) : f K ∈ rootSpace (cartan K) (α : cartan K → K) :=
  f_mem_rootSpace K fun x => by rw [weight_apply K α x, hα]; ring

/-- `f` spans the root space of the negative of a weight with the value `2` at `h`. -/
theorem f_mem_rootSpace_neg_of_apply {α : Weight K (cartan K) (sl (Fin 2) K)}
    (hα : α (hCartan K) = 2) : f K ∈ rootSpace (cartan K) (-(α : cartan K → K)) :=
  f_mem_rootSpace K fun x => by rw [Pi.neg_apply, weight_apply K α x, hα]; ring

/-- There is a root with the value `2` at `h`. -/
theorem exists_root_apply_two : ∃ α : (cartan K).root, α.1 (hCartan K) = 2 := by
  have hne : genWeightSpace (sl (Fin 2) K) (fun x : cartan K => 2 * x.1.val 0 0) ≠ ⊥ := by
    intro hbot
    have he : e K ∈ genWeightSpace (sl (Fin 2) K) (fun x : cartan K => 2 * x.1.val 0 0) :=
      e_mem_rootSpace K fun _ => rfl
    rw [hbot, LieSubmodule.mem_bot] at he
    exact one_ne_zero ((e_val K).2.1.symm.trans (by rw [he]; rfl))
  refine ⟨⟨⟨fun x => 2 * x.1.val 0 0, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
  · intro h0
    have := congrFun h0 (hCartan K)
    change 2 * (hCartan K).1.val 0 0 = 0 at this
    rw [hCartan_val, mul_one] at this
    exact two_ne_zero this
  · change 2 * (hCartan K).1.val 0 0 = 2
    rw [hCartan_val, mul_one]

/-- There is a root with the value `-2` at `h`. -/
theorem exists_root_apply_neg_two : ∃ α : (cartan K).root, α.1 (hCartan K) = -2 := by
  have hne : genWeightSpace (sl (Fin 2) K) (fun x : cartan K => -(2 * x.1.val 0 0)) ≠ ⊥ := by
    intro hbot
    have hf : f K ∈ genWeightSpace (sl (Fin 2) K) (fun x : cartan K => -(2 * x.1.val 0 0)) :=
      f_mem_rootSpace K fun _ => rfl
    rw [hbot, LieSubmodule.mem_bot] at hf
    exact one_ne_zero ((f_val K).2.2.symm.trans (by rw [hf]; rfl))
  refine ⟨⟨⟨fun x => -(2 * x.1.val 0 0), hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
  · intro h0
    have := congrFun h0 (hCartan K)
    change -(2 * (hCartan K).1.val 0 0) = 0 at this
    rw [hCartan_val, mul_one] at this
    exact two_ne_zero (neg_eq_zero.1 this)
  · change -(2 * (hCartan K).1.val 0 0) = -2
    rw [hCartan_val, mul_one]

open LieAlgebra.IsKilling in
/-- Two roots with the values `2` and `-2` at `h` are negatives of each other, so exactly one of
them is positive for a base. -/
theorem isPos_iff_not_of_apply (b : (rootSystem (cartan K)).Base) {α β : (cartan K).root}
    (hα : α.1 (hCartan K) = 2) (hβ : β.1 (hCartan K) = -2) : b.IsPos β ↔ ¬ b.IsPos α := by
  have hr : (rootSystem (cartan K)).root β = -(rootSystem (cartan K)).root α := by
    ext x
    rw [LinearMap.neg_apply, rootSystem_root_apply, rootSystem_root_apply]
    change β.1 x = -(α.1 x)
    rw [weight_apply K β.1 x, weight_apply K α.1 x, hα, hβ]
    ring
  rw [RootPairing.root_eq_neg_iff] at hr
  rw [hr]
  exact RootPairing.Base.IsPos.neg_iff_not b α

open LieAlgebra.IsKilling in
/-- For a base of the root system of `sl₂`, the positive roots are those with the value `2` at
`h`, or those with the value `-2`. -/
theorem forall_isPos_iff (b : (rootSystem (cartan K)).Base) :
    (∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) ∨
      (∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = -2) := by
  obtain ⟨p, hp⟩ := exists_root_apply_two K
  obtain ⟨q, hq⟩ := exists_root_apply_neg_two K
  have h2 : (2 : K) ≠ -2 := by norm_num
  by_cases hpos : b.IsPos p
  · refine Or.inl fun α => ?_
    rcases root_apply_hCartan K α with hα | hα
    · have h1 := isPos_iff_not_of_apply K b hα hq
      have h3 := isPos_iff_not_of_apply K b hp hq
      exact ⟨fun _ => hα, fun _ => by_contra fun hn => (h3.1 (h1.2 hn)) hpos⟩
    · have h1 := isPos_iff_not_of_apply K b hp hα
      exact ⟨fun hα' => absurd hpos (h1.1 hα'), fun hα' => absurd (hα.symm.trans hα') h2.symm⟩
  · refine Or.inr fun α => ?_
    rcases root_apply_hCartan K α with hα | hα
    · have h1 := isPos_iff_not_of_apply K b hα hq
      have h3 := isPos_iff_not_of_apply K b hp hq
      exact ⟨fun hα' => absurd hα' (h1.1 (h3.2 hpos)), fun hα' => absurd (hα.symm.trans hα') h2⟩
    · have h1 := isPos_iff_not_of_apply K b hp hα
      exact ⟨fun _ => hα, fun _ => h1.2 hpos⟩

end Roots

end LieAlgebra.Sl2Chevalley
