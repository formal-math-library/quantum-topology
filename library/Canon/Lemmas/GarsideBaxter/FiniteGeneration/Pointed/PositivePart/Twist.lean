import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Adjoint
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Twisting the free algebra by a bicharacter

A matrix `γ` changes the free algebra linearly by `x i * v ↦ x i * σ (T v)`, `σ` the scaling by the
`i`-th row of `γ`.  When `q' a b * γ a b = q a b * γ b a` this sends the strings of `q` to
multiples of those of `q'` and intertwines the skew derivations of the two braidings.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.twist`: the change.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.twist_mul_of_mem`: a product of homogeneous elements.
* `GarsideBaxter.FiniteGeneration.Pointed.twist_twist`: twists compose by multiplying the matrices.
* `GarsideBaxter.FiniteGeneration.Pointed.twist_adString`, `rightD_twist`, `leftD_twist`: strings
  and derivations.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k]

/-- Induction along the products by generators from the left. -/
theorem induction_left {P : FreeAlgebra k ι → Prop} (one : P 1)
    (add : ∀ u v, P u → P v → P (u + v)) (smul : ∀ (r : k) u, P u → P (r • u))
    (mul : ∀ i v, P v → P (FreeAlgebra.ι k i * v)) (u : FreeAlgebra k ι) : P u := by
  suffices H : ∀ u v, P v → P (u * v) by simpa using H u 1 one
  intro u
  induction u using FreeAlgebra.induction with
  | grade0 r => intro v hv; rw [← Algebra.smul_def]; exact smul r v hv
  | grade1 i => exact mul i
  | mul a b ha hb => intro v hv; rw [mul_assoc]; exact ha _ (hb v hv)
  | add a b ha hb => intro v hv; rw [add_mul]; exact add _ _ (ha v hv) (hb v hv)

section Pieces

variable [DecidableEq ι]

/-- A generator has the degree of its letter. -/
theorem ι_mem_freePiece (i : ι) :
    FreeAlgebra.ι k i ∈ freePiece k (Pi.single i (1 : ℤ)) := by
  simpa [wordProd, wordDegree_cons] using wordProd_mem_freePiece (k := k) [i]

/-- One has degree zero. -/
theorem one_mem_freePiece : (1 : FreeAlgebra k ι) ∈ freePiece k (0 : ι → ℤ) := by
  simpa using wordProd_mem_freePiece (k := k) ([] : List ι)

/-- The degree of a power. -/
theorem pow_mem_freePiece {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v) (n : ℕ) :
    u ^ n ∈ freePiece k (n • v) := by
  induction n with
  | zero => simpa using one_mem_freePiece
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_freePiece ih hu

/-- The degree of an ordered product. -/
theorem prod_ofFn_mem_freePiece {n : ℕ} {v : Fin n → ι → ℤ} {u : Fin n → FreeAlgebra k ι}
    (h : ∀ r, u r ∈ freePiece k (v r)) : (List.ofFn u).prod ∈ freePiece k (∑ r, v r) := by
  induction n with
  | zero => simpa using one_mem_freePiece
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact mul_mem_freePiece (h 0) (ih fun r => h r.succ)

variable [Fintype ι]

/-- The product along a word by its degree. -/
theorem prod_map_eq_prod_zpow {M : Type*} [DivisionCommMonoid M] (c : ι → M) (w : List ι) :
    (w.map c).prod = ∏ i, c i ^ wordDegree w i := by
  rw [Finset.prod_list_map_count]
  simp only [wordDegree, zpow_natCast]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [List.count_eq_zero.2 (by simpa using hi), pow_zero]

/-- A scaling multiplies a homogeneous element by the value at its degree. -/
theorem scaleHom_of_mem (c : ι → k) {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v) :
    scaleHom c u = (∏ i, c i ^ v i) • u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    rw [scaleHom_wordProd, prod_map_eq_prod_zpow]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

end Pieces

/-- The product by a generator after scaling by its row of `γ`. -/
def twistStep (γ : ι → ι → k) (i : ι) : Module.End k (FreeAlgebra k ι) :=
  LinearMap.mulLeft k (FreeAlgebra.ι k i) ∘ₗ (scaleHom (γ i)).toLinearMap

/-- The twist of the free algebra by a matrix. -/
def twist (γ : ι → ι → k) : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι :=
  LinearMap.applyₗ (1 : FreeAlgebra k ι) ∘ₗ (lift k (twistStep γ)).toLinearMap

variable (γ : ι → ι → k)

@[simp] theorem twist_one : twist γ 1 = 1 := by simp [twist]

/-- The recursion of the twist. -/
theorem twist_ι_mul (i : ι) (v : FreeAlgebra k ι) :
    twist γ (FreeAlgebra.ι k i * v) = FreeAlgebra.ι k i * scaleHom (γ i) (twist γ v) := by
  simp [twist, twistStep, map_mul]

@[simp] theorem twist_ι (i : ι) : twist γ (FreeAlgebra.ι k i) = FreeAlgebra.ι k i := by
  simpa using twist_ι_mul γ i 1

/-- The twist commutes with scalings. -/
theorem twist_scaleHom (c : ι → k) (u : FreeAlgebra k ι) :
    twist γ (scaleHom c u) = scaleHom c (twist γ u) := by
  induction u using induction_left with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | mul i v hv =>
    simp only [map_mul, scaleHom_ι, smul_mul_assoc, map_smul, twist_ι_mul, hv,
      scaleHom_comm (γ i) c]

/-- A generator on the right of a twist. -/
theorem twist_mul_ι (u : FreeAlgebra k ι) (i : ι) :
    twist γ (u * FreeAlgebra.ι k i) =
      twist γ (scaleHom (fun j => γ j i) u) * FreeAlgebra.ι k i := by
  induction u using induction_left with
  | one => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | smul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | mul l v hv =>
    simp only [mul_assoc, twist_ι_mul, hv, map_mul, scaleHom_ι, smul_mul_assoc, map_smul,
      mul_smul_comm]

/-- Twists compose. -/
theorem twist_twist (δ : ι → ι → k) (u : FreeAlgebra k ι) :
    twist γ (twist δ u) = twist (γ * δ) u := by
  induction u using induction_left with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | mul i v hv =>
    rw [twist_ι_mul, twist_ι_mul, twist_ι_mul, twist_scaleHom, hv, scaleHom_scaleHom]
    rfl

/-- The twist by ones is the identity. -/
theorem twist_one_matrix (u : FreeAlgebra k ι) : twist (1 : ι → ι → k) u = u := by
  induction u using induction_left with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | mul i v hv => rw [twist_ι_mul, hv, Pi.one_apply, scaleHom_one]

variable {γ}

/-- A bicharacter of a matrix without zeros does not vanish. -/
theorem bichar_ne_zero [Fintype ι] (hγ : ∀ a b, γ a b ≠ 0) (v v' : ι → ℤ) :
    bichar γ v v' ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => zpow_ne_zero _ (hγ a b)

/-- A twist by a matrix without zeros is bijective. -/
theorem twist_bijective (hγ : ∀ a b, γ a b ≠ 0) : Function.Bijective (twist γ) := by
  let δ : ι → ι → k := fun a b => (γ a b)⁻¹
  have h1 : δ * γ = 1 := by ext a b; exact inv_mul_cancel₀ (hγ a b)
  refine ⟨Function.LeftInverse.injective (g := twist δ) fun u => ?_,
    Function.RightInverse.surjective (g := twist δ) fun u => ?_⟩
  · rw [twist_twist, h1, twist_one_matrix]
  · rw [twist_twist, mul_comm, h1, twist_one_matrix]

section Strings

variable {q q' : ι → ι → k} (h : ∀ a b, q' a b * γ a b = q a b * γ b a)
include h

/-- **A twist sends strings to multiples of strings.** -/
theorem twist_adString (i j : ι) (n : ℕ) :
    twist γ (adString q i j n) =
      (∏ r ∈ Finset.range n, (γ i i ^ r * γ i j)) • adString q' i j n := by
  induction n with
  | zero => simp [adString]
  | succ n ih =>
    have e : q' i i ^ n * q' i j * (γ i i ^ n * γ i j) =
        q i i ^ n * q i j * (γ i i ^ n * γ j i) := by
      have h2 : (q' i i * γ i i) ^ n = (q i i * γ i i) ^ n := by rw [h i i]
      rw [mul_pow, mul_pow] at h2
      linear_combination q' i j * γ i j * h2 + q i i ^ n * γ i i ^ n * h i j
    rw [adString, adString, adL_apply, adL_apply, scaleHom_adString, scaleHom_adString, map_sub,
      smul_mul_assoc, map_smul, twist_ι_mul, twist_mul_ι, scaleHom_adString, map_smul, ih,
      Finset.prod_range_succ]
    simp only [map_smul, scaleHom_adString, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    linear_combination (norm := module) (∏ r ∈ Finset.range n, (γ i i ^ r * γ i j)) •
      congrArg (fun c : k => c • (adString q' i j n * FreeAlgebra.ι k i)) e

variable [DecidableEq ι]

/-- **A twist intertwines the right derivations.** -/
theorem rightD_twist (i : ι) (u : FreeAlgebra k ι) :
    rightD q' i (twist γ u) = twist γ (scaleHom (fun j => γ j i) (rightD q i u)) := by
  induction u using induction_left with
  | one =>
    rw [twist_one, ← map_one (algebraMap k (FreeAlgebra k ι))]
    simp only [rightD_algebraMap, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | mul j v hv =>
    rw [twist_ι_mul, rightD_mul, rightD_ι, rightD_mul, rightD_ι, rightD_scaleHom, hv, map_add,
      map_add]
    congr 1
    · by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, one_mul, one_mul, scaleHom_scaleHom, scaleHom_scaleHom, ← twist_scaleHom,
          show q' j * γ j = (fun l => γ l j) * q j from
            funext fun l => (h j l).trans (mul_comm _ _)]
      · simp [hj]
    · simp only [map_mul, scaleHom_ι, smul_mul_assoc, map_smul, twist_ι_mul, twist_scaleHom,
        mul_smul_comm]

/-- **A twist intertwines the left derivations.** -/
theorem leftD_twist (i : ι) (u : FreeAlgebra k ι) :
    leftD q' i (twist γ u) = twist γ (scaleHom (γ i) (leftD q i u)) := by
  induction u using induction_left with
  | one =>
    rw [twist_one, ← map_one (algebraMap k (FreeAlgebra k ι))]
    simp only [leftD_algebraMap, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]
  | mul j v hv =>
    rw [twist_ι_mul, leftD_mul, leftD_ι, leftD_mul, leftD_ι, leftD_scaleHom, hv, map_add, map_add]
    congr 1
    · by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, one_mul, one_mul, twist_scaleHom]
      · simp [hj]
    · simp only [map_mul, scaleHom_ι, smul_mul_assoc, map_smul, twist_ι_mul, twist_scaleHom,
        mul_smul_comm, smul_smul]
      rw [mul_comm (γ j i), h j i]

end Strings

section Homogeneous

variable [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
/-- A twist keeps the degree. -/
theorem twist_mem_freePiece {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v) :
    twist γ u ∈ freePiece k v := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simpa using one_mem_freePiece
    | cons i w ih =>
      rw [wordProd_cons, twist_ι_mul, wordDegree_cons]
      exact mul_mem_freePiece (ι_mem_freePiece i) (scaleHom_mem_freePiece _ ih)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx

/-- A homogeneous left factor of a twist. -/
theorem twist_mul_left {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v)
    (u' : FreeAlgebra k ι) :
    twist γ (u * u') = twist γ u * twist γ (scaleHom (fun j => ∏ a, γ a j ^ v a) u') := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    simp only [← prod_map_eq_prod_zpow]
    induction w generalizing u' with
    | nil => simp [show (fun _ : ι => (1 : k)) = 1 from rfl, scaleHom_one]
    | cons i w ih =>
      rw [wordProd_cons, mul_assoc, twist_ι_mul, twist_ι_mul, ih, map_mul, mul_assoc,
        ← twist_scaleHom, ← twist_scaleHom (c := γ i), scaleHom_scaleHom]
      rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul, map_add, hx, hy]
  | smul r x _ hx => simp only [smul_mul_assoc, map_smul, hx]

/-- **The twist of a product of homogeneous elements.** -/
theorem twist_mul_of_mem {v v' : ι → ℤ} {u u' : FreeAlgebra k ι} (hu : u ∈ freePiece k v)
    (hu' : u' ∈ freePiece k v') :
    twist γ (u * u') = bichar γ v v' • (twist γ u * twist γ u') := by
  rw [twist_mul_left hu, scaleHom_of_mem _ hu', map_smul, mul_smul_comm, bichar, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_zpow]
  simp only [zpow_mul]

/-- The twist of a power of a homogeneous element. -/
theorem exists_twist_pow (hγ : ∀ a b, γ a b ≠ 0) {v : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) (n : ℕ) : ∃ c : kˣ, twist γ (u ^ n) = (c : k) • twist γ u ^ n := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨Units.mk0 _ (bichar_ne_zero hγ (n • v) v) * c, ?_⟩
    rw [pow_succ, twist_mul_of_mem (pow_mem_freePiece hu n) hu, hc, smul_mul_assoc, smul_smul,
      ← pow_succ, Units.val_mul, Units.val_mk0]

/-- The twist of an ordered product of homogeneous elements. -/
theorem exists_twist_prod_ofFn (hγ : ∀ a b, γ a b ≠ 0) {n : ℕ} {v : Fin n → ι → ℤ}
    {u : Fin n → FreeAlgebra k ι} (h : ∀ r, u r ∈ freePiece k (v r)) :
    ∃ c : kˣ, twist γ (List.ofFn u).prod =
      (c : k) • (List.ofFn fun r => twist γ (u r)).prod := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih fun r => h r.succ
    refine ⟨Units.mk0 _ (bichar_ne_zero hγ (v 0) (∑ r : Fin n, v r.succ)) * c, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      twist_mul_of_mem (h 0) (prod_ofFn_mem_freePiece fun r : Fin n => h r.succ), hc, mul_smul_comm,
      smul_smul, Units.val_mul, Units.val_mk0]

end Homogeneous

end GarsideBaxter.FiniteGeneration.Pointed
