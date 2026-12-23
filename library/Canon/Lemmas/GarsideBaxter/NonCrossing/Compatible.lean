import Canon.Lemmas.GarsideBaxter.Artin.Supported
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Compatible sets of positive roots

Let `A` be a positive definite Cartan matrix with a system `R` of positive roots and let `E` be
the Euler form of an ordering of the index set. A set of positive roots is compatible if `E` is
non-negative on it. Every non-negative vector is a positive combination of exactly one compatible
set, and such a set can be ordered so that `E` is triangular on it. This replaces the simplicial
complex on the positive roots of Brady and Watt.

* `GarsideBaxter.NonCrossing.wordForm`: the Euler form of a word in distinct letters.
* `GarsideBaxter.NonCrossing.IsPositiveSystem.hasUniqueDecomposition`: the unique compatible
  set of a non-negative vector.
-/

namespace GarsideBaxter.NonCrossing

open Matrix

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The reflection in the `j`th basis vector, for the bilinear form with matrix `A`. -/
noncomputable def refl (A : Matrix B B ℝ) (j : B) : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
  LinearMap.id - ((LinearMap.proj j).comp A.mulVecLin).smulRight (Pi.single j 1)

/-- The Euler form of a word: the upper triangular half of the bilinear form in that order, with
diagonal entries `1`. -/
def wordForm (A : Matrix B B ℝ) : List B → (B → ℝ) → (B → ℝ) → ℝ
  | [], _, _ => 0
  | s :: t, x, y => x s * (y s + (t.map fun k => A s k * y k).sum) + wordForm A t x y

/-- A positive system for `A`: non-negative vectors of norm two containing the basis, such that
each basic reflection permutes all but its own basis vector. -/
structure IsPositiveSystem (A : Matrix B B ℝ) (R : Set (B → ℝ)) : Prop where
  /-- The matrix is positive definite. -/
  posDef : A.PosDef
  /-- Roots have non-negative coordinates. -/
  nonneg : ∀ b ∈ R, 0 ≤ b
  /-- Roots have norm two. -/
  norm : ∀ b ∈ R, b ⬝ᵥ A *ᵥ b = 2
  /-- The basis vectors are roots. -/
  single_mem : ∀ j, Pi.single j 1 ∈ R
  /-- A basic reflection keeps every other root positive. -/
  refl_mem : ∀ j, ∀ b ∈ R, b ≠ Pi.single j 1 → refl A j b ∈ R

/-- `x` is a positive combination of the compatible set `S` with weights `f`. -/
structure IsDecomposition (A : Matrix B B ℝ) (R : Set (B → ℝ)) (l : List B) (x : B → ℝ)
    (S : Finset (B → ℝ)) (f : (B → ℝ) → ℝ) : Prop where
  /-- The members are roots. -/
  mem : ∀ b ∈ S, b ∈ R
  /-- The members are supported in the word. -/
  supported : ∀ b ∈ S, IsSupported l b
  /-- The Euler form is non-negative on the set. -/
  compatible : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ wordForm A l a b
  /-- The weights are positive. -/
  pos : ∀ b ∈ S, 0 < f b
  /-- The combination is `x`. -/
  sum_eq : ∑ b ∈ S, f b • b = x

variable {A : Matrix B B ℝ} {R : Set (B → ℝ)} {l t : List B} {s : B} {x y : B → ℝ}

omit [Fintype B] [DecidableEq B] in
/-- A sum over a word without repetition is the sum over the index set for a function supported
in the word. -/
theorem sum_map_eq_sum [Fintype B] [DecidableEq B] (ht : t.Nodup) {f : B → ℝ}
    (hf : ∀ k, k ∉ t → f k = 0) : (t.map f).sum = ∑ k, f k := by
  rw [← List.sum_toFinset f ht]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k (by simpa using hk)

/-- The `j`th reflection, coordinate by coordinate. -/
theorem refl_apply (j k : B) (x : B → ℝ) :
    refl A j x k = x k - if k = j then (A *ᵥ x) j else 0 := by
  simp [refl, Pi.single_apply]

/-- The `j`th reflection changes only the `j`th coordinate. -/
theorem refl_apply_of_ne {j k : B} (h : k ≠ j) (x : B → ℝ) : refl A j x k = x k := by
  simp [refl_apply, h]

/-- The `j`th coordinate after the `j`th reflection. -/
theorem refl_apply_self (j : B) (x : B → ℝ) : refl A j x j = x j - (A *ᵥ x) j := by
  simp [refl_apply]

/-- A positive system has diagonal entries two. -/
theorem IsPositiveSystem.diag (h : IsPositiveSystem A R) (j : B) : A j j = 2 := by
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h.norm _ (h.single_mem j)

/-- The matrix of a positive system is symmetric. -/
theorem IsPositiveSystem.symm (h : IsPositiveSystem A R) (i j : B) : A i j = A j i := by
  simpa using h.posDef.isHermitian.apply j i

/-- A basic reflection negates its basis vector. -/
theorem IsPositiveSystem.refl_single (h : IsPositiveSystem A R) (j : B) :
    refl A j (Pi.single j 1) = -Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [refl_apply, h.diag]; norm_num
  · simp [refl_apply, hk]

/-- A basic reflection is an involution. -/
theorem IsPositiveSystem.refl_refl (h : IsPositiveSystem A R) (j : B) (x : B → ℝ) :
    refl A j (refl A j x) = x := by
  have : ∀ v : B → ℝ, refl A j v = v - (A *ᵥ v) j • Pi.single j 1 := fun v => by
    simp [refl]
  rw [this x, map_sub, map_smul, h.refl_single, this x]
  simp

/-- A basic reflection preserves the bilinear form. -/
theorem IsPositiveSystem.refl_norm (h : IsPositiveSystem A R) (j : B) (x : B → ℝ) :
    refl A j x ⬝ᵥ A *ᵥ refl A j x = x ⬝ᵥ A *ᵥ x := by
  have hc : x ⬝ᵥ A *ᵥ Pi.single j 1 = (A *ᵥ x) j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, h.symm _ j, mul_comm]
  have hx : refl A j x = x - (A *ᵥ x) j • Pi.single j 1 := by simp [refl]
  rw [hx]
  simp only [sub_dotProduct, mulVec_sub, mulVec_smul, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, single_dotProduct, smul_eq_mul, one_mul, hc]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, h.diag]
  ring

omit [Fintype B] [DecidableEq B] in
/-- The Euler form of a word only sees the coordinates in the word. -/
theorem wordForm_congr {x' y' : B → ℝ} :
    ∀ l : List B, (∀ k ∈ l, x k = x' k) → (∀ k ∈ l, y k = y' k) →
      wordForm A l x y = wordForm A l x' y'
  | [], _, _ => rfl
  | s :: t, hx, hy => by
    have : (t.map fun k => A s k * y k) = t.map fun k => A s k * y' k :=
      List.map_congr_left fun k hk => by rw [hy k (by simp [hk])]
    simp only [wordForm, hx s (by simp), hy s (by simp), this]
    rw [wordForm_congr t (fun k hk => hx k (by simp [hk])) fun k hk => hy k (by simp [hk])]

omit [Fintype B] [DecidableEq B] in
/-- The Euler form vanishes on a left argument that is zero in the word. -/
theorem wordForm_zero_left : ∀ (l : List B) (y : B → ℝ), wordForm A l 0 y = 0
  | [], _ => rfl
  | s :: t, y => by simp [wordForm, wordForm_zero_left t]

omit [Fintype B] [DecidableEq B] in
/-- The Euler form vanishes on a right argument that is zero in the word. -/
theorem wordForm_zero_right : ∀ (l : List B) (x : B → ℝ), wordForm A l x 0 = 0
  | [], _ => rfl
  | s :: t, x => by simp [wordForm, wordForm_zero_right t]

omit [Fintype B] [DecidableEq B] in
/-- Appending a letter to the word adds one column to the Euler form. -/
theorem wordForm_append_singleton (x y : B → ℝ) : ∀ t : List B,
    wordForm A (t ++ [s]) x y =
      wordForm A t x y + ((t.map fun j => x j * A j s).sum + x s) * y s
  | [] => by simp [wordForm]
  | a :: t => by
    simp [wordForm, wordForm_append_singleton x y t]
    ring

omit [Fintype B] in
/-- Pairing with the first basis vector on the right is the first coordinate. -/
theorem wordForm_cons_single_right (hs : s ∉ t) (x : B → ℝ) :
    wordForm A (s :: t) x (Pi.single s 1) = x s := by
  have hne : ∀ k ∈ t, k ≠ s := fun k hk h => hs (h ▸ hk)
  rw [wordForm, wordForm_congr (y' := 0) t (fun _ _ => rfl)
    (fun k hk => by simp [hne k hk]), wordForm_zero_right]
  rw [List.sum_eq_zero]
  · simp
  · simp +contextual [hne]

/-- The row of the first letter as the word's share of the bilinear form. -/
theorem IsPositiveSystem.row_eq (h : IsPositiveSystem A R) (hl : (s :: t).Nodup)
    (hy : IsSupported (s :: t) y) :
    (t.map fun k => A s k * y k).sum = (A *ᵥ y) s - 2 * y s := by
  rw [List.nodup_cons] at hl
  have := sum_map_eq_sum hl.2 (f := fun k => if k = s then 0 else A s k * y k) fun k hk => by
    split_ifs with hks
    · rfl
    · simp [hy k (by simp [hks, hk])]
  rw [List.map_congr_left (g := fun k => if k = s then 0 else A s k * y k) fun k hk =>
    (if_neg fun h : k = s => hl.1 (h ▸ hk)).symm, this]
  simp only [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    if_true, zero_add, h.diag, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)

/-- Pairing with the first basis vector on the left, through the first reflection. -/
theorem IsPositiveSystem.wordForm_cons_single_left (h : IsPositiveSystem A R)
    (hl : (s :: t).Nodup) (hy : IsSupported (s :: t) y) :
    wordForm A (s :: t) (Pi.single s 1) y = -refl A s y s := by
  have hne : ∀ k ∈ t, k ≠ s := fun k hk e => (List.nodup_cons.1 hl).1 (e ▸ hk)
  rw [wordForm, h.row_eq hl hy, wordForm_congr (x' := 0) t
    (fun k hk => by simp [hne k hk]) (fun _ _ => rfl), wordForm_zero_left, refl_apply_self]
  simp
  ring

/-- Pairing with the last basis vector on the right, through its reflection. -/
theorem IsPositiveSystem.wordForm_append_single_right (h : IsPositiveSystem A R)
    (hl : (s :: t).Nodup) (hx : IsSupported (s :: t) x) :
    wordForm A (t ++ [s]) x (Pi.single s 1) = -refl A s x s := by
  have hne : ∀ k ∈ t, k ≠ s := fun k hk e => (List.nodup_cons.1 hl).1 (e ▸ hk)
  rw [wordForm_append_singleton, wordForm_congr (y' := 0) t (fun _ _ => rfl)
    (fun k hk => by simp [hne k hk]), wordForm_zero_right, refl_apply_self]
  rw [List.map_congr_left (g := fun k => A s k * x k) fun k _ => by rw [h.symm s k, mul_comm],
    h.row_eq hl hx]
  simp
  ring

/-- The Euler form of the rotated word is the old one composed with the first reflection. -/
theorem IsPositiveSystem.wordForm_rotate (h : IsPositiveSystem A R) (hl : (s :: t).Nodup)
    (hx : IsSupported (s :: t) x) (hy : IsSupported (s :: t) y) :
    wordForm A (t ++ [s]) (refl A s x) (refl A s y) = wordForm A (s :: t) x y := by
  have hne : ∀ k ∈ t, k ≠ s := fun k hk e => (List.nodup_cons.1 hl).1 (e ▸ hk)
  have hx' : ∀ k ∈ t, refl A s x k = x k := fun k hk => refl_apply_of_ne (hne k hk) x
  rw [wordForm_append_singleton, wordForm, wordForm_congr t hx'
    fun k hk => refl_apply_of_ne (hne k hk) y,
    List.map_congr_left (g := fun k => A s k * x k) fun k hk => by
      rw [hx' k hk, h.symm s k, mul_comm], h.row_eq hl hx, h.row_eq hl hy, refl_apply_self,
    refl_apply_self]
  ring

/-- A reflection in a letter of the word keeps the support in the word. -/
theorem _root_.GarsideBaxter.IsSupported.map_refl (hx : IsSupported l x) (hs : s ∈ l) :
    IsSupported l (refl A s x) := fun k hk => by
  rw [refl_apply_of_ne (fun h => hk (by rwa [h]))]
  exact hx k hk

omit [Fintype B] [DecidableEq B] in
/-- The set of a mapped list is the image of its set. -/
theorem toFinset_map_eq [DecidableEq (B → ℝ)] (L : List (B → ℝ)) (φ : (B → ℝ) → (B → ℝ)) :
    (L.map φ).toFinset = L.toFinset.image φ := by
  ext; simp

/-- A decomposition without the basis vector of `s` is carried by the reflection in `s`. -/
theorem IsDecomposition.map {l' : List B} {S : Finset (B → ℝ)} {f : (B → ℝ) → ℝ}
    (hd : IsDecomposition A R l x S f) (h : IsPositiveSystem A R)
    (hS : ∀ b ∈ S, b ≠ Pi.single s 1) (hsupp : ∀ b ∈ S, IsSupported l' (refl A s b))
    (hE : ∀ a ∈ S, ∀ b ∈ S,
      wordForm A l' (refl A s a) (refl A s b) = wordForm A l a b) :
    IsDecomposition A R l' (refl A s x) (S.image (refl A s))
      (fun b => f (refl A s b)) where
  mem := by simpa using fun b hb => h.refl_mem s b (hd.mem b hb) (hS b hb)
  supported := by simpa using hsupp
  compatible := by simpa using fun a ha b hb => (hE a ha b hb).symm ▸ hd.compatible a ha b hb
  pos := by simpa [h.refl_refl] using hd.pos
  sum_eq := by
    rw [Finset.sum_image fun a _ b _ e => by rw [← h.refl_refl s a, e, h.refl_refl], ← hd.sum_eq,
      map_sum]
    simp [h.refl_refl]

omit [Fintype B] in
/-- The first basis vector is absent from a decomposition unless its coefficient, read off by
the Euler form, is positive. -/
theorem IsDecomposition.single_notMem {S : Finset (B → ℝ)} {f : (B → ℝ) → ℝ}
    (hd : IsDecomposition A R l x S f) {g : (B → ℝ) →ₗ[ℝ] ℝ}
    (hg : ∀ b ∈ S, Pi.single s 1 ∈ S → 0 ≤ g b) (hgs : g (Pi.single s 1) = 1) (hx : g x ≤ 0) :
    Pi.single s 1 ∉ S := by
  intro hs
  have h1 : f (Pi.single s 1) * g (Pi.single s 1) ≤ ∑ b ∈ S, f b * g b :=
    Finset.single_le_sum (f := fun b => f b * g b)
      (fun b hb => mul_nonneg (hd.pos b hb).le (hg b hb hs)) hs
  have h2 : g x = ∑ b ∈ S, f b * g b := by simp [← hd.sum_eq]
  have := hd.pos _ hs
  rw [hgs, mul_one] at h1
  linarith

/-- The reflections in the letters of a word, the first letter acting first. -/
noncomputable def reflWord (A : Matrix B B ℝ) : List B → (B → ℝ) →ₗ[ℝ] (B → ℝ)
  | [] => LinearMap.id
  | s :: t => (reflWord A t).comp (refl A s)

/-- A product of basic reflections changes only the coordinates in its word. -/
theorem reflWord_apply_of_notMem {k : B} :
    ∀ (l : List B) (x : B → ℝ), k ∉ l → reflWord A l x k = x k
  | [], _, _ => rfl
  | s :: t, x, hk => by
    rw [List.mem_cons, not_or] at hk
    rw [reflWord, LinearMap.comp_apply, reflWord_apply_of_notMem t _ hk.2, refl_apply_of_ne hk.1]

/-- A vector fixed by the product of the reflections in distinct letters is orthogonal to each
of their basis vectors. -/
theorem mulVec_eq_zero_of_reflWord_eq_self :
    ∀ (l : List B) (y : B → ℝ), l.Nodup → reflWord A l y = y → ∀ j ∈ l, (A *ᵥ y) j = 0
  | [], _, _, _ => by simp
  | s :: t, y, hl, hy => by
    rw [List.nodup_cons] at hl
    rw [reflWord, LinearMap.comp_apply] at hy
    have h0 : (A *ᵥ y) s = 0 := by
      have := congrFun hy s
      rw [reflWord_apply_of_notMem t _ hl.1, refl_apply_self] at this
      linarith
    have hfix : refl A s y = y := by ext k; simp [refl_apply, h0]
    rw [hfix] at hy
    simpa [h0] using mulVec_eq_zero_of_reflWord_eq_self t y hl.2 hy

/-- A product of basic reflections preserves the bilinear form. -/
theorem IsPositiveSystem.reflWord_norm (h : IsPositiveSystem A R) :
    ∀ (l : List B) (x : B → ℝ), reflWord A l x ⬝ᵥ A *ᵥ reflWord A l x = x ⬝ᵥ A *ᵥ x
  | [], _ => rfl
  | s :: t, x => by
    rw [reflWord, LinearMap.comp_apply, h.reflWord_norm t, h.refl_norm]

/-- A Coxeter element of a positive definite matrix has no non-zero orbit of non-negative
vectors supported in its word. -/
theorem IsPositiveSystem.eq_zero_of_iterate_nonneg (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hx : ∀ m : ℕ, IsSupported l ((reflWord A l)^[m] x) ∧ 0 ≤ (reflWord A l)^[m] x) :
    x = 0 := by
  by_contra hx0
  set c := reflWord A l
  let V : Submodule ℝ (B → ℝ) :=
    { carrier := {y | IsSupported l y}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
      smul_mem' := fun r a ha k hk => by simp [ha k hk] }
  let d : V →ₗ[ℝ] (B → ℝ) := (LinearMap.id - c).comp V.subtype
  have hd : LinearMap.ker d = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have hfix : c (y : B → ℝ) = y := (sub_eq_zero.1 hy).symm
    have hAy := mulVec_eq_zero_of_reflWord_eq_self l _ hl hfix
    have : (y : B → ℝ) ⬝ᵥ A *ᵥ (y : B → ℝ) = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hk : k ∈ l
      · simp [hAy k hk]
      · simp [y.2 k hk]
    by_contra hy0
    have := h.posDef.dotProduct_mulVec_pos (x := (y : B → ℝ)) (by simpa using hy0)
    simp_all
  obtain ⟨g, hg⟩ := d.exists_leftInverse_of_injective hd
  let σ : (B → ℝ) →ₗ[ℝ] ℝ := ∑ k, LinearMap.proj k
  let ψ : (B → ℝ) →ₗ[ℝ] ℝ := σ.comp (V.subtype.comp g)
  have hψ : ∀ y : B → ℝ, IsSupported l y → ψ y - ψ (c y) = σ y := fun y hy => by
    rw [← map_sub]
    exact congrArg (fun v : V => σ v) (LinearMap.congr_fun hg ⟨y, hy⟩)
  let N : ℝ := x ⬝ᵥ A *ᵥ x
  have hN : ∀ m, c^[m] x ⬝ᵥ A *ᵥ c^[m] x = N := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', h.reflWord_norm, ih]
  have hNpos : 0 < N := by simpa using h.posDef.dotProduct_mulVec_pos hx0
  let K : ℝ := ∑ i, ∑ j, |A i j|
  have hσ : ∀ y : B → ℝ, 0 ≤ y → y ⬝ᵥ A *ᵥ y ≤ K * σ y * σ y := fun y hy => by
    have hle : ∀ k, y k ≤ σ y := fun k => by
      simpa [σ] using Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ k)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, K, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc y i * (A i j * y j) = A i j * y i * y j := by ring
      _ ≤ |A i j| * y i * y j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (hy i)) (hy j)
      _ ≤ |A i j| * σ y * σ y := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _)) (hle j) (hy j)
            (mul_nonneg (abs_nonneg _) ((hy i).trans (hle i)))
  obtain ⟨δ, hδ, hlow⟩ : ∃ δ > 0, ∀ m, δ ≤ σ (c^[m] x) := by
    have hKpos : 0 < K := by
      have := hσ x (by simpa using (hx 0).2)
      by_contra hK
      nlinarith [mul_self_nonneg (σ x)]
    refine ⟨min 1 (N / K), lt_min one_pos (div_pos hNpos hKpos), fun m => ?_⟩
    have h1 := hσ _ (hx m).2
    rw [hN] at h1
    rcases le_or_gt 1 (σ (c^[m] x)) with h2 | h2
    · exact (min_le_left _ _).trans h2
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ hKpos]
      have h0 : 0 ≤ σ (c^[m] x) := by
        simpa [σ] using Finset.sum_nonneg fun k _ => (hx m).2 k
      nlinarith
  have hdec : ∀ m : ℕ, ψ (c^[m] x) + m * δ ≤ ψ x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hψ _ (hx m).1
      have := hlow m
      rw [Function.iterate_succ_apply']
      push_cast
      linarith
  obtain ⟨z, hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 h.posDef.isUnit)
    fun k => ψ (Pi.single k 1)
  have hbound : ∀ y, -(z ⬝ᵥ A *ᵥ z + y ⬝ᵥ A *ᵥ y) / 2 ≤ ψ y := fun y => by
    have h1 : ψ y = y ⬝ᵥ A *ᵥ z := by
      conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
      simp [hz, dotProduct, map_smul]
    have hsymm : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [h.symm j i]; ring
    have h2 := h.posDef.posSemidef.dotProduct_mulVec_nonneg (z + y)
    simp only [star_trivial, add_dotProduct, mulVec_add, dotProduct_add, hsymm] at h2
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((ψ x + (z ⬝ᵥ A *ᵥ z + N) / 2) / δ)
  rw [div_lt_iff₀ hδ] at hm
  have := hbound (c^[m] x)
  rw [hN] at this
  linarith [hdec m]

/-- A list of roots, triangular for the Euler form, whose set is the only compatible set with `x`
in the interior of its cone. -/
def HasUniqueDecomposition (A : Matrix B B ℝ) (R : Set (B → ℝ)) (l : List B) (x : B → ℝ) : Prop :=
  ∃ L : List (B → ℝ), L.Nodup ∧ L.Pairwise (fun a b => wordForm A l a b = 0) ∧
    (∃ f, IsDecomposition A R l x L.toFinset f) ∧
      ∀ S f, IsDecomposition A R l x S f → S = L.toFinset

/-- Zero is only the empty combination. -/
theorem IsPositiveSystem.hasUniqueDecomposition_zero (h : IsPositiveSystem A R) :
    HasUniqueDecomposition A R l 0 := by
  refine ⟨[], List.nodup_nil, List.Pairwise.nil,
    ⟨fun _ => 1, ⟨by simp, by simp, by simp, by simp, by simp⟩⟩, fun S f hd => ?_⟩
  rw [List.toFinset_nil, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  have hb0 : b = 0 := by
    funext k
    have := hd.sum_eq
    have hk := congrFun this k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
      mul_nonneg (hd.pos a ha).le (h.nonneg a (hd.mem a ha) k)).1 hk b hb
    exact (mul_eq_zero.1 this).resolve_left (hd.pos b hb).ne'
  simpa [hb0] using h.norm b (hd.mem b hb)

/-- A vector with positive first coefficient: split off the first root and recurse on the
parabolic word. -/
theorem IsPositiveSystem.hasUniqueDecomposition_cons_of_neg (h : IsPositiveSystem A R)
    (hl : (s :: t).Nodup) (hx : IsSupported (s :: t) x) (ha : refl A s x s < 0)
    (ih : HasUniqueDecomposition A R t (Function.update x s 0)) :
    HasUniqueDecomposition A R (s :: t) x := by
  obtain ⟨hst, ht⟩ := List.nodup_cons.1 hl
  set e : B → ℝ := Pi.single s 1 with he
  set y := Function.update x s 0 with hy
  have hxy : refl A s x = y + refl A s x s • e := by
    ext k
    by_cases hk : k = s
    · subst hk; simp [y, e]
    · simp [y, e, hk, refl_apply_of_ne hk]
  obtain ⟨L, hLn, hLp, ⟨f, hd⟩, huniq⟩ := ih
  have hbs : ∀ b ∈ L.toFinset, b s = 0 := fun b hb => hd.supported b hb s hst
  have hne : ∀ b ∈ L.toFinset, b ≠ e := fun b hb hbe => by simpa [hbe, e] using hbs b hb
  have hsup : ∀ b ∈ L.toFinset, IsSupported (s :: t) b := fun b hb =>
    (hd.supported b hb).mono (List.subset_cons_self _ _)
  have hinv : Function.Injective (refl A s) := Function.LeftInverse.injective (h.refl_refl s)
  have hsup' : ∀ b ∈ L.toFinset, IsSupported (s :: t) (refl A s b) := fun b hb =>
    (hsup b hb).map_refl (by simp)
  have hE : ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset,
      wordForm A (s :: t) (refl A s a) (refl A s b) = wordForm A t a b := fun a ha b hb => by
    rw [← h.wordForm_rotate hl (hsup' a ha) (hsup' b hb), h.refl_refl, h.refl_refl,
      wordForm_append_singleton, hbs b hb, mul_zero, add_zero]
  have hhead : ∀ b ∈ L.toFinset, wordForm A (s :: t) e (refl A s b) = 0 := fun b hb => by
    rw [he, h.wordForm_cons_single_left hl (hsup' b hb), h.refl_refl, hbs b hb, neg_zero]
  have hd' := hd.map h hne hsup' hE
  have hnm : e ∉ L.toFinset.image (refl A s) := by
    intro hm
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hm
    have h1 : b = -e := by rw [← h.refl_refl s b, hbe, he, h.refl_single]
    simpa [h1, e] using hbs b hb
  refine ⟨e :: L.map (refl A s), ?_, ?_,
    ⟨fun b => if b = e then -refl A s x s else f (refl A s b), ?_⟩, fun S g hS => ?_⟩
  · rw [List.nodup_cons]
    refine ⟨fun hm => hnm ?_, hLn.map hinv⟩
    simpa using hm
  · refine List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 (hLp.imp_of_mem fun ha hb hab => ?_)⟩
    · simpa using fun b hb => hhead b (by simpa using hb)
    · rw [hE _ (by simpa using ha) _ (by simpa using hb)]
      exact hab
  · rw [List.toFinset_cons, toFinset_map_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [e] using ⟨h.single_mem s, fun b hb => hd'.mem _ (Finset.mem_image_of_mem _
        (List.mem_toFinset.2 hb))⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · intro k hk
        have hks : k ≠ s := fun hks => hk (by simp [hks])
        simp [e, hks]
      · exact hd'.supported b hb
    · intro a ha b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [he, wordForm_cons_single_right hst]
        rcases Finset.mem_insert.1 ha with rfl | ha
        · simp [e]
        · exact h.nonneg _ (hd'.mem a ha) s
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
          exact (hhead c hc).ge
        · exact hd'.compatible a ha b hb
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · simpa using ha
      · rw [if_neg fun hbe => hnm (by rwa [← hbe])]
        exact hd'.pos b hb
    · rw [Finset.sum_insert hnm, Finset.sum_congr rfl fun b hb => by
        rw [if_neg fun hbe => hnm (by rwa [← hbe])], hd'.sum_eq, if_pos rfl,
        eq_sub_of_add_eq hxy.symm, map_sub, map_smul, h.refl_refl, he, h.refl_single]
      module
  · have heS : e ∈ S := by
      by_contra heS
      have : refl A s x s = ∑ b ∈ S, g b * refl A s b s := by
        conv_lhs => rw [← hS.sum_eq]
        simp
      have := Finset.sum_nonneg fun b hb => mul_nonneg (hS.pos b hb).le
        (h.nonneg _ (h.refl_mem s b (hS.mem b hb) fun hbe => heS (he ▸ hbe ▸ hb)) s)
      linarith
    have h0 : ∀ b ∈ S.erase e, refl A s b s = 0 := fun b hb => by
      obtain ⟨hbe, hb⟩ := Finset.mem_erase.1 hb
      have h1 := hS.compatible e heS b hb
      rw [he, h.wordForm_cons_single_left hl (hS.supported b hb)] at h1
      have h2 := h.nonneg _ (h.refl_mem s b (hS.mem b hb) hbe) s
      simp only [Pi.zero_apply] at h2
      linarith
    have hsum : ∑ b ∈ S.erase e, g b • refl A s b = y := by
      have h1 := hxy
      rw [← hS.sum_eq, map_sum, ← Finset.add_sum_erase _ _ heS] at h1
      funext k
      by_cases hk : k = s
      · subst hk
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy, Function.update_self]
        exact Finset.sum_eq_zero fun b hb => by rw [h0 b hb, mul_zero]
      · have := congrFun h1 k
        simpa [e, hk, he, h.refl_single] using this
    have hsupt : ∀ b ∈ S.erase e, IsSupported t (refl A s b) := fun b hb k hk => by
      by_cases hks : k = s
      · exact hks ▸ h0 b hb
      · rw [refl_apply_of_ne hks]
        exact hS.supported b (Finset.erase_subset _ _ hb) k (by simp [hks, hk])
    have := huniq ((S.erase e).image (refl A s)) (fun b => g (refl A s b))
      { mem := Finset.forall_mem_image.2 fun b hb =>
          h.refl_mem s b (hS.mem b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
        supported := Finset.forall_mem_image.2 hsupt
        compatible := by
          simp only [Finset.forall_mem_image]
          intro a ha b hb
          refine (?_ : 0 ≤ wordForm A (t ++ [s]) (refl A s a) (refl A s b)).trans_eq ?_
          · rw [h.wordForm_rotate hl (hS.supported a (Finset.erase_subset _ _ ha))
              (hS.supported b (Finset.erase_subset _ _ hb))]
            exact hS.compatible _ (Finset.erase_subset _ _ ha) _ (Finset.erase_subset _ _ hb)
          · rw [wordForm_append_singleton, hsupt b hb s hst, mul_zero, add_zero]
        pos := Finset.forall_mem_image.2 fun b hb => by
          simpa [h.refl_refl] using hS.pos b (Finset.mem_of_mem_erase hb)
        sum_eq := by
          rw [Finset.sum_image hinv.injOn]
          simpa [h.refl_refl] using hsum }
    rw [List.toFinset_cons, toFinset_map_eq, ← this, Finset.image_image,
      show refl A s ∘ refl A s = id from funext (h.refl_refl s), Finset.image_id,
      Finset.insert_erase heS]

/-- A vector with non-positive first coefficient: rotate the word. -/
theorem IsPositiveSystem.hasUniqueDecomposition_cons_of_nonneg (h : IsPositiveSystem A R)
    (hl : (s :: t).Nodup) (hx0 : 0 ≤ x) (ha : 0 ≤ refl A s x s)
    (ih : HasUniqueDecomposition A R (t ++ [s]) (refl A s x)) :
    HasUniqueDecomposition A R (s :: t) x := by
  obtain ⟨hst, ht⟩ := List.nodup_cons.1 hl
  obtain ⟨L, hLn, hLp, ⟨f, hd⟩, huniq⟩ := ih
  have hsub : t ++ [s] ⊆ s :: t := fun k hk => by simpa [or_comm] using hk
  have hsub' : s :: t ⊆ t ++ [s] := fun k hk => by simpa [or_comm] using hk
  have hinv : Function.Injective (refl A s) := Function.LeftInverse.injective (h.refl_refl s)
  let g : (B → ℝ) →ₗ[ℝ] ℝ := -((LinearMap.proj s).comp (refl A s))
  have hgs : g (Pi.single s 1) = 1 := by simp [g, h.refl_single]
  have hsup : ∀ b ∈ L.toFinset, IsSupported (s :: t) b := fun b hb =>
    (hd.supported b hb).mono hsub
  have hsup' : ∀ b ∈ L.toFinset, IsSupported (s :: t) (refl A s b) := fun b hb =>
    (hsup b hb).map_refl (by simp)
  have hnot : Pi.single s 1 ∉ L.toFinset := by
    refine hd.single_notMem (g := g) (fun b hb hs => ?_) hgs ?_
    · simpa [g, h.wordForm_append_single_right hl (hsup b hb)] using hd.compatible b hb _ hs
    · simpa [g, h.refl_refl] using hx0 s
  have hE : ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset,
      wordForm A (s :: t) (refl A s a) (refl A s b) = wordForm A (t ++ [s]) a b :=
    fun a ha b hb => by
      rw [← h.wordForm_rotate hl (hsup' a ha) (hsup' b hb), h.refl_refl, h.refl_refl]
  have hd' := hd.map h (fun b hb hbe => hnot (hbe ▸ hb)) hsup' hE
  rw [h.refl_refl] at hd'
  refine ⟨L.map (refl A s), hLn.map hinv, List.pairwise_map.2 (hLp.imp_of_mem fun ha hb hab => ?_),
    ⟨fun b => f (refl A s b), by rwa [toFinset_map_eq]⟩, fun S f' hS => ?_⟩
  · rw [hE _ (by simpa using ha) _ (by simpa using hb)]
    exact hab
  · have hnotS : Pi.single s 1 ∉ S := by
      refine hS.single_notMem (g := g) (fun b hb hs => ?_) hgs ?_
      · simpa [g, h.wordForm_cons_single_left hl (hS.supported b hb)] using
          hS.compatible _ hs b hb
      · simpa [g] using ha
    have := huniq _ _ (hS.map h (fun b hb hbe => hnotS (hbe ▸ hb))
      (fun b hb => ((hS.supported b hb).map_refl (by simp)).mono hsub') fun a ha b hb =>
        h.wordForm_rotate hl (hS.supported a ha) (hS.supported b hb))
    rw [toFinset_map_eq, ← this, Finset.image_image,
      show refl A s ∘ refl A s = id from funext (h.refl_refl s), Finset.image_id]

/-- **Compatible decompositions.** A non-negative vector supported in a word of distinct letters
is a positive combination of exactly one compatible set of positive roots, and that set can be
ordered triangularly for the Euler form. -/
theorem IsPositiveSystem.hasUniqueDecomposition (h : IsPositiveSystem A R) (hl : l.Nodup)
    (hx : IsSupported l x) (hx0 : 0 ≤ x) : HasUniqueDecomposition A R l x := by
  induction hn : l.length using Nat.strong_induction_on generalizing l x with
  | _ n ih =>
    by_contra hfail
    have hpass : ∀ (u v : List B) (y : B → ℝ), (u ++ v).length = n → (u ++ v).Nodup →
        IsSupported (u ++ v) y → 0 ≤ y → ¬HasUniqueDecomposition A R (u ++ v) y →
        IsSupported (v ++ u) (reflWord A u y) ∧ 0 ≤ reflWord A u y ∧
          ¬HasUniqueDecomposition A R (v ++ u) (reflWord A u y) := by
      intro u
      induction u with
      | nil => exact fun v y _ _ h1 h2 h3 => by simpa [reflWord] using And.intro h1 ⟨h2, h3⟩
      | cons s u ihu =>
        intro v y hlen hnd hy hy0 hnot
        rw [List.cons_append] at hlen hnd hy hnot
        have ha : 0 ≤ refl A s y s := by
          by_contra ha
          refine hnot (h.hasUniqueDecomposition_cons_of_neg hnd hy (not_le.1 ha)
            (ih _ (by simp at hlen ⊢; omega) (List.nodup_cons.1 hnd).2 ?_ ?_ rfl))
          · intro k hk
            by_cases hks : k = s
            · simp [hks]
            · simp [hks, hy k (by simp_all)]
          · intro k
            by_cases hks : k = s
            · simp [hks]
            · simpa [hks] using hy0 k
        have hsub : s :: (u ++ v) ⊆ u ++ (v ++ [s]) := fun k hk => by
          simp at hk ⊢; tauto
        have := ihu (v ++ [s]) (refl A s y) (by simp at hlen ⊢; omega)
          ((List.perm_append_singleton s (u ++ v)).symm.trans (by simp) |>.nodup_iff.1 hnd)
          ((hy.map_refl (by simp)).mono hsub)
          (fun k => by
            by_cases hks : k = s
            · exact hks ▸ ha
            · rw [refl_apply_of_ne hks]; exact hy0 k)
          (fun hgood => hnot (h.hasUniqueDecomposition_cons_of_nonneg hnd hy0 ha
            (by simpa using hgood)))
        simpa [reflWord] using this
    have hiter : ∀ m : ℕ, IsSupported l ((reflWord A l)^[m] x) ∧ 0 ≤ (reflWord A l)^[m] x ∧
        ¬HasUniqueDecomposition A R l ((reflWord A l)^[m] x) := by
      intro m
      induction m with
      | zero => exact ⟨hx, hx0, hfail⟩
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        simpa using hpass l [] _ (by simpa using hn) (by simpa using hl) (by simpa using ihm.1)
          ihm.2.1 (by simpa using ihm.2.2)
    exact hfail (h.eq_zero_of_iterate_nonneg hl (fun m => ⟨(hiter m).1, (hiter m).2.1⟩) ▸
      h.hasUniqueDecomposition_zero)

end GarsideBaxter.NonCrossing
