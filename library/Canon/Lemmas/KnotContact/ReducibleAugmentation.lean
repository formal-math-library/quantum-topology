/-
The augmentations of a knot braid from its reducible representations.
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.KnotContact.Burau

/-!
# The line `λ = 1` of the augmentation variety

At the cords for which all entries of the matrix `A` are `1 - μ` the matrices of a braid are
Burau's, whose rows sum to one, up to the weights of the strands. The product of the weights is a
power of `μ` with the exponent sum, so for a braid closing to a knot the point `λ = U = V = 1` is
augmentable for every `μ`.

* `KnotContact.isAugmentablePoint_reducible`.
-/

noncomputable section

namespace KnotContact

open NgDGA Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The rows of Burau's matrix of a letter sum to one. -/
theorem sum_burauLetter (t : K) (g : Fin (n - 1) × Bool) (i : Fin n) :
    ∑ j, burauLetter t g i j = 1 := by
  obtain ⟨k, b⟩ := g
  have hne : (letterFst k : Fin n) ≠ letterSnd k := by
    simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]
    omega
  by_cases h : i = letterFst k ∨ i = letterSnd k
  · rw [Fintype.sum_eq_add _ _ hne fun j hj => by
      rcases h with rfl | rfl <;> cases b <;>
        simp [burauLetter, blockMatrix, hj.1, hj.2, hj.1.symm, hj.2.symm, hne, hne.symm]]
    rcases h with rfl | rfl <;> cases b <;> simp [burauLetter, blockMatrix, hne, hne.symm]
  · rw [not_or] at h
    rw [Fintype.sum_eq_single i fun j hj => by
      cases b <;> simp [burauLetter, blockMatrix, h.1, h.2, hj.symm]]
    cases b <;> simp [burauLetter, blockMatrix, h.1, h.2]

/-- The rows of a product of Burau's matrices sum to one. -/
theorem sum_prod_burauLetter (t : K) (l : List (Fin (n - 1) × Bool)) (i : Fin n) :
    ∑ j, (l.map (burauLetter t)).prod i j = 1 := by
  induction l generalizing i with
  | nil => simp [Matrix.one_apply]
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, ih, sum_burauLetter]

/-- The product of the weights after a word drops by the power of `μ` with the exponent sum. -/
theorem prod_wordWeights (μ : Kˣ) (v : Fin n → Kˣ) (w : List (Fin (n - 1) × Bool)) :
    ∏ i, wordWeights μ v w i = (∏ i, v i) *
      μ ^ (-Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) := by
  induction w generalizing v with
  | nil => simp [wordWeights, ← FreeGroup.one_eq_mk]
  | cons g w ih =>
    rw [wordWeights, ih, Braid.BraidGroup.toAdd_exponentSum_mk,
      Braid.BraidGroup.toAdd_exponentSum_mk]
    obtain ⟨k, b⟩ := g
    have hne : (letterFst k : Fin n) ≠ letterSnd k := by
      simp only [letterFst, letterSnd, Fin.ext_iff, ne_eq]
      omega
    have hprod : ∏ i, letterWeights μ v (k, b) i = (∏ i, v i) * if b then μ⁻¹ else μ := by
      rw [← Equiv.prod_comp (Equiv.swap (letterFst k) (letterSnd k)) v]
      let at' : Fin n := if b then letterFst k else letterSnd k
      have e : ∀ i, letterWeights μ v (k, b) i = v (Equiv.swap (letterFst k) (letterSnd k) i) *
          if i = at' then (if b then μ⁻¹ else μ) else 1 := by
        intro i
        rcases eq_or_ne i (letterFst k) with rfl | h₁ <;>
          (try rcases eq_or_ne i (letterSnd k) with rfl | h₂) <;> cases b <;>
          simp [letterWeights, at', hne.symm, Equiv.swap_apply_of_ne_of_ne, *]
      simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [hprod]
    cases b <;> simp [zpow_add, zpow_sub, mul_assoc, mul_comm, mul_left_comm]

/-- For a braid closing to a knot the point `λ = U = V = 1` is augmentable for every `μ`. -/
theorem isAugmentablePoint_reducible (μ : Kˣ) {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) :
    IsAugmentablePoint 1 μ 1 1 (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  obtain ⟨hn, hcyc⟩ := hw
  obtain ⟨h₁, h₂, h₃⟩ := matrices_burau_word μ (fun _ : Fin n => 1) w
  set u := wordWeights μ (fun _ : Fin n => (1 : Kˣ)) w
  set β := Braid.BraidGroup.mk n (FreeGroup.mk w)
  have hprod : ∏ i, (u i)⁻¹ = ∏ i, longitudeScale 1 μ 1 1 β i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.prod_inv_distrib, prod_wordWeights]
    simp [longitudeScale, β, zpow_neg]
  refine Augmentable.of_prod_eq hcyc hprod ⟨burauPoint (μ : K) fun _ => 1, ?_⟩
  rw [braidTwist_mk]
  set ε := burauPoint (μ : K) fun _ : Fin n => (1 : Kˣ)
  have hw' : (augWeight (μ : K) ((1 : Kˣ) : K) ((1 : Kˣ) : K) n).mA.map ε =
      Matrix.of fun _ _ => 1 - (μ : K) := by
    ext i j
    have hμ := μ.ne_zero
    by_cases h : i = j
    · simp [Weight.mA, weighted, augWeight, h]
    · by_cases h' : i < j <;> simp [Weight.mA, weighted, augWeight, ε, burauPoint, h, h'] <;>
        field_simp
  have hw'' : (augWeight (μ : K) ((1 : Kˣ) : K) ((1 : Kˣ) : K) n).mH.map ε =
      Matrix.of fun _ _ => 1 - (μ : K) := by
    rw [← hw']
    simp [Weight.mA, Weight.mH, augWeight]
  have hS : ∀ (f : Fin n → K) (ψ : CordAlg K (Fin n) →ₐ[K] CordAlg K (Fin n)),
      ((Matrix.diagonal fun i => algebraMap K (CordAlg K (Fin n)) (f i)).map ψ).map ε =
        Matrix.diagonal f := fun f ψ => by
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · refine FreeAlgebra.hom_ext (funext fun p => ?_)
    have h := DFunLike.congr_fun h₁ (FreeAlgebra.ι K p)
    simp only [AlgHom.comp_apply] at h
    simp [scaleTwist, h]
    simp [ε, burauPoint]
    have := (u p.1.1).ne_zero
    have := (u p.1.2).ne_zero
    split_ifs <;> field_simp
  · rw [hw', hw'']
    simp only [Twist.mul_L, scaleTwist, Matrix.map_mul, hS, h₂, inv_one, Units.val_one,
      Matrix.diagonal_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
      Units.inv_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, sum_prod_burauLetter, one_mul]
  · rw [hw', hw'']
    simp only [Twist.mul_R', scaleTwist, Matrix.map_mul, hS, h₃, inv_inv, Units.val_one,
      Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
      Units.inv_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← Finset.mul_sum,
      sum_prod_burauLetter, mul_one]

end KnotContact
