import Canon.Lemmas.FurtherTheory.DefectTQFT.TYThreeBlocks
import Canon.Lemmas.FurtherTheory.DefectTQFT.StateValues

/-!
# Weights of points for a Tambara–Yamagami category

## Main results

* `FurtherTheory.TYThree.weight_one_faces`: the weight of a positive point is `exp(2πi/3) / √3`.
* `FurtherTheory.TYThree.weight_neg_one_faces`: that of a negative point is `exp(-2πi/3) / √3`.
-/

open CategoryTheory MonoidalCategory StateSum DefectTQFT
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.PointWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}

/-- The morphisms dual to a basis give the basis vectors. -/
theorem homVec_isTraceDual {a b c : Fin N} {δ} (hδ : IsTraceDual (k := k) (basis k S a b c) δ) (i) :
    homVec (k := k) (δ i) = Pi.single ⟨(a, b, c), i⟩ 1 := by
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · exact (congrArg _ ((hδ j i).trans (if_neg hj))).trans (Pi.single_zero _)
  · exact congrArg _ ((hδ i i).trans (if_pos rfl))

end FurtherTheory.PointWeights

namespace FurtherTheory.TYThree

open StateValues

variable (i : Fin (Module.finrank ℂ (simple 3 ⟶ simple 1 ⊗ simple 3)))
  (j : Fin (Module.finrank ℂ (simple 3 ⟶ simple 3 ⊗ simple 1)))

/-- The colours of the four faces of a tetrahedron with two edges of one colour `g` and four of the
colour `m`. -/
def faces : Fin 4 → TriangleColour ℂ simple :=
  ![⟨(1, 3, 3), i⟩, ⟨(1, 3, 3), i⟩, ⟨(3, 3, 1), j⟩, ⟨(3, 3, 1), j⟩]

/-- **A value.**  The weight of a positive point. -/
theorem weight_one_faces : sphericalPointWeight simple isSimpleObject_simple 1 (faces i j) =
    Complex.exp (2 * Real.pi * Complex.I / 3) / (√3 : ℝ) := by
  obtain ⟨δ, hδ⟩ := exists_isTraceDual TYThree.isNonDegenerate (PointWeights.basis ℂ simple 1 3 3)
  obtain ⟨δ', hδ'⟩ := exists_isTraceDual TYThree.isNonDegenerate
    (PointWeights.basis ℂ simple 3 3 1)
  have h := sum_weight_one_homVec (hS := isSimpleObject_simple) TYThree.isNonDegenerate
    (fun _ _ => eq_of_iso) (δ i) (δ' j) (ι := Unit) (fun _ => 3)
    (fun _ => Complex.exp (2 * Real.pi * Complex.I / 3) • δ i) (fun _ => δ' j)
    (by rw [hom_tree_eq_exp]; simp)
    (LinearMap.proj ⟨(1, 3, 3), i⟩) (LinearMap.proj ⟨(3, 3, 1), j⟩)
  simp only [homVec_smul, homVec_isTraceDual hδ, homVec_isTraceDual hδ', Finset.univ_unique,
    Finset.sum_singleton, map_smul, scalarDim_simple, LinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h
  exact (sum_mul_single _ (faces i j)).symm.trans (h.trans (mul_comm _ _))

/-- **A value.**  The weight of a negative point. -/
theorem weight_neg_one_faces :
    sphericalPointWeight simple isSimpleObject_simple (-1) (faces i j) =
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) / (√3 : ℝ) := by
  obtain ⟨δ, hδ⟩ := exists_isTraceDual TYThree.isNonDegenerate (PointWeights.basis ℂ simple 1 3 3)
  obtain ⟨δ', hδ'⟩ := exists_isTraceDual TYThree.isNonDegenerate
    (PointWeights.basis ℂ simple 3 3 1)
  have h := sum_weight_neg_one_homVec (hS := isSimpleObject_simple) TYThree.isNonDegenerate
    (fun _ _ => eq_of_iso) (δ' j) (δ i) (ι := Unit) (fun _ => 3) (fun _ => δ' j)
    (fun _ => Complex.exp (-(2 * Real.pi * Complex.I / 3)) • δ i)
    (by rw [inv_tree_eq_exp]; simp)
    (LinearMap.proj ⟨(1, 3, 3), i⟩) (LinearMap.proj ⟨(3, 3, 1), j⟩)
  simp only [homVec_smul, homVec_isTraceDual hδ, homVec_isTraceDual hδ', Finset.univ_unique,
    Finset.sum_singleton, map_smul, scalarDim_simple, LinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h
  refine (sum_mul_single _ (faces i j)).symm.trans (Eq.trans ?_ (h.trans (mul_comm _ _)))
  have hs (t t' : TriangleColour ℂ simple) : (Pi.single t 1 : TriangleColour ℂ simple → ℂ) t' =
      (Pi.single t' 1 : TriangleColour ℂ simple → ℂ) t := by
    classical
    simp only [Pi.single_apply, eq_comm]
  exact Finset.sum_congr rfl fun s _ => congrArg _ (congrArg₂ _
    (congrArg₂ _ (hs _ _) (hs _ _)) (congrArg₂ _ (hs _ _) (hs _ _)))

/-- The basis vectors of these faces are the vectors of morphisms. -/
theorem exists_homVec_eq_single : ∃ i j, ∃ (l : simple 1 ⊗ simple 3 ⟶ simple 3)
    (m : simple 3 ⊗ simple 1 ⟶ simple 3), homVec (k := ℂ) l = Pi.single (faces i j 1) 1 ∧
      homVec (k := ℂ) m = Pi.single (faces i j 3) 1 := by
  obtain ⟨i⟩ := nonempty_index channels (s := label 1) (t := label 3) (u := label 3) (by decide)
  obtain ⟨j⟩ := nonempty_index channels (s := label 3) (t := label 1) (u := label 3) (by decide)
  obtain ⟨δ, hδ⟩ := exists_isTraceDual TYThree.isNonDegenerate (PointWeights.basis ℂ simple 1 3 3)
  obtain ⟨δ', hδ'⟩ := exists_isTraceDual TYThree.isNonDegenerate
    (PointWeights.basis ℂ simple 3 3 1)
  exact ⟨i, j, δ i, δ' j, homVec_isTraceDual hδ i, homVec_isTraceDual hδ' j⟩

/-- There are square roots of the dimensions and of the inverse of the dimension of the category. -/
theorem exists_roots : ∃ (ψ : Fin 4 → ℂˣ) (φ : ℂˣ),
    (∀ i, (ψ i : ℂ) ^ 2 = ![1, 1, 1, ((√3 : ℝ) : ℂ)] i) ∧ (φ : ℂ) ^ 2 = 1 / 6 := by
  have hr (z : ℂ) (hz : z ≠ 0) : ∃ w : ℂˣ, (w : ℂ) ^ 2 = z := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    exact ⟨Units.mk0 w fun e => hz (by rw [← hw, e, zero_pow two_ne_zero]), hw⟩
  choose ψ hψ using fun i => hr (![1, 1, 1, ((√3 : ℝ) : ℂ)] i) (by fin_cases i <;> simp)
  obtain ⟨φ, hφ⟩ := hr (1 / 6) (by norm_num)
  exact ⟨ψ, φ, hψ, hφ⟩

/-- The weights of the regions and surfaces around a point with these faces make `1/12`. -/
theorem pow_four_mul {ψ : Fin 4 → ℂˣ} {φ : ℂˣ}
    (hψ : ∀ i, (ψ i : ℂ) ^ 2 = ![1, 1, 1, ((√3 : ℝ) : ℂ)] i) (hφ : (φ : ℂ) ^ 2 = 1 / 6) :
    (φ : ℂ) ^ 4 * (ψ 1 ^ 2 * ψ 3 ^ 4) = 1 / 12 := by
  have h1 : (ψ 1 : ℂ) ^ 2 = 1 := hψ 1
  have h3 : (ψ 3 : ℂ) ^ 2 = (√3 : ℝ) := hψ 3
  have h : (φ : ℂ) ^ 4 * (ψ 1 ^ 2 * ψ 3 ^ 4) = ((φ : ℂ) ^ 2) ^ 2 * (ψ 1 ^ 2 * (ψ 3 ^ 2) ^ 2) := by
    ring
  rw [h, hφ, h1, h3, sqrt_three_sq]
  norm_num

end FurtherTheory.TYThree
