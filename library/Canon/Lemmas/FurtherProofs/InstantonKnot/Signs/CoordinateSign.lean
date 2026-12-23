/-
The signs of the coordinates of Euclidean spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations

/-!
# The signs of coordinates

The signs of operators with conditions belong to a chosen basis of the conditions.  If the
conditions are coordinates, this basis is compared with the standard one.

## Main definitions

* `FurtherProofs.InstantonKnot.standardBasis k`: the coordinates as conditions.
* `FurtherProofs.InstantonKnot.coordinateSign k`: the sign of the standard basis of the space of
  dimension `k`.

## Main results

* `FurtherProofs.InstantonKnot.basisSign_mul_productSign`: the signs of sums of spaces.
* `FurtherProofs.InstantonKnot.basisSign_sumCoordinates`: the signs for sums of dimensions.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n m : ℕ}

/-- The endomorphism which carries the chosen basis to the basis `b`. -/
private def toBasis (b : Basis (Fin n) ℝ V) : V ≃ₗ[ℝ] V :=
  (finBasis ℝ V).equiv b (finCongr ((finrank_eq_card_basis b).trans (Fintype.card_fin n)))

omit [FiniteDimensional ℝ V] in
/-- The determinant of an endomorphism in a basis. -/
private theorem sign_det_eq (b : Basis (Fin n) ℝ V) (T : V →ₗ[ℝ] V) {v : Fin n → V}
    (h : ∀ i, v i = T (b i)) : (SignType.sign (b.det v) : ℤ) = SignType.sign (LinearMap.det T) := by
  have h1 := b.det_comp T b
  rw [b.det_self, mul_one] at h1
  rw [← h1, funext h]
  rfl

private theorem frameSign_eq (b : Basis (Fin n) ℝ V) :
    frameSign b = SignType.sign (LinearMap.det (toBasis b).toLinearMap) :=
  sign_det_eq _ _ fun i => by simp [toBasis]

/-- **The signs of sums of spaces.** -/
theorem basisSign_mul_productSign {b : Basis (Fin n) ℝ V} {c : Basis (Fin m) ℝ W}
    {d : Basis (Fin (n + m)) ℝ X} (f : (V × W) ≃L[ℝ] X)
    (h₁ : ∀ i, f (b i, 0) = d (Fin.castAdd m i)) (h₂ : ∀ i, f (0, c i) = d (Fin.natAdd n i)) :
    basisSign f * productSign V W = frameSign d * (frameSign b * frameSign c) := by
  let A := (finBasis ℝ X).equiv ((finBasis ℝ (V × W)).map f.toLinearEquiv)
    (finCongr f.finrank_eq.symm)
  let B := (finBasis ℝ (V × W)).equiv ((finBasis ℝ V).prod (finBasis ℝ W))
    (finSumFinEquiv.trans (finCongr (finrank_prod (R := ℝ) (M := V) (M' := W)).symm)).symm
  have hA : basisSign f = SignType.sign (LinearMap.det A.toLinearMap) :=
    sign_det_eq (finBasis ℝ X) A.toLinearMap fun i =>
      (Basis.reindex_apply _ _ _).trans (Basis.equiv_apply _ _ _ _).symm
  have hB : productSign V W = SignType.sign (LinearMap.det B.toLinearMap) :=
    sign_det_eq (finBasis ℝ (V × W)) B.toLinearMap fun i =>
      (Basis.reindex_apply _ _ _).trans (Basis.equiv_apply _ _ _ _).symm
  have h3 : (toBasis d).toLinearMap =
      (f.toLinearEquiv.toLinearMap ∘ₗ (((toBasis b).toLinearMap.prodMap (toBasis c).toLinearMap) ∘ₗ
        B.toLinearMap) ∘ₗ f.toLinearEquiv.symm.toLinearMap) ∘ₗ A.toLinearMap := by
    refine (finBasis ℝ X).ext fun i => ?_
    have hn := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
    have hm := (finrank_eq_card_basis c).trans (Fintype.card_fin m)
    have hX := (finrank_eq_card_basis d).trans (Fintype.card_fin (n + m))
    subst hn hm
    obtain ⟨i, rfl⟩ := (finCongr hX).symm.surjective i
    induction i using Fin.addCases with
    | left i => simp [toBasis, A, B, ← h₁]
    | right i => simp [toBasis, A, B, ← h₂]
  have h4 := congrArg LinearMap.det h3
  rw [LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_comp, LinearMap.det_prodMap] at h4
  have h5 := congrArg (fun x : ℝ => (SignType.sign x : ℤ)) h4
  simp only [sign_mul, SignType.coe_mul] at h5
  have h6 := frameSign_mul_self b
  have h7 := frameSign_mul_self c
  rw [hA, hB, frameSign_eq d, h5]
  rw [frameSign_eq] at h6 h7
  rw [frameSign_eq, frameSign_eq]
  generalize (SignType.sign (LinearMap.det (toBasis b).toLinearMap) : ℤ) = x at *
  generalize (SignType.sign (LinearMap.det (toBasis c).toLinearMap) : ℤ) = y at *
  generalize (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) = u
  generalize (SignType.sign (LinearMap.det B.toLinearMap) : ℤ) = v
  linear_combination (-(u * v * y * y)) * h6 - u * v * h7

/-- The coordinates as conditions. -/
def standardBasis (k : ℕ) : Basis (Fin k) ℝ (Unit × EuclideanSpace ℝ (Fin k)) :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.map
    (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin k)) Unit).symm.toLinearEquiv

theorem standardBasis_apply (k : ℕ) (i : Fin k) :
    standardBasis k i = ((), EuclideanSpace.single i 1) := by
  simp [standardBasis]

/-- The sign of the standard basis of the space of dimension `k` in the basis which is used for the
signs of conditions. -/
def coordinateSign (k : ℕ) : ℤ := frameSign (standardBasis k)

theorem coordinateSign_mul_self (k : ℕ) : coordinateSign k * coordinateSign k = 1 :=
  frameSign_mul_self _

/-- The first coordinate vectors of a sum of spaces. -/
theorem finAddEquivProd_single_castAdd {k j : ℕ} (i : Fin k) :
    EuclideanSpace.finAddEquivProd (EuclideanSpace.single (Fin.castAdd j i) (1 : ℝ)) =
      (EuclideanSpace.single i 1, 0) := by
  refine Prod.ext ?_ ?_ <;> ext m
  · show EuclideanSpace.single (Fin.castAdd j i) (1 : ℝ) (Fin.castAdd j m) =
      EuclideanSpace.single i 1 m
    simp
  · show EuclideanSpace.single (Fin.castAdd j i) (1 : ℝ) (Fin.natAdd k m) = 0
    simp [Fin.ext_iff]
    omega

/-- The last coordinate vectors of a sum of spaces. -/
theorem finAddEquivProd_single_natAdd {k j : ℕ} (i : Fin j) :
    EuclideanSpace.finAddEquivProd (EuclideanSpace.single (Fin.natAdd k i) (1 : ℝ)) =
      (0, EuclideanSpace.single i 1) := by
  refine Prod.ext ?_ ?_ <;> ext m
  · show EuclideanSpace.single (Fin.natAdd k i) (1 : ℝ) (Fin.castAdd j m) = 0
    simp [Fin.ext_iff]
    omega
  · show EuclideanSpace.single (Fin.natAdd k i) (1 : ℝ) (Fin.natAdd k m) =
      EuclideanSpace.single i 1 m
    simp

/-- Pairs of coordinates as coordinates. -/
def sumCoordinates (k j : ℕ) : ((Unit × EuclideanSpace ℝ (Fin k)) ×
    (Unit × EuclideanSpace ℝ (Fin j))) ≃L[ℝ] Unit × EuclideanSpace ℝ (Fin (k + j)) :=
  ((ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin k)) Unit).prodCongr
    (.uniqueProd ℝ (EuclideanSpace ℝ (Fin j)) Unit)).trans
      (EuclideanSpace.finAddEquivProd.symm.trans
        (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin (k + j))) Unit).symm)

/-- **The signs for sums of dimensions.** -/
theorem basisSign_sumCoordinates (k j : ℕ) : basisSign (sumCoordinates k j) *
    productSign (Unit × EuclideanSpace ℝ (Fin k)) (Unit × EuclideanSpace ℝ (Fin j)) =
      coordinateSign (k + j) * (coordinateSign k * coordinateSign j) := by
  refine basisSign_mul_productSign _ (fun i => ?_) fun i => ?_ <;>
    rw [standardBasis_apply, standardBasis_apply] <;>
    refine Prod.ext rfl ((ContinuousLinearEquiv.symm_apply_eq _).2 ?_)
  · exact (finAddEquivProd_single_castAdd i).symm
  · exact (finAddEquivProd_single_natAdd i).symm

end FurtherProofs.InstantonKnot
