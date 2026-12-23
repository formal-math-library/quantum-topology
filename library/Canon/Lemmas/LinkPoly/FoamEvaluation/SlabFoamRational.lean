/-
Integral colour matrices as matrices over rational functions with rational coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorRows
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalCoefficients
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesFillable

/-!
# Colour matrices over the rationals

A matrix on labellings that pairs the colour vectors and covectors of homogeneous foams to
integral symmetric polynomials of their degrees plus `d` gives, on colourings and with rational
coefficients, a matrix of degree `d`.  In particular the colour matrix of a slab foam of weight
degree `d` between webs with dual families does.

* `GlFoam.rationalMatrix`: the matrix on colourings over the rationals.
* `GlFoam.isMatrixOfDegree_rationalMatrix`: its degree.
* `GlFoam.SlabFoam.isMatrixOfDegree_colourMatrix`: colour matrices of slab foams.
* `GlFoam.SlabFoam.colourMatrix_mul_gauge`: a colour matrix from the weights against gauges.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- An integral matrix on labellings, over the colourings and with rational coefficients. -/
noncomputable def rationalMatrix
    (M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))) :
    Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ)) :=
  fun γ γ' => ratFunMap N ℚ (M γ.1 γ'.1)

/-- The rational functions of an integral symmetric polynomial. -/
theorem symPolyMap_symPolyRat (p : SymPoly N ℤ) :
    symPolyMap N (symPolyRat N p) =
      ratFunMap N ℚ (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p) := by
  rw [IsScalarTower.algebraMap_apply (SymPoly N ℤ) (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) p, ratFunMap, IsLocalization.map_eq]
  rfl

/-- Rational coefficients keep degrees. -/
theorem IsSymDegree.symPolyRat {p : SymPoly N ℤ} {m : ℤ} (hp : IsSymDegree p m) :
    IsSymDegree (GlFoam.symPolyRat N p) m :=
  fun s hs => hp s (MvPolynomial.support_map_subset _ _ hs)

/-- Colour vectors and covectors pair through colourings alone, whatever the matrix. -/
theorem vecMul_rationalMatrix_dotProduct
    (M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ)))
    (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty) :
    Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => ratFunMap N ℚ (colourVector N F γ.1))
        (rationalMatrix M) ⬝ᵥ
        (fun γ' : {γ // γ ∈ Γ'.colourings N} => ratFunMap N ℚ (colourCovector N G γ'.1)) =
      ratFunMap N ℚ
        (Matrix.vecMul (colourVector N F) M ⬝ᵥ colourCovector N G) := by
  simp only [dotProduct, Matrix.vecMul, rationalMatrix, map_sum, map_mul]
  rw [sum_labelling_eq_sum_colourings (Γ := Γ')]
  · refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [sum_labelling_eq_sum_colourings (Γ := Γ)]
    intro γ hγ
    rw [colourVector_eq_zero F fun h => hγ h.isColouring, map_zero, zero_mul]
  · intro γ' hγ'
    rw [colourCovector_eq_zero G fun h => hγ' h.isColouring, map_zero, mul_zero]

/-- **The degree.**  A matrix that pairs homogeneous colour vectors and covectors to integral
symmetric polynomials of their degrees plus `d` has degree `d` over the rationals. -/
theorem isMatrixOfDegree_rationalMatrix
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))} {d : ℤ}
    (hM : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty),
      F.toDecoratedFoam.IsHomogeneous → G.toDecoratedFoam.IsHomogeneous →
        ∃ p : SymPoly N ℤ,
          algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
              Matrix.vecMul (colourVector N F) M ⬝ᵥ colourCovector N G ∧
            IsSymDegree p (F.toDecoratedFoam.degree N + d + G.toDecoratedFoam.degree N)) :
    IsMatrixOfDegree d (rationalMatrix M) := by
  intro j u hu e v hv
  refine foamSpanPart_induction (P := fun u => ∃ p, IsSymDegree p (j + d + e) ∧
    symPolyMap N p = Matrix.vecMul (colourRow N u) (rationalMatrix M) ⬝ᵥ colourColumn N v)
    ⟨0, .zero _, by rw [colourRow_zero, Matrix.zero_vecMul, zero_dotProduct, map_zero]⟩
    ?_ ?_ hu
  · rintro x y ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
    exact ⟨p + q, hp.add hq, by
      rw [map_add, ep, eq, colourRow_add, Matrix.add_vecMul, add_dotProduct]⟩
  intro a n F ha hF hd
  refine foamSpanPart_induction (P := fun v => ∃ p, IsSymDegree p (j + d + e) ∧
    symPolyMap N p = Matrix.vecMul (colourRow N (Finsupp.single F a)) (rationalMatrix M) ⬝ᵥ
      colourColumn N v)
    ⟨0, .zero _, by rw [colourColumn_zero, dotProduct_zero, map_zero]⟩ ?_ ?_ hv
  · rintro x y ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
    exact ⟨p + q, hp.add hq, by rw [map_add, ep, eq, colourColumn_add, dotProduct_add]⟩
  intro b m G hb hG he
  obtain ⟨p, ep, hp⟩ := hM F G hF hG
  refine ⟨a * b * symPolyRat N p, ?_, ?_⟩
  · have := ((IsSymDegree.of_isHomogeneous ha).mul (IsSymDegree.of_isHomogeneous hb)).mul
      hp.symPolyRat
    rwa [show 2 * (n : ℤ) + 2 * (m : ℤ) +
      (F.toDecoratedFoam.degree N + d + G.toDecoratedFoam.degree N) = j + d + e by
        rw [← hd, ← he]; ring] at this
  · rw [map_mul, map_mul, symPolyMap_symPolyRat, ep, ← vecMul_rationalMatrix_dotProduct,
      colourRow_single, colourColumn_single]
    simp only [dotProduct, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => by ring

/-- **The colour matrix of a slab foam** of weight degree `d` between webs with dual families has
degree `d` over the rationals. -/
theorem SlabFoam.isMatrixOfDegree_colourMatrix {W : SlabFoam Γ Γ'} {d : ℤ}
    (hW : SlabFoam.HasWeightDegree N W d) (h : HasDualFamilies N Γ) (h' : HasDualFamilies N Γ') :
    IsMatrixOfDegree d (rationalMatrix (SlabFoam.colourMatrix N W)) :=
  isMatrixOfDegree_rationalMatrix fun F G hF hG =>
    SlabFoam.exists_isSymDegree hW F G hF hG (fun _ => h.isFillable) fun _ => h'.isFillable

/-- If transfer weights times a gauge below are a gauge above times weights `w`, so are the
entries of the colour matrix. -/
theorem SlabFoam.colourMatrix_mul_gauge (W : SlabFoam Γ Γ')
    (g : (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ))
    (g' : (Fin Γ'.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ))
    (w : Colouring N W.toFoam → FractionRing (MvPolynomial (Fin N) ℤ))
    {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hw : ∀ y, W.bottomPigments y = γ → W.topPigments y = γ' →
      SlabFoam.transferWeight W y * g γ = g' γ' * w y) :
    g γ * SlabFoam.colourMatrix N W γ γ' =
      g' γ' * ∑ y ∈ Finset.univ.filter (fun y : Colouring N W.toFoam =>
        W.bottomPigments y = γ ∧ W.topPigments y = γ'),
          algebraMap (MvPolynomial (Fin N) ℤ) _ (W.numerator y) * w y := by
  rw [SlabFoam.colourMatrix, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨h₀, h₁⟩ := (Finset.mem_filter.1 hy).2
  rw [mul_left_comm, mul_comm (g γ), hw y h₀ h₁, mul_left_comm]

end GlFoam
