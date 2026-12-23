/-
State spaces over the integers as lattices of colour vectors.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# The lattices of colour vectors

The colour vectors of the foams into a web span, over the symmetric polynomials with integer
coefficients, a lattice in the rational functions on the colourings of the web.  It maps onto the
state space over `ℤ`, the pairing being the product with the colour covectors, and is isomorphic
to it when the covectors separate it.  So a matrix between colourings that carries lattice to
lattice gives a linear map of state spaces, and such maps compose and compare as matrices.

* `GlFoam.colourLattice`, `GlFoam.CovectorsSeparate`: the lattice and the separation.
* `GlFoam.classOfVector`: the class of a lattice vector, with `GlFoam.pairingWith_classOfVector`.
* `GlFoam.StateSpace.matrixMap`: the map of a matrix.
* `GlFoam.StateSpace.mem_part_of_pairing`: a class is homogeneous when its pairings are.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

/-- The rational functions on the labellings of the segments of a web by sets of pigments. -/
abbrev ColourFunction (N : ℕ) (Γ : PlaneWeb) : Type :=
  (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ)

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- The span over symmetric polynomials of the colour vectors of the foams into a web. -/
noncomputable def colourLattice (N : ℕ) (Γ : PlaneWeb) :
    Submodule (SymPoly N ℤ) (ColourFunction N Γ) :=
  Submodule.span (SymPoly N ℤ) (Set.range fun F => colourVector N (Γ := Γ) F)

/-- A colour vector lies in the lattice. -/
theorem colourVector_mem_colourLattice (F : FoamBetween PlaneWeb.empty Γ) :
    colourVector N F ∈ colourLattice N Γ :=
  Submodule.subset_span ⟨F, rfl⟩

/-- The colour covectors tell the vectors of the lattice apart. -/
def CovectorsSeparate (N : ℕ) (Γ : PlaneWeb) : Prop :=
  ∀ x ∈ colourLattice N Γ,
    (∀ G : FoamBetween Γ PlaneWeb.empty, x ⬝ᵥ colourCovector N G = 0) → x = 0

/-- The colour vector of a combination of foams into a web. -/
noncomputable def vectorOfCombination (N : ℕ) (Γ : PlaneWeb) :
    (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ) →ₗ[SymPoly N ℤ] ColourFunction N Γ :=
  Finsupp.linearCombination (SymPoly N ℤ) fun F => colourVector N F

/-- The combinations of foams fill the lattice. -/
theorem range_vectorOfCombination :
    LinearMap.range (vectorOfCombination N Γ) = colourLattice N Γ :=
  Finsupp.range_linearCombination _

/-- An integral symmetric value as a rational function. -/
theorem algebraMap_polynomialValue_int (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) :
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        ((F.stack G).toDecoratedFoam.polynomialValue N ℤ) =
      colourVector N F ⬝ᵥ colourCovector N G := by
  show algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.map (Int.castRingHom ℤ) _) = _
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, MvPolynomial.map_id,
    DecoratedFoam.algebraMap_integralValue _ N (isClosed_stack F G), evaluation_stack_eq_sum]
  rfl

/-- The pairing of a combination with a foam is the product of its vector with the covector. -/
theorem algebraMap_pairingWith_mk (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ)
    (G : FoamBetween Γ PlaneWeb.empty) :
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (StateSpace.pairingWith N ℤ G (Submodule.Quotient.mk u)) =
      vectorOfCombination N Γ u ⬝ᵥ colourCovector N G := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hu, hv, add_dotProduct]
  | single F p =>
    rw [show Submodule.Quotient.mk (Finsupp.single F p) = p • StateSpace.foamClass N ℤ F by
        rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, map_mul, StateSpace.pairingWith_foamClass,
      algebraMap_polynomialValue_int, vectorOfCombination, Finsupp.linearCombination_single,
      smul_dotProduct, Algebra.smul_def]

/-- A combination with the vector zero has the class zero. -/
theorem ker_vectorOfCombination_le :
    LinearMap.ker (vectorOfCombination N Γ) ≤
      LinearMap.ker (foamPairing N ℤ Γ) := by
  intro u hu
  rw [← Submodule.Quotient.mk_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) ?_)
  show algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _ = _
  rw [algebraMap_pairingWith_mk, LinearMap.mem_ker.1 hu, zero_dotProduct, ZeroMemClass.coe_zero,
    map_zero]

/-- The class of a vector of the lattice. -/
noncomputable def classOfVector (N : ℕ) (Γ : PlaneWeb) :
    colourLattice N Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ :=
  ((LinearMap.ker (vectorOfCombination N Γ)).liftQ (Submodule.mkQ _)
      (by rw [Submodule.ker_mkQ]; exact ker_vectorOfCombination_le)).comp
    ((LinearMap.quotKerEquivRange (vectorOfCombination N Γ)).trans
      (LinearEquiv.ofEq _ _ range_vectorOfCombination)).symm.toLinearMap

/-- The class of the vector of a combination is that of the combination. -/
theorem classOfVector_vectorOfCombination (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℤ) :
    classOfVector N Γ ⟨vectorOfCombination N Γ u,
      range_vectorOfCombination.le (LinearMap.mem_range_self _ u)⟩ = Submodule.Quotient.mk u := by
  have h : ((LinearMap.quotKerEquivRange (vectorOfCombination N Γ)).trans
      (LinearEquiv.ofEq _ _ range_vectorOfCombination)).symm
        ⟨vectorOfCombination N Γ u,
          range_vectorOfCombination.le (LinearMap.mem_range_self _ u)⟩ =
      Submodule.Quotient.mk u := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [classOfVector, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- The class of the vector of a foam. -/
theorem classOfVector_colourVector (F : FoamBetween PlaneWeb.empty Γ) :
    classOfVector N Γ ⟨colourVector N F, colourVector_mem_colourLattice F⟩ =
      StateSpace.foamClass N ℤ F := by
  refine Eq.trans ?_ (classOfVector_vectorOfCombination (Finsupp.single F 1))
  congr 1
  exact Subtype.ext (by simp [vectorOfCombination])

/-- Every class is that of a vector. -/
theorem classOfVector_surjective : Function.Surjective (classOfVector N Γ) := fun x => by
  induction x using Submodule.Quotient.induction_on with
  | H u => exact ⟨_, classOfVector_vectorOfCombination u⟩

/-- The pairing of a class is the product of its vector with the covector. -/
theorem pairingWith_classOfVector (x : colourLattice N Γ) (G : FoamBetween Γ PlaneWeb.empty) :
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (StateSpace.pairingWith N ℤ G (classOfVector N Γ x)) =
      x.1 ⬝ᵥ colourCovector N G := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨u, rfl⟩ := range_vectorOfCombination.ge hx
  rw [classOfVector_vectorOfCombination, algebraMap_pairingWith_mk]

/-- When the covectors separate, classes are the same as vectors. -/
theorem CovectorsSeparate.classOfVector_injective (h : CovectorsSeparate N Γ) :
    Function.Injective (classOfVector N Γ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Subtype.ext (h x.1 x.2 fun G => ?_)
  rw [← pairingWith_classOfVector, hx, map_zero, map_zero]

/-- The lattice and the state space of a web with separating covectors. -/
noncomputable def CovectorsSeparate.equiv (h : CovectorsSeparate N Γ) :
    colourLattice N Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Γ :=
  LinearEquiv.ofBijective (classOfVector N Γ)
    ⟨h.classOfVector_injective, classOfVector_surjective⟩

/-- The matrix carries the lattice of the first web into that of the second. -/
def CarriesLattice (M : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Γ'.numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))) : Prop :=
  ∀ F : FoamBetween PlaneWeb.empty Γ,
    Matrix.vecMul (colourVector N F) M ∈ colourLattice N Γ'

/-- A matrix that carries lattices carries every vector of the first. -/
theorem CarriesLattice.vecMul_mem {M : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Γ'.numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) {x : ColourFunction N Γ} (hx : x ∈ colourLattice N Γ) :
    Matrix.vecMul x M ∈ colourLattice N Γ' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact hM F
  | zero => rw [Matrix.zero_vecMul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Matrix.smul_vecMul]
    exact Submodule.smul_mem _ a hx

/-- Products of matrices that carry lattices carry lattices. -/
theorem CarriesLattice.mul {M : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Γ'.numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))}
    {M' : Matrix (Fin Γ'.numEdges → Finset (Fin N)) (Fin Γ''.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) (hM' : CarriesLattice M') : CarriesLattice (M * M') := fun F => by
  rw [← Matrix.vecMul_vecMul]
  exact hM'.vecMul_mem (hM F)

/-- The colour matrix of a foam carries lattices. -/
theorem carriesLattice_colourMatrix (W : FoamBetween Γ Γ') :
    CarriesLattice (colourMatrix N W) := fun F => by
  rw [← colourVector_stack]
  exact colourVector_mem_colourLattice _

namespace StateSpace

/-- The map of state spaces of a matrix that carries lattices. -/
noncomputable def matrixMap (h : CovectorsSeparate N Γ)
    (M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ)))
    (hM : CarriesLattice M) : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  ((classOfVector N Γ').comp
    (LinearMap.codRestrict (colourLattice N Γ')
      (((Matrix.vecMulLinear M).restrictScalars (SymPoly N ℤ)).comp (colourLattice N Γ).subtype)
      fun x => hM.vecMul_mem x.2)).comp h.equiv.symm.toLinearMap

/-- The map of a matrix on the class of a vector. -/
theorem matrixMap_classOfVector (h : CovectorsSeparate N Γ)
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) (x : colourLattice N Γ) :
    matrixMap h M hM (classOfVector N Γ x) =
      classOfVector N Γ' ⟨Matrix.vecMul x.1 M, hM.vecMul_mem x.2⟩ := by
  have he : h.equiv.symm (classOfVector N Γ x) = x := h.equiv.symm_apply_apply x
  simp only [matrixMap, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
  rfl

/-- The map of a matrix on the class of a foam. -/
theorem matrixMap_foamClass (h : CovectorsSeparate N Γ)
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) (F : FoamBetween PlaneWeb.empty Γ) :
    matrixMap h M hM (foamClass N ℤ F) =
      classOfVector N Γ' ⟨Matrix.vecMul (colourVector N F) M, hM F⟩ := by
  rw [← classOfVector_colourVector, matrixMap_classOfVector]

/-- The map of the colour matrix of a foam is the map of the foam. -/
theorem matrixMap_colourMatrix (h : CovectorsSeparate N Γ) (W : FoamBetween Γ Γ') :
    matrixMap h (colourMatrix N W) (carriesLattice_colourMatrix W) = foamMap N ℤ W := by
  refine linearMap_ext fun F => ?_
  rw [matrixMap_foamClass, foamMap_foamClass, ← classOfVector_colourVector]
  congr 1
  exact Subtype.ext (colourVector_stack F W).symm

/-- The map of a product is the composite of the maps. -/
theorem matrixMap_mul (h : CovectorsSeparate N Γ) (h' : CovectorsSeparate N Γ')
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    {M' : Matrix (Fin Γ'.numEdges → Finset (Fin N)) (Fin Γ''.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) (hM' : CarriesLattice M') :
    matrixMap h (M * M') (hM.mul hM') = (matrixMap h' M' hM').comp (matrixMap h M hM) := by
  refine linearMap_ext fun F => ?_
  rw [LinearMap.comp_apply, matrixMap_foamClass, matrixMap_foamClass, matrixMap_classOfVector]
  congr 1
  exact Subtype.ext (Matrix.vecMul_vecMul _ _ _).symm

/-- Matrices that agree on the colour vectors have the same map. -/
theorem matrixMap_congr (h : CovectorsSeparate N Γ)
    {M M' : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) (hM' : CarriesLattice M')
    (e : ∀ F : FoamBetween PlaneWeb.empty Γ,
      Matrix.vecMul (colourVector N F) M = Matrix.vecMul (colourVector N F) M') :
    matrixMap h M hM = matrixMap h M' hM' := by
  refine linearMap_ext fun F => ?_
  rw [matrixMap_foamClass, matrixMap_foamClass]
  congr 1
  exact Subtype.ext (e F)

/-- A class whose pairings with the foams with homogeneous decorations all have the degree that
a class of degree `j` gives has degree `j`. -/
theorem mem_part_of_pairing {j : ℤ} {x : StateSpace N ℤ Γ}
    (h : ∀ G : FoamBetween Γ PlaneWeb.empty, G.toDecoratedFoam.IsHomogeneous →
      IsSymDegree (pairingWith N ℤ G x) (j + G.toDecoratedFoam.degree N)) :
    x ∈ part N ℤ Γ j := by
  classical
  have hx : x ∈ ⨆ i, part N ℤ Γ i := by rw [iSup_part]; exact Submodule.mem_top
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
  suffices h0 : ∀ i, i ≠ j → y i = 0 by
    rw [Finsupp.sum, Finset.sum_eq_single j (fun i _ hi => h0 i hi)
      (fun hj => Finsupp.notMem_support_iff.1 hj)]
    exact hy j
  intro i hi
  refine eq_zero_of_pairingWith_homogeneous N ℤ fun G hG => Subtype.ext ?_
  ext s
  by_contra hs
  rw [ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at hs
  have h₁ := two_mul_degree_eq_of_mem_part N ℤ (hy i) G hG hs
  refine hi ?_
  have h₂ := h G hG s (MvPolynomial.mem_support_iff.2 fun h0 => hs ?_)
  · omega
  rw [Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum] at h0
  rw [Finset.sum_eq_single i] at h0
  · exact h0
  · intro l _ hl
    by_contra hne
    have h₃ := two_mul_degree_eq_of_mem_part N ℤ (hy l) G hG hne
    exact hl (by omega)
  · intro hni
    simp [Finsupp.notMem_support_iff.1 hni]

/-- The map of a matrix shifts the degree by `d` when the products with homogeneous vectors and
covectors do. -/
theorem matrixMap_mem_part (h : CovectorsSeparate N Γ)
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : CarriesLattice M) {d : ℤ}
    (hdeg : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty),
      F.toDecoratedFoam.IsHomogeneous → G.toDecoratedFoam.IsHomogeneous →
      ∃ p : SymPoly N ℤ,
        algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
            Matrix.vecMul (colourVector N F) M ⬝ᵥ colourCovector N G ∧
          IsSymDegree p (F.toDecoratedFoam.degree N + d + G.toDecoratedFoam.degree N))
    {j : ℤ} {x : StateSpace N ℤ Γ} (hx : x ∈ part N ℤ Γ j) :
    matrixMap h M hM x ∈ part N ℤ Γ' (j + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, show 2 * (n : ℤ) + F.toDecoratedFoam.degree N + d =
      F.toDecoratedFoam.degree N + d + 2 * n by ring]
    refine smul_mem_part N ℤ hp (mem_part_of_pairing fun G hG => ?_)
    obtain ⟨q, hq, hdq⟩ := hdeg F G hF hG
    convert hdq using 1
    refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) ?_)
    show algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) _ =
      algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) q
    rw [matrixMap_foamClass, pairingWith_classOfVector, hq]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

end StateSpace

end GlFoam
