/-
The Khovanov chains of a link diagram under a change of the ring of coefficients.
-/
import Canon.Khovanov.KhovanovComplex
import Canon.Lemmas.Homology.MatrixComplexBaseChange
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Khovanov homology with coefficients in a ring, from the integral complex

The chains of a link diagram form a free abelian group with the enhanced states as a basis, and the
entries of the differential are integers.  So extension of scalars to a ring `S` carries the
integral complex of a link diagram to its complex over `S`, and the homology becomes the Khovanov
homology with coefficients in `S`.

* `KhovanovB.nonempty_extendScalars_chainComplex`: extension of scalars of the complex of chains.
* `KhovanovB.nonempty_tensor_homology_equiv`: the homology of `S ⊗ K`, for a complex `K` of abelian
  groups that is homotopy equivalent to the Khovanov complex.
-/

namespace KhovanovB

open Diagram CategoryTheory

section

variable (R : Type) [CommRing R] (D : PD)

/-- The complex of the chains of height `i + a` and degree `b`, with coefficients in `R`. -/
noncomputable abbrev chainComplex (a b : ℤ) : CochainComplex (ModuleCat.{0} R) ℤ :=
  ModuleComplex.ofPieces (differential R D) (fun i => bracketPiece R D (i + a) b)
    (bracketPiece_condition R D.isPlanar a b).1 (bracketPiece_condition R D.isPlanar a b).2

/-- The matrix of the incidence numbers between the enhanced states of degree `b` and of heights `i`
and `j`. -/
def incidenceMatrix (i j b : ℤ) : Matrix {x : EnhancedState D // x.height = i ∧ x.qDegree = b}
    {y : EnhancedState D // y.height = j ∧ y.qDegree = b} R :=
  Matrix.of fun x y => (incidence D x.1 y.1 : R)

/-- On chains of one height and degree, written as functions on the enhanced states of this height
and degree, the differential is the matrix of the incidence numbers. -/
theorem bracketPieceEquiv_eq_vecMul {i j b : ℤ} (f : ↥(bracketPiece R D i b))
    (g : ↥(bracketPiece R D j b)) (h : (g : EnhancedState D → R) = differential R D f) :
    bracketPieceEquiv R D j b g =
      (incidenceMatrix R D i j b).vecMulLinear (bracketPieceEquiv R D i b f) := by
  classical
  funext y
  change (g : EnhancedState D → R) y.1 =
    ∑ x : {x : EnhancedState D // x.height = i ∧ x.qDegree = b},
      f.1 x.1 * (incidence D x.1 y.1 : R)
  rw [h, differential_apply, ← Finset.sum_subtype (Finset.univ.filter fun x : EnhancedState D =>
    x.height = i ∧ x.qDegree = b) (by simp) fun x => f.1 x * (incidence D x y.1 : R),
    Finset.sum_filter_of_ne]
  intro x _ hx
  exact f.2 x (left_ne_zero_of_mul hx)

/-- The chains of height `i + a` and degree `b` are the functions on the enhanced states of this
height and degree. -/
noncomputable def chainIso (a b i : ℤ) : (chainComplex R D a b).X i ≅
    ModuleCat.of R ({x : EnhancedState D // x.height = i + a ∧ x.qDegree = b} → R) :=
  (bracketPieceEquiv R D (i + a) b).toModuleIso

/-- The differential of the complex of the chains of a link diagram is the matrix of the incidence
numbers. -/
theorem d_comp_chainIso (a b i : ℤ) :
    (chainComplex R D a b).d i (i + 1) ≫ (chainIso R D a b (i + 1)).hom = (chainIso R D a b i).hom ≫
      ModuleCat.ofHom (incidenceMatrix R D (i + a) (i + 1 + a) b).vecMulLinear := by
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  exact bracketPieceEquiv_eq_vecMul R D f (((chainComplex R D a b).d i (i + 1)).hom f)
    (ModuleComplex.ofPieces_d_apply (differential R D) (fun i => bracketPiece R D (i + a) b)
      (bracketPiece_condition R D.isPlanar a b).1 (bracketPiece_condition R D.isPlanar a b).2 rfl f)

variable (S : Type) [CommRing S]

/-- **Change of rings.**  Extension of scalars carries the integral complex of the chains of a link
diagram to the complex of its chains over the ring `S`. -/
theorem nonempty_extendScalars_chainComplex (a b : ℤ) :
    Nonempty (((ModuleCat.extendScalars (Int.castRingHom S)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (chainComplex ℤ D a b) ≅ chainComplex S D a b) := by
  classical
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i =>
    (ModuleCat.extendScalars (Int.castRingHom S)).mapIso (chainIso ℤ D a b i) ≪≫
      MatrixBaseChange.extendScalarsFreeIso (Int.castRingHom S) _ ≪≫
        (chainIso S D a b i).symm) fun i j hij => ?_⟩
  obtain rfl : i + 1 = j := hij
  have hZ := congrArg (ModuleCat.extendScalars (Int.castRingHom S)).map (d_comp_chainIso ℤ D a b i)
  have hM := MatrixBaseChange.extendScalarsFreeIso_naturality (Int.castRingHom S)
    (incidenceMatrix ℤ D (i + a) (i + 1 + a) b)
  have hm : (incidenceMatrix ℤ D (i + a) (i + 1 + a) b).map (Int.castRingHom S) =
      incidenceMatrix S D (i + a) (i + 1 + a) b := by
    ext x y
    simp [incidenceMatrix]
  rw [hm] at hM
  rw [Functor.map_comp, Functor.map_comp] at hZ
  have key : ((ModuleCat.extendScalars (Int.castRingHom S)).map (chainIso ℤ D a b i).hom ≫
      (MatrixBaseChange.extendScalarsFreeIso (Int.castRingHom S) _).hom ≫
        (chainIso S D a b i).inv) ≫ (chainComplex S D a b).d i (i + 1) =
      (ModuleCat.extendScalars (Int.castRingHom S)).map ((chainComplex ℤ D a b).d i (i + 1)) ≫
        (ModuleCat.extendScalars (Int.castRingHom S)).map (chainIso ℤ D a b (i + 1)).hom ≫
          (MatrixBaseChange.extendScalarsFreeIso (Int.castRingHom S) _).hom ≫
            (chainIso S D a b (i + 1)).inv := by
    rw [reassoc_of% hZ, reassoc_of% hM, Category.assoc, Category.assoc]
    congr 2
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact d_comp_chainIso S D a b i
  exact key

/-- **Coefficients.**  If a complex `K` of abelian groups is homotopy equivalent to the Khovanov
complex of an oriented link diagram, the homology of `S ⊗ K` is the Khovanov homology of the diagram
with coefficients in the ring `S`. -/
theorem nonempty_tensor_homology_equiv {K : CochainComplex AddCommGrpCat.{0} ℤ} {D : PD}
    {o : D.Orientation} {i j : ℤ} (e : HomotopyEquiv K
      (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (khovanovComplex D o j))) :
    Nonempty (((((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).inv ⋙
      ModuleCat.extendScalars (Int.castRingHom S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        K).homology i ≃ₗ[S] homology S D o i j) := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let G := ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom S)
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.inv.Additive := F.asEquivalence.inverse_additive
  have : G.Additive :=
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom S)).left_adjoint_additive
  let α : F ⋙ F.inv ⋙ G ≅ G := Functor.isoWhiskerRight F.asEquivalence.unitIso.symm G
  let x := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
  let y := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card
  have key : ∀ b b' : ℤ, b = b' → Nonempty ((chainComplex S D x b).homology i ≃ₗ[S]
      bracketHomology S D (i + x) b') := by
    rintro b _ rfl
    obtain ⟨-, -, h⟩ := exists_ofPieces_bracketPiece_equiv S (D := D) x b _ _
    exact h i
  obtain ⟨f⟩ := nonempty_extendScalars_chainComplex D S x (j + 2 * x - y)
  obtain ⟨h⟩ := key (j + 2 * x - y) (j - y + 2 * x) (by ring)
  exact ⟨((((F.inv ⋙ G).mapHomotopyEquiv e).trans (HomotopyEquiv.ofIso
    ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app (khovanovComplex D o j) ≪≫
      f))).toHomologyIso i).toLinearEquiv.trans h⟩

end

end KhovanovB
