import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.Lemmas.AlgebraicGeometry.GeometricallyReducedExamples
import Canon.Lemmas.FurtherNotions.AbelianVariety.Connected
import Canon.Lemmas.FurtherNotions.AbelianVariety.Rigidity
import Canon.Lemmas.FurtherNotions.EllipticCurve.Group
import Canon.Lemmas.FurtherNotions.EllipticCurve.Proper

/-!
# Properties of group varieties and of abelian varieties

Group varieties are smooth, and the connected ones are geometrically integral. Abelian varieties are
commutative, and their morphisms are homomorphisms, up to translations. Elliptic curves are abelian
varieties.

## Main results

* `FurtherNotions.AbelianVariety.smooth`: group varieties are smooth.
* `FurtherNotions.AbelianVariety.isGroupVariety_iff`: the case of an algebraically closed field.
* `FurtherNotions.AbelianVariety.isCommMonObj`: abelian varieties are commutative.
* `FurtherNotions.AbelianVariety.isMonHom`: morphisms that preserve the identity are homomorphisms.
* `FurtherNotions.AbelianVariety.isAbelianVariety_curve`: elliptic curves.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace FurtherNotions.AbelianVariety

variable {K : Type u} [Field K]

/-- A reduced scheme of finite type over an algebraically closed field is geometrically reduced. -/
theorem geometricallyReduced_of_isAlgClosed [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsReduced X] : GeometricallyReduced f := by
  refine FieldExamples.geometricallyReduced_of_openCover f X.affineOpenCover.openCover fun i => ?_
  change GeometricallyReduced (X.affineOpenCover.f i ≫ f)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.affineOpenCover.f i ≫ f)
  let : Algebra K (X.affineOpenCover.X i) := φ.hom.toAlgebra
  have h : Spec.map (CommRingCat.ofHom (algebraMap K (X.affineOpenCover.X i))) =
    X.affineOpenCover.f i ≫ f := hφ
  have : IsOpenImmersion (X.affineOpenCover.f i) := X.affineOpenCover.map_prop i
  have hft : LocallyOfFiniteType (X.affineOpenCover.f i ≫ f) := inferInstance
  have : IsReduced (Spec (X.affineOpenCover.X i)) :=
    isReduced_of_isOpenImmersion (X.affineOpenCover.f i)
  rw [← h] at hft ⊢
  have := (FieldExamples.locallyOfFiniteType_Spec_map_iff _).1 hft
  have := (affine_isReduced_iff _).1 ‹IsReduced (Spec (X.affineOpenCover.X i))›
  exact (FieldExamples.geometricallyReduced_Spec_map_iff _).2 fun L _ _ =>
    FieldExamples.isReduced_tensorProduct_of_isAlgClosed _ L

/-- The group varieties over an algebraically closed field are the reduced and separated group
schemes of finite type. -/
theorem isGroupVariety_iff [IsAlgClosed K] (G : Over (Spec (.of K))) [GrpObj G] :
    IsGroupVariety G ↔ IsReduced G.left ∧ IsSeparated G.hom ∧ LocallyOfFiniteType G.hom ∧
      QuasiCompact G.hom := by
  refine ⟨fun h => ⟨?_, h.toIsSeparated, h.toLocallyOfFiniteType, h.toQuasiCompact⟩,
    fun ⟨_, _, _, _⟩ => ?_⟩
  · exact self_of_isIntegral_of_geometrically (P := fun X => IsReduced X)
      (GeometricallyReduced.geometrically_isReduced (f := G.hom))
  · have := geometricallyReduced_of_isAlgClosed G.hom
    have : IsPrevariety G.hom := by constructor
    have : IsAlgebraicVariety G.hom := by constructor
    constructor

variable (G : Over (Spec (.of K))) [GrpObj G] [IsGroupVariety G]

/-- Group varieties are smooth. -/
theorem smooth : Smooth G.hom :=
  let : GrpObj (Over.mk G.hom) := ‹GrpObj G›
  smooth_of_grpObj G.hom

/-- Connected group varieties are geometrically integral. -/
theorem geometricallyIntegral_of_isGroupVariety [ConnectedSpace G.left] :
    GeometricallyIntegral G.hom :=
  let : GrpObj (Over.mk G.hom) := ‹GrpObj G›
  geometricallyIntegral G.hom

variable (A : Over (Spec (.of K))) [GrpObj A] [IsAbelianVariety A]

/-- Abelian varieties are geometrically integral. -/
theorem geometricallyIntegral_of_isAbelianVariety : GeometricallyIntegral A.hom :=
  have := IsAbelianVariety.connectedSpace (A := A)
  geometricallyIntegral_of_isGroupVariety A

/-- Abelian varieties are commutative. -/
theorem isCommMonObj : IsCommMonObj A :=
  have := geometricallyIntegral_of_isAbelianVariety A
  isCommMonObj_of_isProper_of_geometricallyIntegral A

variable {A G}

/-- A morphism from an abelian variety to a group variety is a homomorphism if it preserves the
identity. -/
theorem isMonHom {f : A ⟶ G} (hf : η ≫ f = η) : IsMonHom f :=
  have := geometricallyIntegral_of_isAbelianVariety A
  isMonHom_of_one_comp hf

/-- A morphism from an abelian variety to a group variety is a homomorphism, followed by a
translation. -/
theorem exists_isMonHom (f : A ⟶ G) : ∃ g : A ⟶ G, IsMonHom g ∧ f = g * (toUnit A ≫ η ≫ f) :=
  have := geometricallyIntegral_of_isAbelianVariety A
  exists_isMonHom_eq_mul f

open WeierstrassScheme in
/-- An elliptic curve over a field is an abelian variety. -/
theorem isAbelianVariety_curve (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    let := grpObj W
    IsAbelianVariety (curve W) := by
  let := grpObj W
  have : IsProper (curve W).hom := isProper_structureMap W
  have : GeometricallyIntegral (curve W).hom := geometricallyIntegral_structureMap W
  have : IsPrevariety (curve W).hom := by constructor
  have : IsAlgebraicVariety (curve W).hom := by constructor
  have : IsGroupVariety (curve W) := by constructor
  exact { connectedSpace := inferInstanceAs (ConnectedSpace (scheme W)) }

end FurtherNotions.AbelianVariety
