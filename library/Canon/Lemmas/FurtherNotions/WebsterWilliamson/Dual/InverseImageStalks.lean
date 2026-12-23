import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothInverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.HalfTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Weights

/-!
# The stalks of smooth inverse images of complexes

The inverse image of a complex under a smooth map of quotient stacks has the same stalks as the
complex, with the same Frobenius automorphisms. The same is true for the dual complexes.

## Main definitions

* `FurtherNotions.WebsterWilliamson.largeInverseImage F hφ E`: the inverse image of complexes.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_toLarge_iso`: the inverse image of an object of the
  equivariant derived category is in the equivariant derived category.
* `FurtherNotions.WebsterWilliamson.nonempty_largeCohomology_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_largeDual_iso`: the stalks.
-/

open CategoryTheory DerivedCategory Idempotents Opposite WebsterWilliamson QuotientStack Weil

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {R K A B B' D : Type*} [CommRing R] [CommRing K] [Algebra R K] [Category* A] [Category* B]
  [Category* B'] [Category* D] [Preadditive A] [Preadditive B] [Preadditive B'] [Preadditive D]
  [Linear R A] [Linear R B] [Linear R B'] [Linear K D]

/-- Functors on extensions of scalars that correspond to each other on a full subcategory. -/
def mapKaroubiNatIso {N : A ⥤ B} {P : B ⥤ B'} [N.Additive] [N.Linear R] [P.Additive] [P.Linear R]
    {G : Karoubi (ScalarExtension R K B') ⥤ D} {H : Karoubi (ScalarExtension R K B) ⥤ D}
    [G.Additive] [G.Linear K] [H.Additive] [H.Linear K] {G₀ : B' ⥤ D} {H₀ : B ⥤ D}
    (g : (ScalarExtension.of R K B' ⋙ toKaroubi _) ⋙ G ≅ G₀)
    (h : (ScalarExtension.of R K B ⋙ toKaroubi _) ⋙ H ≅ H₀) (e : (N ⋙ P) ⋙ G₀ ≅ N ⋙ H₀) :
    (ScalarExtension.mapKaroubi R K N ⋙ ScalarExtension.mapKaroubi R K P) ⋙ G ≅
      ScalarExtension.mapKaroubi R K N ⋙ H :=
  ScalarExtension.karoubiNatIso <| (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ofKaroubiCompIso R K N P) G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ g ≪≫ e ≪≫ Functor.isoWhiskerLeft N h.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (ScalarExtension.ofKaroubiIso K N).symm H ≪≫
            Functor.associator _ _ _

end

section

variable {A B B' W W' V : Type*} [Category* A] [Category* B] [Category* B'] [Category* W]
  [Category* W'] [Category* V] {I : W ⥤ W'} {s : W' ⥤ V} {s' : W ⥤ V} (e : I ⋙ s ≅ s')

/-- The stalks of the values of two functors that correspond to each other. -/
def stalkSquare {P : B ⥤ B'} {H : B ⥤ W} {H' : B' ⥤ W'} (h : P ⋙ H' ≅ H ⋙ I) :
    P ⋙ H' ⋙ s ≅ H ⋙ s' :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight h _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft H e

/-- The stalks of the values of two contravariant functors that correspond to each other. -/
def stalkSquareOp {N : A ⥤ B} {P : A ⥤ B'} {H : Bᵒᵖ ⥤ W} {H' : B'ᵒᵖ ⥤ W'}
    (h : N.op ⋙ H ⋙ I ≅ P.op ⋙ H') : P ⋙ (H' ⋙ s).rightOp ≅ N ⋙ (H ⋙ s').rightOp :=
  let i : P.op ⋙ H' ⋙ s ≅ N.op ⋙ H ⋙ s' :=
    stalkSquare e (h.symm ≪≫ (Functor.associator _ _ _).symm) ≪≫ Functor.associator _ _ _
  NatIso.ofComponents (fun X ↦ (i.app (op X)).op.symm) fun g ↦
    congrArg Quiver.Hom.op (i.inv.naturality g.op).symm

end

/-- An object with a given image. -/
theorem exists_obj_iso {C C' D D' A A' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] [Category* A] [Category* A'] {L : C ⥤ D} [L.EssSurj] {L' : C' ⥤ D'} {M : D' ⥤ D}
    {N : D ⥤ A} {N' : D' ⥤ A'} {G G' : A' ⥤ A} {Λ : C ⥤ A} {Λ' : C' ⥤ A'} (i : M ⋙ N ≅ N' ⋙ G)
    (e : L ⋙ N ≅ Λ) (e' : L' ⋙ N' ≅ Λ') (g : G ≅ G') (X : C') :
    ∃ Y, Nonempty (Λ.obj Y ≅ G'.obj (Λ'.obj X)) :=
  ⟨L.objPreimage _, ⟨e.symm.app _ ≪≫ N.mapIso (L.objObjPreimageIso _) ≪≫ i.app (L'.obj X) ≪≫
    G.mapIso (e'.app X) ≪≫ g.app _⟩⟩

/-- The values of functors that correspond to each other on the image of `N`. The isomorphisms from
`e` to `w` allow one to compare functors instead of their values. -/
theorem nonempty_obj_iso {C C' D A A' V : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* A] [Category* A'] [Category* V] {L : C ⥤ D} {N : D ⥤ A} {Λ Λ₁ : C ⥤ A}
    {M M₁ : C' ⥤ A'} {G G₁ : A ⥤ A'} {U U₁ : A' ⥤ V} {W W₁ : A ⥤ V} (i : (N ⋙ G) ⋙ U ≅ N ⋙ W)
    {X : C} {Y : C'} (y : M.obj Y ≅ G₁.obj (Λ.obj X)) (e : L ⋙ N ≅ Λ) (m : M ≅ M₁) (l : Λ ≅ Λ₁)
    (g : G ≅ G₁) (u : U ≅ U₁) (w : W ≅ W₁) : Nonempty (U₁.obj (M₁.obj Y) ≅ W₁.obj (Λ₁.obj X)) :=
  ⟨u.symm.app _ ≪≫ U.mapIso (m.symm.app Y ≪≫ y ≪≫ g.symm.app _ ≪≫ G.mapIso (e.symm.app X)) ≪≫
    i.app (L.obj X) ≪≫ W.mapIso (e.app X ≪≫ l.app X) ≪≫ w.app _⟩

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic]
  {φ : Map S T} (hφ : φ.IsSmooth) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

/-- The inverse image of a constructible complex is constructible. -/
theorem latticeComplex_inverseImage (L : (latticeComplex T F E).FullSubcategory) :
    latticeComplex S F E ((Weil.inverseImage F hφ _).mapDerivedPlus.obj L.obj) := by
  let G := Weil.inverseImage F hφ (IntegerRing E)
  have : (latticeComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have : ((latticeComplex S F E).inverseImage G.mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (latticeComplex S F E).prop_of_retract (r.map _) h⟩
  suffices h : latticeComplex T F E ≤ (latticeComplex S F E).inverseImage G.mapDerivedPlus from
    h _ L.property
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨V, hV, ⟨e⟩⟩
  exact (latticeComplex S F E).prop_of_iso
    ((_root_.StatementNotions.WebsterWilliamson.singlePlusIso G).symm.app V ≪≫
      G.mapDerivedPlus.mapIso e)
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _
      (isConstructible_inverseImage hφ hV)))

instance : (Weil.inverseImage F hφ (IntegerRing E)).Linear (IntegerRing E) where
  map_smul _ _ := rfl

/-- The inverse image of complexes under a smooth map. -/
abbrev largeInverseImage : LargeComplex T F E ⥤ LargeComplex S F E :=
  ScalarExtension.mapKaroubi _ _ (Weil.inverseImage F hφ (IntegerRing E)).mapDerivedPlus

variable [NeZero (ℓ : k)]

variable {F E} in
/-- The inverse image of an object of the equivariant derived category is in the equivariant derived
category. -/
theorem exists_toLarge_iso (X : RationalComplex T F E) : ∃ Y : RationalComplex S F E,
    Nonempty ((toLarge S F E).obj Y ≅ (largeInverseImage hφ F E).obj ((toLarge T F E).obj X)) := by
  let M : (latticeComplex T F E).FullSubcategory ⥤ (latticeComplex S F E).FullSubcategory :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
      (Weil.inverseImage F hφ (IntegerRing E)).mapDerivedPlus) (latticeComplex_inverseImage hφ F E)
  have : M.Linear (IntegerRing E) := ⟨fun f c ↦ ObjectProperty.hom_ext _
    ((Weil.inverseImage F hφ (IntegerRing E)).mapDerivedPlus.map_smul c f.hom)⟩
  exact exists_obj_iso (L := toLattices S F E) (L' := toLattices T F E) (Λ := toLarge S F E)
    (Λ' := toLarge T F E) (G' := largeInverseImage hφ F E)
    (mapKaroubiSquare (R := IntegerRing E) (L := M) (T := (latticeComplex T F E).ι)
      (T' := (latticeComplex S F E).ι)
      (L' := (Weil.inverseImage F hφ (IntegerRing E)).mapDerivedPlus)
      (Iso.refl _) (AlgebraicClosure ℚ_[ℓ])) (Iso.refl _) (Iso.refl _) (Iso.refl _) X

section

attribute [local instance] linearOpposite

variable {F} {P : (lisseEtaleTopology S F).Point} {Q : (lisseEtaleTopology T F).Point} {r : ℕ}
  {f : frobeniusPoint^[r] P ≅ P} {g : frobeniusPoint^[r] Q ≅ Q}
  (e : Weil.inverseImage F hφ (IntegerRing E) ⋙ systemStalk f ≅ systemStalk g) (j : ℤ)

variable {E} {X : RationalComplex T F E} {Y : RationalComplex S F E}
  (y : (toLarge S F E).obj Y ≅ (largeInverseImage hφ F E).obj ((toLarge T F E).obj X))

include e y

/-- The stalks of the cohomology of the inverse image `Y` of the complex `X`. -/
theorem nonempty_largeCohomology_iso : Nonempty ((largeCohomology f j).obj ((toLarge S F E).obj Y) ≅
    (largeCohomology g j).obj ((toLarge T F E).obj X)) := by
  apply nonempty_obj_iso (L := toLattices T F E)
  case i =>
    exact mapKaroubiNatIso (N := (latticeComplex T F E).ι) (homologyStalkIso E f j)
      (homologyStalkIso E g j) <| Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (stalkSquare
          ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _)
            ((Weil.inverseImage F hφ (IntegerRing E)).mapDerivedPlusHomologyIso j)) _)
  case y => exact y
  all_goals exact Iso.refl _

/-- The stalks of the dual of the inverse image `Y` of the complex `X`. -/
theorem nonempty_largeDual_iso : Nonempty ((largeDual E f j).obj ((toLarge S F E).obj Y) ≅
    (largeDual E g j).obj ((toLarge T F E).obj X)) := by
  obtain ⟨n⟩ := nonempty_dualHomology_inverseImage_iso hφ (latticeComplex T F E).ι
    (fun L ↦ cohomologyProperty_cartesianSystem L.property) ℓ j
  apply nonempty_obj_iso (L := toLattices T F E)
  case i =>
    exact mapKaroubiNatIso (largeDualIso E f j) (largeDualIso E g j) (stalkSquareOp
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _) _) n)
  case y => exact y
  all_goals exact Iso.refl _

end

end FurtherNotions.WebsterWilliamson
