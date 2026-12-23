import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.Links.Proofs.BarNatan.HoleOperation
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.MapFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Cancel
import Canon.Published.BarNatan.PlanarHomotopyEquivalence

/-!
# Gluing a homotopy equivalence of complexes of cobordisms to a fixed complex

The library has two forms of the operation of a planar diagram on complexes of cobordisms: the
complex `BarNatan.PlanarArcDiagram.complexOp` over the categories `BarNatan.Cob3l`, and the complex
`CategoryTheory.Functor.tensorComplex` of the functor `Canon.ArcCode.cobFunctor` over the equivalent
categories `Canon.BarNatan.UndottedCob ℤ`. They agree, naturally in chain maps, and so do the
homotopy equivalences that the two forms make of a homotopy equivalence in one hole.

## Main results

* `Published.Links.AttachHomotopyEquiv.complexOpIso`: the two complexes are isomorphic;
  `complexOpIso_natural` says that the isomorphism is natural.
* `Published.Links.AttachHomotopyEquiv.composeHomotopyEquiv_holeEquivs`: the isomorphisms carry
  `Published.BarNatan.composeHomotopyEquiv` to `Canon.BarNatan.attachMapEquiv`.
* `Published.Links.AttachHomotopyEquiv.complexOperationMap_attachMaps`: over any ring of
  coefficients the chain maps of `Canon.BarNatan.attachMapEquiv` are `BarNatan.complexOperationMap`.
-/

open CategoryTheory SharedLemmasB.CobordismsWithEnds
open Canon.ArcCode (attach attachHoles)
open Canon.BarNatan (UndottedCob attachFamily attachMaps attachMapEquiv)
open Published.Links.HoleSmoothings (isDrawable)
open Published.Links.PlanarArcDiagram (wiring)
open BarNatan (Cob3l Kom)

noncomputable section

namespace Published.Links.AttachHomotopyEquiv

section Functors

universe v u

variable {d : ℕ} {C C' : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Category.{v} (C' i)] [∀ i, Preadditive (C' i)] {E E' : Type u} [Category.{v} E]
  [Preadditive E] [Category.{v} E'] [Preadditive E'] {G : ∀ i, C i ⥤ C' i} [∀ i, (G i).Additive]
  {H : E ⥤ E'} [H.Additive] {K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ}
  [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]

theorem homEntry_map {A A' : Type u} [Category.{v} A] [Preadditive A] [Category.{v} A']
    [Preadditive A'] (G : A ⥤ A') [G.Additive] {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L)
    (a : Σ s, (K.X s).ι) (b : Σ s, (L.X s).ι) :
    HomologicalComplex.homEntry ((G.mapMat_.mapHomologicalComplex _).map f) a b =
      G.map (HomologicalComplex.homEntry f a b) := by
  obtain ⟨r, a⟩ := a
  obtain ⟨s, b⟩ := b
  by_cases h : r = s
  · subst h
    exact (congrFun (congrFun (HomologicalComplex.degreeMatrix_self
      ((G.mapMat_.mapHomologicalComplex _).map f) r) a) b).trans
      (congrArg G.map (congrFun (congrFun (HomologicalComplex.degreeMatrix_self f r) a) b)).symm
  · exact (HomologicalComplex.homEntry_of_ne _ h).trans
      ((congrArg G.map (HomologicalComplex.homEntry_of_ne f h)).trans (G.map_zero _ _)).symm

/-- Applying functors to the factors of a tensor product of complexes is natural in them. -/
theorem tensorComplexMapIso_natural {F : (∀ i, C i) ⥤ E} [F.IsMultiadditive]
    {F' : (∀ i, C' i) ⥤ E'} [F'.IsMultiadditive] (α : Functor.pi G ⋙ F' ≅ F ⋙ H)
    (f : ∀ i, K i ⟶ L i) :
    F'.tensorMap (fun i => ((G i).mapMat_.mapHomologicalComplex _).map (f i)) ≫
        (Functor.tensorComplexMapIso G H L α).hom =
      (Functor.tensorComplexMapIso G H K α).hom ≫
        (H.mapMat_.mapHomologicalComplex _).map (F.tensorMap f) := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x z => ?_
  refine (Mat_.comp_diagonal _ _ x z).trans (Eq.trans ?_ (Mat_.diagonal_comp _ _ x z).symm)
  refine Eq.trans ?_ (α.hom.naturality
    ((fun j => HomologicalComplex.homEntry (f j) (x.1 j) (z.1 j)) :
      Functor.tensorSummand K x.1 ⟶ Functor.tensorSummand L z.1))
  exact congrArg (fun g => F'.map g ≫ α.hom.app (Functor.tensorSummand L z.1))
    (funext fun j => homEntry_map (G j) (f j) (x.1 j) (z.1 j))

end Functors

/-- A complex with finitely many summands has finite length. -/
theorem finiteLength_of_finite {A : Type*} [Category A] [Preadditive A]
    (K : CochainComplex (Mat_ A) ℤ) [Finite (Σ s, (K.X s).ι)] :
    BarNatan.finiteLength (Mat_ A) K := by
  obtain ⟨a, ha⟩ := (ComplexOperation.degrees K).bddBelow
  obtain ⟨b, hb⟩ := (ComplexOperation.degrees K).bddAbove
  exact ⟨a, b, fun i hi => ComplexOperation.isZero_of_notMem_degrees i fun h =>
    hi.elim (ha h).not_gt (hb h).not_gt⟩

section Integers

/-- The equivalence of `Canon.BarNatan.UndottedCob ℤ k` with `BarNatan.Cob3l k`. -/
abbrev fromUndotted (k : ℕ) : UndottedCob ℤ k ⥤ Cob3l k :=
  (toUndotted k).asEquivalence.inverse

theorem additive_fromUndotted (k : ℕ) : (fromUndotted k).Additive :=
  haveI : (toUndotted k).asEquivalence.functor.Additive := inferInstanceAs (toUndotted k).Additive
  Equivalence.inverse_additive (toUndotted k).asEquivalence

attribute [local instance] additive_fromUndotted

/-- The equivalence applied to the summands and the entries of complexes. -/
abbrev complexFunctor (k : ℕ) :
    CochainComplex (Mat_ (UndottedCob ℤ k)) ℤ ⥤ CochainComplex (Mat_ (Cob3l k)) ℤ :=
  (fromUndotted k).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)

theorem finite_complexFunctor {k : ℕ} (T : CochainComplex (Mat_ (UndottedCob ℤ k)) ℤ)
    [Finite (Σ s, (T.X s).ι)] : Finite (Σ s, (((complexFunctor k).obj T).X s).ι) :=
  inferInstanceAs (Finite (Σ s, (T.X s).ι))

attribute [local instance] finite_complexFunctor

/-- A complex with finitely many summands as a complex of finite length over `BarNatan.Cob3l k`. -/
abbrev toKom {k : ℕ} (T : CochainComplex (Mat_ (UndottedCob ℤ k)) ℤ) [Finite (Σ s, (T.X s).ι)] :
    Kom (Mat_ (Cob3l k)) :=
  ⟨(complexFunctor k).obj T, finiteLength_of_finite _⟩

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {P : BarNatan.PlanarArcDiagram (Fin d) k l}
  {D : Canon.ArcCode k l}

/-- The operations of a planar diagram on the two forms of the categories of cobordisms. -/
def planarOperationIso (hP : P.toArcDiagram = wiring D) :
    Functor.pi (fun i => fromUndotted (k i)) ⋙ P.toArcDiagram.coblOp P.planar ≅
      D.cobFunctor ℤ ⋙ fromUndotted l :=
  eqToIso (by congr!) ≪≫
    Iso.inverseCompIso (G := Equivalence.pi fun i => (toUndotted (k i)).asEquivalence)
      (Iso.isoCompInverse (H := (toUndotted l).asEquivalence) (HoleOperation.operationIso D) ≪≫
        Functor.associator _ _ _)

variable (hP : P.toArcDiagram = wiring D)
  (K L : ∀ i, CochainComplex (Mat_ (UndottedCob ℤ (k i))) ℤ)
  [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]

/-- **The operation of a planar diagram on complexes of cobordisms**: for complexes with finitely
many summands in the holes, the equivalences of `Canon.BarNatan.UndottedCob ℤ` with `BarNatan.Cob3l`
carry the complex `CategoryTheory.Functor.tensorComplex` of the functor `Canon.ArcCode.cobFunctor`
to the complex `BarNatan.PlanarArcDiagram.complexOp`. -/
def complexOpIso : (P.complexOp fun i => toKom (K i)).obj ≅
    (complexFunctor l).obj ((D.cobFunctor ℤ).tensorComplex K) :=
  haveI : (P.toArcDiagram.coblOp P.planar).IsMultiadditive :=
    ComplexOperation.isSlotAdditive_iff.1 (P.toArcDiagram.isSlotAdditive_coblOp P.planar)
  ComplexOperation.tensorIso (P.toArcDiagram.coblOp P.planar) (fun i => toKom (K i)) ≪≫
    Functor.tensorComplexMapIso (fun i => fromUndotted (k i)) (fromUndotted l) K
      (planarOperationIso hP)

variable {K L}

/-- The isomorphism of the two complexes carries the chain map `Published.BarNatan.composeMap` to
the chain map `CategoryTheory.Functor.tensorMap`. -/
theorem complexOpIso_natural (f : ∀ i, K i ⟶ L i) :
    (BarNatan.composeMap P fun i => ObjectProperty.homMk (X := toKom (K i)) (Y := toKom (L i))
        ((complexFunctor (k i)).map (f i))).hom ≫ (complexOpIso hP L).hom =
      (complexOpIso hP K).hom ≫ (complexFunctor l).map ((D.cobFunctor ℤ).tensorMap f) := by
  have : (P.toArcDiagram.coblOp P.planar).IsMultiadditive :=
    ComplexOperation.isSlotAdditive_iff.1 (P.toArcDiagram.isSlotAdditive_coblOp P.planar)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (ComplexOperation.tensorIso_natural (F := P.toArcDiagram.coblOp P.planar) fun i =>
      ObjectProperty.homMk (X := toKom (K i)) (Y := toKom (L i))
        ((complexFunctor (k i)).map (f i)))).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (tensorComplexMapIso_natural (planarOperationIso hP) f)).trans
    (Category.assoc _ _ _).symm

variable {m : ℕ}

/-- There is a planar arc diagram with a disc of `m` ends inside a strip. -/
theorem exists_toArcDiagram_eq (m : ℕ) : ∃ Q : BarNatan.PlanarArcDiagram (Fin 2) (attachHoles m) m,
    Q.toArcDiagram = wiring (attach m) :=
  (isDrawable (attach m)).exists_planarArcDiagram

variable {Q : BarNatan.PlanarArcDiagram (Fin 2) (attachHoles m) m}
  (hQ : Q.toArcDiagram = wiring (attach m)) (T : CochainComplex (Mat_ (UndottedCob ℤ m)) ℤ)
  {A A' : CochainComplex (Mat_ (UndottedCob ℤ (m + m))) ℤ} [Finite (Σ s, (T.X s).ι)]
  [Finite (Σ s, (A.X s).ι)] [Finite (Σ s, (A'.X s).ι)] (ε : HomotopyEquiv A A')

/-- The identity for the disc and a given homotopy equivalence for the strip. -/
def holeEquivs :
    ∀ i, HomotopyEquiv (toKom (attachFamily T A i)).obj (toKom (attachFamily T A' i)).obj
  | 0 => HomotopyEquiv.refl _
  | 1 => (fromUndotted (m + m)).mapMat_.mapHomotopyEquiv ε

theorem holeEquivs_hom : ∀ i, (holeEquivs T ε i).hom =
    (complexFunctor (attachHoles m i)).map (attachMaps (𝟙 T) ε.hom i)
  | 0 => ((complexFunctor m).map_id T).symm
  | 1 => rfl

theorem holeEquivs_inv : ∀ i, (holeEquivs T ε i).inv =
    (complexFunctor (attachHoles m i)).map (attachMaps (𝟙 T) ε.inv i)
  | 0 => ((complexFunctor m).map_id T).symm
  | 1 => rfl

/-- **Gluing a homotopy equivalence to a fixed complex**: let `ε` be a homotopy equivalence of
complexes of cobordisms for a strip and `T` a complex for the disc inside it, over the integers, and
let `Q` be the planar arc diagram of the disc in the strip. The isomorphisms of the composed
complexes carry the two chain maps of `Published.BarNatan.composeHomotopyEquiv`, for `ε` and the
identity of `T`, to those of `Canon.BarNatan.attachMapEquiv T ε`. The homotopies are in both any
that exist. -/
theorem composeHomotopyEquiv_holeEquivs :
    (BarNatan.composeHomotopyEquiv Q (holeEquivs T ε)).hom ≫
          (complexOpIso hQ (attachFamily T A')).hom =
        (complexOpIso hQ (attachFamily T A)).hom ≫
          (complexFunctor m).map (attachMapEquiv T ε).hom ∧
      (BarNatan.composeHomotopyEquiv Q (holeEquivs T ε)).inv ≫
          (complexOpIso hQ (attachFamily T A)).hom =
        (complexOpIso hQ (attachFamily T A')).hom ≫
          (complexFunctor m).map (attachMapEquiv T ε).inv := by
  refine ⟨Eq.trans ?_ (complexOpIso_natural hQ (attachMaps (𝟙 T) ε.hom)),
    Eq.trans ?_ (complexOpIso_natural hQ (attachMaps (𝟙 T) ε.inv))⟩
  · exact congrArg (fun f => (BarNatan.composeMap Q f).hom ≫ _)
      (funext fun i => congrArg ObjectProperty.homMk (holeEquivs_hom T ε i))
  · exact congrArg (fun f => (BarNatan.composeMap Q f).hom ≫ _)
      (funext fun i => congrArg ObjectProperty.homMk (holeEquivs_inv T ε i))

end Integers

section Coefficients

variable {R : Type*} [CommRing R] {m : ℕ} (T : CochainComplex (Mat_ (UndottedCob R m)) ℤ)
  (A : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ) [Finite (Σ s, (T.X s).ι)]
  [Finite (Σ s, (A.X s).ι)]

/-- The complexes for a disc and a strip around it as complexes of finite length. -/
abbrev attachKom (i : Fin 2) : Kom (Mat_ (UndottedCob R (attachHoles m i))) :=
  ⟨attachFamily T A i, finiteLength_of_finite _⟩

variable {A} {A' : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ} [Finite (Σ s, (A'.X s).ι)]

/-- Over any ring of coefficients the chain map of `Canon.BarNatan.attachMapEquiv` is the chain map
`BarNatan.complexOperationMap` that the functor `Canon.ArcCode.cobFunctor` of the diagram makes of
the identity and the given homotopy equivalence. -/
theorem complexOperationMap_attachMaps (ε : HomotopyEquiv A A') :
    (BarNatan.complexOperationMap (F := (attach m).cobFunctor R)
        (ComplexOperation.isSlotAdditive_iff.2 inferInstance) fun i =>
          ObjectProperty.homMk (X := attachKom T A i) (Y := attachKom T A' i)
            (attachMaps (𝟙 T) ε.hom i)).hom ≫
        (ComplexOperation.tensorIso ((attach m).cobFunctor R) (attachKom T A')).hom =
      (ComplexOperation.tensorIso ((attach m).cobFunctor R) (attachKom T A)).hom ≫
        (attachMapEquiv T ε).hom :=
  ComplexOperation.tensorIso_natural _

end Coefficients

end Published.Links.AttachHomotopyEquiv
