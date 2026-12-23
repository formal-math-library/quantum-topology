import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.CanonicalTransformation
import Canon.Lemmas.FurtherNotions.GrayMonoidal.GrayHomomorphism
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells
import Canon.TensorCat.Suspension.CompositeHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.IdentityEnd
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictCarries

/-!
# Composites and identities of strict functors as monoidal homomorphisms

A composite of strict functors of linear Gray categories, as a monoidal homomorphism, is isomorphic
to the composite of their monoidal homomorphisms by a transformation whose cells are identities, and
the same holds for identities.

## Main results

* `HigherFusion.LinearGrayCat.exists_strictComp`, `exists_strictId`: the transformations.
-/

universe w v u w' v' u' w'' v'' u''

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

set_option allowUnsafeReducibility true in
attribute [local reducible] Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp
  PrelaxFunctorStruct.comp Prefunctor.comp

section Strict

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {B'' : Type u''} [Bicategory.{w'', v''} B'']

/-- The squares of the transformation between equal pseudofunctors are equalities. -/
theorem exists_naturalOfEq [Bicategory.Strict B'] {F G : B ⥤ᵖ B'} (h : F = G) {a b : B}
    (f : a ⟶ b) : ∃ e, ((naturalOfEq h).toStrongTrans.naturality f).hom = eqToHom e := by
  subst h
  refine ⟨(Strict.comp_id _).trans (Strict.id_comp _).symm, ?_⟩
  change (ρ_ (F.map f)).hom ≫ 𝟙 _ ≫ (λ_ (F.map f)).inv = _
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  rfl

/-- The marking of an image under a composite is that of the image of the image. -/
theorem isCanonical_image_comp (F : B ⥤ᵖ B') (G : B' ⥤ᵖ B'') {a b : B} (f : a ⟶ b)
    [m : (equalityCompanionSystem B).Marked f] :
    @Companions.IsCanonical _ _ (equalityCompanionSystem B'') _ _ _ _ (markedImage (F.comp G) f)
      (markedImage G (F.map f) (m := markedImage F f)) (𝟙 (G.map (F.map f))) := by
  refine @Companions.IsCanonical.mk _ _ _ _ _ _ _ (markedImage (F.comp G) f)
    (markedImage G (F.map f) (m := markedImage F f)) _ ⟨rfl, ?_⟩
  obtain ⟨⟨rfl⟩, i⟩ := m
  change f ≅ 𝟙 a at i
  change 𝟙 _ ≫ G.map₂ (F.map₂ i.hom ≫ (F.mapId a).hom) ≫ (G.mapId _).hom =
    (G.map₂ (F.map₂ i.hom) ≫ G.map₂ (F.mapId a).hom ≫ (G.mapId _).hom) ≫ 𝟙 _
  simp

/-- The marking of an image under the identity is the marking. -/
theorem isCanonical_image_id {a b : B} (f : a ⟶ b) [m : (equalityCompanionSystem B).Marked f] :
    @Companions.IsCanonical _ _ (equalityCompanionSystem B) _ _ _ _
      (markedImage (Pseudofunctor.id B) f) m (𝟙 f) := by
  refine @Companions.IsCanonical.mk _ _ _ _ _ _ _ (markedImage (Pseudofunctor.id B) f) m _
    ⟨rfl, ?_⟩
  obtain ⟨⟨rfl⟩, i⟩ := m
  change 𝟙 _ ≫ i.hom = (i.hom ≫ 𝟙 _) ≫ 𝟙 _
  simp

end Strict

namespace StrictTensorHom

open TensorComparison

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {B'' : Type u''} [Bicategory.{w'', v''} B''] {S : StrictTensor B} {S' : StrictTensor B'}
  {S'' : StrictTensor B''} (H : StrictTensorHom S S') (K : StrictTensorHom S' S'')

/-- The cells of the monoidal homomorphism. -/
@[reducible]
def data : MonoidalHomomorphismData S.monoidalCompanions.tensorUnit
    S'.monoidalCompanions.tensorUnit where
  toPseudofunctor := H.toPseudofunctor
  χ := H.χ
  ι := H.ι
  ω := H.ω
  ω_naturality := H.ω_naturality
  γ := H.γ
  γ_naturality := H.γ_naturality
  δ := H.δ
  δ_naturality := H.δ_naturality

/-- The cells of the composite. -/
@[reducible]
def compData : MonoidalHomomorphismData S.monoidalCompanions.tensorUnit
    S''.monoidalCompanions.tensorUnit :=
  SymBicatComp.compMonoidal H.data K.data

/-- The squares of the comparison of tensor products are canonical. -/
instance isCanonical_χNaturality {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b')
    [S.companions.toCompanions.Marked f] [S.companions.toCompanions.Marked g] :
    S'.companions.toCompanions.IsCanonical
      (f := S'.companions.tensor.map (H.map f ×ₘ H.map g) ≫ H.χApp a' b')
      (g := H.χApp a b ≫ H.map (S.companions.tensor.map (f ×ₘ g)))
      (H.χ.hom.naturality (f ×ₘ g : ((a, b) : B × B) ⟶ (a', b'))).hom :=
  H.isCanonical_χNat f g

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The associativity cells of a composite are canonical. -/
instance isCanonical_compOmega (a b c : B) : S''.companions.toCompanions.IsCanonical
    (f := S''.companions.tensor.map ((K.χApp (H.obj a) (H.obj b) ≫ K.map (H.χApp a b)) ×ₘ
        𝟙 (K.obj (H.obj c))) ≫
      (K.χApp (H.obj (S.companions.tensor.obj (a, b))) (H.obj c) ≫
        K.map (H.χApp (S.companions.tensor.obj (a, b)) c)) ≫
        K.map (H.map (S.monoidalCompanions.tensorAssociator.assocApp a b c)))
    (g := S''.monoidalCompanions.tensorAssociator.assocApp (K.obj (H.obj a)) (K.obj (H.obj b))
        (K.obj (H.obj c)) ≫
      S''.companions.tensor.map (𝟙 (K.obj (H.obj a)) ×ₘ
        (K.χApp (H.obj b) (H.obj c) ≫ K.map (H.χApp b c))) ≫
        K.χApp (H.obj a) (H.obj (S.companions.tensor.obj (b, c))) ≫
          K.map (H.χApp a (S.companions.tensor.obj (b, c))))
    ((H.compData K).ω a b c).hom := by
  dsimp only [compData, data, SymBicatComp.compMonoidal, SymBicatComp.compOmega,
    Pseudofunctor.mapComp₃]
  infer_instance

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The left unit cells of a composite are canonical. -/
instance isCanonical_compGamma (a : B) : S''.companions.toCompanions.IsCanonical
    (f := S''.monoidalCompanions.tensorUnit.lApp (K.obj (H.obj a)))
    (g := S''.companions.tensor.map ((K.ι.hom ≫ K.map H.ι.hom) ×ₘ 𝟙 (K.obj (H.obj a))) ≫
      (K.χApp (H.obj S.monoidalCompanions.unit) (H.obj a) ≫
        K.map (H.χApp S.monoidalCompanions.unit a)) ≫
        K.map (H.map (S.monoidalCompanions.tensorUnit.lApp a)))
    ((H.compData K).γ a).hom := by
  dsimp only [compData, data, SymBicatComp.compMonoidal, SymBicatComp.compGamma,
    Pseudofunctor.mapComp₃]
  infer_instance

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The right unit cells of a composite are canonical. -/
instance isCanonical_compDelta (a : B) : S''.companions.toCompanions.IsCanonical
    (f := S''.companions.tensor.map (𝟙 (K.obj (H.obj a)) ×ₘ (K.ι.hom ≫ K.map H.ι.hom)) ≫
      (K.χApp (H.obj a) (H.obj S.monoidalCompanions.unit) ≫
        K.map (H.χApp a S.monoidalCompanions.unit)) ≫
        K.map (H.map (S.monoidalCompanions.tensorUnit.rApp a)))
    (g := S''.monoidalCompanions.tensorUnit.rApp (K.obj (H.obj a)))
    ((H.compData K).δ a).hom := by
  dsimp only [compData, data, SymBicatComp.compMonoidal, SymBicatComp.compDelta,
    Pseudofunctor.mapComp₃]
  infer_instance

/-- A comparison of tensor products of a composite is marked. -/
@[reducible]
def markedCompChi (a b : B) : S''.companions.toCompanions.Marked ((H.compData K).χApp a b) :=
  inferInstanceAs (S''.companions.toCompanions.Marked
    (K.χApp (H.obj a) (H.obj b) ≫ K.map (H.χApp a b)))

/-- The comparison of units of a composite is marked. -/
@[reducible]
def markedCompIota : S''.companions.toCompanions.Marked (H.compData K).ι.hom :=
  inferInstanceAs (S''.companions.toCompanions.Marked (K.ι.hom ≫ K.map H.ι.hom))

/-- The transformation from a functor to the composite of two functors. -/
def compTransformation (L : StrictTensorHom S S'')
    (h : L.toPseudofunctor = H.toPseudofunctor.comp K.toPseudofunctor) :
    MonoidalTransformation L.monoidalHomomorphism
      (FurtherNotions.compHomomorphism H.monoidalHomomorphism K.monoidalHomomorphism) :=
  L.transformation (H.compData K) h (mK := fun f _ => K.markedMap (H.map f))
    (mχ := H.markedCompChi K) (mι := H.markedCompIota K) (hω := H.isCanonical_compOmega K)
    (hγ := H.isCanonical_compGamma K) (hδ := H.isCanonical_compDelta K)
    (fun f m => isCanonical_image_comp H.toPseudofunctor K.toPseudofunctor f (m := m))
    (fun f g => (K.isSquare_χNat (H.map f) (H.map g)).paste (K.isSquare_map (H.isSquare_χNat f g)))
    (FurtherNotions.compHomomorphism H.monoidalHomomorphism K.monoidalHomomorphism).hta1
    (FurtherNotions.compHomomorphism H.monoidalHomomorphism K.monoidalHomomorphism).hta2

/-- The cells of the identity. -/
@[reducible]
def idData (S : StrictTensor B) : MonoidalHomomorphismData S.monoidalCompanions.tensorUnit
    S.monoidalCompanions.tensorUnit :=
  SymBicatId.monoidalId S.monoidalCompanions.tensorUnit

/-- The associativity cells of the identity are canonical. -/
theorem isCanonical_idOmega (a b c : B) : S.companions.toCompanions.IsCanonical
    (f := S.companions.tensor.map (𝟙 (S.companions.tensor.obj (a, b)) ×ₘ 𝟙 c) ≫ 𝟙 _ ≫
      S.monoidalCompanions.tensorAssociator.assocApp a b c)
    (g := S.monoidalCompanions.tensorAssociator.assocApp a b c ≫
      S.companions.tensor.map (𝟙 a ×ₘ 𝟙 (S.companions.tensor.obj (b, c))) ≫ 𝟙 _)
    ((idData S).ω a b c).hom := by
  dsimp only [idData, SymBicatId.monoidalId, SymBicatId.omega]
  infer_instance

/-- The left unit cells of the identity are canonical. -/
theorem isCanonical_idGamma (a : B) : S.companions.toCompanions.IsCanonical
    (f := S.monoidalCompanions.tensorUnit.lApp a)
    (g := S.companions.tensor.map (𝟙 S.monoidalCompanions.unit ×ₘ 𝟙 a) ≫ 𝟙 _ ≫
      S.monoidalCompanions.tensorUnit.lApp a) ((idData S).γ a).hom := by
  dsimp only [idData, SymBicatId.monoidalId, SymBicatId.gamma]
  infer_instance

/-- The right unit cells of the identity are canonical. -/
theorem isCanonical_idDelta (a : B) : S.companions.toCompanions.IsCanonical
    (f := S.companions.tensor.map (𝟙 a ×ₘ 𝟙 S.monoidalCompanions.unit) ≫ 𝟙 _ ≫
      S.monoidalCompanions.tensorUnit.rApp a)
    (g := S.monoidalCompanions.tensorUnit.rApp a) ((idData S).δ a).hom := by
  dsimp only [idData, SymBicatId.monoidalId, SymBicatId.delta]
  infer_instance

/-- The transformation from a functor to the identity. -/
def idTransformation (L : StrictTensorHom S S) (h : L.toPseudofunctor = Pseudofunctor.id B) :
    MonoidalTransformation L.monoidalHomomorphism
      (.ofData (SymBicatId.monoidalId S.monoidalBicategory.tensorUnit)
        (SymBicatId.monoidalId_hta1 S.monoidalBicategory)
        (SymBicatId.monoidalId_hta2 S.monoidalBicategory)) :=
  L.transformation (idData S) h (mK := fun _ m => m)
    (mχ := fun a b => S.companions.toCompanions.markedId (S.companions.tensor.obj (a, b)))
    (mι := S.companions.toCompanions.markedId S.unit) (hω := isCanonical_idOmega)
    (hγ := isCanonical_idGamma) (hδ := isCanonical_idDelta)
    (fun f m => isCanonical_image_id f (m := m))
    (fun f g => S.companions.toCompanions.isSquare_idNat (S.companions.tensor.map (f ×ₘ g)))
    (SymBicatId.monoidalId_hta1 S.monoidalBicategory)
    (SymBicatId.monoidalId_hta2 S.monoidalBicategory)

end StrictTensorHom

end CategoryTheory.Bicategory

namespace HigherFusion.LinearGrayCat

open FurtherNotions.CentralEnd FurtherProofs.MultifusionClassification DefectTQFT.Pasting

variable {k : Type w} [Field k] {C D E : LinearGrayCat.{w, u} k (Fin 1)}

/-- The pseudofunctor of a composite is the composite of the pseudofunctors. -/
theorem toPseudofunctor_comp (Φ : C ⟶ D) (Ψ : D ⟶ E) :
    (Functor.strictTensorHom 0 (Φ ≫ Ψ)).toPseudofunctor =
      (Functor.strictTensorHom 0 Φ).toPseudofunctor.comp
        (Functor.strictTensorHom 0 Ψ).toPseudofunctor := by
  refine pseudofunctor_ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun x => ?_)
    (fun f g => ?_)
  · obtain ⟨e, h⟩ := exists_comp_eqToHom (exists_map₂_eqToHom
      (Functor.strictTensorHom 0 Ψ).toPseudofunctor ((Functor.fn Φ 0 0).exists_mapId_eq x))
      ((Functor.fn Ψ 0 0).exists_mapId_eq _)
    exact heq_of_eq h.symm
  · obtain ⟨e, h⟩ := exists_comp_eqToHom (exists_map₂_eqToHom
      (Functor.strictTensorHom 0 Ψ).toPseudofunctor ((Functor.fn Φ 0 0).exists_mapComp_eq f g))
      ((Functor.fn Ψ 0 0).exists_mapComp_eq _ _)
    exact heq_of_eq h.symm

/-- The pseudofunctor of an identity is the identity. -/
theorem toPseudofunctor_id (C : LinearGrayCat.{w, u} k (Fin 1)) :
    (Functor.strictTensorHom 0 (𝟙 C)).toPseudofunctor = Pseudofunctor.id (C.hom 0 0) :=
  pseudofunctor_ext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun _ _ => HEq.rfl)

/-- **A composite of strict functors is the composite of their monoidal homomorphisms**, up to a
transformation whose cells are identities. -/
theorem exists_strictComp (Φ : C ⟶ D) (Ψ : D ⟶ E) :
    ∃ θ : MonoidalTransformation (strictHom (Φ ≫ Ψ))
        (FurtherNotions.compHomomorphism (strictHom Φ) (strictHom Ψ)),
      (∀ a, ∃ d, arr (θ.app a) = idArr d) ∧
      (∀ {a b : C.hom 0 0} (f : a ⟶ b), ∃ e, (θ.naturality f).hom = eqToHom e) ∧
      ∃ e, θ.unitMod.hom = eqToHom e :=
  ⟨(Functor.strictTensorHom 0 Φ).compTransformation (Functor.strictTensorHom 0 Ψ) _
      (toPseudofunctor_comp Φ Ψ),
    fun _ => ⟨_, arr_eqToHom rfl⟩, fun f => exists_naturalOfEq _ f,
    exists_of_isCanonical (exists_iso_comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_map Ψ ⟨rfl, rfl⟩))
      ((Functor.strictTensorHom 0 (Φ ≫ Ψ)).isCanonical_transUnit
        ((Functor.strictTensorHom 0 Φ).compData (Functor.strictTensorHom 0 Ψ))
        (toPseudofunctor_comp Φ Ψ)
        (mι := (Functor.strictTensorHom 0 Φ).markedCompIota (Functor.strictTensorHom 0 Ψ)))⟩

/-- **The identity is the identity monoidal homomorphism**, up to a transformation whose cells are
identities. -/
theorem exists_strictId (C : LinearGrayCat.{w, u} k (Fin 1)) :
    ∃ θ : MonoidalTransformation (strictHom (𝟙 C)) (idHom _),
      (∀ a, ∃ d, arr (θ.app a) = idArr d) ∧
      (∀ {a b : C.hom 0 0} (f : a ⟶ b), ∃ e, (θ.naturality f).hom = eqToHom e) ∧
      ∃ e, θ.unitMod.hom = eqToHom e :=
  ⟨StrictTensorHom.idTransformation _ (toPseudofunctor_id C),
    fun _ => ⟨_, arr_eqToHom rfl⟩, fun f => exists_naturalOfEq _ f,
    exists_of_isCanonical (exists_iso_comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      ((Functor.strictTensorHom 0 (𝟙 C)).isCanonical_transUnit
        (StrictTensorHom.idData (C.strictTensor 0)) (toPseudofunctor_id C)
        (mι := (C.strictTensor 0).companions.toCompanions.markedId _))⟩

end HigherFusion.LinearGrayCat
