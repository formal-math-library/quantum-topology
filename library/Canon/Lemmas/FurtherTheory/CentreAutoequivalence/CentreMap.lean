/-
Functors to Drinfeld centres: carrying them along equivalences.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorPrecomp
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso
import Canon.Lemmas.TensorCat.SurfaceDefects.CarriedAlong
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The functor of Drinfeld centres of a monoidal equivalence

* `FurtherTheory.centreMap P`: the braided functor of Drinfeld centres that a monoidal equivalence
  `P` induces.
* `FurtherTheory.exists_monoidal_iso_iff`: monoidal functors are monoidally isomorphic exactly when
  their images under two equivalences are.
* `FurtherTheory.isCarriedAlong_of_centralize`: let `L : Z ⥤ Z(E)` be braided and an equivalence
  over `E`, let `R : Y ⥤ Z(E)` have an image that centralizes that of `L`, and let `α : Y ⥤ Z` turn
  `R` into `L` over `E`. Then the product of `L` and `R` depends only on `Z` and `α`: it is carried
  along from the product of the two embeddings of `Z` into its centre.
-/

noncomputable section

universe v u u₁ u₂ u₃ v₁ v₂

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

open TensorCat.DrinfeldCenter (forget halfBraiding ofBraided ofReverseBraided)

/-- A natural transformation is monoidal when its composite with a faithful monoidal functor
is. -/
theorem isMonoidal_of_whiskerRight {X : Type*} [Category* X] [MonoidalCategory X] {Y : Type*}
    [Category* Y] [MonoidalCategory Y] {Z : Type*} [Category* Z] [MonoidalCategory Z]
    {F G : X ⥤ Y} [F.Monoidal] [G.Monoidal] (U : Y ⥤ Z) [U.Monoidal] [U.Faithful] (θ : F ⟶ G)
    [h : NatTrans.IsMonoidal (Functor.whiskerRight θ U)] : NatTrans.IsMonoidal θ where
  unit := U.map_injective ((cancel_epi (Functor.LaxMonoidal.ε U)).1 (by
    simpa [← Functor.map_comp] using h.unit))
  tensor x y := U.map_injective ((cancel_epi (Functor.LaxMonoidal.μ U _ _)).1 (by
    rw [Functor.map_comp, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
    simpa using h.tensor x y))

/-- Monoidal functors are monoidally isomorphic exactly when their images under two equivalences
are. -/
theorem exists_monoidal_iso_iff {X : Type*} [Category* X] [MonoidalCategory X] [BraidedCategory X]
    {X' : Type*} [Category* X'] [MonoidalCategory X'] [BraidedCategory X'] {Y : Type*}
    [Category* Y] [MonoidalCategory Y] {Y' : Type*} [Category* Y'] [MonoidalCategory Y']
    (P : X ⥤ X') [P.Braided] [P.IsEquivalence] (U : Y ⥤ Y') [U.Monoidal] [U.Full] [U.Faithful]
    {F G : X ⥤ Y} [F.Monoidal] [G.Monoidal] {F' G' : X' ⥤ Y'} [F'.Monoidal] [G'.Monoidal]
    (i : F ⋙ U ≅ P ⋙ F') [NatTrans.IsMonoidal i.hom] (j : G ⋙ U ≅ P ⋙ G')
    [NatTrans.IsMonoidal j.hom] :
    (∃ φ : F ≅ G, NatTrans.IsMonoidal φ.hom) ↔ ∃ φ : F' ≅ G', NatTrans.IsMonoidal φ.hom := by
  constructor
  · rintro ⟨φ, _⟩
    let ψ : P ⋙ F' ≅ P ⋙ G' := i.symm ≪≫ Functor.isoWhiskerRight φ U ≪≫ j
    have hψ : NatTrans.IsMonoidal ψ.hom :=
      inferInstanceAs (NatTrans.IsMonoidal (i.inv ≫ Functor.whiskerRight φ.hom U ≫ j.hom))
    let θ := ((Functor.whiskeringLeft X X' Y').obj P).preimageIso ψ
    have hθ : Functor.whiskerLeft P θ.hom = ψ.hom :=
      ((Functor.whiskeringLeft X X' Y').obj P).map_preimage ψ.hom
    have : NatTrans.IsMonoidal (Functor.whiskerLeft P θ.hom) := hθ ▸ hψ
    exact ⟨θ, BraidedFunctor.isMonoidal_of_whiskerLeft (E := P) θ.hom⟩
  · rintro ⟨φ, _⟩
    let ψ : F ⋙ U ≅ G ⋙ U := i ≪≫ Functor.isoWhiskerLeft P φ ≪≫ j.symm
    have hψ : NatTrans.IsMonoidal ψ.hom :=
      inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ Functor.whiskerLeft P φ.hom ≫ j.inv))
    let θ := ((Functor.whiskeringRight X Y Y').obj U).preimageIso ψ
    have hθ : Functor.whiskerRight θ.hom U = ψ.hom :=
      ((Functor.whiskeringRight X Y Y').obj U).map_preimage ψ.hom
    have : NatTrans.IsMonoidal (Functor.whiskerRight θ.hom U) := hθ ▸ hψ
    exact ⟨θ, isMonoidal_of_whiskerRight U θ.hom⟩

section CentreMap

variable {Z : Type u₁} [Category.{v₁} Z] [MonoidalCategory Z] {E : Type u₂} [Category.{v₂} E]
  [MonoidalCategory E] (P : Z ⥤ E) [P.Monoidal] [P.IsEquivalence]

local instance : P.asEquivalence.functor.Monoidal :=
  inferInstanceAs P.Monoidal

/-- The functor of Drinfeld centres that a monoidal equivalence induces. -/
def centreMap : DrinfeldCenter Z ⥤ DrinfeldCenter E :=
  CenterTransport.centerFunctor P.asEquivalence

instance : (centreMap P).Braided :=
  inferInstanceAs (CenterTransport.centerFunctor P.asEquivalence).Braided

instance : (centreMap P).IsEquivalence :=
  let _ := P.asEquivalence.inverseMonoidal
  have := isMonoidal_inverseMonoidal P.asEquivalence
  inferInstanceAs (CenterTransport.centerFunctor P.asEquivalence).IsEquivalence

/-- The half-braiding of an image at an image. -/
theorem halfBraiding_centreMap (z : DrinfeldCenter Z) (x : Z) :
    (halfBraiding ((centreMap P).obj z) (P.obj x)).hom =
      μ P ((forget Z).obj z) x ≫ P.map (halfBraiding z x).hom ≫ δ P x ((forget Z).obj z) :=
  CenterTransport.pushIso_functor_obj P.asEquivalence (show Center Z from z).2 x

/-- The functor of centres lies over the given one. -/
def centreMapForgetIso : forget Z ⋙ P ≅ centreMap P ⋙ forget E :=
  NatIso.ofComponents (fun z => Iso.refl (P.obj ((forget Z).obj z)))
    fun {_ _} f => (Category.comp_id (P.map ((forget Z).map f))).trans
      (Category.id_comp (P.map ((forget Z).map f))).symm

instance : NatTrans.IsMonoidal (centreMapForgetIso P).hom where
  unit := by
    change (ε P ≫ P.map (𝟙 (𝟙_ Z))) ≫ 𝟙 _ = 𝟙 _ ≫ ε P
    simp
  tensor a b := by
    change (μ P ((forget Z).obj a) ((forget Z).obj b) ≫ P.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ P ((forget Z).obj a) ((forget Z).obj b)
    simp

omit [MonoidalCategory Z] [P.Monoidal] in
/-- Morphisms of `E` commute with half-braidings as soon as they do so at the images of `P`. -/
theorem central_of_obj {a b : DrinfeldCenter E} (g : (forget E).obj a ⟶ (forget E).obj b)
    (h : ∀ x : Z, g ▷ P.obj x ≫ (halfBraiding b (P.obj x)).hom =
      (halfBraiding a (P.obj x)).hom ≫ P.obj x ◁ g) (U : E) :
    g ▷ U ≫ (halfBraiding b U).hom = (halfBraiding a U).hom ≫ U ◁ g :=
  CenterTransport.comm_of_functor_obj P.asEquivalence (show Center E from a).2
    (show Center E from b).2 g h U

end CentreMap

section Carried

variable {X : Type u₁} [Category.{v} X] [MonoidalCategory X] {Z : Type u₂} [Category.{v} Z]
  [MonoidalCategory Z] {E : Type u₃} [Category.{v} E] [MonoidalCategory E]

/-- A monoidal isomorphism over the category that commutes with the half-braidings comes from
one of functors to the centre. -/
theorem exists_centre_iso {F G : X ⥤ DrinfeldCenter E} [F.Monoidal] [G.Monoidal]
    (e : F ⋙ forget E ≅ G ⋙ forget E) [he : NatTrans.IsMonoidal e.hom]
    (h : ∀ x U, e.hom.app x ▷ U ≫ (halfBraiding (G.obj x) U).hom =
      (halfBraiding (F.obj x) U).hom ≫ U ◁ e.hom.app x) :
    ∃ i : F ≅ G, NatTrans.IsMonoidal i.hom := by
  have : ∀ x, IsIso (DrinfeldCenter.homMk (e.hom.app x) (h x)) := fun x =>
    have : IsIso ((forget E).map (DrinfeldCenter.homMk (e.hom.app x) (h x))) :=
      inferInstanceAs (IsIso (e.hom.app x))
    isIso_of_reflects_iso _ (forget E)
  let i : F ≅ G := NatIso.ofComponents (fun x => asIso (DrinfeldCenter.homMk (e.hom.app x) (h x)))
    fun f => DrinfeldCenter.hom_ext (e.hom.naturality f)
  have : NatTrans.IsMonoidal (Functor.whiskerRight i.hom (forget E)) := he
  exact ⟨i, isMonoidal_of_whiskerRight (forget E) i.hom⟩

/-- A functor to the centre is carried to its image under the induced functor of centres. -/
theorem isCarriedAlong_of_iso (P : Z ⥤ E) [P.Monoidal] [P.IsEquivalence]
    {K : X ⥤ DrinfeldCenter Z} [K.Monoidal] {O : X ⥤ DrinfeldCenter E} [O.Monoidal]
    (i : K ⋙ centreMap P ≅ O) [NatTrans.IsMonoidal i.hom] : IsCarriedAlong K P O := by
  refine ⟨Functor.isoWhiskerLeft K (centreMapForgetIso P) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i (forget E), inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft K (centreMapForgetIso P).hom ≫
        (Functor.associator K (centreMap P) (forget E)).inv ≫
          Functor.whiskerRight i.hom (forget E))), fun x U => ?_⟩
  have h0 : (Functor.isoWhiskerLeft K (centreMapForgetIso P) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i (forget E)).hom.app x = (forget E).map (i.hom.app x) :=
      (Category.id_comp _).trans (Category.id_comp _)
  rw [h0]
  refine (DrinfeldCenter.halfBraiding_comm (i.hom.app x) (P.obj U)).trans
    ((congrArg (· ≫ _) (halfBraiding_centreMap P (K.obj x) U)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

variable [BraidedCategory Z] (L : Z ⥤ DrinfeldCenter E) [L.Braided]

/-- The half-braidings of the image of a braided functor to a centre, at the image. -/
theorem halfBraiding_of_braided (a b : Z) :
    (halfBraiding (L.obj a) ((L ⋙ forget E).obj b)).hom =
      μ (L ⋙ forget E) a b ≫ (L ⋙ forget E).map (β_ a b).hom ≫ δ (L ⋙ forget E) b a := by
  have h := congrArg (forget E).map (Functor.LaxBraided.braided (F := L) a b)
  rw [Functor.map_comp, Functor.map_comp] at h
  have h' : μ (L ⋙ forget E) a b ≫ (L ⋙ forget E).map (β_ a b).hom =
      (halfBraiding (L.obj a) ((L ⋙ forget E).obj b)).hom ≫ μ (L ⋙ forget E) b a :=
    (congrArg (· ≫ _) (Category.id_comp _)).trans
      (h.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  rw [← Category.assoc, h', Category.assoc, Functor.Monoidal.μ_δ]
  exact (Category.comp_id _).symm

variable [(L ⋙ forget E).IsEquivalence]

/-- A braided functor to the centre of `E` that is an equivalence over `E` is the first embedding
into the centre, carried along. -/
theorem exists_ofBraided_iso :
    ∃ i : ofBraided Z ⋙ centreMap (L ⋙ forget E) ≅ L, NatTrans.IsMonoidal i.hom := by
  let P := L ⋙ forget E
  let e : (ofBraided Z ⋙ centreMap P) ⋙ forget E ≅ L ⋙ forget E :=
    NatIso.ofComponents (fun z => Iso.refl (P.obj z)) fun f =>
      (Category.comp_id (P.map f)).trans (Category.id_comp (P.map f)).symm
  have : NatTrans.IsMonoidal e.hom := by
    refine ⟨?_, fun a b => ?_⟩
    · change (𝟙 _ ≫ ε P ≫ P.map (𝟙 _)) ≫ 𝟙 _ = ε P
      simp
    · change (𝟙 _ ≫ μ P a b ≫ P.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ P a b
      simp
  refine exists_centre_iso e fun z => central_of_obj (a := (centreMap P).obj ((ofBraided Z).obj z))
    (b := L.obj z) P (𝟙 (P.obj z)) fun x => ?_
  exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
    ((Category.id_comp _).trans ((halfBraiding_of_braided L z x).trans ((halfBraiding_centreMap P
      ((ofBraided Z).obj z) x).symm.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)))))

variable {Y : Type u} [Category.{v} Y] [MonoidalCategory Y] (R : Y ⥤ DrinfeldCenter E) [R.Monoidal]
  (hLR : ∀ z y, Centralize (L.obj z) (R.obj y)) (α : Y ⥤ Z) [α.Monoidal]
  (φ : α ⋙ L ⋙ forget E ≅ R ⋙ forget E) [NatTrans.IsMonoidal φ.hom]

include hLR φ

/-- A functor to the centre of `E` whose image centralizes that of `L` and that `α` turns into `L`
is the second embedding into the centre after `α`, carried along. -/
theorem exists_ofReverseBraided_iso :
    ∃ j : (α ⋙ ofReverseBraided Z) ⋙ centreMap (L ⋙ forget E) ≅ R, NatTrans.IsMonoidal j.hom := by
  let P := L ⋙ forget E
  let e : ((α ⋙ ofReverseBraided Z) ⋙ centreMap P) ⋙ forget E ≅ R ⋙ forget E :=
    NatIso.ofComponents (fun y => φ.app y) fun f => φ.hom.naturality f
  have : NatTrans.IsMonoidal e.hom := by
    refine ⟨?_, fun a b => ?_⟩
    · have h : (ε P ≫ P.map (ε α)) ≫ φ.hom.app (𝟙_ Y) = ε (R ⋙ forget E) :=
        NatTrans.IsMonoidal.unit (τ := φ.hom)
      change (𝟙 _ ≫ ε P ≫ P.map (𝟙 _ ≫ ε α)) ≫ φ.hom.app (𝟙_ Y) = _
      rw [← h]
      simp
    · have h : (μ P (α.obj a) (α.obj b) ≫ P.map (μ α a b)) ≫ φ.hom.app (a ⊗ b) =
          (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ μ (R ⋙ forget E) a b :=
        NatTrans.IsMonoidal.tensor (τ := φ.hom) a b
      change (𝟙 _ ≫ μ P (α.obj a) (α.obj b) ≫ P.map (𝟙 _ ≫ μ α a b)) ≫ φ.hom.app (a ⊗ b) = _
      refine Eq.trans ?_ h
      simp
  refine exists_centre_iso e fun y => central_of_obj
    (a := (centreMap P).obj ((ofReverseBraided Z).obj (α.obj y))) (b := R.obj y) P (φ.hom.app y)
      fun x => ?_
  let f : P.obj (α.obj y) ⟶ (forget E).obj (R.obj y) := φ.hom.app y
  have h1 : (halfBraiding (L.obj x) (P.obj (α.obj y))).hom ≫ f ▷ P.obj x ≫
      (halfBraiding (R.obj y) (P.obj x)).hom = P.obj x ◁ f := by
    have h := congrArg (forget E).map (hLR x y)
    rw [Functor.map_comp] at h
    have h' : P.obj x ◁ f ≫ (halfBraiding (L.obj x) ((forget E).obj (R.obj y))).hom =
      (halfBraiding (L.obj x) (P.obj (α.obj y))).hom ≫ f ▷ P.obj x :=
        DrinfeldCenter.halfBraiding_naturality (L.obj x) f
    rw [← reassoc_of% h']
    exact (congrArg (_ ≫ ·) h).trans (Category.comp_id _)
  have h2 : f ▷ P.obj x ≫ (halfBraiding (R.obj y) (P.obj x)).hom =
      (μ P (α.obj y) x ≫ P.map (β_ x (α.obj y)).inv ≫ δ P x (α.obj y)) ≫ P.obj x ◁ f := by
    rw [← h1, halfBraiding_of_braided]
    simp only [Category.assoc]
    rw [Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc]
  exact h2.trans (congrArg (· ≫ _)
    (halfBraiding_centreMap P ((ofReverseBraided Z).obj (α.obj y)) x).symm)

/-- Let `L` be braided and an equivalence over `E`, let the images of `L` and `R` centralize each
other and let `α` turn `R` into `L` over `E`. Then the product of `L` and `R` is carried along from
the product of the two embeddings of `Z` into its centre. -/
theorem isCarriedAlong_of_centralize :
    IsCarriedAlong ((ofBraided Z).prod (α ⋙ ofReverseBraided Z) ⋙ tensor (DrinfeldCenter Z))
      (L ⋙ forget E) (L.prod R ⋙ tensor (DrinfeldCenter E)) := by
  obtain ⟨i, _⟩ := exists_ofBraided_iso L
  obtain ⟨j, _⟩ := exists_ofReverseBraided_iso L R hLR α φ
  have := isMonoidal_prodCompTensorIso (centreMap (L ⋙ forget E)) i j
  exact isCarriedAlong_of_iso (L ⋙ forget E) (prodCompTensorIso (centreMap (L ⋙ forget E)) i j)

end Carried

end FurtherTheory
