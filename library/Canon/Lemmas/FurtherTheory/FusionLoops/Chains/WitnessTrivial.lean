import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.ActionSpaces
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.ConstantImages
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.MarkedMap
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.TCReading
import Canon.Lemmas.HigherFusion.GappedBoundary.LiftedInterchange

/-!
# Trivialised 1-morphisms among the witnesses

* `isEquivalence_homFunctor_comp`: if a composite of two maps of marked spaces is a third one that
  is an equivalence on the edges between two marks, so is the composite of their functors.
* `OverWitnesses`: the witnesses at arrows with a contraction of their target.
* `isJointlyFullyFaithful_overWitnesses`: the first and second legs are jointly fully faithful.
* `isSurjectiveOnTrivialised_overWitnesses`: the composite leg is full and essentially surjective
  on trivialised 1-morphisms.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge

open _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {k : IsMarked σ} {k' : IsMarked σ'} {k'' : IsMarked σ''}
  (F : MarkMap k k') (G : MarkMap k' k'') (K : MarkMap k k'')

/-- An edge between marks, between equal marks. -/
def recastArr {a b a' b' : MarkedBicat k} (f : MarkedArr k a b) (ha : a.mark = a'.mark)
    (hb : b.mark = b'.mark) : MarkedArr k a' b' :=
  ⟨f.edge, f.start_eq.trans ha, f.end_eq.trans hb⟩

/-- Cells between points with equal arrows, after identities of names, are equal. -/
theorem arrow_injective_transport {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (hp : p = p') (hq : q' = q) (f : p ⟶ q) (f' : p' ⟶ q')
    (h : HoPoint.arrow f = HoPoint.arrow f') : f = eqToHom hp ≫ f' ≫ eqToHom hq := by
  subst hp hq
  simpa using HoPoint.arrow_injective h

/-- If a composite of two maps of marked spaces is a third one that is an equivalence on the
edges between two marks, so is the composite of their functors. -/
theorem isEquivalence_homFunctor_comp (hs : F.space ≫ G.space = K.space) (a b : MarkedBicat k)
    (ha : (G.obj (F.obj a)).mark = (K.obj a).mark) (hb : (G.obj (F.obj b)).mark = (K.obj b).mark)
    [(K.homFunctor a b).IsEquivalence] :
    (F.homFunctor a b ⋙ G.homFunctor (F.obj a) (F.obj b)).IsEquivalence := by
  let C := F.homFunctor a b ⋙ G.homFunctor (F.obj a) (F.obj b)
  have e : ∀ f : a ⟶ b, (⟨(C.obj f).edge⟩ : HoPoint (k''.isPinned.segal 1)) =
      ⟨((K.homFunctor a b).obj f).edge⟩ := fun f =>
    congrArg HoPoint.mk (congrArg (fun φ => mapPoint φ f.edge) hs)
  have key : ∀ {f g : a ⟶ b} (φ : f ⟶ g), (C.map φ : (⟨(C.obj f).edge⟩ :
      HoPoint (k''.isPinned.segal 1)) ⟶ ⟨(C.obj g).edge⟩) =
        eqToHom (e f) ≫ (K.homFunctor a b).map φ ≫ eqToHom (e g).symm := fun {f g} φ => by
    refine arrow_injective_transport _ _ _ _ ?_
    change HoPoint.arrow (G.cell (F.cell φ)) = HoPoint.arrow (K.cell φ)
    refine (k'.isPinned.arrow_mapCell k''.isPinned G.space (F.cell φ)).trans ?_
    refine (congrArg (fun u => HoArrow.map _ u)
      (k.isPinned.arrow_mapCell k'.isPinned F.space φ)).trans ?_
    refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_
      (k.isPinned.arrow_mapCell k''.isPinned K.space φ).symm)
    rw [← hs, NatTrans.comp_app]
  exact
    { faithful := ⟨fun {f g} φ ψ h => (K.homFunctor a b).map_injective <| by
        have h' := (key φ).symm.trans (h.trans (key ψ))
        exact (cancel_mono (eqToHom (e g).symm)).1 ((cancel_epi (eqToHom (e f))).1 h')⟩
      full := ⟨fun {f g} c => by
        obtain ⟨φ, hφ⟩ := (K.homFunctor a b).map_surjective
          (eqToHom (e f).symm ≫ c ≫ eqToHom (e g) :)
        refine ⟨φ, (key φ).trans ?_⟩
        rw [hφ]
        simp⟩
      essSurj := ⟨fun g => by
        let g' : K.obj a ⟶ K.obj b := recastArr g ha hb
        refine ⟨(K.homFunctor a b).objPreimage g', ⟨isoOfCell (eqToIso (e _) ≪≫ ?_)⟩⟩
        exact (BraidedDualizability.Reading.pointFunctor _ _).mapIso
          ((K.homFunctor a b).objObjPreimageIso g')⟩ }

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

open FusionFieldTheory.Dualizable _root_.CobordismLow.DimensionTwo.DualPart
  CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

noncomputable section

namespace HigherFusion

section Generic

variable {B : Type*} [Bicategory B]

/-- Whiskering by an equality of objects is bijective on 2-morphisms. -/
theorem bijective_whiskerRight_eqToHom {a c r : B} (e : c = r) (f g : a ⟶ c) :
    Function.Bijective fun η : f ⟶ g => Bicategory.whiskerRight η (eqToHom e) := by
  subst e
  change Function.Bijective fun η : f ⟶ g => Bicategory.whiskerRight η (𝟙 c)
  have h : (fun η : f ⟶ g => Bicategory.whiskerRight η (𝟙 c)) =
      (Iso.homCongr (Bicategory.rightUnitor f).symm (Bicategory.rightUnitor g).symm) := by
    funext η
    simp
  rw [h]
  exact Equiv.bijective _

/-- An object with the mark of another is that object. -/
theorem markedBicat_ext {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {k : IsMarked σ} {a b : MarkedBicat k}
    (e : a.mark = b.mark) : a = b := by
  cases a
  cases b
  exact congrArg MarkedBicat.mk e

variable {m : ℕ} {A W V V' : NUpleSimplicialSpace.{u} (m + 2)}

/-- A map through the point carries all marks to the mark of that point. -/
theorem mapPoint_eq_objMark (g : A ⟶ W) (φ : W ⟶ V) (p : V.Obj)
    (e : g ≫ φ = toPoint A ≫ spacePoint V p) (x : levelPoint (A.cells 1) 0) :
    mapPoint (Bridge.cellsMap 1 φ) (mapPoint (Bridge.cellsMap 1 g) x) = objMark V p := by
  let q : (pointFold.{u} (m := m)).Obj := SSet.stdSimplex.obj₀Equiv.symm 0
  rw [← mapPoint_comp' (Bridge.cellsMap 1 g), ← cellsMap_one_comp, e, cellsMap_one_comp,
    mapPoint_comp', Subsingleton.elim (mapPoint (Bridge.cellsMap 1 (toPoint A)) x)
      (objMark (pointFold.{u} (m := m)) q),
    mapPoint_objMark, objMap_spacePoint]

/-- The legs of a span of pairs are jointly bijective on the cells between two edges. -/
theorem bijective_mapHom₂ {α : W ⟶ V} {β : W ⟶ V'}
    (hs : BraidedDualizability.Reading.IsPairSpan α β)
    (hW : IsCompleteNFoldSegal W) (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V')
    {a a' : MarkedBicat (isMarked_cells hW)} (f g : a ⟶ a') :
    Function.Bijective fun η : f ⟶ g =>
      ((markedMap α hW hV).mapHom₂ η, (markedMap β hW hV').mapHom₂ η) := by
  have := hs.isEquivalence_cells a a'
  exact ⟨fun η η' e => (hs.cellsPairing.mapFunctor a a').map_injective
      (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e)),
    fun p => ((hs.cellsPairing.mapFunctor a a').map_surjective (X := f) (Y := g)
      (Prod.mkHom p.1 p.2)).imp fun η e => Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

/-- The legs of a span of pairs stay jointly fully faithful on chosen objects whose second
image is one object. -/
theorem isJointlyFullyFaithful_induced {α : W ⟶ V} {β : W ⟶ V'}
    (hs : BraidedDualizability.Reading.IsPairSpan α β)
    (hW : IsCompleteNFoldSegal W) (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V')
    {S : Type u} (o : S → MarkedBicat (isMarked_cells hW))
    {r : MarkedBicat (isMarked_cells hV')} (e : ∀ t, (markedMap β hW hV').obj (o t) = r) :
    Lift.IsJointlyFullyFaithful
      ((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
        (markedMap α hW hV).pseudofunctor)
      ((Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp
        (markedMap β hW hV').pseudofunctor)
      fun t => eqToHom (e t) where
  bijective {t t'} f g := by
    have hP := bijective_mapHom₂ hs hW hV hV' f.hom g.hom
    have hw := (Function.bijective_id (α := (markedMap α hW hV).mapHom f.hom ⟶
        (markedMap α hW hV).mapHom g.hom)).prodMap
      (bijective_whiskerRight_eqToHom (e t') ((markedMap β hW hV').mapHom f.hom)
        ((markedMap β hW hV').mapHom g.hom))
    exact (hw.comp hP).comp ⟨fun η η' e => Bicategory.InducedBicategory.hom₂_ext e,
      fun η => ⟨⟨η⟩, rfl⟩⟩

/-- A 1-morphism with the edge of one isomorphic to an identity, followed by the equality of its
target with `r`, is the equality of its source with `r`. -/
def trivOfEdge {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {k : IsMarked σ} {a b r : MarkedBicat k} (f : a ⟶ b)
    (i : a ⟶ a) (ι : i ≅ 𝟙 a) (ea : a = r) (eb : b = r) (e : f.edge = i.edge) :
    f ≫ eqToHom eb ≅ eqToHom ea := by
  subst ea eb
  exact ρ_ f ≪≫ eqToIso (MarkedArr.ext' e) ≪≫ ι

/-- Identities of names respect the trivialisations. -/
theorem whiskerRight_trivOfEdge {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {k : IsMarked σ} {a b r : MarkedBicat k} {f f' : a ⟶ b}
    (i : a ⟶ a) (ι : i ≅ 𝟙 a) (ea : a = r) (eb : b = r) (e : f.edge = i.edge)
    (e' : f'.edge = i.edge) (η : f ⟶ f')
    (hη : (η : (⟨f.edge⟩ : HoPoint (k.isPinned.segal 1)) ⟶ ⟨f'.edge⟩) =
      eqToHom (congrArg HoPoint.mk (e.trans e'.symm))) :
    Bicategory.whiskerRight η (eqToHom eb) ≫ (trivOfEdge f' i ι ea eb e').hom =
      (trivOfEdge f i ι ea eb e).hom := by
  subst ea eb
  obtain rfl : f = f' := MarkedArr.ext' (e.trans e'.symm)
  have hη' : η = 𝟙 f := hη.trans (eqToHom_refl _ _)
  subst hη'
  simp [trivOfEdge]

variable (g : A ⟶ W) (hA : IsCompleteNFoldSegal A) (hW : IsCompleteNFoldSegal W)

/-- A composite that is a levelwise weak equivalence is an equivalence on 1-morphisms. -/
theorem isEquivalence_markedMap_comp (hV : IsCompleteNFoldSegal V) {φ : W ⟶ V} {π : A ⟶ V}
    (e : g ≫ φ = π) (hπ : ∀ K, IsWeakEquivalence (π.app K))
    (t t' : MarkedBicat (isMarked_cells hA)) :
    ((markedMap g hA hW).homFunctor t t' ⋙ (markedMap φ hW hV).homFunctor
      ((markedMap g hA hW).obj t) ((markedMap g hA hW).obj t')).IsEquivalence := by
  have := FusionFieldTheory.isEquivalence_homFunctor_of_isWeakEquivalence
    (fun a => hA.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hA.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun a => hV.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hV.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (ψ := Bridge.cellsMap 1 π) (fun a b => hπ _) t t'
  refine isEquivalence_homFunctor_comp (markedMap g hA hW) (markedMap φ hW hV)
    (markedMap π hA hV) ?_ t t' ?_ ?_
  · exact ((pinnedMap_cellsMap_comp g φ).symm).trans
      (congrArg (fun ψ => pinnedMap (Bridge.cellsMap 1 ψ)) e)
  all_goals exact congrArg (fun ψ => mapPoint (Bridge.cellsMap 1 ψ) _) e

variable (β : W ⟶ V') (p : V'.Obj) (hV' : IsCompleteNFoldSegal V')
  (hβ : g ≫ β = toPoint A ≫ spacePoint V' p)

include hβ in
/-- Images of objects are the point. -/
theorem markedMap_obj_eq_pt (t : MarkedBicat (isMarked_cells hA)) :
    (markedMap β hW hV').obj ((markedMap g hA hW).obj t) = pt hV' p :=
  markedBicat_ext (mapPoint_eq_objMark g β p hβ t.mark)

include hβ in
/-- Images of 1-morphisms have the edge of the image of the identity. -/
theorem edge_mapHom_mapHom {t t' : MarkedBicat (isMarked_cells hA)} (f : t ⟶ t') :
    ((markedMap β hW hV').mapHom ((markedMap g hA hW).mapHom f)).edge =
      ((markedMap β hW hV').mapHom ((markedMap g hA hW).mapHom (𝟙 t))).edge := by
  have h := mapPoint_eq_of_factor (g ≫ β) (spacePoint V' p) hβ f.edge (𝟙 t : t ⟶ t).edge
  rw [pinnedMap_cellsMap_comp] at h
  exact h

/-- The image of an identity is one. -/
def imageIdIso (t : MarkedBicat (isMarked_cells hA)) :
    (markedMap β hW hV').mapHom ((markedMap g hA hW).mapHom (𝟙 t)) ≅
      𝟙 ((markedMap β hW hV').obj ((markedMap g hA hW).obj t)) :=
  (((markedMap β hW hV').homFunctor _ _).mapIso ((markedMap g hA hW).pseudofunctor.mapId t)) ≪≫
    (markedMap β hW hV').pseudofunctor.mapId _

/-- The trivialisation of the image of a 1-morphism. -/
def imageTriv {t t' : MarkedBicat (isMarked_cells hA)} (f : t ⟶ t') :
    (markedMap β hW hV').mapHom ((markedMap g hA hW).mapHom f) ≫
        eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t') ≅
      eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t) :=
  trivOfEdge _ _ (imageIdIso g hA hW β hV' t) _ _ (edge_mapHom_mapHom g hA hW β p hV' hβ f)

include hβ in
/-- Images of 2-morphisms respect the trivialisations. -/
theorem whiskerRight_imageTriv {t t' : MarkedBicat (isMarked_cells hA)} {f f' : t ⟶ t'}
    (φ : f ⟶ f') :
    Bicategory.whiskerRight ((markedMap β hW hV').mapHom₂ ((markedMap g hA hW).mapHom₂ φ))
        (eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t')) ≫
          (imageTriv g hA hW β p hV' hβ f').hom =
      (imageTriv g hA hW β p hV' hβ f).hom := by
  refine whiskerRight_trivOfEdge _ _ _ _ _ _ _ (HoPoint.arrow_injective ?_)
  have h := congrArg HoPoint.arrow (mapCell_eq_eqToHom_of_factor (g ≫ β) (spacePoint V' p) hβ
    (isMarked_cells hA).isPinned (isMarked_cells hV').isPinned rfl rfl φ)
  refine ((isMarked_cells hW).isPinned.arrow_mapCell (isMarked_cells hV').isPinned _ _).trans ?_
  refine (congrArg (fun a => HoArrow.map _ a)
    ((isMarked_cells hA).isPinned.arrow_mapCell (isMarked_cells hW).isPinned _ φ)).trans ?_
  refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_ (h.trans ?_))
  · rw [IsPinned.arrow_mapCell, pinnedMap_cellsMap_comp, NatTrans.comp_app]
    rfl
  · exact arrow_eqToHom_congr _ _
      (congrArg HoPoint.mk (by rw [pinnedMap_cellsMap_comp]; rfl))
      (congrArg HoPoint.mk (by rw [pinnedMap_cellsMap_comp]; rfl))

/-- The witnesses at arrows, as an induced bicategory. -/
abbrev InducedWitnesses : Type u :=
  Bicategory.InducedBicategory (MarkedBicat (isMarked_cells hW)) (markedMap g hA hW).obj

/-- The image of a 1-morphism of arrows with its trivialisation. -/
def liftedTriv (t t' : InducedWitnesses g hA hW) (f : MarkedArr (isMarked_cells hA) t t') :
    Lift.Trivialised
      ((Bicategory.InducedBicategory.forget (F := (markedMap g hA hW).obj)).toPseudofunctor.comp
        (markedMap β hW hV').pseudofunctor)
      (fun t => eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t))
      t t' :=
  ⟨Bicategory.InducedBicategory.mkHom ((markedMap g hA hW).mapHom f),
    imageTriv g hA hW β p hV' hβ f⟩

/-- Every trivialised 1-morphism is, compatibly, the image of a 1-morphism of arrows. -/
theorem exists_iso_liftedTriv {α : W ⟶ V}
    (hs : BraidedDualizability.Reading.IsPairSpan α β) (hV : IsCompleteNFoldSegal V)
    {π : A ⟶ V} (hπ : ∀ K, IsWeakEquivalence (π.app K)) (hα : g ≫ α = π)
    {t t' : InducedWitnesses g hA hW}
    (h : Lift.Trivialised
      ((Bicategory.InducedBicategory.forget (F := (markedMap g hA hW).obj)).toPseudofunctor.comp
        (markedMap β hW hV').pseudofunctor)
      (fun t => eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t)) t t') :
    ∃ f, ∃ e : h.hom ≅ (liftedTriv g hA hW β p hV' hβ t t' f).hom,
      Bicategory.whiskerRight
          (((Bicategory.InducedBicategory.forget
            (F := (markedMap g hA hW).obj)).toPseudofunctor.comp
              (markedMap β hW hV').pseudofunctor).map₂ e.hom)
          (eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t')) ≫
        (liftedTriv g hA hW β p hV' hβ t t' f).triv.hom = h.triv.hom := by
  let t₀ : MarkedBicat (isMarked_cells hA) := t
  let t₀' : MarkedBicat (isMarked_cells hA) := t'
  let C := (markedMap g hA hW).homFunctor t₀ t₀' ⋙ (markedMap α hW hV).homFunctor _ _
  have : C.IsEquivalence := isEquivalence_markedMap_comp g hA hW hV hα hπ t₀ t₀'
  have hb := isJointlyFullyFaithful_induced hs hW hV hV' (markedMap g hA hW).obj
    (markedMap_obj_eq_pt g hA hW β p hV' hβ)
  refine ⟨C.objPreimage ((markedMap α hW hV).mapHom h.hom.hom),
    Lift.liftIso hb (f := h.hom)
      (g := (liftedTriv g hA hW β p hV' hβ t t' (C.objPreimage _)).hom)
      (C.objObjPreimageIso _).symm
      (h.triv ≪≫ (liftedTriv g hA hW β p hV' hβ t t' _).triv.symm), ?_⟩
  exact (congrArg (fun u => u ≫ _) (Lift.map₂_liftIso_second hb _ _)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun u => h.triv.hom ≫ u) (Iso.inv_hom_id _)).trans (Category.comp_id _)))

/-- Conjugating back a conjugate gives it back. -/
theorem conjugate_back {E : Type*} [Category E] {a a' b b' : E} (e : a ≅ a') (e' : b ≅ b')
    (φ : a ⟶ b) : e.hom ≫ (e.inv ≫ φ ≫ e'.hom) ≫ e'.inv = φ := by simp

/-- Conjugates respect trivialisations. -/
theorem conjugate_triv {E : Type*} [Category E] {a a' b b' r : E} {i : a ⟶ a'} {j : a' ⟶ b'}
    {k : b' ⟶ b} {k' : b ⟶ b'} {ta : a ⟶ r} {ta' : a' ⟶ r} {tb : b ⟶ r} {tb' : b' ⟶ r}
    (hk : k ≫ k' = 𝟙 b') (h : i ≫ ta' = ta) (hj : j ≫ tb' = ta') (h' : k' ≫ tb' = tb) :
    (i ≫ j ≫ k) ≫ tb = ta := by
  rw [← h', Category.assoc, Category.assoc, reassoc_of% hk, hj, h]

/-- **The composite leg is surjective on trivialised 1-morphisms.** -/
theorem isSurjectiveOnTrivialised_induced {α γ : W ⟶ V}
    (hs : BraidedDualizability.Reading.IsPairSpan α β) (hV : IsCompleteNFoldSegal V)
    {π : A ⟶ V} (hπ : ∀ K, IsWeakEquivalence (π.app K)) (hα : g ≫ α = π) (hγ : g ≫ γ = π)
    (t t' : InducedWitnesses g hA hW) :
    Lift.IsSurjectiveOnTrivialised
      ((Bicategory.InducedBicategory.forget (F := (markedMap g hA hW).obj)).toPseudofunctor.comp
        (markedMap β hW hV').pseudofunctor)
      (fun t => eqToHom (markedMap_obj_eq_pt g hA hW β p hV' hβ t))
      ((Bicategory.InducedBicategory.forget (F := (markedMap g hA hW).obj)).toPseudofunctor.comp
        (markedMap γ hW hV).pseudofunctor) t t' := by
  let t₀ : MarkedBicat (isMarked_cells hA) := t
  let t₀' : MarkedBicat (isMarked_cells hA) := t'
  let C := (markedMap g hA hW).homFunctor t₀ t₀' ⋙ (markedMap γ hW hV).homFunctor _ _
  have : C.IsEquivalence := isEquivalence_markedMap_comp g hA hW hV hγ hπ t₀ t₀'
  refine ⟨fun q => ⟨liftedTriv g hA hW β p hV' hβ t t' (C.objPreimage q),
    ⟨C.objObjPreimageIso q⟩⟩, fun h h' φ => ?_⟩
  let G := (Bicategory.InducedBicategory.forget
    (F := (markedMap g hA hW).obj)).toPseudofunctor.comp (markedMap β hW hV').pseudofunctor
  let H := (Bicategory.InducedBicategory.forget
    (F := (markedMap g hA hW).obj)).toPseudofunctor.comp (markedMap γ hW hV).pseudofunctor
  obtain ⟨f, e, he⟩ := exists_iso_liftedTriv g hA hW β p hV' hβ hs hV hπ hα h
  obtain ⟨f', e', he'⟩ := exists_iso_liftedTriv g hA hW β p hV' hβ hs hV hπ hα h'
  obtain ⟨χ, hχ⟩ := C.map_surjective (X := show t₀ ⟶ t₀' from f) (Y := show t₀ ⟶ t₀' from f')
    (H.map₂ e.inv ≫ φ ≫ H.map₂ e'.hom :)
  let ψ : (liftedTriv g hA hW β p hV' hβ t t' f).hom ⟶
      (liftedTriv g hA hW β p hV' hβ t t' f').hom :=
    Bicategory.InducedBicategory.mkHom₂ ((markedMap g hA hW).mapHom₂ χ)
  refine ⟨e.hom ≫ ψ ≫ e'.inv, ?_, ?_⟩
  · rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Bicategory.comp_whiskerRight,
      Bicategory.comp_whiskerRight]
    refine conjugate_triv ?_ he (whiskerRight_imageTriv g hA hW β p hV' hβ χ) he'
    rw [← Bicategory.comp_whiskerRight, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight]
  · rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
    exact (congrArg (fun u => H.map₂ e.hom ≫ u ≫ H.map₂ e'.inv) hχ).trans
      (conjugate_back (H.map₂Iso e) (H.map₂Iso e') φ)

end Generic

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} (u x : X.Obj)
  (hX : IsCompleteNFoldSegal X)

/-- The map to the witnesses, in the homotopy bicategories. -/
abbrev overMap : MarkMap (isMarked_cells (isCompleteNFoldSegal_arrowOver u x hX))
    (isMarked_cells (isCompleteNFoldSegal_witness u x hX)) :=
  markedMap (overWitness u x) (isCompleteNFoldSegal_arrowOver u x hX)
    (isCompleteNFoldSegal_witness u x hX)

/-- The witnesses at arrows with a contraction of their target. -/
abbrev OverWitnesses : Type u :=
  Bicategory.InducedBicategory (MarkedBicat (isMarked_cells (isCompleteNFoldSegal_witness u x hX)))
    (overMap u x hX).obj

/-- The first leg. -/
abbrev firstLeg : MarkMap (isMarked_cells (isCompleteNFoldSegal_witness u x hX))
    (isMarked_cells (isCompleteNFoldSegal_homSpace hX u x)) :=
  markedMap (witnessFirst u x) (isCompleteNFoldSegal_witness u x hX)
    (isCompleteNFoldSegal_homSpace hX u x)

/-- The second leg. -/
abbrev secondLeg : MarkMap (isMarked_cells (isCompleteNFoldSegal_witness u x hX))
    (isMarked_cells (isCompleteNFoldSegal_homSpace hX x x)) :=
  markedMap (witnessSecond u x) (isCompleteNFoldSegal_witness u x hX)
    (isCompleteNFoldSegal_homSpace hX x x)

/-- The composite leg. -/
abbrev compositeLeg : MarkMap (isMarked_cells (isCompleteNFoldSegal_witness u x hX))
    (isMarked_cells (isCompleteNFoldSegal_homSpace hX u x)) :=
  markedMap (witnessComposite u x) (isCompleteNFoldSegal_witness u x hX)
    (isCompleteNFoldSegal_homSpace hX u x)

/-- The first leg at arrows with a contraction of their target. -/
abbrev overFirst : Pseudofunctor (OverWitnesses u x hX)
    (MarkedBicat (isMarked_cells (isCompleteNFoldSegal_homSpace hX u x))) :=
  (Bicategory.InducedBicategory.forget.toPseudofunctor).comp (firstLeg u x hX).pseudofunctor

/-- The second leg at arrows with a contraction of their target. -/
abbrev overSecond : Pseudofunctor (OverWitnesses u x hX)
    (MarkedBicat (isMarked_cells (isCompleteNFoldSegal_homSpace hX x x))) :=
  (Bicategory.InducedBicategory.forget.toPseudofunctor).comp (secondLeg u x hX).pseudofunctor

/-- The composite leg at arrows with a contraction of their target. -/
abbrev overComposite : Pseudofunctor (OverWitnesses u x hX)
    (MarkedBicat (isMarked_cells (isCompleteNFoldSegal_homSpace hX u x))) :=
  (Bicategory.InducedBicategory.forget.toPseudofunctor).comp (compositeLeg u x hX).pseudofunctor

/-- The identity of `x`, as an object. -/
abbrev idPt : MarkedBicat (isMarked_cells (isCompleteNFoldSegal_homSpace hX x x)) :=
  pt (isCompleteNFoldSegal_homSpace hX x x) (X.idHom x)

/-- The maps to the identity of `x` agree on marks. -/
theorem secondLeg_mark (t : MarkedBicat (isMarked_cells (isCompleteNFoldSegal_arrowOver u x hX))) :
    ((secondLeg u x hX).obj ((overMap u x hX).obj t)).mark =
      (idPt x hX).mark :=
  mapPoint_eq_objMark (overWitness u x) (witnessSecond u x) (X.idHom x)
    (overWitness_comp_second u x) t.mark

/-- The second leg of an object is equal to the identity of `x`. -/
theorem overSecond_obj (t : OverWitnesses u x hX) : (overSecond u x hX).obj t = idPt x hX :=
  markedBicat_ext (secondLeg_mark u x hX _)

/-- The comparisons with the identity of `x`. -/
def overBase (t : OverWitnesses u x hX) : (overSecond u x hX).obj t ⟶ idPt x hX :=
  eqToHom (overSecond_obj u x hX t)

/-- **The first and second legs are jointly fully faithful.** -/
theorem isJointlyFullyFaithful_overWitnesses :
    Lift.IsJointlyFullyFaithful (overFirst u x hX) (overSecond u x hX) (overBase u x hX) :=
  isJointlyFullyFaithful_induced (m := n) (W := WitnessSpace u x) (V := X.homSpace u x)
    (V' := X.homSpace x x) (α := witnessFirst u x) (β := witnessSecond u x)
    (isPairSpan_witness u x hX)
    (isCompleteNFoldSegal_witness u x hX) (isCompleteNFoldSegal_homSpace hX u x)
    (isCompleteNFoldSegal_homSpace hX x x) (overMap u x hX).obj (r := idPt x hX)
    (overSecond_obj u x hX)

/-- **The composite leg is full and essentially surjective on trivialised 1-morphisms.** -/
theorem isSurjectiveOnTrivialised_overWitnesses (t t' : OverWitnesses u x hX) :
    Lift.IsSurjectiveOnTrivialised (overSecond u x hX) (overBase u x hX) (overComposite u x hX)
      t t' :=
  isSurjectiveOnTrivialised_induced (m := n) (A := ArrowOver u x) (W := WitnessSpace u x)
    (V := X.homSpace u x) (V' := X.homSpace x x) (overWitness u x)
    (isCompleteNFoldSegal_arrowOver u x hX) (isCompleteNFoldSegal_witness u x hX)
    (witnessSecond u x) (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    (overWitness_comp_second u x) (isPairSpan_witness u x hX)
    (isCompleteNFoldSegal_homSpace hX u x) (isWeakEquivalence_arrowOverFst u x hX)
    (overWitness_comp_first u x) (overWitness_comp_composite u x) t t'

end HigherFusion

end

end FurtherTheory.FusionLoops
