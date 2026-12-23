import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.Lemmas.Bicategory.OverTransformation
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject

/-!
# Transformations pass back along a local equivalence

Let `P` be a homomorphism of bicategories that is an equivalence on every category of 1-morphisms,
and let `G` and `H` be homomorphisms to its source. Every transformation between the composites of
`G` and `H` with `P` is isomorphic to the image of a transformation from `G` to `H`. More generally
`G P` may be replaced by a homomorphism `Q` with a transformation to `G P` whose components are
equivalences; and if the given transformation is an equivalence, so is the one over it.

## Main results

* `FurtherProofs.EmergentFermions.exists_transBetweenEnds`: the transformation over a given one.
* `FurtherProofs.EmergentFermions.exists_equivalenceBetweenEnds`: the same for equivalences.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- A cell that lies over a naturality cell `θ`, with an identity as second end, satisfies the
modification law with `θ`. -/
private theorem whiskerLeft_comp_of_overCell (P : A ⥤ᵖ D) {z z' : D} {X X' Y Y' : A} {u : z ⟶ z'}
    {e : z ⟶ P.obj X} {e' : z' ⟶ P.obj X'} {g : X ⟶ X'} {t : X ⟶ Y} {t' : X' ⟶ Y'} {h : Y ⟶ Y'}
    {q : z ⟶ P.obj Y} {q' : z' ⟶ P.obj Y'} {ν : u ≫ e' ≅ e ≫ P.map g} {n : q ≫ 𝟙 _ ≅ e ≫ P.map t}
    {n' : q' ≫ 𝟙 _ ≅ e' ≫ P.map t'} {s : g ≫ t' ≅ t ≫ h} {θ : u ≫ q' ⟶ q ≫ P.map h}
    (H : P.OverCell (P.compOver ν n') (P.compOver n (idNat (P.map h))) θ s.hom) :
    u ◁ (n'.inv ≫ (ρ_ q').hom) ≫ θ =
      ((α_ _ _ _).inv ≫ ν.hom ▷ P.map t' ≫ (α_ _ _ _).hom ≫ e ◁ (P.mapSquare s).hom ≫
        (α_ _ _ _).inv) ≫ (n.inv ≫ (ρ_ q).hom) ▷ P.map h := by
  have h₁ := H =≫ e ◁ (P.mapComp t h).hom
  simp only [compOver, sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at h₁
  have h₂ : θ ≫ ((ρ_ q).inv ≫ n.hom) ▷ P.map h ≫ (α_ _ _ _).hom =
      u ◁ ((ρ_ q').inv ≫ n'.hom) ≫ (α_ _ _ _).inv ≫ ν.hom ▷ P.map t' ≫ (α_ _ _ _).hom ≫
        e ◁ (P.mapSquare s).hom := by
    calc
      _ = (ρ_ _).inv ≫ (θ ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
          q ◁ ((ρ_ (P.map h)).hom ≫ (λ_ (P.map h)).inv) ≫ (α_ _ _ _).inv ≫ n.hom ▷ P.map h ≫
            (α_ _ _ _).hom) := by bicategory
      _ = _ := by
        rw [h₁]
        simp [mapSquare]
  have := u ◁ (n'.inv ≫ (ρ_ q').hom) ≫= h₂ =≫ ((α_ _ _ _).inv ≫ (n.inv ≫ (ρ_ q).hom) ▷ P.map h)
  simpa using this

variable (P : A ⥤ᵖ D) [∀ a b : A, (P.mapFunctor a b).IsEquivalence] {G H : C ⥤ᵖ A} {Q : C ⥤ᵖ D}

/-- **Transformations pass back between ends that are equivalences.** -/
theorem exists_transBetweenEnds (E : Q ⟶ G.comp P) (hE : ∀ c, Bicategory.IsEquivalence (E.app c))
    (θ : Q ⟶ H.comp P) : ∃ η : G ⟶ H, Nonempty (E ≫ StrongTrans.postWhisker η P ≅ θ) := by
  let e (c : C) : Q.obj c ⟶ P.obj (G.obj c) := E.app c
  let q (c : C) : Q.obj c ⟶ P.obj (H.obj c) := θ.app c
  have he (c : C) : Bicategory.IsEquivalence (e c) := hE c
  choose t ht using fun c => P.exists_over (he c) (q c) (𝟙 (P.obj (H.obj c)))
  let n c := (ht c).some
  let s {c c' : C} (f : c ⟶ c') : G.map f ≫ t c' ≅ t c ≫ H.map f :=
    P.reflect₂Iso (he c) (P.compOver (E.naturality f) (n c'))
      (P.compOver (n c) (idNat (P.map (H.map f)))) (θ.naturality f)
  have hs {c c' : C} (f : c ⟶ c') : P.OverCell (P.compOver (E.naturality f) (n c'))
      (P.compOver (n c) (idNat (P.map (H.map f)))) (θ.naturality f).hom (s f).hom :=
    P.overCell_reflect₂ (he c) _ _ _
  have h₁ {c c' : C} {f g : c ⟶ c'} (β : f ⟶ g) :
      P.OverCell (E.naturality f) (E.naturality g) (Q.map₂ β) (G.map₂ β) :=
    E.naturality_naturality β
  have h₂ (c : C) : P.OverCell (idNat (P.map (H.map (𝟙 c)))) (P.idOver (𝟙 _))
      ((H.comp P).mapId c).hom (H.mapId c).hom := by
    have := (P.overCell_map₂ (H.mapId c).hom).comp (P.overCell_mapId _)
    rwa [Category.comp_id] at this
  have h₃ {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c'') : P.OverCell (idNat (P.map (H.map (f ≫ g))))
      (P.compOver (idNat (P.map (H.map f))) (idNat (P.map (H.map g))))
      ((H.comp P).mapComp f g).hom (H.mapComp f g).hom := by
    have := (P.overCell_map₂ (H.mapComp f g).hom).comp (P.overCell_mapComp _ _)
    rwa [Category.comp_id] at this
  let η : G ⟶ H :=
    { app := t
      naturality := s
      naturality_naturality := fun {c c' f g} β =>
        OverCell.unique (he c) (((h₁ β).whiskerRight (n c')).comp (hs g))
          ((hs f).comp ((P.overCell_map₂ (H.map₂ β)).whiskerLeft (n c)))
          (θ.naturality_naturality β)
      naturality_id := fun c =>
        OverCell.unique (he c) ((hs (𝟙 c)).comp ((h₂ c).whiskerLeft (n c)))
          (((overCell_naturality_id E c).whiskerRight (n c)).comp
            ((OverCell.leftUnitor_hom (n c)).comp (OverCell.rightUnitor_inv (n c))))
          (θ.naturality_id c)
      naturality_comp := fun {c c' c''} f g =>
        OverCell.unique (he c) ((hs (f ≫ g)).comp ((h₃ f g).whiskerLeft (n c)))
          (((overCell_naturality_comp E f g).whiskerRight (n c'')).comp <|
            (OverCell.associator_hom _ _ _).comp <| ((hs g).whiskerLeft _).comp <|
            (OverCell.associator_inv _ _ _).comp <| ((hs f).whiskerRight _).comp
              (OverCell.associator_hom _ _ _))
          (θ.naturality_comp f g) }
  exact ⟨η, ⟨StrongTrans.isoMk (fun c => (n c).symm ≪≫ ρ_ (q c)) fun f =>
    whiskerLeft_comp_of_overCell P (hs f)⟩⟩

/-- **Equivalences pass back between ends that are equivalences.** -/
theorem exists_equivalenceBetweenEnds (E : Q ⟶ G.comp P)
    (hE : ∀ c, Bicategory.IsEquivalence (E.app c)) (θ : Q ⟶ H.comp P)
    (hθ : ∀ c, Bicategory.IsEquivalence (θ.app c)) :
    ∃ η : Bicategory.Equivalence G H, Nonempty (E ≫ StrongTrans.postWhisker η.hom P ≅ θ) := by
  obtain ⟨η, ⟨m⟩⟩ := exists_transBetweenEnds P E hE θ
  obtain ⟨κ, ⟨u⟩, ⟨c⟩⟩ := StrongTrans.isEquivalence_of_app η fun c =>
    P.isEquivalence_of_over (hE c) (isEquivalence_id _) (hθ c)
      (ρ_ _ ≪≫ (MonoidalBicategory.modIso m c).symm)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, ⟨m⟩⟩

end FurtherProofs.EmergentFermions
