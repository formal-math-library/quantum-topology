/-
The interchange of lifted loops with the images of lifts of 1-morphisms.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LiftedLoops

/-!
# The interchange downstairs

Let a third pseudofunctor be full and essentially surjective on trivialised 1-morphisms.  Then the
interchange of lifted loops descends to all 1-morphisms between the images: it is natural in them
and carries composites to composites.

* `HigherFusion.Lift.IsSurjectiveOnTrivialised`: the hypothesis.
* `HigherFusion.Lift.interchange`: the interchange.
* `HigherFusion.Lift.interchange_eq`, `interchange_naturality`, `interchange_comp`: its laws.
-/

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion.Lift

universe w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {K₁ : Type u₁} [Bicategory.{w₁, v₁} K₁]
  {K₂ : Type u₂} [Bicategory.{w₂, v₂} K₂] {K₃ : Type u₃} [Bicategory.{w₃, v₃} K₃]
  {F : Pseudofunctor K K₁} {G : Pseudofunctor K K₂} {r : K₂} {b : ∀ x, G.obj x ⟶ r}
  (H : Pseudofunctor K K₃) {ℓ : r ⟶ r} {x y z : K}

variable (G b) in
/-- Every 1-morphism between the images comes from a trivialised one and every 2-morphism between
such images from one that respects the trivialisations. -/
structure IsSurjectiveOnTrivialised (x y : K) : Prop where
  /-- Every 1-morphism comes from a trivialised one. -/
  exists_hom : ∀ g : H.obj x ⟶ H.obj y,
    ∃ h : Trivialised G b x y, Nonempty (H.map h.hom ≅ g)
  /-- Every 2-morphism comes from one that respects the trivialisations. -/
  exists_map₂ : ∀ (h h' : Trivialised G b x y) (φ : H.map h.hom ⟶ H.map h'.hom),
    ∃ ψ : h.hom ⟶ h'.hom, G.map₂ ψ ▷ b y ≫ h'.triv.hom = h.triv.hom ∧ H.map₂ ψ = φ

variable (hb : IsJointlyFullyFaithful F G b) (l : Loop F G b ℓ x) (m : Loop F G b ℓ y)

/-- The image of the interchange at a trivialised 1-morphism. -/
def imageCrossing (h : Trivialised G b x y) :
    H.map l.hom ≫ H.map h.hom ≅ H.map h.hom ≫ H.map m.hom :=
  (H.mapComp _ _).symm ≪≫ H.map₂Iso (crossing hb l m h) ≪≫ H.mapComp _ _

variable (hs : IsSurjectiveOnTrivialised G b H x y)

/-- **The interchange downstairs.** -/
def interchange (g : H.obj x ⟶ H.obj y) : H.map l.hom ≫ g ≅ g ≫ H.map m.hom :=
  whiskerLeftIso _ (hs.exists_hom g).choose_spec.some.symm ≪≫
    imageCrossing H hb l m (hs.exists_hom g).choose ≪≫
      whiskerRightIso (hs.exists_hom g).choose_spec.some _

include hs in
/-- The image of the interchange is natural in all 2-morphisms of images. -/
theorem imageCrossing_naturality {h h' : Trivialised G b x y}
    (φ : H.map h.hom ⟶ H.map h'.hom) :
    H.map l.hom ◁ φ ≫ (imageCrossing H hb l m h').hom =
      (imageCrossing H hb l m h).hom ≫ φ ▷ H.map m.hom := by
  obtain ⟨ψ, hψ, rfl⟩ := hs.exists_map₂ h h' φ
  have e := congrArg H.map₂ (crossing_naturality hb l m ψ hψ)
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, H.map₂_whisker_left,
    H.map₂_whisker_right] at e
  rw [← cancel_epi (H.mapComp l.hom h.hom).hom, ← cancel_mono (H.mapComp h'.hom m.hom).inv]
  simp only [Category.assoc] at e
  simpa [imageCrossing] using e

/-- The interchange at a 1-morphism, read through any lift. -/
theorem interchange_eq {g : H.obj x ⟶ H.obj y} (h : Trivialised G b x y) (e : H.map h.hom ≅ g) :
    interchange H hb l m hs g =
      whiskerLeftIso _ e.symm ≪≫ imageCrossing H hb l m h ≪≫ whiskerRightIso e _ := by
  ext
  let h₀ := (hs.exists_hom g).choose
  let e₀ := (hs.exists_hom g).choose_spec.some
  have n := imageCrossing_naturality H hb l m hs (h := h₀) (h' := h) (e₀.hom ≫ e.inv)
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] at n
  simp only [interchange, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  change H.map l.hom ◁ e₀.inv ≫ (imageCrossing H hb l m h₀).hom ≫ e₀.hom ▷ _ = _
  have n' := congrArg (fun t => H.map l.hom ◁ e₀.inv ≫ t ≫ e.hom ▷ H.map m.hom) n
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight,
    Category.comp_id] at n'
  exact n'.symm

/-- The interchange is natural. -/
theorem interchange_naturality {g g' : H.obj x ⟶ H.obj y} (φ : g ⟶ g') :
    H.map l.hom ◁ φ ≫ (interchange H hb l m hs g').hom =
      (interchange H hb l m hs g).hom ≫ φ ▷ H.map m.hom := by
  obtain ⟨h, ⟨e⟩⟩ := hs.exists_hom g
  obtain ⟨h', ⟨e'⟩⟩ := hs.exists_hom g'
  rw [interchange_eq H hb l m hs h e, interchange_eq H hb l m hs h' e']
  have n := imageCrossing_naturality H hb l m hs (h := h) (h' := h') (e.hom ≫ φ ≫ e'.inv)
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] at n
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [← cancel_epi (H.map l.hom ◁ e.hom), reassoc_of% n]
  simp

/-- The image of the interchange at a composite. -/
theorem imageCrossing_comp (p : Loop F G b ℓ z) (h : Trivialised G b x y)
    (h' : Trivialised G b y z) :
    (imageCrossing H hb l p (h.comp G b h')).hom =
      H.map l.hom ◁ (H.mapComp h.hom h'.hom).hom ≫ (α_ _ _ _).inv ≫
        (imageCrossing H hb l m h).hom ▷ H.map h'.hom ≫ (α_ _ _ _).hom ≫
          H.map h.hom ◁ (imageCrossing H hb m p h').hom ≫ (α_ _ _ _).inv ≫
            (H.mapComp h.hom h'.hom).inv ▷ H.map p.hom := by
  dsimp only [imageCrossing, Iso.trans_hom]
  rw [PrelaxFunctor.map₂Iso_hom, crossing_comp hb l m p]
  simp only [Trivialised.comp, PrelaxFunctor.map₂_comp, H.map₂_whisker_left,
    H.map₂_whisker_right, H.map₂_associator, map₂_associator_inv]
  simp

/-- **The interchange at a composite is the composite of the interchanges.** -/
theorem interchange_comp (p : Loop F G b ℓ z) (hs' : IsSurjectiveOnTrivialised G b H y z)
    (hs'' : IsSurjectiveOnTrivialised G b H x z) (g : H.obj x ⟶ H.obj y)
    (g' : H.obj y ⟶ H.obj z) :
    (interchange H hb l p hs'' (g ≫ g')).hom =
      (α_ _ _ _).inv ≫ (interchange H hb l m hs g).hom ▷ g' ≫ (α_ _ _ _).hom ≫
        g ◁ (interchange H hb m p hs' g').hom ≫ (α_ _ _ _).inv := by
  obtain ⟨h, ⟨e⟩⟩ := hs.exists_hom g
  obtain ⟨h', ⟨e'⟩⟩ := hs'.exists_hom g'
  rw [interchange_eq H hb l m hs h e, interchange_eq H hb m p hs' h' e',
    interchange_eq H hb l p hs'' (h.comp G b h')
      (H.mapComp _ _ ≪≫ whiskerRightIso e _ ≪≫ whiskerLeftIso _ e')]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    imageCrossing_comp H hb l m p h h']
  dsimp only [Trivialised.comp, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  simp [whisker_exchange_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, comp_whiskerLeft_assoc]
  simp only [Iso.inv_hom_id_assoc, ← whisker_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [← whisker_exchange_assoc, whisker_assoc, associator_naturality_left_assoc,
    Iso.inv_hom_id_assoc]

end HigherFusion.Lift
