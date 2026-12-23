/-
Functors to groupoids with contractible slices are localizations.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Functors to groupoids with contractible slices

Let `F : P ⥤ S` be a functor to a groupoid whose slices are contractible by natural transformations.
Then `S` is the localization of `P` at all morphisms.

## Main results

* `FurtherProofs.MultifusionClassification.exists_whiskerLeft_eq_of_contracts`: natural
  transformations between functors on `S` may be given on `P`.
* `FurtherProofs.MultifusionClassification.exists_iso_comp_of_contracts`: functors on `P` that
  invert all morphisms factor through `S`.
-/

open CategoryTheory

namespace FurtherProofs.MultifusionClassification

variable {C : Type*} [Category* C]

/-- A category that is contractible by natural transformations is connected. -/
theorem Contracts.isConnected {R : Type*} [Category* R] (h : Contracts R) : IsConnected R := by
  obtain ⟨r, h⟩ := h
  have : Nonempty R := ⟨r⟩
  have h1 (x : R) : Zigzag x r := zigzag_obj_of_zigzag ((evaluation R R).obj x) h
  exact zigzag_isConnected fun x y => (h1 x).trans (h1 y).symm

/-- A functor on a contractible category that inverts the morphisms is constant. -/
theorem Contracts.exists_iso_const {R : Type*} [Category* R] (h : Contracts R) (D : R ⥤ C)
    (hD : ∀ {x y : R} (f : x ⟶ y), IsIso (D.map f)) :
    ∃ X, Nonempty (D ≅ (Functor.const R).obj X) := by
  obtain ⟨r, h⟩ := h
  have key (G : R ⥤ R) (h : Zigzag (𝟭 R) G) : Nonempty (D ≅ G ⋙ D) := by
    have h1 {G G' : R ⥤ R} (α : G ⟶ G') : Nonempty (G ⋙ D ≅ G' ⋙ D) := by
      have (x : R) : IsIso ((Functor.whiskerRight α D).app x) := hD (α.app x)
      have := NatIso.isIso_of_isIso_app (Functor.whiskerRight α D)
      exact ⟨asIso (Functor.whiskerRight α D)⟩
    induction h with
    | refl => exact ⟨D.leftUnitor.symm⟩
    | tail _ h' ih =>
      obtain ⟨i⟩ := ih
      rcases h' with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
      · exact ⟨i ≪≫ (h1 α).some⟩
      · exact ⟨i ≪≫ (h1 α).some.symm⟩
  exact ⟨_, ⟨(key _ h).some ≪≫ Functor.constComp R r D⟩⟩

variable {P : Type*} [Category* P] {S : Type*} [Groupoid S] {F : P ⥤ S}
  (hF : ∀ t, Contracts (CostructuredArrow F t))
include hF

/-- **A functor to a groupoid with contractible slices is a localization**: natural transformations
extend. -/
theorem exists_whiskerLeft_eq_of_contracts {A B : S ⥤ C} (α : F ⋙ A ⟶ F ⋙ B) :
    ∃ β : A ⟶ B, Functor.whiskerLeft F β = α := by
  have h1 (t : S) := (hF t).isConnected
  let b {t : S} (x : CostructuredArrow F t) : A.obj t ⟶ B.obj t :=
    A.map (inv x.hom) ≫ α.app x.left ≫ B.map x.hom
  have hb {t : S} (x y : CostructuredArrow F t) : b x = b y :=
    constant_of_preserves_morphisms b (fun x y f => by
      have h2 := α.naturality f.left
      simp only [b, ← CostructuredArrow.w f, Functor.comp_map] at h2 ⊢
      rw [Functor.map_comp, ← reassoc_of% h2, ← A.map_comp_assoc, IsIso.inv_comp, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]) x y
  refine ⟨{ app := fun t => b (Classical.arbitrary (CostructuredArrow F t))
            naturality := fun t t' g => ?_ }, NatTrans.ext (funext fun p => ?_)⟩
  · rw [hb _ ((CostructuredArrow.map g).obj (Classical.arbitrary (CostructuredArrow F t)))]
    simp [b]
  · refine (hb _ (CostructuredArrow.mk (𝟙 (F.obj p)))).trans ?_
    simp [b]

/-- **A functor to a groupoid with contractible slices is a localization**: functors that invert the
morphisms extend. -/
theorem exists_iso_comp_of_contracts (V : P ⥤ C)
    (hV : ∀ {p q : P} (f : p ⟶ q), IsIso (V.map f)) : ∃ W : S ⥤ C, Nonempty (V ≅ F ⋙ W) := by
  have h1 (t : S) := (hF t).isConnected
  choose W z using fun t => (hF t).exists_iso_const (CostructuredArrow.proj F t ⋙ V) fun f => hV _
  let ζ {p : P} {t : S} (h : F.obj p ⟶ t) : V.obj p ≅ W t :=
    (z t).some.app (CostructuredArrow.mk h)
  have hζ {p q : P} {t : S} (f : p ⟶ q) (h : F.obj q ⟶ t) :
      V.map f ≫ (ζ h).hom = (ζ (F.map f ≫ h)).hom :=
    ((z t).some.hom.naturality (CostructuredArrow.homMk f : CostructuredArrow.mk (F.map f ≫ h) ⟶
      CostructuredArrow.mk h)).trans (Category.comp_id _)
  let w {t t' : S} (g : t ⟶ t') (x : CostructuredArrow F t) : W t ⟶ W t' :=
    (ζ x.hom).inv ≫ (ζ (x.hom ≫ g)).hom
  have hw {t t' : S} (g : t ⟶ t') (x y : CostructuredArrow F t) : w g x = w g y :=
    constant_of_preserves_morphisms (w g) (fun x y f => by
      rw [Iso.inv_comp_eq, ← CostructuredArrow.w f, ← hζ, Category.assoc, Category.assoc, ← hζ,
        Iso.hom_inv_id_assoc]) x y
  refine ⟨{ obj := W
            map := fun {t t'} g => w g (Classical.arbitrary _)
            map_id := fun t => by simp [w]
            map_comp := fun {t t' t''} g g' => ?_ },
    ⟨NatIso.ofComponents (fun p => ζ (𝟙 (F.obj p))) fun {p q} f => ?_⟩⟩
  · rw [hw g' _ ((CostructuredArrow.map g).obj (Classical.arbitrary (CostructuredArrow F t)))]
    simp [w]
  · refine (hζ f (𝟙 _)).trans (Eq.trans ?_
      (congrArg ((ζ (𝟙 (F.obj p))).hom ≫ ·) (hw (F.map f) (CostructuredArrow.mk (𝟙 _)) _)))
    simp [w]

end FurtherProofs.MultifusionClassification
