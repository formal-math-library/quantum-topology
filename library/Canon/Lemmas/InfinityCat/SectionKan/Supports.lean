import Canon.Lemmas.InfinityCat.SectionKan.StageBelow

/-!
# Supports of arrows

Let `W` be a wide subcategory of a category `B`.  An arrow `ι : r ⟶ a` of `W` is a support of
`f : a ⟶ b` if its composite with `f` lies in `W` and every arrow of `W` with this property factors
through it uniquely.  For partial maps of finite sets and the total ones, it is the inclusion of the
domain of definition.

## Main results

* `InfinityCat.SectionKan.exists_contraction_of_isSupport`: supports contract the arrows over an
  object onto those in `W`, among which the identity is terminal.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {W : MorphismProperty B}

/-- An arrow of `W` is a support of `f` if its composite with `f` lies in `W`, and it is universal
with this property among the arrows of `W`. -/
structure IsSupport (W : MorphismProperty B) {r a b : B} (ι : r ⟶ a) (f : a ⟶ b) : Prop where
  mem : W ι
  comp_mem : W (ι ≫ f)
  existsUnique_fac : ∀ {c : B} (g : c ⟶ a), W g → W (g ≫ f) → ∃! h : c ⟶ r, W h ∧ h ≫ ι = g

variable (W) [W.IsMultiplicative]

/-- The identity of an object, as an arrow from time `0` to time `1`. -/
abbrev identityBelow (b : B) : KanExtension.Below.{0, u} (Stage.IsBottom (fun _ ↦ True) W)
    ((Stage.top _ W).obj b) :=
  CostructuredArrow.mk (S := Stage.bottom (fun _ ↦ True) W)
    (Y := (⟨⟨b, 0, fun _ ↦ trivial⟩, rfl⟩ : Stage.Bottom (fun _ ↦ True) W))
    ((Stage.toTop _ W).app ⟨b, 0, fun _ ↦ trivial⟩)

variable {W}

/-- **Supports contract the arrows over an object onto those in `W`.** -/
theorem exists_contraction_of_isSupport {b : B}
    (hW : ∀ {a : B} (f : a ⟶ b), ∃ (r : B) (ι : r ⟶ a), IsSupport W ι f) :
    ∃ (r : KanExtension.Below.{0, u} (Stage.IsBottom (fun _ ↦ True) W) ((Stage.top _ W).obj b) ⥤
        (isActiveBelow W ((Stage.top _ W).obj b)).FullSubcategory)
      (ε : r ⋙ (isActiveBelow W ((Stage.top _ W).obj b)).ι ⟶ 𝟭 _),
      (∀ k, IsSupport W (ε.app k).left.hom.1 k.hom.1) ∧
        Nonempty (IsTerminal (r.obj (identityBelow W b))) := by
  let q : Stage (fun _ ↦ True) W := (Stage.top _ W).obj b
  let K := KanExtension.Below.{0, u} (Stage.IsBottom (fun _ ↦ True) W) q
  choose R ι hι using @hW
  let obj (k : K) : (isActiveBelow W q).FullSubcategory :=
    ⟨CostructuredArrow.mk (S := Stage.bottom (fun _ ↦ True) W)
      (Y := (⟨⟨R k.hom.1, 0, fun _ ↦ trivial⟩, rfl⟩ : Stage.Bottom (fun _ ↦ True) W))
      ⟨ι k.hom.1 ≫ k.hom.1, Fin.zero_le _, fun h ↦ absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩,
        (hι k.hom.1).comp_mem⟩
  let ε (k : K) : (obj k).obj ⟶ k := CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨ι k.hom.1, Fin.zero_le _, fun _ ↦ (hι k.hom.1).mem⟩) rfl
  have hε (z : (isActiveBelow W q).FullSubcategory) (k : K) (g : z.obj ⟶ k) :
      ∃! t : z ⟶ obj k, t.hom ≫ ε k = g := by
    have hg : W (g.left.hom.1 ≫ k.hom.1) :=
      (congrArg (W ·) (congrArg Subtype.val (CostructuredArrow.w g))).mpr z.property
    obtain ⟨t, ⟨ht, htg⟩, hu⟩ := (hι k.hom.1).existsUnique_fac g.left.hom.1
      (g.left.hom.2.2 k.left.property) hg
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk
      ⟨t, z.obj.left.property.le, fun _ ↦ ht⟩) (Stage.hom_ext ?_)), ?_, fun s hs ↦ ?_⟩
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k.hom.1) htg)).trans ?_
      exact congrArg Subtype.val (CostructuredArrow.w g)
    · exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Stage.hom_ext htg))
    · refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
        (Stage.hom_ext (hu _ ⟨s.hom.left.hom.2.2 rfl, ?_⟩))))
      exact congrArg (fun g ↦ g.left.hom.1) hs
  choose t ht hu using hε
  let r : K ⥤ (isActiveBelow W q).FullSubcategory :=
    { obj := obj
      map := fun {k k'} g ↦ t (obj k) k' (ε k ≫ g)
      map_id := fun k ↦ (hu _ _ _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)).symm
      map_comp := fun {k k' k''} g g' ↦ (hu _ _ _ _ (by
        change (_ ≫ _) ≫ _ = _
        rw [Category.assoc, ht, ← Category.assoc, ht, Category.assoc])).symm }
  refine ⟨r, { app := ε, naturality := fun k k' g ↦ ht _ _ _ }, fun k ↦ hι _, ⟨?_⟩⟩
  let g (z : (isActiveBelow W q).FullSubcategory) : z.obj ⟶ identityBelow W b :=
    CostructuredArrow.homMk (ObjectProperty.homMk
      ⟨z.obj.hom.1, z.obj.left.property.le, fun _ ↦ z.property⟩)
      (Stage.hom_ext (Category.comp_id _))
  exact IsTerminal.ofUniqueHom (fun z ↦ t z _ (g z)) fun z m ↦ hu z _ _ m
    (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Stage.hom_ext
      ((Category.comp_id _).symm.trans (congrArg Subtype.val (CostructuredArrow.w (m.hom ≫ _)))))))

end InfinityCat.SectionKan
