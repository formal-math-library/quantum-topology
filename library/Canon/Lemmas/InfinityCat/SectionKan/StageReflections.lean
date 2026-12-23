import Canon.Lemmas.InfinityCat.SectionKan.StageBelow

/-!
# The parts of the diagram of a Kan extension from a wide subcategory

Let `W` and `act` be classes of maps of `B` with universal factorisations and `b` an object at
time `1` of the stage of `W`.  Composed with maps `ρ j : b ⟶ c` the active objects over it have
parts over `c`; as objects at time `0` these are reached by the maps to the parts, which form
natural transformations commuting with the maps to the targets (Lurie, *Higher algebra*, the
proof of Proposition 3.1.3.3).

## Main definitions and results

* `InfinityCat.SectionKan.activeSrc`: the active objects as objects at time `0`.
* `InfinityCat.SectionKan.slot`, `InfinityCat.SectionKan.toSlot`: the parts.
-/

universe v u

open CategoryTheory

namespace InfinityCat.SectionKan

variable {B : Type (max u v)} [Category.{v} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] {act : MorphismProperty B}

section

variable (O W act) (b : B)

/-- The active objects at time `0` over `b` at time `1`. -/
abbrev activeBelow : ObjectProperty (KanExtension.Below.{v, u} (Stage.IsBottom O W)
    ((Stage.top O W).obj b)) :=
  isActiveBelow act ((Stage.top O W).obj b)

/-- An object at time `1` is not at time `0`. -/
theorem not_isBottom_top : ¬ Stage.IsBottom O W ((Stage.top O W).obj b) := fun h ↦
  absurd (show (1 : Fin 2) = 0 from h) (by decide)

/-- The objects at time `0` with an active map to `b`, as objects at time `0`. -/
abbrev belowSrc : (activeBelow.{v, u} O W act b).FullSubcategory ⥤ Stage.Bottom O W :=
  (activeBelow O W act b).ι ⋙ CostructuredArrow.proj _ _

/-- The maps to `b` of the active objects. -/
def belowTarget : belowSrc.{v, u} O W act b ⋙ Stage.bottom O W ⋙ Stage.proj O W ⟶
    (Functor.const _).obj b where
  app A := A.obj.hom.1
  naturality _ _ k := (congrArg Subtype.val (CostructuredArrow.w k.hom)).trans
    (Category.comp_id _).symm

variable {O} (hO : ∀ a, O a)

/-- The active objects over `b`, as objects at time `0`. -/
@[simps]
def activeSrc : ActiveParts.Active W act b ⥤ Stage.Bottom O W where
  obj A := ⟨⟨A.obj.left.obj, 0, fun _ ↦ hO _⟩, rfl⟩
  map k := ObjectProperty.homMk ⟨k.hom.left.hom, le_rfl, fun _ ↦ k.hom.left.property⟩

/-- Their maps to `b`. -/
def activeTarget : activeSrc W act b hO ⋙ Stage.bottom O W ⋙ Stage.proj O W ⟶
    (Functor.const _).obj b where
  app A := A.obj.hom
  naturality _ _ k := (CostructuredArrow.w k.hom).trans (Category.comp_id _).symm

end

section Slots

variable (hO : ∀ a, O a) (F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f)
  {b c : B} {ι : Type*} (ρ : ι → (b ⟶ c))

/-- The parts at `j` of the active objects at time `0` over `b`. -/
noncomputable abbrev slot (j : ι) :
    (activeBelow.{v, u} O W act b).FullSubcategory ⥤ ActiveParts.Active W act c :=
  toActive act ((Stage.top O W).obj b) ⋙ ActiveParts.split F ρ ⋙ Pi.eval _ j

/-- The maps to the parts. -/
noncomputable def toSlot (j : ι) :
    belowSrc.{v, u} O W act b ⟶ slot.{v, u} F ρ j ⋙ activeSrc W act c hO where
  app A := ObjectProperty.homMk
    ⟨ActiveParts.part F ρ ((toActive act ((Stage.top O W).obj b)).obj A) j,
      (le_of_eq A.obj.left.property).trans (Fin.zero_le _),
      fun _ ↦ (ActiveParts.unit F _).left.property⟩
  naturality _ _ k := ObjectProperty.hom_ext _ (Stage.hom_ext
    (ActiveParts.part_naturality F ρ ((toActive act ((Stage.top O W).obj b)).map k) j).symm)

/-- The map to a part followed by its map is the map followed by `ρ j`. -/
theorem toSlot_comp_activeTarget (j : ι) (A : (activeBelow.{v, u} O W act b).FullSubcategory) :
    (belowTarget O W act b).app A ≫ ρ j =
      ((toSlot hO F ρ j).app A).hom.1 ≫
        (activeTarget W act c hO).app ((slot F ρ j).obj A) :=
  (ActiveParts.part_comp_hom F ρ ((toActive act ((Stage.top O W).obj b)).obj A) j).symm

end Slots

end InfinityCat.SectionKan
