import Canon.Lemmas.InfinityCat.KanExtension.Cells
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.InfinityCat.SectionKan.ActiveParts
import Canon.Lemmas.InfinityCat.SectionKan.Stage

/-!
# The diagram of a Kan extension from a wide subcategory

In the stage of a wide subcategory `W` of `B`, the objects at time `0` over an object `q` at
time `1` are the arrows to the object of `q` with the triangles in `W` as morphisms.  So the
diagrams of relative Kan extensions along the part at time `0` have the arrows in the active
class as a reflective part, equivalent to the active objects (`InfinityCat.ActiveParts`).

## Main definitions and results

* `InfinityCat.SectionKan.fromStage`: the comparison, an equivalence.
* `InfinityCat.SectionKan.isActiveBelow`, `InfinityCat.SectionKan.toActive`: the active part and
  its comparison, an equivalence.
* `InfinityCat.SectionKan.hasReflections_isActiveBelow`: the reflections into the active part.
-/

universe v u

open CategoryTheory

namespace InfinityCat.SectionKan

variable {B : Type (max u v)} [Category.{v} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] (act : MorphismProperty B) (q : Stage O W)

/-- The objects at time `0` over `q`, as arrows to its object. -/
@[simps!]
def fromStage : KanExtension.Below.{v, u} (Stage.IsBottom O W) q ⥤ ActiveParts.Below W q.obj where
  obj A := ActiveParts.Below.mk A.hom.1
  map {A A'} k := ActiveParts.Below.homMk k.left.hom.1 (k.left.hom.2.2 A'.left.property)
    (congrArg Subtype.val (CostructuredArrow.w k))

instance : (fromStage q).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (Stage.hom_ext (congrArg (fun k ↦ k.left.hom) h)))

instance : (fromStage q).Full where
  map_surjective {A A'} g := ⟨CostructuredArrow.homMk
    (ObjectProperty.homMk ⟨g.left.hom, (A.left.property.trans A'.left.property.symm).le,
      fun _ ↦ g.left.property⟩) (Stage.hom_ext (CostructuredArrow.w g)), rfl⟩

/-- The arrows over `q` from time `0` in the active class. -/
def isActiveBelow : ObjectProperty (KanExtension.Below.{v, u} (Stage.IsBottom O W) q) :=
  fun A ↦ act A.hom.1

/-- The active part, as active objects over the object of `q`. -/
def toActive : (isActiveBelow act q).FullSubcategory ⥤ ActiveParts.Active W act q.obj :=
  ObjectProperty.lift _ ((isActiveBelow act q).ι ⋙ fromStage q) fun A ↦ A.property

instance : (toActive act q).Faithful where
  map_injective h := ObjectProperty.hom_ext _ ((fromStage q).map_injective (congrArg (·.hom) h))

instance : (toActive act q).Full where
  map_surjective g := ⟨ObjectProperty.homMk ((fromStage q).preimage g.hom),
    ObjectProperty.hom_ext _ ((fromStage q).map_preimage g.hom)⟩

variable {q} (hO : ∀ a, O a) (hq : ¬ Stage.IsBottom O W q)

/-- An arrow to the object of `q` at time `1`, as an arrow from time `0`. -/
abbrev stageObj (A : ActiveParts.Below W q.obj) :
    KanExtension.Below.{v, u} (Stage.IsBottom O W) q :=
  CostructuredArrow.mk (Y := (⟨⟨A.left.obj, 0, fun _ ↦ hO _⟩, rfl⟩ : Stage.Bottom O W))
    ⟨A.hom, Fin.zero_le _, fun h ↦ absurd h hq⟩

include hO hq

/-- Over an object at time `1` the comparison is an equivalence. -/
theorem isEquivalence_fromStage : (fromStage q).IsEquivalence where
  essSurj := ⟨fun A ↦ ⟨stageObj hO hq A, ⟨Iso.refl _⟩⟩⟩

/-- Over an object at time `1` the comparison of the active parts is an equivalence. -/
theorem isEquivalence_toActive : (toActive act q).IsEquivalence where
  essSurj := ⟨fun A ↦ ⟨⟨stageObj hO hq A.obj, A.property⟩, ⟨Iso.refl _⟩⟩⟩

variable {act}

/-- Universal factorisations give the reflections into the active part. -/
theorem hasReflections_isActiveBelow
    (F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f) :
    Reflective.HasReflections (isActiveBelow act q) := by
  intro A _
  let R := ActiveParts.reflectObj F ((fromStage q).obj A)
  let f : A ⟶ stageObj hO hq R.obj :=
    (fromStage q).preimage (Y := stageObj hO hq R.obj) (ActiveParts.unit F _)
  refine ⟨_, f, R.property, fun {A'} hA' g ↦ ?_⟩
  obtain ⟨k, hk, huniq⟩ :=
    ActiveParts.existsUnique_unit_comp F (A' := ⟨(fromStage q).obj A', hA'⟩) ((fromStage q).map g)
  refine ⟨(fromStage q).preimage k.hom, (fromStage q).map_injective ?_, fun t ht ↦
    (fromStage q).map_injective ?_⟩
  · rw [Functor.map_comp]
    refine Eq.trans ?_ hk
    exact congrArg₂ (· ≫ ·) (Functor.map_preimage _ _) (Functor.map_preimage _ _)
  · refine Eq.trans ?_ (Functor.map_preimage _ _).symm
    refine congrArg (·.hom) (huniq (ObjectProperty.homMk ((fromStage q).map t)) ?_)
    subst ht
    exact (congrArg (· ≫ (fromStage q).map t) ((fromStage q).map_preimage _)).symm.trans
      ((fromStage q).map_comp f t).symm

end InfinityCat.SectionKan
