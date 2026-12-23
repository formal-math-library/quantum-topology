import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs
import Canon.Lemmas.InfinityCat.MarkedDescent.InitialObject
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.InfinityCat.SectionsRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Segal.StarSegal
import Canon.Lemmas.InfinityCat.StructuredArrowDescent

/-!
# Descent of coCartesian sections to the ends of legs

Let `P` be a class of objects of a category such that every arrow to an object of the class factors
uniquely through exactly one of finitely many arrows from the same source, the legs.  If the legs
split the fibres of a coCartesian fibration, coCartesian sections over the nerve of the category are
determined by their restriction to the class: they are right Kan extended from it (Lurie, *Higher
topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.SplitsFibreOver`: edges that exhibit the fibre over their source as a product.
* `InfinityCat.MarkedPair.descends_of_adjunction`: descent along a left adjoint.
* `InfinityCat.MarkedPair.descends_discrete_of_isInitial`: descent from the objects under `x` to the
  ends of arrows that split the fibre over `x`.
* `InfinityCat.MarkedPair.descends_ι_of_areLegs`: descent to the class.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S} {n : ℕ}

variable (q) in
/-- Edges with a common source *split the fibre* over it if functors associated to them exhibit it
as the product of the fibres over their ends. -/
def SplitsFibreOver {I : Type} {s : S _⦋0⦌} {t : I → S _⦋0⦌} (e : ∀ i, Edge s (t i)) : Prop :=
  ∃ F : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (t i),
    (∀ i, IsAssociatedFunctor q (e i) (F i)) ∧ IsEquivalence (Pi.lift F)

/-- Splitting a fibre depends on the 1-simplices only. -/
theorem SplitsFibreOver.of_eq {I : Type} {s s' : S _⦋0⦌} {t t' : I → S _⦋0⦌}
    {e : ∀ i, Edge s (t i)} {e' : ∀ i, Edge s' (t' i)} (h : SplitsFibreOver q e) (hs : s' = s)
    (he : ∀ i, (e' i).edge = (e i).edge) : SplitsFibreOver q e' := by
  subst hs
  obtain rfl : t' = t := funext fun i => by rw [← (e' i).tgt_eq, he, (e i).tgt_eq]
  obtain rfl : e' = e := funext fun i => Edge.ext (he i)
  exact h

/-- A functor after one on a discrete category, on nerves. -/
theorem nerveMap_discreteFunctor_comp {I C D : Type u} [SmallCategory C] [SmallCategory D]
    (c : I → C) (F : C ⥤ D) : nerveMap (Discrete.functor c) ≫ nerveMap F =
      nerveMap (Discrete.functor fun i => F.obj (c i)) := by
  have h : Discrete.functor c ⋙ F = Discrete.functor fun i => F.obj (c i) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (by
      rintro ⟨i⟩ ⟨j⟩ f
      obtain rfl : i = j := Discrete.eq_of_hom f
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact ((Category.id_comp _).trans (Category.id_comp _)).symm)
  rw [← h]
  rfl

namespace Star

/-- The centre of a star is initial. -/
def isInitialCentre (n : ℕ) : IsInitial (C := WidePushoutShape (ULift.{u} (Fin n))) none :=
  @IsInitial.ofUniqueHom (WidePushoutShape (ULift.{u} (Fin n))) _ none (fun x => match x with
    | none => WidePushoutShape.Hom.id none
    | some j => WidePushoutShape.Hom.init j) fun _ _ => Subsingleton.elim _ _

/-- The leaves of a star, as a functor. -/
abbrev leaves (n : ℕ) : Discrete (ULift.{u} (Fin n)) ⥤ WidePushoutShape (ULift.{u} (Fin n)) :=
  Discrete.functor some

instance : Mono (nerveMap (leaves.{u} n)) := by
  have : ∀ Δ, Mono ((nerveMap (leaves.{u} n)).app Δ) := fun Δ => (mono_iff_injective _).2
    fun a b h => CategoryTheory.Functor.ext (fun i => Discrete.ext (Option.some_injective _
      (congrArg (fun F : ComposableArrows _ Δ.unop.len => F.obj i) h)))
      fun _ _ _ => Subsingleton.elim _ _
  exact NatTrans.mono_of_mono_app _

/-- The chains of leaves are the constant ones. -/
theorem range_nerveMap_leaves : Subcomplex.range (nerveMap (leaves.{u} n)) = points leaf := by
  ext Δ c
  rw [points, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨(d.obj 0).as.down, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const _ _ 0, simplex_ext fun k => ?_⟩⟩
    change some _ = some (d.obj k).as
    exact congrArg some (Discrete.eq_of_hom (d.map (homOfLE (Fin.zero_le k))))
  · rintro ⟨i, hi⟩
    obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
    exact ⟨(nerve _).map θ.op (nerveEquiv.symm ⟨⟨i⟩⟩), simplex_ext fun k => rfl⟩

/-- Sections over a star whose rays split the fibre descend to the leaves. -/
theorem descends_leaves [Quasicategory S] (hq : IsCoCartesianFibration q) (w : Star.{u} n ⟶ S)
    (hw : SplitsFibreOver q fun i => (rayEdge i).map w) :
    MarkedPair.Descends q w (nerveMap (leaves n)) := by
  obtain ⟨G, hG, hE⟩ := hw
  rw [MarkedPair.descends_iff_extends hq, MarkedPair.extends_iff_isStablyExtendable,
    range_nerveMap_leaves]
  exact isStablyExtendable_leaves hq G hG hE

end Star

/-- The legs, among the arrows from `b` to objects of the class. -/
def KanExtension.AreLegs.functor {J : Type u} [SmallCategory J] {P : ObjectProperty J} {b : J}
    {c : Fin n → J} {a : ∀ i, b ⟶ c i} (h : AreLegs P a) : Discrete (ULift.{u} (Fin n)) ⥤
      (P.inverseImage (StructuredArrow.proj b (𝟭 J))).FullSubcategory :=
  Discrete.functor fun i => ⟨StructuredArrow.mk (a i.down), h.mem i.down⟩

/-- The legs are coreflective among the arrows from `b` to objects of the class. -/
theorem KanExtension.AreLegs.isLeftAdjoint {J : Type u} [SmallCategory J] {P : ObjectProperty J}
    {b : J} {c : Fin n → J} {a : ∀ i, b ⟶ c i} (h : AreLegs P a) : h.functor.IsLeftAdjoint := by
  have : ∀ e, HasTerminal (CostructuredArrow h.functor e) := fun e => by
    obtain ⟨x, hx, hu⟩ := h.existsUnique e.property e.obj.hom
    let T : CostructuredArrow h.functor e := CostructuredArrow.mk
      (Y := (⟨⟨x.1⟩⟩ : Discrete (ULift.{u} (Fin n))))
      (show h.functor.obj ⟨⟨x.1⟩⟩ ⟶ e from ObjectProperty.homMk
        (StructuredArrow.homMk (show (h.functor.obj ⟨⟨x.1⟩⟩).obj.right ⟶ e.obj.right from x.2) hx))
    have : ∀ Y, Subsingleton (Y ⟶ T) := fun _ => ⟨fun _ _ =>
      CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    have : ∀ Y, Nonempty (Y ⟶ T) := fun Y => by
      obtain ⟨⟨⟨j⟩⟩, ⟨⟨⟩⟩, f⟩ := Y
      obtain rfl := hu ⟨j, f.hom.right⟩ (StructuredArrow.w f.hom)
      exact ⟨CostructuredArrow.homMk (𝟙 _) (by
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _)⟩
    exact hasTerminal_of_unique T
  exact isLeftAdjoint_of_costructuredArrowTerminals h.functor

namespace MarkedPair

/-- Sections descend along the nerve of a left adjoint. -/
theorem descends_of_adjunction {Y B : SSet.{max u v}} [Quasicategory B] {p : Y ⟶ B}
    (hp : IsCoCartesianFibration p) {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) (w : nerve D ⟶ B) : Descends p w (nerveMap F) :=
  have : Quasicategory (Δ[0] : SSet.{max u v}) := HomInitial.quasicategory_point.{max u v}
  descends_of_isEquivalence_coCartesianSectionsRestrict hp.1 w _
    (isEquivalence_coCartesianSectionsRestrict_of_adjunction hp adj _)

variable [Quasicategory S] (hq : IsCoCartesianFibration q)

include hq in
/-- Sections descend to an object exactly if they descend to the ends of arrows out of it that
split the fibre. -/
theorem descends_discrete_iff_descends_const {U : Type u} [SmallCategory U] {x : U}
    {c : Fin n → U} (a : ∀ i, x ⟶ c i) (v : nerve U ⟶ S)
    (hs : SplitsFibreOver q fun i => (nerve.edgeMk (a i)).map v) :
    Descends q v (nerveMap (Discrete.functor fun i : ULift.{u} (Fin n) => c i.down)) ↔
      Descends q v (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve U) := by
  let W := WidePushoutShape.wideSpan x (fun i : ULift.{u} (Fin n) => c i.down) fun i => a i.down
  have e : (SSet.const (nerveEquiv.symm none) : Δ[0] ⟶ Star.{u} n) ≫ nerveMap W =
      SSet.const (nerveEquiv.symm x) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  have hi := descends_initialObject hq (nerveMap W ≫ v) (Star.isInitialCentre n)
  have hs' : SplitsFibreOver q fun i => (Star.rayEdge i).map (nerveMap W ≫ v) :=
    hs.of_eq (congrArg (v.app _) (ComposableArrows.ext₀ rfl)) fun i => congrArg (v.app _) (by
      refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
      change W.map (ComposableArrows.hom (Star.rayEdge i).edge) =
        W.map (WidePushoutShape.Hom.init (ULift.up i))
      exact congrArg W.map (Subsingleton.elim
        (α := @Quiver.Hom (WidePushoutShape (ULift.{u} (Fin n))) _ none (some ⟨i⟩)) _ _))
  have hl := Star.descends_leaves hq _ hs'
  have h : Descends q v (nerveMap (Star.leaves n) ≫ nerveMap W) ↔
      Descends q v ((SSet.const (nerveEquiv.symm none) : Δ[0] ⟶ Star.{u} n) ≫ nerveMap W) :=
    ⟨fun h => (hl.of_comp_right h).comp hi, fun h => (hi.of_comp_right h).comp hl⟩
  rwa [e, Star.leaves, nerveMap_discreteFunctor_comp (C := WidePushoutShape (ULift.{u} (Fin n)))]
    at h

include hq in
/-- **Sections under an object descend to the ends of arrows that split the fibre** over it. -/
theorem descends_discrete_of_isInitial {U : Type u} [SmallCategory U] {x : U} (hx : IsInitial x)
    {c : Fin n → U} (a : ∀ i, x ⟶ c i) (v : nerve U ⟶ S)
    (hs : SplitsFibreOver q fun i => (nerve.edgeMk (a i)).map v) :
    Descends q v (nerveMap (Discrete.functor fun i : ULift.{u} (Fin n) => c i.down)) :=
  (descends_discrete_iff_descends_const hq a v hs).2 (descends_initialObject hq v hx)

/-- **Descent from structured arrows**: coCartesian sections descend to a full subcategory if, for
every object `x`, they descend to the arrows out of `x` into it. -/
theorem descends_ι_of_forall_structuredArrow {K K₀ : Type max u v} [Category.{v} K]
    [Category.{v} K₀] (π : K ⥤ K₀) (P : ObjectProperty K) {Y B : SSet.{max u v}} [Quasicategory B]
    {p : Y ⟶ B} (hp : IsCoCartesianFibration p) (w : nerve K ⟶ B)
    (h : ∀ x : K₀, Descends p (nerveMap (StructuredArrow.proj x π) ≫ w)
      (nerveMap (P.inverseImage (StructuredArrow.proj x π)).ι)) :
    Descends p w (nerveMap P.ι) := by
  have := mono_nerveMap_ι P
  refine (descends_iff_extends hp).2 (Extends.of_forall_structuredArrow π P hp w fun x => ?_)
  have := mono_nerveMap_ι (P.inverseImage (StructuredArrow.proj x π))
  exact (descends_iff_extends hp).1 (h x)

variable {J : Type u} [SmallCategory J] {P : ObjectProperty J}

include hq in
/-- Sections under `b` descend to the arrows to objects of the class if the legs split the fibre. -/
theorem descends_ι_under_of_areLegs {b : J} {c : Fin n → J} {a : ∀ i, b ⟶ c i} (h : AreLegs P a)
    (v : nerve J ⟶ S) (hs : SplitsFibreOver q fun i => (nerve.edgeMk (a i)).map v) :
    Descends q (nerveMap (StructuredArrow.proj b (𝟭 J)) ≫ v)
      (nerveMap (P.inverseImage (StructuredArrow.proj b (𝟭 J))).ι) := by
  have := h.isLeftAdjoint
  refine Descends.of_comp_right
    (descends_of_adjunction hq (Adjunction.ofIsLeftAdjoint h.functor) _) ?_
  have hi : IsInitial (StructuredArrow.mk (Y := b) (T := 𝟭 J) (𝟙 b)) := Under.mkIdInitial
  have h' := descends_discrete_of_isInitial hq hi (c := fun i => StructuredArrow.mk (a i))
    (fun i => StructuredArrow.homMk (a i) (Category.id_comp _))
    (nerveMap (StructuredArrow.proj b (𝟭 J)) ≫ v)
    (hs.of_eq (congrArg (v.app _) (ComposableArrows.ext₀ rfl)) fun i =>
      congrArg (v.app _) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  rwa [AreLegs.functor, nerveMap_discreteFunctor_comp]

include hq in
/-- **Sections descend to the ends of legs** that split the fibres. -/
theorem descends_ι_of_areLegs {n : J → ℕ} {c : ∀ b, Fin (n b) → J} {a : ∀ b i, b ⟶ c b i}
    (h : ∀ b, AreLegs P (a b)) (v : nerve J ⟶ S)
    (hs : ∀ b, SplitsFibreOver q fun i => (nerve.edgeMk (a b i)).map v) :
    Descends q v (nerveMap P.ι) :=
  descends_ι_of_forall_structuredArrow (𝟭 J) P hq v fun b =>
    descends_ι_under_of_areLegs hq (h b) v (hs b)

end MarkedPair

end InfinityCat
