import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.LoopingReplacement

/-!
# The points of a diagram of spaces that come from given morphisms

Let `W` be a class of morphisms of a category `D` and `F` a diagram of simplicial sets on `D`.  The
points of `F x` whose image under every morphism `x ⟶ y` is joined by a path to the image of a point
under every morphism `z ⟶ y` in `W` form a union of path components, the *liftable part* of `F`.
Natural weak equivalences between diagrams restrict to weak equivalences between liftable parts.

## Main definitions

* `HigherCat.liftablePart W`: the liftable part, as a functor of the diagram.

## Main results

* `HigherCat.areWeaklyEquivalent_liftablePart`
* `HigherCat.areWeaklyEquivalent_liftablePart_of_range`: a criterion for a diagram to be weakly
  equivalent to the liftable part of another one.
* `HigherCat.liftableComponents_uncurry`: the liftable components of a family of diagrams pulled
  back along a functor.
-/

universe u v w

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace HigherCat

/-- A map that sends the components in `S` to components in `T`, restricted to these components. -/
def componentsMap {A B : SSet.{u}} (f : A ⟶ B) (S : Set (π₀ A)) (T : Set (π₀ B))
    (h : ∀ c ∈ S, mapπ₀ f c ∈ T) :
    (componentsSubcomplex A S : SSet.{u}) ⟶ componentsSubcomplex B T :=
  Subcomplex.lift ((componentsSubcomplex A S).ι ≫ f) (by
    rintro L - ⟨x, rfl⟩ i
    have := h _ (x.2 i)
    rwa [mapπ₀_mk, show f.app (op ⦋0⦌) (vertex (n := L.unop) x.1 i) =
      vertex (n := L.unop) (f.app L x.1) i from NatTrans.naturality_apply f _ x.1] at this)

/-- A weak equivalence restricts to a weak equivalence between corresponding unions of path
components. -/
theorem isWeakEquivalence_componentsMap {A B : SSet.{u}} {f : A ⟶ B} (hf : IsWeakEquivalence f)
    (S : Set (π₀ A)) (T : Set (π₀ B)) (h : ∀ c, c ∈ S ↔ mapπ₀ f c ∈ T) :
    IsWeakEquivalence (componentsMap f S T fun c hc => (h c).1 hc) := by
  obtain rfl : T = Set.range (mapπ₀ ((componentsSubcomplex A S).ι ≫ f)) := by
    ext c
    constructor
    · obtain ⟨a, rfl⟩ := hf.bijective_mapπ₀.2 c
      obtain ⟨a, rfl⟩ := π₀.mk_surjective a
      exact fun ha => ⟨π₀.mk ⟨a, mem_componentsSubcomplex_zero.2 ((h _).2 ha)⟩,
        (mapπ₀_mk _ _).trans (mapπ₀_mk f a).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := π₀.mk_surjective a
      exact (h _).1 (mem_componentsSubcomplex_zero.1 ha)
  exact (isComponentwiseMono_componentsSubcomplex S).isWeakEquivalence_components f hf _

variable {C : Type*} [Category* C] {D : Type w} [Category.{v} D] (W : MorphismProperty D)

/-- The path components of a value of a diagram whose images come from all morphisms in `W`. -/
def liftableComponents (F : D ⥤ SSet.{u}) (x : D) : Set (π₀ (F.obj x)) :=
  {c | ∀ ⦃y z : D⦄ (f : x ⟶ y) (g : z ⟶ y), W g →
    mapπ₀ (F.map f) c ∈ Set.range (mapπ₀ (F.map g))}

variable {W}

/-- A morphism of `D` keeps the liftable components. -/
theorem mapπ₀_map_mem_liftableComponents {F : D ⥤ SSet.{u}} {x x' : D} (h : x ⟶ x')
    {c : π₀ (F.obj x)} (hc : c ∈ liftableComponents W F x) :
    mapπ₀ (F.map h) c ∈ liftableComponents W F x' := by
  intro y z f g hg
  rw [← mapπ₀_comp_apply, ← F.map_comp]
  exact hc (h ≫ f) g hg

/-- A natural map keeps the liftable components. -/
theorem mapπ₀_app_mem_liftableComponents {F G : D ⥤ SSet.{u}} (τ : F ⟶ G) {x : D}
    {c : π₀ (F.obj x)} (hc : c ∈ liftableComponents W F x) :
    mapπ₀ (τ.app x) c ∈ liftableComponents W G x := by
  intro y z f g hg
  obtain ⟨b, hb⟩ := hc f g hg
  exact ⟨mapπ₀ (τ.app z) b, by
    rw [← mapπ₀_comp_apply, ← τ.naturality, mapπ₀_comp_apply, hb, ← mapπ₀_comp_apply, τ.naturality,
      mapπ₀_comp_apply]⟩

variable (W)

/-- The *liftable part* of a diagram of simplicial sets: the union of its liftable path
components. -/
def liftablePart : (D ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u} where
  obj F :=
    { obj x := componentsSubcomplex (F.obj x) (liftableComponents W F x)
      map h := componentsMap (F.map h) _ _ fun _ => mapπ₀_map_mem_liftableComponents h
      map_id x := (cancel_mono (componentsSubcomplex (F.obj x) _).ι).1
        (congrArg ((componentsSubcomplex (F.obj x) _).ι ≫ ·) (F.map_id x))
      map_comp {x y z} h h' := (cancel_mono (componentsSubcomplex (F.obj z) _).ι).1
        (congrArg ((componentsSubcomplex (F.obj x) _).ι ≫ ·) (F.map_comp h h')) }
  map {F G} τ :=
    { app x := componentsMap (τ.app x) _ _ fun _ => mapπ₀_app_mem_liftableComponents τ
      naturality x y h := (cancel_mono (componentsSubcomplex (G.obj y) _).ι).1
        (congrArg ((componentsSubcomplex (F.obj x) _).ι ≫ ·) (τ.naturality h)) }

/-- The inclusion of the liftable part. -/
def liftablePartι : liftablePart.{u} W ⟶ 𝟭 _ where
  app F := { app x := (componentsSubcomplex (F.obj x) (liftableComponents W F x)).ι }

/-- The liftable part is a union of path components. -/
theorem isComponentwiseMono_liftablePartι (F : D ⥤ SSet.{u}) (x : D) :
    IsComponentwiseMono (((liftablePartι W).app F).app x) :=
  isComponentwiseMono_componentsSubcomplex _

variable {W}

/-- Along a natural weak equivalence the liftable components correspond. -/
theorem mem_liftableComponents_iff {F G : D ⥤ SSet.{u}} (τ : F ⟶ G)
    (hτ : ∀ x, IsWeakEquivalence (τ.app x)) {x : D} (c : π₀ (F.obj x)) :
    c ∈ liftableComponents W F x ↔ mapπ₀ (τ.app x) c ∈ liftableComponents W G x := by
  refine ⟨mapπ₀_app_mem_liftableComponents τ, fun hc y z f g hg => ?_⟩
  obtain ⟨b, hb⟩ := hc f g hg
  obtain ⟨a, rfl⟩ := (hτ z).bijective_mapπ₀.2 b
  refine ⟨a, (hτ y).bijective_mapπ₀.1 ?_⟩
  rw [← mapπ₀_comp_apply, τ.naturality, mapπ₀_comp_apply, hb, ← mapπ₀_comp_apply, ← τ.naturality,
    mapπ₀_comp_apply]

/-- A natural weak equivalence restricts to the liftable parts. -/
theorem isWeakEquivalence_liftablePart_map {F G : D ⥤ SSet.{u}} (τ : F ⟶ G)
    (hτ : ∀ x, IsWeakEquivalence (τ.app x)) (x : D) :
    IsWeakEquivalence (((liftablePart W).map τ).app x) :=
  isWeakEquivalence_componentsMap (hτ x) _ _ (mem_liftableComponents_iff τ hτ)

/-- **The liftable parts of weakly equivalent diagrams are weakly equivalent.** -/
theorem areWeaklyEquivalent_liftablePart {F G : D ⥤ SSet.{u}}
    (h : CobordismProgram.AreWeaklyEquivalent F G) :
    CobordismProgram.AreWeaklyEquivalent ((liftablePart W).obj F) ((liftablePart W).obj G) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨(liftablePart W).map τ, isWeakEquivalence_liftablePart_map τ hτ⟩
  | refl F => exact .refl _
  | symm F G _ ih => exact ih.symm
  | trans F G H _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A diagram with an injective map to `F` whose image is the liftable part of `F` is weakly
equivalent to the liftable part. -/
theorem areWeaklyEquivalent_liftablePart_of_range {G F : D ⥤ SSet.{u}} (ι : G ⟶ F)
    [∀ x, Mono (ι.app x)] (h : ∀ x, Subcomplex.range (ι.app x) =
      componentsSubcomplex (F.obj x) (liftableComponents W F x)) :
    CobordismProgram.AreWeaklyEquivalent G ((liftablePart W).obj F) :=
  .rel _ _ ⟨{ app x := Subcomplex.toRange (ι.app x) ≫ (Subcomplex.eqToIso (h x)).hom
              naturality _ y f := (cancel_mono (componentsSubcomplex (F.obj y) _).ι).1
                (ι.naturality f) }, fun x =>
    isWeakEquivalence_of_isIso (Subcomplex.toRange (ι.app x) ≫ (Subcomplex.eqToIso (h x)).hom)⟩

/-- Let `V` be a class of morphisms of `E × C` that are isomorphisms in the first variable and go to
`W` under a functor `p : C ⥤ D`.  If every pair of morphisms `p x ⟶ y ⟵ z`, the second in `W`,
receives a map from the image of such a pair at `x`, the liftable components of a family of diagrams
on `D` and of its restriction along `p` are the same. -/
theorem liftableComponents_uncurry {E : Type*} [Category* E] {V : MorphismProperty (E × C)}
    (p : C ⥤ D) (hV : ∀ ⦃x y⦄ (g : x ⟶ y), V g → IsIso g.1 ∧ W (p.map g.2))
    (h : ∀ (e : E) ⦃x : C⦄ ⦃y z : D⦄ (f : p.obj x ⟶ y) (g : z ⟶ y), W g →
      ∃ (y' z' : C) (f' : x ⟶ y') (g' : z' ⟶ y') (a : p.obj y' ⟶ y) (b : p.obj z' ⟶ z),
        V ((𝟙 e, g') : (e, z') ⟶ (e, y')) ∧ p.map f' ≫ a = f ∧ p.map g' ≫ a = b ≫ g)
    (Z : E ⥤ D ⥤ SSet.{u}) (x : E × C) :
    liftableComponents V ((𝟭 E).prod p ⋙ Functor.uncurry.obj Z) x =
      liftableComponents W (Z.obj x.1) (p.obj x.2) := by
  refine Set.Subset.antisymm (fun c hc y z f g hg => ?_) fun c hc y z f g hg => ?_
  · obtain ⟨y', z', f', g', a, b, hg', rfl, hb⟩ := h x.1 f g hg
    obtain ⟨d, hd⟩ := hc ((𝟙 x.1, f') : (x.1, x.2) ⟶ (x.1, y')) _ hg'
    have key {y z : C} (f : y ⟶ z) : ((𝟭 E).prod p ⋙ Functor.uncurry.obj Z).map
        ((𝟙 x.1, f) : (x.1, y) ⟶ (x.1, z)) = (Z.obj x.1).map (p.map f) := by
      simp
    rw [key, key] at hd
    refine ⟨mapπ₀ ((Z.obj x.1).map b) d, ?_⟩
    rw [← mapπ₀_comp_apply, ← Functor.map_comp, ← hb, Functor.map_comp, Functor.map_comp,
      mapπ₀_comp_apply, mapπ₀_comp_apply, hd]
  · obtain ⟨hg₁, hg₂⟩ := hV g hg
    obtain ⟨b, hb⟩ := hc (p.map f.2) _ hg₂
    have key : (Z.map (f.1 ≫ inv g.1)).app (p.obj z.2) ≫
        ((𝟭 E).prod p ⋙ Functor.uncurry.obj Z).map g =
          (Z.map f.1).app _ ≫ (Z.obj y.1).map (p.map g.2) := by
      simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]
    refine ⟨mapπ₀ ((Z.map (f.1 ≫ inv g.1)).app (p.obj z.2)) b, ?_⟩
    refine (mapπ₀_comp_apply _ _ b).symm.trans ?_
    rw [key, ← (Z.map f.1).naturality, mapπ₀_comp_apply, hb, ← mapπ₀_comp_apply,
      (Z.map f.1).naturality]
    rfl

end HigherCat
