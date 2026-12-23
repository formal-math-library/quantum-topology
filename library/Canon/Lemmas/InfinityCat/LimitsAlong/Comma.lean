/- The arrows to the values of a functor, over their sources -/
import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.FurtherNotions.NerveFibre
import Canon.Lemmas.SatakeTheory.NerveCartesian
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The arrows to the values of a functor

Let `G : K ⥤ S` be a functor.  The arrows `s ⟶ G k` are the objects of a category over `S`, which
remembers `s`.  Its nerve is a Cartesian fibration over the nerve of `S`.  The fibre over `s` is the
nerve of the category of the arrows out of `s`.

## Main definitions

* `InfinityCat.commaSource G`: the map of nerves that remembers the source of an arrow.
* `InfinityCat.commaSource.fibreIso`: its fibres.

## Main results

* `InfinityCat.commaSource.isCartesianFibration`
* `InfinityCat.commaSource.isCartesianEdge_mk₁`: the Cartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {S K : Type u} [SmallCategory S] [SmallCategory K] (G : K ⥤ S)

/-- The source of an arrow to a value of `G`. -/
abbrev commaSource : nerve (Comma (𝟭 S) G) ⟶ nerve S :=
  nerveMap (Comma.fst (𝟭 S) G)

namespace commaSource

variable {G}

/-- **A morphism of arrows is Cartesian if its part in `K` is invertible.** -/
theorem isCartesianEdge_mk₁ {x y : Comma (𝟭 S) G} (f : x ⟶ y) [IsIso f.right] :
    SSet.IsCartesianEdge (commaSource G) (ComposableArrows.mk₁ f) := by
  refine (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w hw => ?_
  have hx : x.hom = f.left ≫ y.hom ≫ G.map (inv f.right) := by
    have h : f.left ≫ y.hom = x.hom ≫ G.map f.right := f.w
    rw [reassoc_of% h, ← G.map_comp, IsIso.hom_inv_id, G.map_id, Category.comp_id]
  refine ⟨{ left := w, right := g.right ≫ inv f.right, w := ?_ }, ⟨rfl, ?_⟩, ?_⟩
  · have h₁ : w ≫ f.left = g.left := hw
    have h₂ : g.left ≫ y.hom = z.hom ≫ G.map g.right := g.w
    change w ≫ x.hom = z.hom ≫ G.map _
    rw [hx, reassoc_of% h₁, reassoc_of% h₂, G.map_comp]
  · exact CommaMorphism.ext hw (by simp)
  · rintro h ⟨rfl, rfl⟩
    exact CommaMorphism.ext rfl (by simp)

/-- The morphism of arrows given by a morphism between the sources. -/
def precomp (x : Comma (𝟭 S) G) {s : S} (f : s ⟶ x.left) :
    ({ left := s, right := x.right, hom := f ≫ x.hom } : Comma (𝟭 S) G) ⟶ x where
  left := f
  right := 𝟙 _

variable (G) in
/-- **The arrows to the values of `G` form a Cartesian fibration over their sources.** -/
theorem isCartesianFibration : IsCartesianFibration (commaSource G) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨s, s', f, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : s' = x.left := congrArg (fun y : ComposableArrows S 0 => y.obj 0) hxf
  have : IsIso (precomp x f).right := inferInstanceAs (IsIso (𝟙 x.right))
  exact ⟨ComposableArrows.mk₁ (precomp x f), ComposableArrows.ext₀ rfl,
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm,
    (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (isCartesianEdge_mk₁ _)⟩

variable (G)

/-- The arrows out of `s` among all arrows to values of `G`. -/
def arrowsFrom (s : S) : StructuredArrow s G ⥤ Comma (𝟭 S) G where
  obj x := { left := s, right := x.right, hom := x.hom }
  map f := { left := 𝟙 s, right := f.right }

instance (s : S) : (arrowsFrom G s).Faithful where
  map_injective h := StructuredArrow.hom_ext _ _ (congrArg CommaMorphism.right h :)

/-- Different arrows remain different. -/
theorem arrowsFrom_obj_injective (s : S) : Function.Injective (arrowsFrom G s).obj := by
  rintro ⟨⟨⟨⟩⟩, k, f⟩ ⟨⟨⟨⟩⟩, k', f'⟩ h
  obtain ⟨-, rfl, h⟩ := Comma.mk.inj h
  obtain rfl := eq_of_heq h
  rfl

/-- The arrows out of `s` lie over `s`. -/
theorem range_arrowsFrom_le (s : S) : Subcomplex.range (nerveMap (arrowsFrom G s)) ≤
    fibre (commaSource G) (nerveEquiv.symm s) :=
  range_le_fibre _ _ _ (nerveMap_const (J := StructuredArrow s G) s)

/-- There are no other arrows over `s`. -/
theorem isIso_lift_arrowsFrom (s : S) :
    IsIso (Subcomplex.lift (nerveMap (arrowsFrom G s)) (range_arrowsFrom_le G s)) := by
  refine isIso_lift_nerveMap _ (arrowsFrom_obj_injective G s) _ _ (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨⟨s', k, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective y
    obtain rfl : s' = s := Functor.congr_obj ((FurtherNotions.NerveFibre.mem_fibre_iff _ _ _).1 hy) 0
    exact ⟨ComposableArrows.mk₀ (StructuredArrow.mk a), ComposableArrows.ext₀ rfl⟩
  · obtain ⟨⟨s₁, k₁, a₁⟩, ⟨s₂, k₂, a₂⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective y
    have h := (FurtherNotions.NerveFibre.edge_mem_fibre_iff _ _ _).1 hy
    obtain rfl : s₁ = s := IsHomLift.domain_eq (Comma.fst (𝟭 S) G) (𝟙 s) f
    obtain rfl : s₂ = s₁ := IsHomLift.codomain_eq (Comma.fst (𝟭 S) G) (𝟙 s₁) f
    have hf : f.left = 𝟙 s₂ := (IsHomLift.fac' (Comma.fst (𝟭 S) G) (𝟙 s₂) f).trans
      ((Category.id_comp _).trans (Category.id_comp _))
    have hw : f.left ≫ a₂ = a₁ ≫ G.map f.right := f.w
    rw [hf, Category.id_comp] at hw
    exact ⟨ComposableArrows.mk₁ (StructuredArrow.homMk f.right hw.symm :
      StructuredArrow.mk a₁ ⟶ StructuredArrow.mk a₂), (nerveMap_app_mk₁ _ _).trans
        (congrArg ComposableArrows.mk₁ (CommaMorphism.ext hf.symm rfl))⟩

/-- **The fibre over `s` is the nerve of the category of the arrows out of `s`.** -/
def fibreIso (s : S) : nerve (StructuredArrow s G) ≅
    (fibre (commaSource G) (nerveEquiv.symm s) : SSet.{u}) :=
  have := isIso_lift_arrowsFrom G s
  asIso (Subcomplex.lift (nerveMap (arrowsFrom G s)) (range_arrowsFrom_le G s))

/-- The isomorphism keeps the arrows. -/
theorem fibreIso_hom_ι (s : S) :
    (fibreIso G s).hom ≫ (fibre (commaSource G) (nerveEquiv.symm s)).ι =
      nerveMap (arrowsFrom G s) :=
  Subcomplex.lift_ι _ (range_arrowsFrom_le G s)

/-- The isomorphism keeps the objects of `K`. -/
theorem fibreIso_hom_snd (s : S) :
    (fibreIso G s).hom ≫ (fibre (commaSource G) (nerveEquiv.symm s)).ι ≫
      nerveMap (Comma.snd (𝟭 S) G) = nerveMap (StructuredArrow.proj s G) :=
  congrArg (· ≫ nerveMap (Comma.snd (𝟭 S) G)) (fibreIso_hom_ι G s)

end commaSource

end InfinityCat
