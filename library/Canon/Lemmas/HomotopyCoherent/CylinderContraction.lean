/-
From a homotopy between the two ends of the cylinder to a contraction of a homotopy colimit.
-/
import Canon.Lemmas.HomotopyCoherent.CylinderEnds
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Canon.Lemmas.HomotopyCoherent.PathCast
import Canon.Lemmas.Topology.PairHomotopy
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Contractions of homotopy colimits from the cylinder

The cylinder on a category `C` is the product `C × Bool`, where `Bool` has one morphism from
`false` to `true`; it has the two ends `C × {false}` and `C × {true}`.  A homotopy coherent
diagram `Y` on `C` is pulled back to the cylinder along the projection, and the inclusions of
the two ends induce two maps from the homotopy colimit of `Y` to the homotopy colimit of the
pullback, which are homotopic by a homotopy `H` that fixes the base point
(`HomotopyCoherentDiagram.Hocolim.exists_homotopy_sections`).  This file draws consequences.

A functor `Φ` from the cylinder to `C` and a strict map from the pullback of `Y` along the
projection to the pullback of `Y` along `Φ` turn `H` into a homotopy between two self-maps of
the homotopy colimit of `Y`: the ones given by the restrictions of `Φ` to the two ends.

Let `C` have at most one morphism between two objects, let `E` be an endofunctor of `C` that is
idempotent on objects and has a morphism `E x ⟶ x` for every `x`, and let `o` be an object with
a morphism `E x ⟶ o` for every `x` such that the space at `E o` of a diagram `Z` has at most
one point.  Then the homotopy colimit of the pullback of `Z` along `E` is contracted to its
base point: the functor `(x, false) ↦ E x`, `(x, true) ↦ x` gives a homotopy from the identity
to the map induced by `E`, and the functor `(x, false) ↦ E x`, `(x, true) ↦ o` gives a homotopy
from the constant map to the same map.

## Main definitions

* `HomotopyCoherentDiagram.cylinderFunctor E₀ E₁ α`: the functor from the cylinder on `C` to a
  category with at most one morphism between two objects that is `E₀` on the end `false` and
  `E₁` on the end `true`.
* `HomotopyCoherentDiagram.cylinderStrictMap`: the strict map from the pullback along the
  projection to the pullback along a functor from the cylinder.

## Main results

* `HomotopyCoherentDiagram.mapPath_eq_cast_of_obj_eq_on`,
  `HomotopyCoherentDiagram.map_mapPath_of_obj_eq_on`: two functors that agree on some objects.
* `HomotopyCoherentDiagram.Hocolim.exists_homotopy_cylinder`: the homotopy given by a
  functor from the cylinder.
* `HomotopyCoherentDiagram.Hocolim.exists_contraction_pullback_of_idempotent`: the
  contraction of the homotopy colimit of the pullback along an idempotent functor.
-/

universe v v' u u' w

open CategoryTheory unitInterval

namespace HomotopyCoherentDiagram

section PathCast

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [Quiver.IsThin D]

/-- Two functors into a category with at most one morphism between two objects that agree on
the objects with a property `T`, where the source of every morphism whose target has the
property `T` has the property `T`, send a sequence of composable morphisms between objects with
the property `T` to the same sequence, up to the equalities of the objects. -/
theorem mapPath_eq_cast_of_obj_eq_on (E₁ E₂ : C ⥤ D) (T : C → Prop)
    (hT : ∀ c, T c → E₁.obj c = E₂.obj c) (hcl : ∀ {u v : C}, (u ⟶ v) → T v → T u) {x : C} :
    ∀ {y : C} (p : Quiver.Path x y) (hx : T x) (hy : T y),
      E₁.toPrefunctor.mapPath p =
        (E₂.toPrefunctor.mapPath p).cast (hT x hx).symm (hT y hy).symm
  | _, .nil, hx, _ => (Quiver.Path.cast_nil (hT x hx).symm).symm
  | z, .cons (b := y) p f, hx, hz =>
    (congrArg₂ (fun (P : Quiver.Path (E₁.obj x) (E₁.obj y)) (g : E₁.obj y ⟶ E₁.obj z) => P.cons g)
      (mapPath_eq_cast_of_obj_eq_on E₁ E₂ T hT hcl p hx (hcl f hz))
      (Subsingleton.elim (E₁.map f)
        ((E₂.map f).cast (hT y (hcl f hz)).symm (hT z hz).symm))).trans
      (cast_cons_cast (hT x hx).symm (hT y (hcl f hz)).symm (hT z hz).symm _ _)

variable {X : D → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}
  (G : HomotopyCoherentDiagram X base)

/-- The maps of a homotopy coherent diagram on the images of a sequence of composable morphisms
under two functors that agree on the objects with a property `T` closed under sources are
equal, up to the equalities of the objects, for a sequence between objects with the property
`T`. -/
theorem map_mapPath_of_obj_eq_on (E₁ E₂ : C ⥤ D) (T : C → Prop)
    (hT : ∀ c, T c → E₁.obj c = E₂.obj c) (hcl : ∀ {u v : C}, (u ⟶ v) → T v → T u) {x y : C}
    (p : Quiver.Path x y) (hx : T x) (hy : T y) (t : ℕ → unitInterval) (a : X (E₂.obj x)) :
    G.map (E₁.toPrefunctor.mapPath p) (fun j => t j, cast (congrArg X (hT x hx).symm) a) =
      cast (congrArg X (hT y hy).symm) (G.map (E₂.toPrefunctor.mapPath p) (fun j => t j, a)) := by
  rw [mapPath_eq_cast_of_obj_eq_on E₁ E₂ T hT hcl p hx hy]
  exact map_cast G (hT x hx).symm (hT y hy).symm _ t a

/-- The functor from the cylinder `C × Bool` on a category `C` to a category with at most one
morphism between two objects that is a functor `E₀` on the end `false` and a functor `E₁` on
the end `true`, given morphisms `E₀ x ⟶ E₁ x` for all objects `x`. -/
def cylinderFunctor (E₀ E₁ : C ⥤ D) (α : ∀ x, E₀.obj x ⟶ E₁.obj x) : C × Bool ⥤ D where
  obj q := bif q.2 then E₁.obj q.1 else E₀.obj q.1
  map {q q'} f :=
    match q, q', f with
    | (_, false), (_, false), f => E₀.map f.1
    | (_, true), (_, true), f => E₁.map f.1
    | (_, false), (x', true), f => E₀.map f.1 ≫ α x'
    | (_, true), (_, false), f => absurd (leOfHom f.2 : true ≤ false) (by decide)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end PathCast

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {base : ∀ c, X c}

section CylinderFun

variable (base) (E : C ⥤ C) (Φ : C × Bool ⥤ C) (T : C × Bool → Prop)
  (hT : ∀ q, T q → E.obj (Φ.obj q) = E.obj q.1)

open Classical in
/-- The maps of the spaces of the strict map `HomotopyCoherentDiagram.cylinderStrictMap`: at an
object `q` of the cylinder with the property `T`, where `E (Φ q)` is `E q.1`, the space at
`E q.1` is moved along this equality; at the other objects the map is constant. -/
noncomputable def cylinderFun (q : C × Bool) : C(X (E.obj q.1), X (E.obj (Φ.obj q))) :=
  if h : T q then
    ⟨fun a => cast (congrArg X (hT q h).symm) a, continuous_cast_obj (hT q h).symm⟩
  else ContinuousMap.const _ (base (E.obj (Φ.obj q)))

/-- At an object with the property `T` the map moves the points along the equality of the
objects. -/
theorem cylinderFun_of_pos {q : C × Bool} (h : T q) (a : X (E.obj q.1)) :
    cylinderFun base E Φ T hT q a = cast (congrArg X (hT q h).symm) a := by
  rw [cylinderFun, dif_pos h]
  rfl

/-- The maps keep the base points. -/
theorem cylinderFun_base (q : C × Bool) :
    cylinderFun base E Φ T hT q (base (E.obj q.1)) = base (E.obj (Φ.obj q)) := by
  by_cases h : T q
  · rw [cylinderFun_of_pos base E Φ T hT h]
    exact cast_base (hT q h).symm
  · rw [cylinderFun, dif_neg h]
    rfl

end CylinderFun

/-- **The strict map on the cylinder given by a functor from the cylinder.**  Let `Z` be a
homotopy coherent diagram on a category `C` with at most one morphism between two objects, `E`
an endofunctor of `C` and `Φ` a functor from the cylinder `C × Bool` to `C`.  Let `T` be a
property of the objects of the cylinder, closed under sources of morphisms, such that
`E (Φ q) = E q.1` for the objects `q` with the property `T` and the space of `Z` at `E (Φ q)`
has at most one point for the other objects `q`.  Then the pullback of `Z ∘ E` to the cylinder
along the projection maps to its pullback along `Φ`, by the equalities of the spaces at the
objects with the property `T` and by the constant maps at the other objects. -/
noncomputable def cylinderStrictMap [Quiver.IsThin C] (Z : HomotopyCoherentDiagram X base)
    (E : C ⥤ C) (Φ : C × Bool ⥤ C) (T : C × Bool → Prop)
    (hT : ∀ q, T q → E.obj (Φ.obj q) = E.obj q.1)
    (hS : ∀ q, ¬ T q → Subsingleton (X (E.obj (Φ.obj q))))
    (hcl : ∀ {q q' : C × Bool}, (q ⟶ q') → T q' → T q) :
    StrictMap ((Z.pullback E).pullback (CategoryTheory.Prod.fst C Bool))
      ((Z.pullback E).pullback Φ) where
  toFun := cylinderFun base E Φ T hT
  map_pt := cylinderFun_base base E Φ T hT
  map_map {q q'} P t a := by
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    by_cases h' : T q'
    · have h : T q := hcl (composePath P) h'
      have key := map_mapPath_of_obj_eq_on Z (Φ ⋙ E) (CategoryTheory.Prod.fst C Bool ⋙ E) T hT
        hcl P h h' t' a
      have e₁ : (Φ ⋙ E).toPrefunctor.mapPath P =
          E.toPrefunctor.mapPath (Φ.toPrefunctor.mapPath P) :=
        Prefunctor.mapPath_comp_apply Φ.toPrefunctor E.toPrefunctor P
      have e₂ : (CategoryTheory.Prod.fst C Bool ⋙ E).toPrefunctor.mapPath P =
          E.toPrefunctor.mapPath ((CategoryTheory.Prod.fst C Bool).toPrefunctor.mapPath P) :=
        Prefunctor.mapPath_comp_apply (CategoryTheory.Prod.fst C Bool).toPrefunctor
          E.toPrefunctor P
      rw [e₁, e₂] at key
      rw [cylinderFun_of_pos base E Φ T hT h, cylinderFun_of_pos base E Φ T hT h']
      exact key
    · have := hS q' h'
      exact Subsingleton.elim _ _

namespace Hocolim

/-- **The homotopy given by a functor from the cylinder.**  Let `Y` be a homotopy coherent
diagram on `C`.  A functor `Φ` from the cylinder `C × Bool` to `C`, together with a strict map
`κ` from the pullback of `Y` along the projection to the pullback of `Y` along `Φ`, gives a
homotopy of self-maps of the homotopy colimit of `Y` that fixes the base point: at time `0`
the point `(p; t; a)` goes to the point over the image under `Φ` of the sequence `p` in the
end `true`, with the image of `a` under `κ`, and at time `1` the same holds with the end
`false`.  It is the image of the homotopy between the inclusions of the two ends of the
cylinder. -/
theorem exists_homotopy_cylinder (Y : HomotopyCoherentDiagram X base) (Φ : C × Bool ⥤ C)
    (κ : StrictMap (Y.pullback (CategoryTheory.Prod.fst C Bool)) (Y.pullback Φ)) :
    ∃ Θ : C(I × (Hocolim Y).right, (Hocolim Y).right),
      (∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → I) (a : X x),
        Θ (0, mk Y p (fun j => t j) a) =
          mk Y (Φ.toPrefunctor.mapPath ((CategoryTheory.Prod.sectL C true).toPrefunctor.mapPath p))
            (fun j => t j) (κ.toFun (x, true) a)) ∧
      (∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → I) (a : X x),
        Θ (1, mk Y p (fun j => t j) a) =
          mk Y (Φ.toPrefunctor.mapPath ((CategoryTheory.Prod.sectL C false).toPrefunctor.mapPath p))
            (fun j => t j) (κ.toFun (x, false) a)) ∧
      ∀ u, Θ (u, (Hocolim Y).pt) = (Hocolim Y).pt := by
  obtain ⟨H, hH0, hH1, hHpt⟩ := exists_homotopy_sections Y
    (homOfLE (Bool.false_le true) : (false : Bool) ⟶ true)
  refine ⟨⟨fun z => pullbackMap Φ Y (map κ (H z)),
    (continuous_pullbackMap Φ Y).comp ((map κ).continuous.comp H.continuous)⟩, ?_, ?_, ?_⟩
  · intro x y p t a
    change pullbackMap Φ Y (map κ (H (0, mk Y p (fun j => t j) a))) = _
    rw [hH0]
    rfl
  · intro x y p t a
    change pullbackMap Φ Y (map κ (H (1, mk Y p (fun j => t j) a))) = _
    rw [hH1]
    rfl
  · intro u
    change pullbackMap Φ Y (map κ (H (u, (Hocolim Y).pt))) = _
    rw [hHpt]
    rfl

/-- **The pullback along an idempotent functor with a cone point is contractible.**  Let `C`
have at most one morphism between two objects, let `E` be an endofunctor of `C` with
`E (E x) = E x` and a morphism `E x ⟶ x` for every object `x`, and let `o` be an object with a
morphism `E x ⟶ o` for every `x`.  Let `Z` be a homotopy coherent diagram on `C` whose space at
`E o` has at most one point.  Then the homotopy colimit of the pullback `Z ∘ E` is contracted
to its base point by a homotopy fixing the base point. -/
theorem exists_contraction_pullback_of_idempotent [Quiver.IsThin C]
    (Z : HomotopyCoherentDiagram X base) (E : C ⥤ C) (hE : ∀ x, E.obj (E.obj x) = E.obj x)
    (α : ∀ x, E.obj x ⟶ x) (o : C) (β : ∀ x, E.obj x ⟶ o) [Subsingleton (X (E.obj o))] :
    ∃ K : C(I × (Hocolim (Z.pullback E)).right, (Hocolim (Z.pullback E)).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (Hocolim (Z.pullback E)).pt) ∧
        ∀ u, K (u, (Hocolim (Z.pullback E)).pt) = (Hocolim (Z.pullback E)).pt := by
  -- the functor `(x, false) ↦ E x`, `(x, true) ↦ x` and its homotopy
  have hT₁ : ∀ q : C × Bool, True →
      E.obj ((cylinderFunctor E (𝟭 C) α).obj q) = E.obj q.1 := by
    rintro ⟨x, b⟩ -
    cases b
    · exact hE x
    · rfl
  obtain ⟨Θ₁, hΘ₁0, hΘ₁1, hΘ₁pt⟩ := exists_homotopy_cylinder (Z.pullback E)
    (cylinderFunctor E (𝟭 C) α)
    (cylinderStrictMap Z E (cylinderFunctor E (𝟭 C) α) (fun _ => True) hT₁
      (fun _ h => absurd trivial h) fun _ _ => trivial)
  -- the functor `(x, false) ↦ E x`, `(x, true) ↦ o` and its homotopy
  have hT₂ : ∀ q : C × Bool, q.2 = false →
      E.obj ((cylinderFunctor E ((Functor.const C).obj o) β).obj q) = E.obj q.1 := by
    rintro ⟨x, b⟩ (rfl : b = false)
    exact hE x
  have hS₂ : ∀ q : C × Bool, ¬ q.2 = false →
      Subsingleton (X (E.obj ((cylinderFunctor E ((Functor.const C).obj o) β).obj q))) := by
    rintro ⟨x, b⟩ hb
    cases b
    · exact absurd rfl hb
    · exact ‹Subsingleton (X (E.obj o))›
  have hcl₂ : ∀ {q q' : C × Bool}, (q ⟶ q') → q'.2 = false → q.2 = false := by
    rintro ⟨x, b⟩ ⟨x', b'⟩ f (rfl : b' = false)
    have hle : b ≤ false := leOfHom f.2
    cases b
    · rfl
    · exact absurd hle (by decide)
  obtain ⟨Θ₂, hΘ₂0, hΘ₂1, hΘ₂pt⟩ := exists_homotopy_cylinder (Z.pullback E)
    (cylinderFunctor E ((Functor.const C).obj o) β)
    (cylinderStrictMap Z E (cylinderFunctor E ((Functor.const C).obj o) β)
      (fun q => q.2 = false) hT₂ hS₂ hcl₂)
  -- the first homotopy starts at the identity
  have hA : ∀ z, Θ₁ (0, z) = z := by
    intro z
    induction z using induction_on (Z.pullback E) with
    | base => exact hΘ₁pt 0
    | @mk x y p t a =>
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      rw [hΘ₁0]
      have hp : (cylinderFunctor E (𝟭 C) α).toPrefunctor.mapPath
          ((CategoryTheory.Prod.sectL C true).toPrefunctor.mapPath p) = p := by
        have h₁ := mapPath_eq_cast_of_obj_eq
          (CategoryTheory.Prod.sectL C true ⋙ cylinderFunctor E (𝟭 C) α) (𝟭 C) (fun _ => rfl) p
        have h₂ : (CategoryTheory.Prod.sectL C true ⋙
            cylinderFunctor E (𝟭 C) α).toPrefunctor.mapPath p =
            (cylinderFunctor E (𝟭 C) α).toPrefunctor.mapPath
              ((CategoryTheory.Prod.sectL C true).toPrefunctor.mapPath p) :=
          Prefunctor.mapPath_comp_apply (CategoryTheory.Prod.sectL C true).toPrefunctor
            (cylinderFunctor E (𝟭 C) α).toPrefunctor p
        rw [← h₂, h₁]
        exact Prefunctor.mapPath_id p
      have ha : cylinderFun base E (cylinderFunctor E (𝟭 C) α) (fun _ => True) hT₁ (x, true) a
          = a := by
        rw [cylinderFun_of_pos base E _ _ hT₁ trivial]
        rfl
      exact (congrArg (fun P => mk (Z.pullback E) P (fun j => t' j) _) hp).trans
        (congrArg (mk (Z.pullback E) p _) ha)
  -- the two homotopies end at the same map
  have hB : ∀ z, Θ₂ (1, z) = Θ₁ (1, z) := by
    intro z
    induction z using induction_on (Z.pullback E) with
    | base => exact (hΘ₂pt 1).trans (hΘ₁pt 1).symm
    | @mk x y p t a =>
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      rw [hΘ₁1, hΘ₂1]
      have hp : (cylinderFunctor E ((Functor.const C).obj o) β).toPrefunctor.mapPath
          ((CategoryTheory.Prod.sectL C false).toPrefunctor.mapPath p) =
          (cylinderFunctor E (𝟭 C) α).toPrefunctor.mapPath
            ((CategoryTheory.Prod.sectL C false).toPrefunctor.mapPath p) := by
        have h₁ := mapPath_eq_cast_of_obj_eq
          (CategoryTheory.Prod.sectL C false ⋙ cylinderFunctor E ((Functor.const C).obj o) β)
          (CategoryTheory.Prod.sectL C false ⋙ cylinderFunctor E (𝟭 C) α) (fun _ => rfl) p
        exact ((Prefunctor.mapPath_comp_apply (CategoryTheory.Prod.sectL C false).toPrefunctor
          (cylinderFunctor E ((Functor.const C).obj o) β).toPrefunctor p).symm.trans h₁).trans
          (Prefunctor.mapPath_comp_apply (CategoryTheory.Prod.sectL C false).toPrefunctor
            (cylinderFunctor E (𝟭 C) α).toPrefunctor p)
      have ha : cylinderFun base E (cylinderFunctor E ((Functor.const C).obj o) β)
          (fun q => q.2 = false) hT₂ (x, false) a =
          cylinderFun base E (cylinderFunctor E (𝟭 C) α) (fun _ => True) hT₁ (x, false) a := by
        rw [cylinderFun_of_pos base E _ _ hT₂ rfl, cylinderFun_of_pos base E _ _ hT₁ trivial]
        rfl
      exact (congrArg (fun P => mk (Z.pullback E) P (fun j => t' j) _) hp).trans
        (congrArg (mk (Z.pullback E) _ _) ha)
  -- the second homotopy starts at the constant map
  have hC : ∀ z, Θ₂ (0, z) = (Hocolim (Z.pullback E)).pt := by
    intro z
    induction z using induction_on (Z.pullback E) with
    | base => exact hΘ₂pt 0
    | @mk x y p t a =>
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      rw [hΘ₂0]
      have hsub : Subsingleton (X (E.obj ((cylinderFunctor E ((Functor.const C).obj o) β).obj
          (x, true)))) := ‹Subsingleton (X (E.obj o))›
      have ha : cylinderFun base E (cylinderFunctor E ((Functor.const C).obj o) β)
          (fun q => q.2 = false) hT₂ (x, true) a =
          base (E.obj ((cylinderFunctor E ((Functor.const C).obj o) β).obj (x, true))) :=
        Subsingleton.elim _ _
      exact (congrArg (mk (Z.pullback E) _ _) ha).trans (mk_base (Z.pullback E) _ _)
  -- the composite homotopy
  have h₁ : ContinuousMap.HomotopicOfPairs (ContinuousMap.id (Hocolim (Z.pullback E)).right)
      ⟨fun z => Θ₁ (1, z), Θ₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
      {(Hocolim (Z.pullback E)).pt} {(Hocolim (Z.pullback E)).pt} :=
    ContinuousMap.homotopicOfPairs_of_map Θ₁ hA (fun _ => rfl) fun u z hz => by
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [hz]
      exact hΘ₁pt u
  have h₂ : ContinuousMap.HomotopicOfPairs
      (ContinuousMap.const (Hocolim (Z.pullback E)).right (Hocolim (Z.pullback E)).pt)
      ⟨fun z => Θ₁ (1, z), Θ₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
      {(Hocolim (Z.pullback E)).pt} {(Hocolim (Z.pullback E)).pt} :=
    ContinuousMap.homotopicOfPairs_of_map Θ₂ hC hB fun u z hz => by
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [hz]
      exact hΘ₂pt u
  obtain ⟨K, hK0, hK1, hKpt⟩ := ContinuousMap.exists_map_of_homotopicOfPairs (h₁.trans h₂.symm)
  exact ⟨K, hK0, hK1, fun u => hKpt u _ rfl⟩

end Hocolim

end HomotopyCoherentDiagram
