/-
The map of homotopy colimits induced by a strict map of homotopy coherent diagrams.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim

/-!
# Maps of homotopy colimits

Let `F` and `G` be homotopy coherent diagrams of pointed spaces on the same category. A strict
map from `F` to `G` is a family of continuous maps `φ c : F c → G c` that keep the base points
and commute with the maps of the two diagrams, for every sequence of composable morphisms and
all parameters. It induces a continuous map of the homotopy colimits: the point
`(fₙ, …, f₁; t₁, …, tₙ; a)` goes to `(fₙ, …, f₁; t₁, …, tₙ; φ a)`. The identity induces the
identity, and composites induce composites. Hence a family of homeomorphisms that commute with
the maps of the diagrams induces a homeomorphism of the homotopy colimits.

## Main definitions

* `HomotopyCoherentDiagram.StrictMap F G`: the strict maps from `F` to `G`.
* `HomotopyCoherentDiagram.Hocolim.map φ`: the map of homotopy colimits induced by a strict
  map `φ`.
* `HomotopyCoherentDiagram.Hocolim.homeomorph F G h hpt hmap`: the homeomorphism of homotopy
  colimits induced by a family of homeomorphisms.

## Main results

* `HomotopyCoherentDiagram.Hocolim.map_mk`, `HomotopyCoherentDiagram.Hocolim.map_pt`: the values
  of the induced map.
* `HomotopyCoherentDiagram.Hocolim.map_id`, `HomotopyCoherentDiagram.Hocolim.map_comp`: the
  induced maps of the identity and of a composite.
* `HomotopyCoherentDiagram.Hocolim.map_surjective`: a family of surjective maps induces a
  surjective map.
-/

universe v u w w' w''

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {X : C → Type w} {X' : C → Type w'} {X'' : C → Type w''}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)] [∀ c, TopologicalSpace (X'' c)]
  {pt : ∀ c, X c} {pt' : ∀ c, X' c} {pt'' : ∀ c, X'' c}

/-- A strict map between two homotopy coherent diagrams of pointed spaces on the same category:
a family of continuous maps of the spaces that keep the base points and commute with the maps
of the two diagrams, for every sequence of composable morphisms and all parameters. -/
structure StrictMap (F : HomotopyCoherentDiagram X pt) (G : HomotopyCoherentDiagram X' pt') where
  /-- The maps of the spaces. -/
  toFun : ∀ c, C(X c, X' c)
  /-- The maps keep the base points. -/
  map_pt : ∀ c, toFun c (pt c) = pt' c
  /-- The maps commute with the maps of the two diagrams. -/
  map_map : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
    G.map p (t, toFun x a) = toFun y (F.map p (t, a))

variable {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}
  {H : HomotopyCoherentDiagram X'' pt''}

namespace StrictMap

/-- The identity strict map of a homotopy coherent diagram. -/
def id (F : HomotopyCoherentDiagram X pt) : StrictMap F F where
  toFun c := ContinuousMap.id (X c)
  map_pt _ := rfl
  map_map _ _ _ := rfl

/-- The composite of two strict maps of homotopy coherent diagrams. -/
def comp (ψ : StrictMap G H) (φ : StrictMap F G) : StrictMap F H where
  toFun c := (ψ.toFun c).comp (φ.toFun c)
  map_pt c := (congrArg (ψ.toFun c) (φ.map_pt c)).trans (ψ.map_pt c)
  map_map p t a := (ψ.map_map p t (φ.toFun _ a)).trans (congrArg (ψ.toFun _) (φ.map_map p t a))

section Homeomorph

variable (F G) (h : ∀ c, X c ≃ₜ X' c) (hpt : ∀ c, h c (pt c) = pt' c)
  (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
    G.map p (t, h x a) = h y (F.map p (t, a)))

/-- The strict map of a family of homeomorphisms that keep the base points and commute with the
maps of two diagrams. -/
def ofHomeomorph : StrictMap F G where
  toFun c := ⟨h c, (h c).continuous⟩
  map_pt := hpt
  map_map := hmap

/-- The inverses of a family of homeomorphisms that keep the base points and commute with the
maps of two diagrams form a strict map in the other direction. -/
def ofHomeomorphSymm : StrictMap G F where
  toFun c := ⟨(h c).symm, (h c).symm.continuous⟩
  map_pt c := (h c).symm_apply_eq.2 (hpt c).symm
  map_map {x y} p t a' := by
    refine ((h y).symm_apply_eq.2 ?_).symm
    change G.map p (t, a') = h y (F.map p (t, (h x).symm a'))
    rw [← hmap p t ((h x).symm a'), Homeomorph.apply_symm_apply]

end Homeomorph

end StrictMap

namespace Hocolim

/-- The images under a strict map of diagrams of the points of the pieces of the homotopy
colimit respect the identifications of the homotopy colimit. -/
theorem cellsLift_map_eq_of_hocolimRel (φ : StrictMap F G) (c c' : HocolimCells X)
    (hc : HocolimRel F c c') :
    cellsLift (Hocolim G).pt (fun ⦃x _⦄ p t a => mk G p t (φ.toFun x a)) c =
      cellsLift (Hocolim G).pt (fun ⦃x _⦄ p t a => mk G p t (φ.toFun x a)) c' :=
  cellsLift_eq_of_hocolimRel F (Hocolim G).pt (fun ⦃x _⦄ p t a => mk G p t (φ.toFun x a))
    (fun q t _ => mk_id_first G q t _)
    (fun p f q t _ => mk_id_later G p f q t _)
    (fun p f q t a ht => (mk_zero G p f q t _ ht).trans
      (congrArg (mk G q fun j => t (p.length + 1 + j)) (φ.map_map (p.cons f) _ a)))
    (fun p f g q t _ ht => mk_one G p f g q t _ ht)
    (fun p f t _ ht => mk_one_last G p f t _ ht)
    (fun {x _} p t => (congrArg (mk G p t) (φ.map_pt x)).trans (mk_base G p t))
    c c' hc

/-- **The map of homotopy colimits induced by a strict map of diagrams**: it sends the point
`(fₙ, …, f₁; t₁, …, tₙ; a)` of the homotopy colimit of `F` to the point
`(fₙ, …, f₁; t₁, …, tₙ; φ a)` of the homotopy colimit of `G`. -/
def map (φ : StrictMap F G) : C((Hocolim F).right, (Hocolim G).right) where
  toFun := lift F (Hocolim G).pt (fun ⦃x _⦄ p t a => mk G p t (φ.toFun x a))
    (cellsLift_map_eq_of_hocolimRel φ)
  continuous_toFun := continuous_lift F _ _ _ fun ⦃x _⦄ p =>
    (continuous_mk G p).comp (continuous_fst.prodMk ((φ.toFun x).continuous.comp continuous_snd))

/-- The induced map on a point of a piece. -/
@[simp]
theorem map_mk (φ : StrictMap F G) {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) :
    map φ (mk F p t a) = mk G p t (φ.toFun x a) :=
  rfl

/-- The induced map keeps the base points. -/
@[simp]
theorem map_pt (φ : StrictMap F G) : map φ (Hocolim F).pt = (Hocolim G).pt :=
  rfl

/-- The identity strict map induces the identity of the homotopy colimit. -/
@[simp]
theorem map_id (F : HomotopyCoherentDiagram X pt) :
    map (StrictMap.id F) = ContinuousMap.id (Hocolim F).right := by
  ext z
  induction z using induction_on F with
  | base => rfl
  | mk p t a => rfl

/-- The map of homotopy colimits induced by a composite of strict maps of diagrams is the
composite of the induced maps. -/
theorem map_comp (ψ : StrictMap G H) (φ : StrictMap F G) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext z
  induction z using induction_on F with
  | base => rfl
  | mk p t a => rfl

/-- The map of homotopy colimits induced by a family of surjective maps is surjective. -/
theorem map_surjective (φ : StrictMap F G) (hs : ∀ c, Function.Surjective (φ.toFun c)) :
    Function.Surjective (map φ) := by
  intro z
  induction z using induction_on G with
  | base => exact ⟨(Hocolim F).pt, rfl⟩
  | mk p t a' =>
    obtain ⟨a, rfl⟩ := hs _ a'
    exact ⟨mk F p t a, rfl⟩

section Homeomorph

variable (F G) (h : ∀ c, X c ≃ₜ X' c) (hpt : ∀ c, h c (pt c) = pt' c)
  (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : X x),
    G.map p (t, h x a) = h y (F.map p (t, a)))

/-- **The homeomorphism of homotopy colimits induced by homeomorphisms of the spaces**: a family
of homeomorphisms `h c : F c ≃ₜ G c` that keep the base points and commute with the maps of the
two diagrams induces a homeomorphism of the homotopy colimits, which sends the point
`(fₙ, …, f₁; t₁, …, tₙ; a)` to `(fₙ, …, f₁; t₁, …, tₙ; h a)`. -/
def homeomorph : (Hocolim F).right ≃ₜ (Hocolim G).right where
  toFun := map (StrictMap.ofHomeomorph F G h hpt hmap)
  invFun := map (StrictMap.ofHomeomorphSymm F G h hpt hmap)
  left_inv z := by
    induction z using induction_on F with
    | base => rfl
    | mk p t a => exact congrArg (mk F p t) ((h _).symm_apply_apply a)
  right_inv z := by
    induction z using induction_on G with
    | base => rfl
    | mk p t a' => exact congrArg (mk G p t) ((h _).apply_symm_apply a')
  continuous_toFun := (map (StrictMap.ofHomeomorph F G h hpt hmap)).continuous
  continuous_invFun := (map (StrictMap.ofHomeomorphSymm F G h hpt hmap)).continuous

end Homeomorph

end Hocolim

end HomotopyCoherentDiagram
