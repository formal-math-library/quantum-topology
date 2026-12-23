import Canon.HigherCat.PointedMorita
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Pointed objects of a symmetric monoidal infinity-category

Criteria for `InfinityCat.IsPointedObjects` and its first examples.  A symmetric monoidal
infinity-category whose unit object is initial is its own infinity-category of pointed
objects: every object has exactly one pointing.  This is so for the truth values with
disjunction, whose unit is the false proposition.  For a partial order with finite meets,
taken with the meet as tensor product, the unit is the greatest element and it is the only
pointed object: the pointed objects form the trivial symmetric monoidal infinity-category.

## Main results

* `InfinityCat.isPointedObjects_id_iff`: a symmetric monoidal infinity-category is its own
  infinity-category of pointed objects exactly when it has an initial unit object.
* `InfinityCat.IsPointedObjects.exists_edge`: every pointed object receives an edge from the
  unit.
* `InfinityCat.PropFam.isPointedObjects_id`, `InfinityCat.PropFam.not_isPointedObjects_proj`,
  `InfinityCat.PropFam.not_isPointedObjects_unitSection`: the truth values.
* `InfinityCat.MeetFam.isPointedObjects_unitSection`,
  `InfinityCat.MeetFam.not_isPointedObjects_id`: partial orders with finite meets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V V' : SSet.{u}}

/-- A symmetric monoidal infinity-category `q`, with the identity as forgetful functor, is
its own symmetric monoidal infinity-category of pointed objects exactly when some unit object
of `q` is an initial object of its underlying infinity-category. -/
theorem isPointedObjects_id_iff (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q] :
    IsPointedObjects q q (𝟙 V) ↔
      ∃ (e : V _⦋1⦌) (x : (underlying q : SSet.{u}) _⦋0⦌),
        q.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q e ∧ V.δ 0 e = x.1 ∧
          IsStronglyInitial x :=
  ⟨fun h => h.2.2.2.2, fun h => ⟨hq, ⟨Category.id_comp q, fun _ he => he⟩,
    isCoCartesianFibration_id V, isCoCartesianEdge_id, h⟩⟩

/-- In a symmetric monoidal infinity-category of pointed objects some unit object, the target
of a coCartesian edge over the map from `{*}` to `{*, 1}`, has an edge of the underlying
infinity-category to every object: every object is pointed. -/
theorem IsPointedObjects.exists_edge {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}
    (h : IsPointedObjects q q' U) :
    ∃ (e : V' _⦋1⦌) (x : (underlying q' : SSet.{u}) _⦋0⦌),
      q'.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q' e ∧ V'.δ 0 e = x.1 ∧
        ∀ y : (underlying q' : SSet.{u}) _⦋0⦌, Nonempty (Edge x y) := by
  obtain ⟨-, -, -, -, e, x, he, hco, hex, hx⟩ := h
  exact ⟨e, x, he, hco, hex, hx.nonempty_edge⟩

namespace PropFam

/-- The truth values with disjunction are their own symmetric monoidal infinity-category of
pointed objects: the unit object, the false proposition, is initial, so that every truth
value has exactly one pointing. -/
theorem isPointedObjects_id : IsPointedObjects proj.{u} proj.{u} (𝟙 _) :=
  (isPointedObjects_id_iff _).2 exists_unit

/-- The truth values are not the symmetric monoidal infinity-category of pointed objects of
the trivial symmetric monoidal infinity-category, the identity of `N(Fin_*)`: the projection
is not a left fibration, since the implication from the false proposition to the true one is
an edge over an identity that is not coCartesian. -/
theorem not_isPointedObjects_proj : ¬ IsPointedObjects (𝟙 NFin.{u}) proj.{u} proj.{u} :=
  fun h => not_isCoCartesianEdge_falseToTrue (h.2.2.2.1 _)

/-- The families of false propositions, with their inclusion in all finite families of
propositions, are not the symmetric monoidal infinity-category of pointed objects of the
truth values, although the false proposition is the unit: the inclusion is not a coCartesian
fibration, since the implication from the false proposition to the true one does not lift.
Every truth value is pointed, not only the unit. -/
theorem not_isPointedObjects_unitSection :
    ¬ IsPointedObjects proj.{u} (𝟙 NFin.{u}) (nerveMap unitSection.{u}) := fun h => by
  obtain ⟨e, -, he, -⟩ := h.2.2.1.2 (NFin.pt 1) (ComposableArrows.mk₁ falseToTrue)
    (ComposableArrows.ext₀ rfl)
  exact not_exists_nerveMap_unitSection_app_eq ⟨e, he⟩

/-- Whatever symmetric monoidal infinity-category of pointed objects the truth values with
disjunction have, its forgetful functor reaches every truth value: each of them is pointed,
because the unit, the false proposition, implies it. -/
theorem exists_app_eq_of_isPointedObjects {q' : V' ⟶ NFin.{u}} {U : V' ⟶ nerve PropFam.{u}}
    (h : IsPointedObjects proj.{u} q' U) (v : (underlying proj.{u} : SSet.{u}) _⦋0⦌) :
    ∃ y : (underlying q' : SSet.{u}) _⦋0⦌, U.app _ y.1 = v.1 := by
  obtain ⟨-, ⟨hU, hUco⟩, ⟨-, hlift⟩, -, e, x, he, hco, hex, -⟩ := h
  have hq : ∀ (Δ : SimplexCategoryᵒᵖ) (s : V'.obj Δ),
      proj.{u}.app Δ (U.app Δ s) = q'.app Δ s := fun Δ s =>
    congrArg (fun φ : V' ⟶ NFin.{u} => φ.app Δ s) hU
  obtain ⟨f, hf1, hf0⟩ := exists_edge_of_unit (U.app _ e) ((hq _ e).trans he) (hUco e hco) v
  obtain ⟨e', he1, hUe', -⟩ := hlift (V'.δ 0 e) f
    (hf1.trans (δ_naturality_apply U 0 e).symm)
  have hy : U.app _ (V'.δ 0 e') = v.1 :=
    (δ_naturality_apply U 0 e').trans ((congrArg ((nerve PropFam.{u}).δ 0) hUe').trans hf0)
  refine ⟨⟨V'.δ 0 e', (vertex_mem_fibre_iff _ _ _).2 ?_⟩, hy⟩
  exact (hq _ _).symm.trans ((congrArg (proj.{u}.app _) hy).trans
    ((vertex_mem_fibre_iff _ _ _).1 v.2))

end PropFam

namespace MeetFam

variable (L : Type u) [SemilatticeInf L] [OrderTop L]

/-- For a partial order `L` with finite meets, taken with the meet as tensor product, the
symmetric monoidal infinity-category of pointed objects is the trivial one, the identity of
`N(Fin_*)`, with the unit objects as forgetful functor: the unit, the greatest element, is
the only object with a map from the unit. -/
theorem isPointedObjects_unitSection :
    IsPointedObjects (proj L) (𝟙 NFin.{u}) (nerveMap (unitSection L)) :=
  ⟨inferInstance, ⟨rfl, fun e _ => isCoCartesianEdge_proj_unitSection L e⟩,
    isCoCartesianFibration_nerveMap_unitSection L, isCoCartesianEdge_nerveMap_unitSection L,
    exists_unit_id⟩

/-- A partial order `L` with finite meets and an element other than the greatest one, taken
with the meet as tensor product, is not its own symmetric monoidal infinity-category of
pointed objects: the unit, the greatest element, has no map to a smaller element, which so
has no pointing. -/
theorem not_isPointedObjects_id {y : L} (hy : y ≠ ⊤) :
    ¬ IsPointedObjects (proj L) (proj L) (𝟙 _) := fun h => by
  obtain ⟨-, -, -, -, e, x, he, -, hex, hx⟩ := h
  exact not_isStronglyInitial_of_ne_top L hy e x he hex hx

/-- Whatever symmetric monoidal infinity-category of pointed objects a partial order `L` with
finite meets has, taken with the meet as tensor product, its forgetful functor sends every
object over `{*, 1}` to the greatest element: the unit is the only object with a pointing. -/
theorem app_eq_top_of_isPointedObjects {q' : V' ⟶ NFin.{u}} {U : V' ⟶ nerve (MeetFam L)}
    (h : IsPointedObjects (proj L) q' U) (y : (underlying q' : SSet.{u}) _⦋0⦌) :
    U.app _ y.1 = ComposableArrows.mk₀ ⟨1, fun _ => ⊤⟩ := by
  obtain ⟨e, x, he, -, hex, hedge⟩ := h.exists_edge
  obtain ⟨E⟩ := hedge y
  have hq : ∀ (Δ : SimplexCategoryᵒᵖ) (s : V'.obj Δ),
      (proj L).app Δ (U.app Δ s) = q'.app Δ s := fun Δ s =>
    congrArg (fun φ : V' ⟶ NFin.{u} => φ.app Δ s) h.2.1.1
  have hf : U.app _ E.edge.1 ∈ (underlying (proj L)).obj (op ⦋1⦌) := by
    change (proj L).app _ (U.app _ E.edge.1) ∈ (Subcomplex.ofSimplex (NFin.pt 1)).obj _
    rw [hq]
    exact E.edge.2
  have hsrc : V'.δ 1 E.edge.1 = x.1 := congrArg Subtype.val E.src_eq
  have htgt : V'.δ 0 E.edge.1 = y.1 := congrArg Subtype.val E.tgt_eq
  have key := δ_zero_eq_of_unit_edge L (U.app _ e) (U.app _ E.edge.1) ((hq _ e).trans he) hf
    ((δ_naturality_apply U 0 e).symm.trans ((congrArg (U.app _) (hex.trans hsrc.symm)).trans
      (δ_naturality_apply U 1 E.edge.1)))
  exact (congrArg (U.app _) htgt).symm.trans ((δ_naturality_apply U 0 E.edge.1).trans key)

end MeetFam

end InfinityCat
