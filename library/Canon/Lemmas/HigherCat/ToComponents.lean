import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.NerveNotDiscrete

/-!
# The map from a simplicial set to its path components

The map from a simplicial set `K` to the discrete simplicial set on its set of path components
that sends a vertex to its path component corresponds to the identity function of the set of
path components under `HigherCat.discreteHomEquiv`. This file says when it is a weak homotopy
equivalence, that is, when every path component of `K` is weakly contractible:

* exactly when some map from `K` to a discrete simplicial set is a weak homotopy equivalence
  (`isWeakEquivalence_toComponents_iff_exists`);
* for `K` and `L` together when there is a weak homotopy equivalence from `K` to `L`
  (`isWeakEquivalence_toComponents_iff_of_isWeakEquivalence`);
* for a simplicial set with exactly one path component, exactly when it is weakly contractible
  (`isWeakEquivalence_toComponents_iff_toUnit`);
* for discrete simplicial sets, simplicial sets without vertices, the point and the nerve of a
  category with a terminal object, and not for the nerve of a non-trivial group.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {K L : SSet.{u}} {S : Type u}

/-- A map to a discrete simplicial set factors through the map to the path components, by the
function on path components that it induces. -/
theorem toComponents_comp (f : K ⟶ discrete.obj S) :
    discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ discrete.map (↾(discreteHomEquiv f)) =
      f := by
  apply discrete_hom_ext
  intro x
  change discreteHomEquiv f ((discreteHomEquiv.symm id).app (op ⦋0⦌) x) = _
  rw [discreteHomEquiv_symm_app]
  rfl

/-- The function on path components of a weak homotopy equivalence to a discrete simplicial
set is bijective. -/
theorem bijective_discreteHomEquiv {f : K ⟶ discrete.obj S} (hf : IsWeakEquivalence f) :
    Function.Bijective (discreteHomEquiv f) := by
  have h : discreteHomEquiv f = π₀DiscreteEquiv S ∘ SSet.mapπ₀ f := by
    funext c
    induction c with | _ x
    rfl
  rw [h]
  exact (π₀DiscreteEquiv S).bijective.comp hf.bijective_mapπ₀

/-- The map to the path components is a weak homotopy equivalence exactly when some map to a
discrete simplicial set is one. -/
theorem isWeakEquivalence_toComponents_iff_exists (K : SSet.{u}) :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) ↔
      ∃ (S : Type u) (f : K ⟶ discrete.obj S), IsWeakEquivalence f := by
  refine ⟨fun h => ⟨_, _, h⟩, fun ⟨S, f, hf⟩ => ?_⟩
  refine IsWeakEquivalence.of_comp_right
    ((isWeakEquivalence_discrete_map_iff _).2 (bijective_discreteHomEquiv hf)) ?_
  rw [toComponents_comp]
  exact hf

/-- Along a weak homotopy equivalence, the maps to the path components of its source and of its
target are weak homotopy equivalences together. -/
theorem isWeakEquivalence_toComponents_iff_of_isWeakEquivalence {f : K ⟶ L}
    (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) ↔
      IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L)) := by
  have e : f ≫ discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L) =
      discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫ discrete.map (↾(SSet.mapπ₀ f)) := by
    apply discrete_hom_ext
    intro x
    change (discreteHomEquiv.symm id).app (op ⦋0⦌) (f.app _ x) =
      SSet.mapπ₀ f ((discreteHomEquiv.symm id).app (op ⦋0⦌) x)
    rw [discreteHomEquiv_symm_app, discreteHomEquiv_symm_app]
    rfl
  have hπ : IsWeakEquivalence (discrete.map (↾(SSet.mapπ₀ f))) :=
    (isWeakEquivalence_discrete_map_iff _).2 hf.bijective_mapπ₀
  constructor
  · intro h
    exact hf.of_comp_left (e ▸ h.comp hπ)
  · intro h
    exact hπ.of_comp_right (e ▸ hf.comp h)

/-- For isomorphic simplicial sets the maps to the path components are weak homotopy
equivalences together. -/
theorem isWeakEquivalence_toComponents_iff_of_iso (e : K ≅ L) :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) ↔
      IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L)) :=
  isWeakEquivalence_toComponents_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso e.hom)

/-- The map from a discrete simplicial set to its path components is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_toComponents_discrete (S : Type u) :
    IsWeakEquivalence (discreteHomEquiv.symm
      (id : SSet.π₀ (discrete.obj S) → SSet.π₀ (discrete.obj S))) :=
  (isWeakEquivalence_toComponents_iff_exists _).2 ⟨S, 𝟙 _, isWeakEquivalence_id _⟩

/-- The map from a simplicial set without vertices to its path components is a weak homotopy
equivalence: an isomorphism of empty simplicial sets. -/
theorem isWeakEquivalence_toComponents_of_isEmpty (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) := by
  have : IsEmpty ((discrete.obj (SSet.π₀ K)) _⦋0⦌) :=
    ⟨fun c => by
      obtain ⟨x, -⟩ := SSet.π₀.mk_surjective (X := K) c
      exact isEmptyElim x⟩
  have := isIso_of_isEmpty_vertices (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K))
  exact isWeakEquivalence_of_isIso _

/-- The map from a weakly contractible simplicial set to its path components is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_toComponents_of_toUnit (h : IsWeakEquivalence (toUnit K)) :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) :=
  (isWeakEquivalence_toComponents_iff_exists K).2 ⟨PUnit, toUnit K, h⟩

/-- For a simplicial set with exactly one path component, the map to the path components is a
weak homotopy equivalence exactly when the simplicial set is weakly contractible. -/
theorem isWeakEquivalence_toComponents_iff_toUnit [Unique (SSet.π₀ K)] :
    IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)) ↔
      IsWeakEquivalence (toUnit K) := by
  refine ⟨fun h => ?_, isWeakEquivalence_toComponents_of_toUnit⟩
  have e : toUnit K = discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫
      discrete.map (↾fun _ : SSet.π₀ K => PUnit.unit.{u + 1}) := toUnit_unique _ _
  rw [e]
  exact h.comp ((isWeakEquivalence_discrete_map_iff _).2
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨default, rfl⟩⟩)

/-- The point is weakly contractible. -/
theorem isWeakEquivalence_toUnit_point : IsWeakEquivalence (toUnit (Δ[0] : SSet.{u})) := by
  have e : toUnit (Δ[0] : SSet.{u}) =
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).hom :=
    toUnit_unique _ _
  rw [e]
  exact isWeakEquivalence_of_isIso _

/-- The map from the point to its path components is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toComponents_point :
    IsWeakEquivalence (discreteHomEquiv.symm
      (id : SSet.π₀ (Δ[0] : SSet.{u}) → SSet.π₀ (Δ[0] : SSet.{u}))) :=
  isWeakEquivalence_toComponents_of_toUnit isWeakEquivalence_toUnit_point

/-- The constant chain at an object, as a map from the point to the nerve. -/
def nerveConstPoint {C : Type u} [SmallCategory C] (X : C) : 𝟙_ SSet.{u} ⟶ nerve C where
  app k := ↾fun _ => (Functor.const _).obj X
  naturality k k' θ := by
    ext x
    rfl

/-- The nerve of a category with a terminal object is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve {C : Type u} [SmallCategory C] {X : C}
    (hX : IsTerminal X) : IsWeakEquivalence (toUnit (nerve C)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (nerveConstPoint X) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  have e : toUnit (nerve C) ≫ nerveConstPoint X = nerveMap ((Functor.const C).obj X) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact (homotopyClass_nerveMap_eq
    ({ app := fun c => hX.from c, naturality := fun _ _ _ => hX.hom_ext _ _ } :
      𝟭 C ⟶ (Functor.const C).obj X)).symm

/-- The map from the nerve of a non-trivial group to its path components is not a weak homotopy
equivalence. -/
theorem not_isWeakEquivalence_toComponents_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    ¬ IsWeakEquivalence (discreteHomEquiv.symm
      (id : SSet.π₀ (nerve (SingleObj G)) → SSet.π₀ (nerve (SingleObj G)))) :=
  not_isWeakEquivalence_nerve_singleObj_to_discrete G _

end HigherCat
