import Canon.Lemmas.HigherCat.Witnesses.SegalCompletion

/-!
# Simplicial spaces that present equivalent `∞`-categories

A simplicial space that satisfies the Segal condition up to homotopy presents an `∞`-category.  A
map of such simplicial spaces presents an equivalence if it is fully faithful and meets every path
component of objects.  Two simplicial spaces that are joined by such maps have completions that are
joined by levelwise weak homotopy equivalences: these are the same complete Segal space.

## Main definitions

* `HigherCat.IsSegalEquivalence φ`: these maps.
* `HigherCat.SegalEquivalent X Y`: simplicial spaces that are joined by such maps.

## Main results

* `HigherCat.SegalEquivalent.hasSegalSquares_iff`
* `HigherCat.exists_functor_completion_of_segalEquivalent`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {X Y : SimplicialObject SSet.{u}} {φ : X ⟶ Y}

/-- A map of simplicial spaces is an equivalence of the `∞`-categories that they present if it is
fully faithful in all degrees and meets every path component of objects. -/
def IsSegalEquivalence (φ : X ⟶ Y) : Prop :=
  (∀ a, IsFullyFaithfulAt φ a) ∧ Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))

/-- Two simplicial spaces present equivalent `∞`-categories if they are joined by equivalences, in
any directions. -/
def SegalEquivalent : SimplicialObject SSet.{u} → SimplicialObject SSet.{u} → Prop :=
  Relation.EqvGen fun X Y => ∃ φ : X ⟶ Y, IsSegalEquivalence φ

/-- Levelwise weak homotopy equivalences are equivalences. -/
theorem IsSegalEquivalence.of_isWeakEquivalence (h : ∀ a, IsWeakEquivalence (φ.app a)) :
    IsSegalEquivalence φ :=
  ⟨isFullyFaithfulAt_of_isWeakEquivalence h, (h _).bijective_mapπ₀.2⟩

/-- A simplicial space satisfies the Segal condition if it has a fully faithful map to one that
does. -/
theorem hasSegalSquares_of_isFullyFaithfulAt_of_target (hφ : ∀ a, IsFullyFaithfulAt φ a)
    (h : HasSegalSquares Y) : HasSegalSquares X := by
  obtain ⟨R, ι, hR, hι⟩ := exists_functor_isWeakEquivalence_levels.{u}
  replace hφ a := (isFullyFaithfulAt_iff_of_isWeakEquivalence (ι.naturality φ) (hι X) (hι Y) a).1
    (hφ a)
  refine (hasSegalSquares_iff_of_isWeakEquivalence (hι X)).2 fun m n => ?_
  have kX := hR X
  have kY := hR Y
  have hV (W : SSet.{u}) [SSet.KanComplex W] := isSegalSpace_vertexPower_flip_obj W
  have kVX := (hV ((R.obj X) _⦋0⦌)).1
  have kVY := (hV ((R.obj Y) _⦋0⦌)).1
  have key := ((hasSegalSquares_iff_of_isWeakEquivalence (hι Y)).1 h m n).hoPullback_map
    ((hV ((R.obj X) _⦋0⦌)).2 m n) ((hV ((R.obj Y) _⦋0⦌)).2 m n)
    (f := (toVertexObjects (R.obj Y)).app _) (f₁ := (toVertexObjects (R.obj Y)).app _)
    (f₂ := (toVertexObjects (R.obj Y)).app _) (f₀ := (toVertexObjects (R.obj Y)).app _)
    (g := (vertexPower.obj _).map ((R.map φ).app (op ⦋0⦌)))
    (g₁ := (vertexPower.obj _).map ((R.map φ).app (op ⦋0⦌)))
    (g₂ := (vertexPower.obj _).map ((R.map φ).app (op ⦋0⦌)))
    (g₀ := (vertexPower.obj _).map ((R.map φ).app (op ⦋0⦌)))
    ((toVertexObjects (R.obj Y)).naturality _).symm ((toVertexObjects (R.obj Y)).naturality _).symm
    ((toVertexObjects (R.obj Y)).naturality _).symm ((toVertexObjects (R.obj Y)).naturality _).symm
    ((vertexPower.map _).naturality _) ((vertexPower.map _).naturality _)
    ((vertexPower.map _).naturality _) ((vertexPower.map _).naturality _)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hφ _).isWeakEquivalence_lift
    (hφ _).isWeakEquivalence_lift (hφ _).isWeakEquivalence_lift (hφ _).isWeakEquivalence_lift
    ?_ ?_ ?_ ?_ (map_subinterval_comp_map_const _ m n) key.w).2 key <;>
  · rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ ((R.map φ).naturality _)
      ((toVertexObjects (R.obj X)).naturality _)

/-- Simplicial spaces that present equivalent `∞`-categories satisfy the Segal condition
together. -/
theorem SegalEquivalent.hasSegalSquares_iff (h : SegalEquivalent X Y) :
    HasSegalSquares X ↔ HasSegalSquares Y := by
  induction h with
  | rel X Y h =>
    obtain ⟨φ, hφ⟩ := h
    exact ⟨hasSegalSquares_of_isFullyFaithfulAt hφ.1 hφ.2,
      hasSegalSquares_of_isFullyFaithfulAt_of_target hφ.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Simplicial spaces that present equivalent `∞`-categories have the same completion**, up to
levelwise weak homotopy equivalences. -/
theorem exists_functor_completion_of_segalEquivalent :
    ∃ (L : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}) (η : 𝟭 _ ⟶ L),
      (∀ X, HasSegalSquares X → IsCompleteSegalSpace (L.obj X) ∧ IsSegalEquivalence (η.app X)) ∧
        ∀ X Y, SegalEquivalent X Y → HasSegalSquares X →
          Relation.EqvGen (fun X Y : SimplicialObject SSet.{u} =>
            ∃ φ : X ⟶ Y, ∀ a, IsWeakEquivalence (φ.app a)) (L.obj X) (L.obj Y) := by
  obtain ⟨L, η, hL, hL'⟩ := exists_functor_completion.{u}
  refine ⟨L, η, hL, fun X Y h => ?_⟩
  induction h with
  | rel X Y h =>
    obtain ⟨φ, hφ⟩ := h
    exact fun hX => .rel _ _ ⟨L.map φ, hL' φ hX hφ.1 hφ.2⟩
  | refl => exact fun _ => .refl _
  | symm _ _ h ih => exact fun hY => .symm _ _ (ih (SegalEquivalent.hasSegalSquares_iff h |>.2 hY))
  | trans _ _ _ h _ ih ih' =>
    exact fun hX => .trans _ _ _ (ih hX) (ih' (SegalEquivalent.hasSegalSquares_iff h |>.1 hX))

end HigherCat
