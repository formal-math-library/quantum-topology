import Canon.InfinityCat.Cofinal
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Connected components of products and of homotopy equivalences

Connected components take products of simplicial sets to products of sets and homotopy
equivalences to bijections.

## Main results

* `InfinityCat.bijective_mapπ₀_fst_snd`
* `InfinityCat.IsHomotopyEquivalence.bijective_mapπ₀`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- Homotopic maps agree on connected components. -/
theorem mapπ₀_eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) (c : π₀ X) :
    mapπ₀ f c = mapπ₀ g c := by
  induction c using π₀.rec with
  | mk x =>
    let s : (X ⊗ Δ[1]) _⦋1⦌ :=
      ((Edge.id x).edge, stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)))
    refine π₀.sound (Edge.mk (H.h.app _ s) ?_ ?_)
    · refine ((NatTrans.naturality_apply H.h (SimplexCategory.δ 1).op s).symm.trans ?_).trans
        (congrArg (fun φ : X ⟶ Y => φ.app (op ⦋0⦌) x) H.h₀)
      exact congrArg (H.h.app _) (Prod.ext (Edge.id x).src_eq
        (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    · refine ((NatTrans.naturality_apply H.h (SimplexCategory.δ 0).op s).symm.trans ?_).trans
        (congrArg (fun φ : X ⟶ Y => φ.app (op ⦋0⦌) x) H.h₁)
      exact congrArg (H.h.app _) (Prod.ext (Edge.id x).tgt_eq
        (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- A homotopy equivalence is a bijection on connected components. -/
theorem IsHomotopyEquivalence.bijective_mapπ₀ {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) :
    Function.Bijective (mapπ₀ f) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  refine Function.bijective_iff_has_inverse.2 ⟨mapπ₀ g, fun c => ?_, fun c => ?_⟩
  · rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H, mapπ₀_id_apply]
  · rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H', mapπ₀_id_apply]

/-- The components of a product are the pairs of components. -/
theorem bijective_mapπ₀_fst_snd (X Y : SSet.{u}) :
    Function.Bijective fun c : π₀ (X ⊗ Y : SSet.{u}) =>
      (mapπ₀ (fst X Y) c, mapπ₀ (snd X Y) c) := by
  let pair : π₀ X → π₀ Y → π₀ (X ⊗ Y : SSet.{u}) := fun a b =>
    π₀.lift (fun x => π₀.lift (fun y => π₀.mk (X := (X ⊗ Y : SSet.{u})) (x, y))
      (fun _ _ e => π₀.sound (Edge.mk (X := (X ⊗ Y : SSet.{u})) ((Edge.id x).edge, e.edge)
        (Prod.ext (Edge.id x).src_eq e.src_eq) (Prod.ext (Edge.id x).tgt_eq e.tgt_eq))) b)
      (fun _ _ e => by
        induction b using π₀.rec with
        | mk y => exact π₀.sound (Edge.mk (X := (X ⊗ Y : SSet.{u})) (e.edge, (Edge.id y).edge)
          (Prod.ext e.src_eq (Edge.id y).src_eq) (Prod.ext e.tgt_eq (Edge.id y).tgt_eq))) a
  refine Function.bijective_iff_has_inverse.2 ⟨fun p => pair p.1 p.2, fun c => ?_, fun p => ?_⟩
  · induction c using π₀.rec with
    | mk x => rfl
  · obtain ⟨a, b⟩ := p
    induction a using π₀.rec with
    | mk x => induction b using π₀.rec with
      | mk y => rfl

/-- Maps that give a homotopy equivalence to a product give a bijection to the product of the
sets of components. -/
theorem bijective_mapπ₀_pair {Z : SSet.{u}} {f : Z ⟶ X} {g : Z ⟶ Y}
    (h : IsHomotopyEquivalence (lift f g)) :
    Function.Bijective fun c => (mapπ₀ f c, mapπ₀ g c) := by
  have e : (fun c => (mapπ₀ f c, mapπ₀ g c)) =
      (fun c => (mapπ₀ (fst X Y) c, mapπ₀ (snd X Y) c)) ∘ mapπ₀ (lift f g) := by
    funext c
    simp only [Function.comp_apply, ← mapπ₀_comp_apply, lift_fst, lift_snd]
  rw [e]
  exact (bijective_mapπ₀_fst_snd X Y).comp h.bijective_mapπ₀

/-- A simplicial set that is homotopy equivalent to the point has one component. -/
theorem nonempty_unique_π₀ (h : IsHomotopyEquivalence (toUnit X)) :
    Nonempty (Unique (π₀ X)) := by
  have := h.bijective_mapπ₀
  have hu : ∀ c d : π₀ (𝟙_ SSet.{u}), c = d := fun c d => by
    induction c using π₀.rec with
    | mk x => induction d using π₀.rec with
      | mk y => exact congrArg π₀.mk (Subsingleton.elim (α := PUnit) x y)
  obtain ⟨c, -⟩ := this.2 (π₀.mk PUnit.unit)
  exact ⟨{ default := c, uniq := fun d => this.1 (hu _ _) }⟩

end InfinityCat
