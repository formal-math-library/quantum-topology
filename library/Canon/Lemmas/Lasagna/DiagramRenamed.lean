/-
Values of diagrams with renamed balls whose links are given up to equality.
-/
import Canon.Lemmas.Lasagna.DiagramReindex

/-!
# Diagrams with renamed balls

A diagram can be put in the form that an equation needs by renaming its balls, the links given up
to equality.  Its value is unchanged if the renumbering is even on the labels.

## Main results

* `Lasagna.Theory.exists_renamed`: the renamed diagram and its value.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ}

/-- A diagram with renamed balls, its links given up to equality, has the same value if the
renumbering is even on the labels. -/
theorem Theory.exists_renamed (A : Theory.{v} R N) {ι ι' : Type} [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] {K : SphereLink} {L : ι → SphereLink} {L' : ι' → SphereLink}
    (D : Diagram L K) (e : ι' ≃ ι) (h : ∀ i, L' i = L (e i)) :
    ∃ D' : Diagram L' K, (∀ i, D'.ball i = D.ball (e i)) ∧ D'.surface = D.surface ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (d' : ι' → ℤ × ℤ)
        (v' : ∀ i, A.space (L' i) (d' i)), (∀ i, d' i = d (e i)) → (∀ i, HEq (v' i) (v (e i))) →
        (∀ i j, i < j → e j < e i → Even ((d' i).1 * (d' j).1)) →
        DirectSum.of (fun q => A.space K q) (D'.surface.degree N d') (A.evaluate D' d' v') =
          DirectSum.of (fun q => A.space K q) (D.surface.degree N d) (A.evaluate D d v) := by
  obtain rfl : L' = fun i => L (e i) := funext h
  refine ⟨D.reindex e, fun _ => rfl, rfl, fun d v d' v' hd hv hs => ?_⟩
  obtain rfl : d' = fun i => d (e i) := funext hd
  obtain rfl : v' = fun i => v (e i) := funext fun i => eq_of_heq (hv i)
  refine ((A.of_evaluate_eq_of_isCarriedTo (D.reindex e) D (f := Diffeomorph.refl _ _ ∞) (e := e)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨by simp [Diagram.reindex, Diffeomorph.coe_refl],
      by simp [Diagram.reindex, tangentMap_id, Prod.map, Diffeomorph.coe_refl],
      by simp [Diagram.reindex, tangentMap_id, Diffeomorph.coe_refl],
      fun i => by simp [Diagram.reindex, Diffeomorph.coe_refl], fun i p => rfl,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun i => (L (e i)).isMappedTo_refl⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans ?_).symm
  rw [koszulSign_eq_one hs, Units.val_one, one_smul]

end Lasagna

end
