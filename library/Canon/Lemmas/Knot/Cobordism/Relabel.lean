/-
The cylinder over a link as a cobordism to a second parametrization of the same oriented curves.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Knot.Isotopy

/-!
# Cylinders between two parametrizations of the same oriented curves

Two links `L` and `L'` of `ℝ³` with the same points and the same velocity at each of them, for
instance a link and the same link with its components renumbered, are the two ends of a link
cobordism whose surface is the cylinder over their common points.  Stacked with the cylinder
back it is the product cobordism of `L`.

## Main definitions

* `Knot.LinkCobordism.cylinderTo`: the cylinder over `L` as a link cobordism from `L` to `L'`.

## Main results

* `Knot.LinkCobordism.stack_cylinderTo`: the cylinder from `L` to `L'` followed by the cylinder
  from `L'` to `L` is the product cobordism of `L`.
* `Knot.Link.velocityAt_reindex`: renumbering the components does not change the velocities.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n n' : ℕ}

/-- Renumbering the components of a link does not change its velocity at any point. -/
theorem Link.velocityAt_reindex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Link 𝓘(ℝ, F) F n) (σ : Equiv.Perm (Fin n)) (x : F) :
    (L.reindex σ).velocityAt x = L.velocityAt x := by
  by_cases h : ∃ i s, L i s = x
  · obtain ⟨i, s, rfl⟩ := h
    have h1 : L i s = (L.reindex σ) (σ.symm i) s := by
      rw [Link.reindex_apply, Equiv.apply_symm_apply]
    have h2 : (L.reindex σ) (σ.symm i) = L i := by
      funext t
      rw [Link.reindex_apply, Equiv.apply_symm_apply]
    rw [L.velocityAt_apply]
    conv_lhs => rw [h1]
    rw [(L.reindex σ).velocityAt_apply, h2]
  · have h' : ¬ ∃ j s, (L.reindex σ) j s = x := fun ⟨j, s, hjs⟩ => h ⟨σ j, s, hjs⟩
    rw [Link.velocityAt, dif_neg h', Link.velocityAt, dif_neg h]

namespace LinkCobordism

variable (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')

/-- The cylinder over the link `L`, as a link cobordism from `L` to a link `L'` that has the
same points as `L` and the same velocity at each of them. -/
def cylinderTo (hc : L.carrier = L'.carrier) (hv : ∀ x, L.velocityAt x = L'.velocityAt x) :
    LinkCobordism L L' where
  carrier := {p | p.1 ∈ L.carrier}
  coframe p := collarCoframe (L.velocityAt p.1)
  exists_chart' := (cylinder L).exists_chart'
  isCompact' := (cylinder L).isCompact'
  bottom' := (cylinder L).bottom'
  top' := ⟨1, one_pos, fun _ _ => ⟨fun x => by rw [← hc]; exact Iff.rfl, fun i s => by
    show collarCoframe (L.velocityAt (L' i s)) = _
    rw [hv, L'.velocityAt_apply]⟩⟩

/-- The points of the cylinder from `L` to `L'`. -/
theorem cylinderTo_carrier (hc : L.carrier = L'.carrier)
    (hv : ∀ x, L.velocityAt x = L'.velocityAt x) :
    (cylinderTo L L' hc hv).carrier = {p | p.1 ∈ L.carrier} := rfl

/-- The cylinder from `L` to `L'` followed by the cylinder from `L'` to `L` is the product
cobordism of `L`. -/
theorem stack_cylinderTo (hc : L.carrier = L'.carrier)
    (hv : ∀ x, L.velocityAt x = L'.velocityAt x) :
    (cylinderTo L L' hc hv).stack (cylinderTo L' L hc.symm fun x => (hv x).symm) =
      cylinder L := by
  refine ext_carrier_coframe ?_ ?_
  · ext p
    show (p.2 ≤ 1 / 2 ∧ p.1 ∈ L.carrier ∨ 1 / 2 ≤ p.2 ∧ p.1 ∈ L'.carrier) ↔ p.1 ∈ L.carrier
    rw [← hc]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      rcases le_total p.2 (1 / 2) with hp | hp
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  · funext p
    show (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (collarCoframe (L.velocityAt p.1))
      else rescaleCoframe 2 (collarCoframe (L'.velocityAt p.1))) =
        collarCoframe (L.velocityAt p.1)
    rw [rescaleCoframe_collarCoframe (by norm_num), rescaleCoframe_collarCoframe (by norm_num),
      hv, ite_self]

end LinkCobordism

end Knot
