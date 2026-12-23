import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Natural equivalences in a fibre are natural equivalences over the base

## Main results

* `InfinityCat.AreNaturallyEquivalent.comp_fibre_ι`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D S : SSet.{u}}

/-- Naturally equivalent maps into a fibre of an inner fibration are naturally equivalent over the
base after the inclusion of the fibre. -/
theorem AreNaturallyEquivalent.comp_fibre_ι {q : D ⟶ S} [InnerFibration q] {s : S _⦋0⦌}
    {F G : C ⟶ (fibre q s : SSet.{u})} (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalentOver q (F ≫ (fibre q s).ι) (G ≫ (fibre q s).ι) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine areNaturallyEquivalentOver_of_transformation (H ≫ (fibre q s).ι)
    (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁])
    (by simp only [Category.assoc, fibre_ι_comp, comp_const]) fun k => ?_
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hH k
  refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (fibre q s).ι) ?_
    ⟨g.map _, l.map _, ⟨(σ.map (fibre q s).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩,
      ⟨(τ.map (fibre q s).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩
  change (fibre q s).ι.app _ (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H)) =
    SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H ≫ (fibre q s).ι)
  rw [← SSet.yonedaEquiv_comp, Category.assoc]

end InfinityCat
