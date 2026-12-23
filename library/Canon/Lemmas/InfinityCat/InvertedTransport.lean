/-
Transport is invisible to functors that invert coCartesian edges.
-/
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Functors that invert coCartesian edges

A functor out of the total space of a coCartesian fibration that carries coCartesian edges to
invertible edges takes naturally equivalent values on a family of objects and on its transport
along a family of edges of the base.  For a balanced functor on a two-sided bar construction this
moves every value over `[n]` to the fibre over `[0]`.

See more: Lurie, *Higher algebra*, Lemma 4.8.4.3.

## Main results

* `InfinityCat.exists_areNaturallyEquivalent_transport`
* `InfinityCat.exists_areNaturallyEquivalent_transport_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B S E Z : SSet.{u}} {π : B ⟶ S}

/-- A functor that inverts coCartesian edges takes naturally equivalent values on a family over
the start of a homotopy in the base and on some family over its end. -/
theorem exists_areNaturallyEquivalent_transport (hπ : IsCoCartesianFibration π) (G : B ⟶ E)
    (hG : ∀ e : B _⦋1⦌, IsCoCartesianEdge π e → IsInvertibleEdge (Edge.mk' (G.app _ e)))
    (σ : Z ⟶ B) (θ : Z ⊗ Δ[1] ⟶ S) (hθ : ι₀ ≫ θ = σ ≫ π) :
    ∃ σ' : Z ⟶ B, σ' ≫ π = ι₁ ≫ θ ∧ AreNaturallyEquivalent (σ ≫ G) (σ' ≫ G) := by
  obtain ⟨H, hH, hH₀, hH₁⟩ := hπ.exists_coCartesian_homotopy σ θ hθ
  refine ⟨ι₁ ≫ H, by rw [Category.assoc, hH], H ≫ G, by rw [← Category.assoc, hH₀],
    (Category.assoc _ _ _).symm, fun k => ?_⟩
  rw [← Category.assoc, yonedaEquiv_comp]
  exact hG _ (hH₁ k)

/-- A functor that inverts coCartesian edges takes naturally equivalent values on a family in one
fibre and on some family in the fibre at the end of an edge of the base. -/
theorem exists_areNaturallyEquivalent_transport_edge (hπ : IsCoCartesianFibration π) (G : B ⟶ E)
    (hG : ∀ e : B _⦋1⦌, IsCoCartesianEdge π e → IsInvertibleEdge (Edge.mk' (G.app _ e)))
    {s t : S _⦋0⦌} (f : Edge s t) (σ : Z ⟶ B) (hσ : σ ≫ π = SSet.const s) :
    ∃ σ' : Z ⟶ B, σ' ≫ π = SSet.const t ∧ AreNaturallyEquivalent (σ ≫ G) (σ' ≫ G) := by
  obtain ⟨σ', hσ', h⟩ := exists_areNaturallyEquivalent_transport hπ G hG σ
    (snd Z Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) (by
      rw [hσ, ← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero, f.src_eq])
  exact ⟨σ', by rw [hσ', ← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one, f.tgt_eq],
    h⟩

end InfinityCat
