/-
Chains of exchanges to renamed lifted triangulations.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.CuspRenaming
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LiftedExchanges
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.NondegenerateFlips

/-!
# Exchanges lead to renamed triangulations

A renaming of the cusps that keeps their cyclic order carries the lift of a triangulation without
self-folded faces to a triangulation on the same Farey set with the same table of sides.  A chain
of diagonal exchanges through triangulations without self-folded faces leads from the triangulation
to one that has this lift, up to naming the edges.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_chain_renamed`: exchanges lead to every renamed lift.
-/

open FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {M X : Type*} [TopologicalSpace M] {P : Finset M} [TopologicalSpace X] {C : Type*}
  [CircularOrder C] {G : Type*} [Group G] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → ↥((P : Set M)ᶜ)} {cusp : C → Filter X} {ι : Type*} [Finite ι] {n : ℕ}

/-- **Exchanges lead to every renamed triangulation.**  From a triangulation without self-folded
faces, proper exchanges lead to one whose lift is, up to naming the edges, the renamed lift. -/
theorem exists_chain_renamed (T : FareySet.IdealTriangulation G p cusp ι)
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label μ.side π) (hL : HasFaceLifts p cusp T.label μ π)
    (hμ : ∀ f, Function.Injective (μ.side f)) (ρ : G ≃* G) (φ : C ≃ C)
    (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c)
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) :
    ∃ (U : FareySet.IdealTriangulation G p cusp ι) (σ : Equiv.Perm ι)
      (μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι)
      (π' : C × C × C → Fin n × Fin 3),
      (∀ s, U.label (Sym2.map φ s) = T.label s) ∧
      IsCornerMap G U.label μ.side (fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2)) ∧
      Relation.ReflTransGen IsProperExchange μ μ' ∧
      IsCornerMap G (U.reindex σ).label μ'.side π' ∧
      HasFaceLifts p cusp (U.reindex σ).label μ' π' := by
  have := T.isFareyAction
  have := Fintype.ofFinite ι
  obtain ⟨U, hU, hside⟩ := exists_renamed_triangulation (n := n) T ρ φ hφρ hord
  obtain ⟨σ, hchain⟩ := exists_reflTransGen_isFlip_nondegenerate T U
    ((forall_side_injective_iff T hπ).1 hμ) ((forall_side_injective_iff U (hside hπ)).1 hμ)
  obtain ⟨μ', π', hπ', hL', hc⟩ := exists_reflTransGen_isProperExchange hchain hπ hL
  exact ⟨U, σ, μ', π', hU, hside hπ, hc, hπ', hL'⟩

end GarsideBaxter.DonaldsonThomas
