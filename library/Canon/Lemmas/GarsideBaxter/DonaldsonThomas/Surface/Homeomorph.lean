/-
Homeomorphisms of the surface read on the cusps.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.RotationChain
import Canon.Lemmas.QuantumTrace.Bridge.CoveringPart

/-!
# Homeomorphisms of the surface on the Farey set

A homeomorphism of a punctured surface lifts to its universal cover, permutes the cusps and
normalises the group.  If the permutation preserves the cyclic order, the image of an ideal
triangulation without self-folded faces has its lift on the same Farey set, so exchanges through
such triangulations lead to it up to renaming of the edges: no arcs and no isotopy are needed.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_lift_homeomorph`: the lift, with its permutation of the
  cusps.
* `GarsideBaxter.DonaldsonThomas.exists_exchanges_to_image`: the chain of exchanges.
-/

open Filter Topology FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → S}
  {cusp : C → Filter X} {ι : Type*} {n : ℕ}

/-- **The lift of a homeomorphism.**  A homeomorphism `h` of the surface lifts to a homeomorphism
`Ψ` of the universal cover that carries the cusp `c` to the cusp `φ c` and the action of `g` to
that of `ρ g`. -/
theorem exists_lift_homeomorph [LocallyPathConnectedSpace S]
    (T : FareySet.IdealTriangulation G p cusp ι) (h : S ≃ₜ S) :
    ∃ (Ψ : X ≃ₜ X) (ρ : G ≃* G) (φ : C ≃ C), (∀ z, p (Ψ z) = h (p z)) ∧
      (∀ (g : G) (z : X), Ψ (g • z) = ρ g • Ψ z) ∧
      (∀ c : C, map Ψ (cusp c) = cusp (φ c)) ∧ ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c := by
  have := T.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace
  have hcomp : ∀ {l : Filter X},
      Tendsto (h ∘ p) l (cocompact S) ↔ Tendsto p l (cocompact S) :=
    ⟨fun hl => by
      simpa [Function.comp_def] using h.symm.isClosedEmbedding.tendsto_cocompact.comp hl,
      fun hl => h.isClosedEmbedding.tendsto_cocompact.comp hl⟩
  exact exists_homeomorph_mulEquiv_equiv_of_cusp (p := h ∘ p)
    (T.isQuotientCoveringMap.homeomorph_comp h) T.isQuotientCoveringMap T.cusp_neBot
    T.disjoint_cusp T.map_smul_cusp (fun c => hcomp.2 (T.tendsto_cusp c))
    (fun l h1 h2 h3 => T.exists_le_cusp l h1 (hcomp.1 h3) h2) T.exists_isPreconnected_cusp
    T.cusp_neBot T.disjoint_cusp T.map_smul_cusp T.tendsto_cusp
    (fun l h1 h2 h3 => T.exists_le_cusp l h1 h3 h2) T.exists_isPreconnected_cusp

/-- **Exchanges to the image of a triangulation.**  Let `μ`, without self-folded faces, have the
lift `T`, and let the lift `Ψ` of a homeomorphism `h` permute the cusps by `φ`, preserving their
cyclic order.  Then there is a lift `U` of the image of `μ`, reading `T` through `φ`, and proper
exchanges lead from `μ` to a triangulation with the lift `U` up to renaming of the edges. -/
theorem exists_exchanges_to_image {M : Type*} [TopologicalSpace M] {P : Finset M}
    {p : X → ↥((P : Set M)ᶜ)} (T : FareySet.IdealTriangulation G p cusp ι)
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hμ : ∀ f, Function.Injective (μ.side f)) (hπ : IsCornerMap G T.label μ.side π)
    (hL : HasFaceLifts p cusp T.label μ π) {h : ↥((P : Set M)ᶜ) ≃ₜ ↥((P : Set M)ᶜ)}
    {Ψ : X ≃ₜ X} {ρ : G ≃* G} {φ : C ≃ C}
    (hΨ : ∀ z, p (Ψ z) = h (p z)) (hΨφ : ∀ c : C, map Ψ (cusp c) = cusp (φ c))
    (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c)
    (hord : ∀ a b c : C, sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c) :
    ∃ (U : FareySet.IdealTriangulation G p cusp ι) (σ : Equiv.Perm ι)
      (μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι)
      (π' : C × C × C → Fin n × Fin 3),
      (∀ s, U.label (Sym2.map φ s) = T.label s) ∧
      IsCornerMap G U.label (μ.congr h).side
        (fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2)) ∧
      HasFaceLifts p cusp U.label (μ.congr h)
        (fun t => π (φ.symm t.1, φ.symm t.2.1, φ.symm t.2.2)) ∧
      IsCornerMap G (U.reindex σ).label μ'.side π' ∧
      HasFaceLifts p cusp (U.reindex σ).label μ' π' ∧
      Relation.ReflTransGen IsProperExchange μ μ' := by
  have := T.finite_index
  obtain ⟨U, σ, μ', π', hU, hUπ, hsteps, hπ', hL'⟩ :=
    exists_chain_renamed T hπ hL hμ ρ φ hφρ hord
  exact ⟨U, σ, μ', π', hU, hUπ,
    hasFaceLifts_of_lift hU hord hL (μ' := μ.congr h) (h := h)
      (fun f x => μ.congr_faceMap h f x) Ψ.continuous hΨ fun c => (hΨφ c).le,
    hπ', hL', hsteps⟩

end GarsideBaxter.DonaldsonThomas
