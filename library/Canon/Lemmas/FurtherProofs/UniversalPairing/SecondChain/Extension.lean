/-
The exchange of a part of a union, and of a larger part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Frontier

/-!
# Exchange of a larger part

Let a part `O` of a union be exchanged for `O'`, and a larger part `P` for `P'`, so that the paths
in `O` correspond to the same paths in `O'` both times.  Then the isomorphism of the fundamental
groups of the larger unions extends that of the smaller ones.

## Main definitions

* `UniversalPairing.ArcEquiv.Extends`: correspondences that extend one of smaller parts.

## Main results

* `UniversalPairing.IsFlatUnion.exchange_map`: the isomorphisms of the fundamental groups.
-/

open CategoryTheory Function

noncomputable section

namespace UniversalPairing

variable {S O O' P P' B C C' D D' : Type} [TopologicalSpace S] [TopologicalSpace O]
  [TopologicalSpace O'] [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace C'] [TopologicalSpace D] [TopologicalSpace D']
  {σ : C(S, O)} {σ' : C(S, O')} {ε : C(O, P)} {ε' : C(O', P')}

/-- **A correspondence of larger parts** extends one of smaller parts. -/
def ArcEquiv.Extends (ψ : ArcEquiv (ε.comp σ) (ε'.comp σ')) (φ : ArcEquiv σ σ') : Prop :=
  ∀ ⦃s t⦄ (p : Path (σ s) (σ t)) (p' : Path (σ' s) (σ' t)),
    φ.toEquiv s t (pathArrow p) = pathArrow p' →
      ψ.toEquiv s t (pathArrow (p.map ε.continuous)) = pathArrow (p'.map ε'.continuous)

/-- Bundles with the same marks on the larger parts have the same marks on the smaller ones. -/
theorem ArcEquiv.Extends.sameMark {ψ : ArcEquiv (ε.comp σ) (ε'.comp σ')} {φ : ArcEquiv σ σ'}
    (h : ψ.Extends φ) {G : Type*} [Group G] {ρ : PathTransport P G} {ρ' : PathTransport P' G}
    (hρ : ψ.SameMark ρ ρ') : φ.SameMark (ρ.comap ε) (ρ'.comap ε') := fun s t p => by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨p', hp'⟩ := Path.Homotopic.Quotient.mk_surjective (φ.toEquiv s t (pathArrow p))
  have h1 := hρ s t (pathArrow (p.map ε.continuous))
  rw [h p p' hp'.symm] at h1
  exact h1.trans (congrArg (arrowValue (ρ'.comap ε')) hp')

namespace IsFlatUnion

variable {τ : C(S, B)} {i : C(O, C)} {j : C(B, C)} {i' : C(O', C')} {j' : C(B, C')} {e : C(C, D)}
  {e' : C(C', D')} {l : C(P, D)} {l' : C(P', D')} {φ : ArcEquiv σ σ'}
  {ψ : ArcEquiv (ε.comp σ) (ε'.comp σ')} {b : B}

/-- **The exchange of a larger part** extends that of a smaller one. -/
theorem exchange_map [PathConnectedSpace D'] (h : IsFlatUnion (ε.comp σ) τ l (e.comp j))
    (h' : IsFlatUnion (ε'.comp σ') τ l' (e'.comp j')) (hP : ∀ o, ∃ s, Joined (ε.comp σ s) o)
    (hσ : Injective (ε.comp σ)) (he : e.comp i = l.comp ε) (he' : e'.comp i' = l'.comp ε')
    (hψ : ψ.Extends φ) {ξ : FundamentalGroup C (j b) ≃* FundamentalGroup C' (j' b)}
    (hξ : ∀ {G : Type} [Group G] (ρ : PathTransport C G) (ρ' : PathTransport C' G),
      ρ.comap j = ρ'.comap j' → φ.SameMark (ρ.comap i) (ρ'.comap i') →
        ∀ c, ρ.holonomyHom (j b) c = ρ'.holonomyHom (j' b) (ξ c))
    {ζ : FundamentalGroup D (e (j b)) ≃* FundamentalGroup D' (e' (j' b))}
    (hζ : ∀ {G : Type} [Group G] (ρ : PathTransport D G) (ρ' : PathTransport D' G),
      ρ.comap (e.comp j) = ρ'.comap (e'.comp j') → ψ.SameMark (ρ.comap l) (ρ'.comap l') →
        ∀ c, ρ.holonomyHom (e (j b)) c = ρ'.holonomyHom (e' (j' b)) (ζ c))
    (c : FundamentalGroup C (j b)) :
    ζ (FundamentalGroup.map e (j b) c) = FundamentalGroup.map e' (j' b) (ξ c) := by
  obtain ⟨θ', hθ'⟩ := PathTransport.exists_holonomyHom_eq (e' (j' b))
    (MonoidHom.id (FundamentalGroup D' (e' (j' b))))
  obtain ⟨μ, hμ⟩ := ψ.exists_sameMark hσ hP (θ'.comap l')
  obtain ⟨θ, ⟨hθl, hθj⟩, -⟩ := h.existsUnique μ (θ'.comap (e'.comp j')) (by
    rw [hμ.comap_eq, ← PathTransport.comap_comp, ← PathTransport.comap_comp, h'.seam])
  have hmark : ψ.SameMark (θ.comap l) (θ'.comap l') := by rwa [hθl]
  have hcomap : ∀ {C D : Type} [TopologicalSpace C] [TopologicalSpace D] (e : C(C, D)) {c : C}
      {G : Type} [Group G] (ρ : PathTransport D G) (x : FundamentalGroup C c),
      (ρ.comap e).holonomyHom c x = ρ.holonomyHom (e c) (FundamentalGroup.map e c x) :=
    fun e c G _ ρ x => by
      induction x using Quotient.inductionOn with
      | _ γ => rfl
  have h1 := hζ θ θ' hθj hmark (FundamentalGroup.map e (j b) c)
  have h2 := hξ (θ.comap e) (θ'.comap e') hθj (by
    rw [← PathTransport.comap_comp, ← PathTransport.comap_comp, he, he']
    exact hψ.sameMark hmark) c
  rw [hcomap, hcomap] at h2
  have h3 := h1.symm.trans h2
  rwa [hθ'] at h3

end IsFlatUnion

end UniversalPairing
