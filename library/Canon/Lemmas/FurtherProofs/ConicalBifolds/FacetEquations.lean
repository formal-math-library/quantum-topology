/-
Local equations of the facets of a foam which extend given ones.
-/
import Canon.Lemmas.Manifold.EquationSystem.Opens
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetCover

/-!
# Local equations of facets

The facets of a foam have a system of local equations off the seams.  It may be prescribed near a
closed set; the double covers which are branched along the facets are then the same over this set.

## Main result

* `FoamBifolds.exists_isEquationSystem_extension`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb Manifold

namespace FoamBifolds

variable {S Z D : Set SpaceTime} {κ : Type} {V : κ → Set SpaceTime} {g : κ → SpaceTime → ℂ}

/-- **Local equations of the facets extend** from a neighbourhood of a closed set. -/
theorem exists_isEquationSystem_extension (hS : IsClosed S) (hZ : IsClosed Z) (hD : IsClosed D)
    (hSD : IsCompact (closure (S \ D))) (hf : ∀ p ∈ closure (S \ D), p ∉ Z ∧ IsSurfaceAt S p)
    (hg : IsEquationSystem 𝓘(ℝ, SpaceTime) S V g)
    (hDV : ∃ O, IsOpen O ∧ D ⊆ O ∧ (S ∩ O) \ Z ⊆ ⋃ k, V k) :
    ∃ (ι : Type) (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ),
      IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧ (∀ i, Disjoint (U i) Z) ∧ S \ Z ⊆ ⋃ i, U i ∧
        ∀ {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (c : N → SpaceTime) (x : N),
          c x ∈ D → IsCoverAt S V g c x → IsCoverAt S U f c x := by
  obtain ⟨O, hO, hDO, hOV⟩ := hDV
  obtain ⟨P, hP, hDP, hPO⟩ := normal_exists_closure_subset hD hO hDO
  have hPi : P ⊆ interior (closure P) := interior_maximal subset_closure hP
  have h1 : S \ interior (closure P) ⊆ closure (S \ D) := fun x hx =>
    subset_closure ⟨hx.1, fun hxD => hx.2 (hPi (hDP hxD))⟩
  obtain ⟨b, U, f, hf', hUZ, hSU, hk⟩ := hg.exists_of_isCompact_of_subset
    (O := ⟨Zᶜ, hZ.isOpen_compl⟩) hS isClosed_closure (fun x hx => hOV ⟨⟨hx.1.1, hPO hx.1.2⟩, hx.2⟩)
    (hSD.of_isClosed_subset (hS.sdiff isOpen_interior) h1) (fun x hx => (hf x (h1 hx)).1)
    fun x hx => by
      obtain ⟨g, hg, hgs⟩ := (hf x (h1 hx)).2
      exact ⟨g, hg.mono fun y hy => ⟨hy.1.contMDiffAt, hy.2.symm⟩, by rwa [mfderiv_eq_fderiv]⟩
  refine ⟨_, U, f, hf', fun i => disjoint_left.2 (hUZ i), hSU, fun c x hx hc hxS i hi => ?_⟩
  obtain ⟨k, hxk⟩ := mem_iUnion.1 (hOV ⟨⟨hxS, hDO hx⟩, hUZ i hi⟩)
  obtain ⟨w, hw⟩ := hc hxS k hxk
  have h2 : c x ∈ U (.inl k) := (hk k).2.2 ⟨⟨⟨hxS, subset_closure (hDP hx)⟩, hxk⟩, hUZ i hi⟩
  exact isCoverAt_of_isRootAt hf' h2 (by rwa [(hk k).1]) hxS i hi

end FoamBifolds
