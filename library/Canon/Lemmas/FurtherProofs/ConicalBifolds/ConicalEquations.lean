/-
Local equations of the facets of bifolds in normal coordinates.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Equations
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetCover

/-!
# Equations of facets from bifolds

A bifold in normal coordinates is the double cover which is branched along the facets, for suitable
local equations.

## Main result

* `FoamBifolds.exists_isEquationSystem_of_isConicalAt`
-/

open scoped ContDiff Manifold
open Set InstantonWeb Manifold

namespace FoamBifolds

variable {S O : Set SpaceTime}

/-- **Bifolds in normal coordinates have local equations** along the facets. -/
theorem exists_isEquationSystem_of_isConicalAt {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S}
    (hO : IsOpen O) (hf : ∀ p ∈ S ∩ O, IsSurfaceAt S p ∧ A.IsConicalAt p) :
    ∃ (ι : Type) (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ),
      IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧ (∀ i, U i ⊆ O) ∧ S ∩ O ⊆ ⋃ i, U i ∧
        ∀ j, ∀ x ∈ A.domain j, IsCoverAt S U f (A.chart j) x := by
  have h0 {p} (hp : p ∈ S \ Oᶜ) : p ∈ S ∩ O := ⟨hp.1, not_not.1 hp.2⟩
  obtain ⟨U, f, h, hU, hr⟩ := FurtherProofs.ConicalBifolds.exists_isEquationSystem (A := A)
    hO.isClosed_compl (fun p hp => by
      obtain ⟨w, hw, hs⟩ := (hf p (h0 hp)).1
      exact ⟨w, hw.mono fun y hy => ⟨hy.1.contMDiffAt, hy.2⟩, by rwa [mfderiv_eq_fderiv]⟩)
    fun p hp => (hf p (h0 hp)).2
  exact ⟨_, fun p => U p ∩ O, f, ⟨fun p => (h.isOpen p).inter hO,
    fun p => (h.contMDiffOn p).mono inter_subset_left, fun hx => h.eq_zero_iff hx.1,
    fun hx => h.surjective hx.1, fun hx hx' => h.isConformalAt hx.1 hx'.1⟩,
    fun _ => inter_subset_right, fun p hp => mem_iUnion.2 ⟨⟨p, hp.1, not_not.2 hp.2⟩, hU _, hp.2⟩,
    fun j x hx _ p hp => hr p j x hx hp.1⟩

end FoamBifolds
