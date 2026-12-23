import Canon.Bridge.Proofs.Hyperbolic.VolumeContinuity.LimitGroup
import Canon.Published3.Hyperbolic.LimitGroup

/-!
# Limit groups along ultrafilters

The proof that the hyperbolic volume is continuous uses limits of sequences of uniformly discrete
groups along an ultrafilter.  They are the official limits for the filter that the ultrafilter is.

## Main results

* `Published3.Links.LimitGroup.isLimitGroup_iff`
-/

open _root_.Hyperbolic Filter Topology

namespace Published3.Links.LimitGroup

/-- **Limit groups** along an ultrafilter are the limits, along it as a filter, of groups that are
uniformly discrete at every point. -/
theorem isLimitGroup_iff (𝒰 : Ultrafilter ℕ) (Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    _root_.Hyperbolic.IsLimitGroup 𝒰 Γ G ↔
      Published3.Hyperbolic.IsLimitGroup (𝒰 : Filter ℕ) Γ G ∧
        ∀ p : UpperHalfSpace, ∃ ε > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ γ ∈ Γ n, γ ≠ 1 →
          ε ≤ dist p (γ p) := by
  classical
  -- elements that lie in the groups only far along may be changed into elements of all groups
  have key (δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : ∀ᶠ n in (𝒰 : Filter ℕ), δ n ∈ Γ n) :
      ∃ δ' : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ n, δ' n ∈ Γ n) ∧
        ∀ᶠ n in (𝒰 : Filter ℕ), δ n = δ' n :=
    ⟨fun n => if δ n ∈ Γ n then δ n else 1, fun n => by
      dsimp only
      split_ifs with hn
      exacts [hn, one_mem _], h.mono fun n hn => (if_pos hn).symm⟩
  rw [Published3.Hyperbolic.IsLimitGroup, and_assoc]
  refine and_congr (forall₂_congr fun g _ => ⟨?_, ?_⟩) (and_congr ⟨?_, ?_⟩ ?_)
  · rintro ⟨δ, h, hδ⟩
    obtain ⟨δ', h', he⟩ := key δ h
    exact ⟨δ', h', fun p => (hδ p).congr' (he.mono fun n hn => by rw [hn])⟩
  · rintro ⟨δ, h, hδ⟩
    exact ⟨δ, Eventually.of_forall h, hδ⟩
  · intro H l' hl' hne δ g h hδ
    obtain rfl := 𝒰.unique hl' hne
    exact H δ g (Eventually.of_forall h) hδ
  · intro H δ g h hδ
    obtain ⟨δ', h', he⟩ := key δ h
    exact H 𝒰 le_rfl inferInstance δ' g h' fun p =>
      (hδ p).congr' (he.mono fun n hn => by rw [hn])
  · simp only [dist_comm]

end Published3.Links.LimitGroup
