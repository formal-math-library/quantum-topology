import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Inverse

/-!
# Generation by left-handed twists

On a closed oriented surface the classes of diffeomorphisms are those of homeomorphisms, and the
inverse of a Dehn twist about a smooth curve is the left-handed twist about it. So the left-handed
twists about smooth curves in Humphries' pattern generate.

## Main results

* `FurtherProofs.DInvariant.Surface.ClosedOriented.closure_leftTwists_eq_top`
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Left-handed twists about smooth curves in Humphries' pattern generate. -/
theorem ClosedOriented.closure_leftTwists_eq_top (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    {c : ℕ → Set S} (hc : IsHumphriesSystem g c)
    (hex : ∀ i ∈ humphriesIndices g, ∃ τ, IsDehnTwist Sg.orientation ∅ (c i) τ)
    {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i ∈ humphriesIndices g, IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    Subgroup.closure (T '' (humphriesIndices g : Set ℕ)) = ⊤ := by
  classical
  have := Sg.isOfType.compactSpace
  let τ : ℕ → Surface.Mod Sg.orientation (∅ : Set S) := fun i =>
    if h : i ∈ humphriesIndices g then (hex i h).choose else 1
  have hτ : ∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (τ i) := fun i hi => by
    simp only [τ, dif_pos hi]
    exact (hex i hi).choose_spec
  refine top_le_iff.1 fun y _ => ?_
  obtain ⟨m, rfl⟩ := (Sg.bijective_toHomeoMod hg).2 y
  have hm : m ∈ Subgroup.closure (τ '' (humphriesIndices g : Set ℕ)) := by
    rw [DehnLickorish.closure_twists_eq_top Sg hg hc hτ]; exact Subgroup.mem_top m
  have h := Subgroup.mem_map_of_mem (toHomeoMod Sg.orientation) hm
  rw [MonoidHom.map_closure] at h
  refine Subgroup.closure_le _ |>.2 ?_ h
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have e := (hT i hi).eq (hτ i hi).isLeftDehnTwist
  rw [map_inv] at e
  rw [← inv_inv (toHomeoMod Sg.orientation (τ i)), ← e]
  exact inv_mem (Subgroup.subset_closure ⟨i, hi, rfl⟩)

end FurtherProofs.DInvariant.Surface
