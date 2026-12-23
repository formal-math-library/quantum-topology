/-
Continuous families of plane embeddings, in the proofs and in the weak topology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.RoundFamilies
import Canon.Lemmas.Links2.WeakTopology.NormedSpace

/-!
# Continuous families of embeddings of the plane

The proofs call a family of maps `f t : ℂ → ℂ` tame into a set `V` if every `f t` is an embedding of
the plane with values in `V`, and `f t v` and the differential of `f t` at `v` are continuous in `t`
and `v` together.  This continuity is that of the family for the official weak topology
`Published2.weakTopology` on the maps of class `C¹`.

## Main result

* `Published2.Links.FactorizationHomology.isTameInto_iff`: tame families in terms of the weak
  topology.
-/

open scoped Manifold ContDiff Topology

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology.Bridge

variable {T : Type*} [TopologicalSpace T]

/-- **Tame families.**  A family `f` of maps of the plane is tame into `V` exactly when it consists
of embeddings with values in `V` and is a continuous map from the space of parameters to the maps of
class `C¹` with the weak topology.  This holds for all families and all sets `V`. -/
theorem isTameInto_iff {V : Set ℂ} {f : T → ℂ → ℂ} :
    IsTameInto V f ↔ (∀ t, IsPlaneEmbedding (f t)) ∧ (∀ t v, f t v ∈ V) ∧
      ∃ F : T → C^(1 : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℂ), ℂ⟯, (∀ t, ⇑(F t) = f t) ∧
        Continuous[_, weakTopology 𝓘(ℝ, ℂ) ℂ 𝓘(ℝ, ℂ) ℂ 1] F := by
  constructor
  · intro h
    have hC : ∀ t, ContDiff ℝ (1 : ℕ∞) (f t) := fun t => (h.embedding t).contDiff.of_le (by simp)
    exact ⟨h.embedding, h.mem, fun t => ⟨f t, (hC t).contMDiff⟩, fun t => rfl,
      (WeakTopology.continuous_one_iff _).2 ⟨h.continuous, h.continuous_fderiv⟩⟩
  · rintro ⟨he, hV, F, hF, hc⟩
    obtain rfl : (fun t => ⇑(F t)) = f := funext hF
    obtain ⟨h₀, h₁⟩ := (WeakTopology.continuous_one_iff F).1 hc
    exact ⟨he, hV, h₀, h₁⟩

end Published2.Links.FactorizationHomology
