/-
Loops of Sobolev class in an embedded group.
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Manifold.EmbeddedFactor

/-!
# Loops of Sobolev class in an embedded group

A map from the circle to a compact Lie group is of Sobolev class `s` if its coordinates are, in an
embedding of the group in a vector space, for example as a group of matrices.  The library asks this
of the composites with all smooth real functions on the group.

## Main results

* `LieGroup.exists_sobolevLoop_iff_coordinates`: the two conditions agree for `s > 1/2`.
-/

open SobolevCircle Function Topology
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] {ι : Type} [Fintype ι]
  {s : ℝ}

/-- **The loops of class `H^s` are those whose coordinates are of class `H^s`** in an embedding of
the group in a vector space. -/
theorem exists_sobolevLoop_iff_coordinates (hs : 1 / 2 < s) {e : G → ι → ℝ}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ e) (hemb : IsClosedEmbedding e)
    (himm : ∀ g, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e g)) (γ : C(AddCircle (1 : ℝ), G)) :
    (∃ δ : SobolevLoop E G s, ∀ x, δ x = γ x) ↔ ∀ i,
      ∑' n : ℤ, ENNReal.ofReal ((1 + (n : ℝ) ^ 2) ^ s) *
        ‖fourierCoeff (fun x => ((e (γ x) i : ℝ) : ℂ)) n‖ₑ ^ 2 ≠ ⊤ := by
  constructor
  · rintro ⟨δ, hδ⟩ i
    have h := δ.2 (fun g => e g i) ((contMDiff_pi_space.1 he) i)
    exact ne_of_eq_of_ne (congrArg (energy s) (funext fun x => by rw [← hδ x]; rfl)) h
  · intro h
    refine ⟨⟨γ, fun f hf => ?_⟩, fun _ => rfl⟩
    obtain ⟨g, hg, hge⟩ := Manifold.exists_contDiff_factor he hemb himm hf
    let u : C(AddCircle (1 : ℝ), ι → ℝ) := ⟨fun x => e (γ x), he.continuous.comp γ.continuous⟩
    have hu : ∀ i, energy s (component u i) ≠ ⊤ := h
    obtain ⟨C, hC⟩ := exists_energy_comp_le (T := (1 : ℝ)) hs hg
      (∑ i, (energy s (component u i)).toNNReal)
    have key := hC u fun i => by
      rw [← ENNReal.coe_toNNReal (hu i)]
      exact_mod_cast Finset.single_le_sum (f := fun i => (energy s (component u i)).toNNReal)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    refine ne_of_eq_of_ne (congrArg (energy s) (funext fun x => ?_))
      (ne_top_of_le_ne_top ENNReal.coe_ne_top key)
    show ((f (γ x) : ℝ) : ℂ) = ((g (e (γ x)) : ℝ) : ℂ)
    rw [hge]

end LieGroup
