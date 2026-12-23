/-
Families of maps of the disc carried into the solid tori of a tube of a link of space.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Disc families in a tube

A family of diffeomorphisms of the plane supported in the open unit disc, one for each component of
a link of space, acts on every disc of a tube of the link at once and extends by the identity to a
compactly supported family of space.

## Main results

* `Knot.Tube.exists_supportedFamily_of_discFamily`: the family of space.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function

noncomputable section

namespace Knot.Tube

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E3 n}

/-- **Disc families act on a tube.**  Supported families of the unit disc, one for each component,
give a supported family of space that is the family of the component on every disc of its solid
torus. -/
theorem exists_supportedFamily_of_discFamily (T : Tube L) {ρ : Fin n → ℝ → ℂ → ℂ}
    (hρ : ∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (ρ i)) :
    ∃ Θ : ℝ → E3 → E3, Manifold.IsSupportedFamily univ Θ ∧
      ∀ s i (t : ℝ) (w : ℂ), Θ s (T i (t, w)) = T i (t, ρ i s w) := by
  classical
  choose ρ' hρ' hinv using fun i => (hρ i).exists_inverse
  let C : Set E3 := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) 1)
  let ext : (Fin n → ℝ → ℂ → ℂ) → ℝ → E3 → E3 := fun σ s x =>
    if h : ∃ i t w, T i (t, w) = x then
      T h.choose (h.choose_spec.choose, σ h.choose s h.choose_spec.choose_spec.choose)
    else x
  have hext : ∀ σ s i t w, ext σ s (T i (t, w)) = T i (t, σ i s w) := fun σ s i t w => by
    have h : ∃ i' t' w', T i' (t', w') = T i (t, w) := ⟨i, t, w, rfl⟩
    obtain ⟨hi, hw, k, hk⟩ := T.injective h.choose_spec.choose_spec.choose_spec
    simp only [ext, dif_pos h]
    exact T.apply_eq_iff.2 ⟨hi, congr (congrFun (congrArg σ hi) s) hw, k, hk⟩
  have hout : ∀ σ : Fin n → ℝ → ℂ → ℂ, (∀ i s, ∀ w ∉ ball (0 : ℂ) 1, σ i s w = w) →
      ∀ s, ∀ x ∉ C, ext σ s x = x := fun σ hσ s x hx => by
    by_cases h : ∃ i t w, T i (t, w) = x
    · obtain ⟨i, t, w, rfl⟩ := h
      rw [hext, hσ i s w fun hw =>
        hx (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, ball_subset_closedBall hw⟩, rfl⟩)]
    · simp only [ext, dif_neg h]
  have hC : IsCompact C := isCompact_iUnion fun i => T.isCompact_image_closedBall i 1
  have hsm : ∀ σ : Fin n → ℝ → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (uncurry (σ i))) →
      (∀ i s, ∀ w ∉ ball (0 : ℂ) 1, σ i s w = w) → ContDiff ℝ ∞ (uncurry (ext σ)) := by
    intro σ hσ hσ1
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s₀, x₀⟩
    by_cases hx₀ : x₀ ∈ C
    · obtain ⟨i, ⟨t₀, w₀⟩, -, rfl⟩ := mem_iUnion.1 hx₀
      obtain ⟨inv, hi1, hi2, hi3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
        ((T.contMDiff_self i) (t₀, w₀)) (T.mfderiv_self_bijective i (t₀, w₀))
      have hT : ContDiff ℝ ∞ (T i) := contMDiff_iff_contDiff.1 (T.contMDiff_self i)
      have hinv : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => inv p.2) (s₀, T i (t₀, w₀)) :=
        (contMDiffAt_iff_contDiffAt.1 hi2).comp (s₀, T i (t₀, w₀)) contDiffAt_snd
      refine ((hT.contDiffAt.comp _ ((hinv.fst).prodMk ((hσ i).contDiffAt.comp _
        (contDiffAt_fst.prodMk hinv.snd)))).congr_of_eventuallyEq ?_)
      filter_upwards [(continuousAt_snd (p := (s₀, T i (t₀, w₀)))).eventually hi3] with p hp
      show ext σ p.1 p.2 = T i ((inv p.2).1, σ i p.1 (inv p.2).2)
      nth_rewrite 1 [← hp]
      exact hext σ p.1 i _ _
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (s₀, x₀).2 ∈ Cᶜ from hx₀)] with p hp
      exact hout σ hσ1 p.1 p.2 hp
  have hfix : ∀ i s, ∀ w ∉ ball (0 : ℂ) 1, ρ i s w = w := fun i s w hw => (hρ i).eq_of_notMem s hw
  have hfix' : ∀ i s, ∀ w ∉ ball (0 : ℂ) 1, ρ' i s w = w :=
    fun i s w hw => (hρ' i).eq_of_notMem s hw
  have hback : ∀ σ σ' : Fin n → ℝ → ℂ → ℂ, (∀ i s w, σ' i s (σ i s w) = w) →
      ∀ s x, ext σ' s (ext σ s x) = x := fun σ σ' h s x => by
    by_cases hx : ∃ i t w, T i (t, w) = x
    · obtain ⟨i, t, w, rfl⟩ := hx
      rw [hext, hext, h]
    · simp only [ext, dif_neg hx]
  refine ⟨ext ρ, ⟨hsm ρ (fun i => (hρ i).1) hfix, fun x => ?_,
    ⟨ext ρ', hsm ρ' (fun i => (hρ' i).1) hfix', fun s x =>
      ⟨hback ρ ρ' (fun i s w => (hinv i s w).1) s x,
        hback ρ' ρ (fun i s w => (hinv i s w).2) s x⟩⟩,
    C, hC, subset_univ _, hout ρ hfix⟩, hext ρ⟩
  by_cases hx : ∃ i t w, T i (t, w) = x
  · obtain ⟨i, t, w, rfl⟩ := hx
    rw [hext, (hρ i).2.1]
  · simp only [ext, dif_neg hx]

end Knot.Tube

end
