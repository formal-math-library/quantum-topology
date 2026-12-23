/-
The crossings of a carried path with its own push.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedPush
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Separation
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Transport

/-!
# The crossings of a path with its own push

The crossing count of a path with its own small push is that of any field that points to the same
side at its two ends.  So a diffeomorphism that keeps the orientation, and at the ends the side of
the field, carries a path to one with the same count.

## Main results

* `FloerTheory.AbsoluteGrading.eventually_crossCount_self_map`: the count of the carried path.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : ℝ → S → S} {V : S → ℂ}

/-- **A carried path crosses its push as the path does**, when at the two ends the field and the
carried field point to one side of it. -/
theorem eventually_crossCount_self_map (hΦ : IsPush Φ V) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hφ : IsOrientationPreservingOn φ univ) {δ : ℝ → S} (hR : IsCompact (range δ)) {W : Set S}
    {s₀ : ℝ} (hs₀ : s₀ ≠ 0) (hδ : IsPushablePath Φ s₀ W δ)
    (hside : ∀ t : ℝ, t = 0 ∨ t = 1 → ∃ w v : ℂ,
      v = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (δ t) : ℂ →L[ℝ] ℂ) (V (δ t)) ∧
        IsTangentTo (range (φ ∘ δ)) (φ (δ t)) w ∧
        0 < (conj w * V (φ (δ t))).im * (conj w * v).im) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), crossCount (Φ u) (φ ∘ δ) (φ ∘ δ) = crossCount (Φ u) δ δ := by
  set f := φ.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨Φ', V', hΦ', ⟨ε, hε, hagree⟩, hV'⟩ := exists_carriedPush f
    (φ.contMDiff.of_le (by simp)).contMDiffOn hΦ hR (fun _ _ => mem_univ _)
  set P : Set S := {φ (δ 0), φ (δ 1)}
  have hγc : Continuous (φ ∘ δ) := φ.continuous.comp hδ.continuous
  have hU : IsCompact (range (φ ∘ δ)) := by
    rw [range_comp]
    exact hR.image φ.continuous
  have hap := eventually_pushApartTwo hΦ hΦ' (W := P) ((finite_singleton _).insert _)
    (A := fun _ : Unit => range (φ ∘ δ)) (fun _ => hU) fun p hp _ _ => by
      have key : ∀ t : ℝ, t = 0 ∨ t = 1 → ∃ w, IsTangentTo (range (φ ∘ δ)) (φ (δ t)) w ∧
          0 < (conj w * V (φ (δ t))).im * (conj w * V' (φ (δ t))).im := fun t ht => by
        obtain ⟨w, v, hv, hw, hpos⟩ := hside t ht
        have e : V' (φ (δ t)) = v := (hV' (δ t) (mem_range_self t)).trans hv.symm
        exact ⟨w, hw, by rwa [e]⟩
      rcases hp with rfl | rfl
      exacts [key 0 (Or.inl rfl), key 1 (Or.inr rfl)]
  have hsmall : ∀ᶠ u : ℝ in 𝓝 0, |u| ≤ ε ∧ |u| ≤ |s₀| :=
    ((continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds hε)).and
      ((continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds (abs_pos.2 hs₀)))
  filter_upwards [(hap.and hsmall).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with u hev (hu : u ≠ 0)
  obtain ⟨⟨h₁, h₂⟩, hue, hus⟩ := hev
  rw [iUnion_const] at h₁ h₂
  rw [crossCount_push_eq (s := u) hΦ hΦ' hu le_rfl h₁ h₂ hγc
    (show φ (δ 0) ∈ P from Or.inl rfl) (show φ (δ 1) ∈ P from Or.inr rfl) Subset.rfl hγc
    (show φ (δ 0) ∈ P from Or.inl rfl) (show φ (δ 1) ∈ P from Or.inr rfl) Subset.rfl]
  exact crossCount_map isOpen_univ (φ.contMDiff.of_le (by simp)).contMDiffOn
    (fun x _ => hφ x (mem_univ x)) φ.injective.injOn (continuous_push hΦ u) hδ.continuous
    hδ.continuous (subset_univ _) (fun _ => mem_univ _)
    (fun t => (hagree u hue (δ t) (mem_range_self t)).2)
    (endsApart_push hΦ hu (hδ.mono hus) (hδ.mono hus))

end FloerTheory.AbsoluteGrading

end
