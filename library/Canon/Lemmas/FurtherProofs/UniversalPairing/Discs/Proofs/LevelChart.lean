/-
A chart about an essential disc on one side of a regular level.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.LevelFlow

/-!
# Essential discs on one side of a level

A loop of a regular level which is essential there and contractible on the positive side gives, by
the loop theorem, an embedded disc of the positive side whose rim is essential in the level, with a
chart in which the side is a solid cylinder.

## Main results

* `UniversalPairing.exists_meridianChart`
-/

open Set Metric Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {g : N → ℝ} {Φ : ℝ → N → N} {δ : ℝ}

/-- The flow at a fixed time is a homeomorphism. -/
def IsLevelFlow.homeomorph (h : IsLevelFlow g Φ δ) (t : ℝ) : N ≃ₜ N where
  toFun := Φ t
  invFun := Φ (-t)
  left_inv := h.neg_apply t
  right_inv := h.apply_neg t
  continuous_toFun := (h.contMDiff_time t).continuous
  continuous_invFun := (h.contMDiff_time (-t)).continuous

/-- **An essential loop of a level which is contractible on the positive side gives an essential
disc there.** -/
theorem exists_meridianChart [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    {γ : C(Circle, {x // g x = 0})} (hγ : ¬ γ.Nullhomotopic)
    {j : C({x // g x = 0}, {x // 0 ≤ g x})} (hj : ∀ x, (j x : N) = x)
    (hjγ : (j.comp γ).Nullhomotopic) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, IsMeridianChart g e ∧
      ¬ BoundsDiscIn {x | g x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) := by
  have hh : IsCompactSide g := ⟨hg, hreg, (isClosed_le continuous_const hg.continuous).isCompact⟩
  obtain ⟨F, c, hF, hF0, hc0, hcn⟩ := WaldhausenSphere.Sweep.exists_euclideanDisc hj hjγ
  obtain ⟨δ₁, hδ₁, hε⟩ := hh.exists_essential_meridianChart hF hF0 c hc0 fun hn => hγ (hcn hn)
  obtain ⟨Φ, δ, h⟩ := exists_levelFlow hg hreg
  have hδ := h.pos
  set ε := min δ₁ (δ / 2)
  have hε0 : 0 < ε := lt_min hδ₁ (half_pos hδ)
  have hεδ : |ε| < δ := by
    rw [abs_of_pos hε0]
    linarith [min_le_right δ₁ (δ / 2)]
  obtain ⟨-, e, he, hno⟩ := hε ε hε0 (min_le_left _ _)
  let E := e.transHomeomorph (h.homeomorph (-ε))
  have hE : ∀ p, E p = Φ (-ε) (e p) := fun _ => rfl
  refine ⟨E, ⟨?_, ?_, he.disc_subset, fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
  · exact (h.contMDiff_time (-ε)).comp_contMDiffOn he.contMDiffOn
  · exact he.contMDiffOn_symm.comp (h.contMDiff_time (- -ε)).contMDiffOn fun y hy => hy
  · rw [hE, h.pos_iff hg.continuous hεδ, ← he.pos_iff p hp, sub_pos]
  · rw [hE, h.eq_zero_iff hεδ, ← he.eq_zero_iff p hp, sub_eq_zero]
  · rintro ⟨f, hf, hfS, hfrim⟩
    refine hno ⟨fun p => Φ ε (f p), (h.homeomorph ε).isEmbedding.comp hf, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      change g (Φ ε (f p)) - ε = 0
      rw [h.apply_flow_zero (hfS ⟨p, rfl⟩) hεδ, sub_self]
    · rw [← image_image (Φ ε) f, hfrim, image_image]
      refine image_congr fun z _ => ?_
      exact h.apply_neg ε _

end UniversalPairing
