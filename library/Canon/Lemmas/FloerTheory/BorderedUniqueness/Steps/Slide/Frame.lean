/-
Frames of slides whose cores are the middle lines of bands turned into general position.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinFamily
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# Turned frames

The bands of a frame of a slide may be turned by angles so that no zero of the sine on their
middle lines is at one of finitely many given points.  The frame with these lines as the circles
before the slide has the same thin families, so the circles before the slide may be translated by
sines first.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.exists_turnedFrame`: the frame and the bands.
-/

open Set Function Filter Topology Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve waveGraph wave)
open FarFloer.Signs (SlideFrame thinFamily)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {K : Set S}

/-- **Turned bands.**  With the middle lines as the circles before the slide they make a frame
with the same thin families, and the zeros of the sine are off given points. -/
theorem exists_turnedFrame (B : SlideFrame S d K) {A : Set S}
    (hA : (A ∩ circleSet B.coreCurve).Finite) :
    ∃ G : Fin d → ℝ × ℝ → S, IsBandFamily K G ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (bandCurve G 0 i)) ∧
      (∀ i, range (bandCurve G 0 i) = range fun θ => B.shell i (θ, 0)) ∧
      ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ A := by
  classical
  have hS := B.isBandFamily_shell
  have hφ : ∀ i, ∃ φ : ℝ, ∀ k : ℤ, B.shell i (φ + k * π, 0) ∉ A := by
    intro i
    have hbad : {θ : ℝ | B.shell i (θ, 0) ∈ A}.Countable := by
      refine ((hA.countable.biUnion fun a _ => ?_ :
        (⋃ a ∈ A ∩ circleSet B.coreCurve, {θ : ℝ | B.shell i (θ, 0) = a}).Countable)).mono
        fun θ hθ => mem_iUnion₂.2 ⟨_, ⟨hθ, mem_iUnion.2 ⟨i, ?_⟩⟩, rfl⟩
      · rcases {θ : ℝ | B.shell i (θ, 0) = a}.eq_empty_or_nonempty with h | ⟨θ₀, hθ₀⟩
        · rw [h]; exact countable_empty
        · refine (countable_range fun k : ℤ => θ₀ + k * (2 * π)).mono fun θ hθ => ?_
          obtain ⟨-, k, hk⟩ := (hS.isBand i).injective (θ, 0) (θ₀, 0) (by simp) (by simp)
            (hθ.trans hθ₀.symm)
          exact ⟨k, show θ₀ + k * (2 * π) = θ by linarith⟩
      · rw [B.range_coreCurve]; exact mem_range_self θ
    have hc : (⋃ k : ℤ, (fun φ => φ + k * π) ⁻¹' {θ | B.shell i (θ, 0) ∈ A}).Countable :=
      countable_iUnion fun k => hbad.preimage (add_left_injective _)
    obtain ⟨φ, hφ⟩ := (ne_univ_iff_exists_notMem _).1 fun h =>
      Cardinal.not_countable_real (h ▸ hc)
    exact ⟨φ, fun k h => hφ (mem_iUnion.2 ⟨k, h⟩)⟩
  choose φ hφ using hφ
  let G : Fin d → ℝ × ℝ → S := fun i p => B.shell i (p.1 + φ i, p.2)
  have hG : IsBandFamily K G := by
    refine ⟨fun i => ?_, fun i j p q hp hq h =>
        hS.eq_of_apply_eq i j (p.1 + φ i, p.2) (q.1 + φ j, q.2) hp hq h,
      fun i p hp => hS.notMem i (p.1 + φ i, p.2) hp⟩
    set e : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + φ i, p.2)
    have he : ContDiff ℝ ∞ e := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    refine ⟨(hS.isBand i).contMDiff.comp he.contMDiff, fun s t => ?_, fun p hp => ?_,
      fun p q hp hq h => ?_⟩
    · show B.shell i (s + 2 * π + φ i, t) = B.shell i (s + φ i, t)
      rw [show s + 2 * π + φ i = s + φ i + 2 * π by ring, (hS.isBand i).periodic]
    · let E : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
        { toEquiv :=
            { toFun := e
              invFun := fun p => (p.1 - φ i, p.2)
              left_inv := fun p => by simp [e]
              right_inv := fun p => by simp [e] }
          contMDiff_toFun := he.contMDiff
          contMDiff_invFun :=
            ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff }
      exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (E.isLocalDiffeomorph p)
        ((hS.isBand i).isLocalDiffeomorphAt (e p) hp)
    · obtain ⟨h2, k, hk⟩ := (hS.isBand i).injective (e p) (e q) hp hq h
      exact ⟨h2, k, by simpa [e] using hk⟩
  refine ⟨G, hG, fun i => (hG.isCircleSystem_waveGraph (v := 0)
    (by simp)).isSmoothEmbedding_circleDescent i, fun i => ?_, fun i u hu => ?_⟩
  · rw [hG.range_bandCurve_zero]
    exact (Equiv.addRight (φ i)).surjective.range_comp fun θ => B.shell i (θ, 0)
  · obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 hu
    show B.shell i (k * π + φ i, 0) ∉ A
    rw [add_comm]
    exact hφ i k

end FloerTheory.BorderedUniqueness.Slide

end
