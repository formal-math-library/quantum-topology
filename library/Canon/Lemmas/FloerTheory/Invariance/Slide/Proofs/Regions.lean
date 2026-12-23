/-
Lemmas only: the regions of the small triangles of a thin slide miss fixed points.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinRegions
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCrossings
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSplit

/-!
# The regions at the translates of a thin slide

Every choice of crossings, one on each circle, bounds with its translates and the rising zeros
disjoint regions of small translates in the bands of the frame.  So they miss whatever the bands
miss, in particular the avoided set and, in a narrow frame, points fixed before the parameters,
and they keep clear of the falling zeros.  No admissibility is used (Ozsváth and Szabó,
Section 9.2).

## Main results

* `FloerTheory.Slide.exists_translateRegions`: the regions.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy FarFloer.Signs
open scoped Manifold ContDiff Real

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- **The regions at the translates.**  They are disjoint, meet the two families in those of
their band only, and miss the falling zeros and every set off the bands. -/
theorem exists_translateRegions {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcor : Disjoint (thinCorners B) (circleSet a)) :
    ∃ U : S → Set S, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        (∀ l, thinTop B ν η l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) ∧
        ∀ (Kw : Set S) (circ : S → Fin d) (lo hi : S → ℝ) (V : S → Set S) (T T' : S → S),
          IsThinTranslates B ν η a Kw circ lo hi V T T' →
          (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, V p ⊆ U p) →
          ∀ (x : Fin d → S) (τ : Equiv.Perm (Fin d)),
            (∀ c, x c ∈ range (a c) ∩ range (B.coreCurve (τ c))) →
            ∃ (Kr E : Fin d → Set S) (Φ : Fin d → S → ℂ) (Ψ : Fin d → ℂ → S)
              (χ : Fin d → OpenPartialHomeomorph S ℂ),
              (∀ c, IsTranslateRegion (circleSet a) (a c) (B.coreCurve (τ c))
                (thinFamily B ν η (τ c)) (Kr c) (E c) (Φ c) (Ψ c) (χ c)) ∧
              Pairwise (onFun Disjoint Kr) ∧
              (∀ c, circleSet B.coreCurve ∩ Kr c ⊆ range (B.coreCurve (τ c))) ∧
              (∀ c, circleSet (thinFamily B ν η) ∩ Kr c ⊆ range (thinFamily B ν η (τ c))) ∧
              (∀ c, Ψ c (-Complex.I) = x c ∧ Ψ c Complex.I = T (x c) ∧
                Ψ c (-1) = thinTop B ν η (τ c)) ∧
              IsClosed (⋃ c, Kr c) ∧ (∀ l, thinBottom B ν η l ∉ ⋃ c, Kr c) ∧
              ∀ P : Set S, (∀ l (q : ℝ × ℝ), |q.2| < 1 → B.shell l q ∉ P) →
                Disjoint (⋃ c, Kr c) P := by
  classical
  obtain ⟨U, hU, hev⟩ := exists_thinRegions ha hae hb hab haA hcor
  refine ⟨U, hU, ?_⟩
  filter_upwards [hev] with ν h1
  filter_upwards [h1] with η ⟨P, hzeros, hreg⟩
  refine ⟨P, fun l => (hzeros l).1, fun Kw circ lo hi V T T' H hV x τ hx => ?_⟩
  have hxm : ∀ c, x c ∈ circleSet a ∩ circleSet B.coreCurve := fun c =>
    ⟨mem_iUnion.2 ⟨c, (hx c).1⟩, mem_iUnion.2 ⟨τ c, (hx c).2⟩⟩
  have hregion : ∀ c, ∃ (Kr E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet a) (a c) (B.coreCurve (τ c)) (thinFamily B ν η (τ c))
        Kr E Φ Ψ χ ∧
      Kr ⊆ posBand B (τ c) '' {q | |q.2| < 1} ∧
      (∀ q ∈ Kr, q ∈ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) →
        q ∈ range (B.coreCurve (τ c)) ∪ range (thinFamily B ν η (τ c))) ∧
      thinBottom B ν η (τ c) ∉ Kr ∧
      Ψ (-Complex.I) = x c ∧ Ψ Complex.I = T (x c) ∧ Ψ (-1) = thinTop B ν η (τ c) := fun c => by
    refine hreg c (τ c) (x c) (hx c) (T (x c)) (hV _ (hxm c) (H.near _ (hxm c)).1)
      ⟨((H.near _ (hxm c)).2 c).1 (hx c).1, ?_⟩ fun hl => H.left _ ⟨(hxm c).1, hl ▸ (hx c).2⟩
    by_cases hl : τ c = B.slid
    · exact hl ▸ (H.inter_slid.symm.subset (Or.inl ⟨x c, ⟨(hxm c).1, hl ▸ (hx c).2⟩, rfl⟩)).2
    · exact ((H.bijOn _ hl).mapsTo ⟨(hxm c).1, (hx c).2⟩).2
  choose Kr E Φ Ψ χ hR hstrip hother hbot hvert using hregion
  have hshell : ∀ c, ∀ q ∈ Kr c, ∃ r : ℝ × ℝ, |r.2| < 1 ∧ B.shell (τ c) r = q := by
    rintro c q hq
    obtain ⟨r, hr, rfl⟩ := hstrip c hq
    obtain ⟨r', hr', he⟩ := exists_shell_eq_posBand B (τ c) r
    exact ⟨r', hr'.symm ▸ hr, he⟩
  have hindex : ∀ c l, ∀ q ∈ Kr c, q ∈ range (B.coreCurve l) → l = τ c := fun c l q hq hl => by
    obtain ⟨r, hr, hre⟩ := hshell c q hq
    obtain ⟨θ, hθ⟩ := (B.range_coreCurve l).le hl
    exact B.isBandFamily_shell.eq_of_apply_eq l (τ c) (θ, 0) r (by simp) hr (hθ.trans hre.symm)
  refine ⟨Kr, E, Φ, Ψ, χ, hR, fun c c' hne => disjoint_left.2 fun q hq hq' => hne (τ.injective ?_),
    fun c q hq => ?_, fun c q hq => ?_, fun c => hvert c, ?_, fun l h => ?_, fun Q hQ => ?_⟩
  · obtain ⟨r, hr, hre⟩ := hshell c q hq
    obtain ⟨r', hr', hre'⟩ := hshell c' q hq'
    exact B.isBandFamily_shell.eq_of_apply_eq _ _ r r' hr hr' (hre.trans hre'.symm)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hq.1
    exact hindex c l q hq.2 hl ▸ hl
  · rcases hother c q hq.2 (Or.inr hq.1) with h | h
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hq.1
      exact eq_of_mem_thinFamily P h hl ▸ hl
    · exact h
  · exact isClosed_iUnion_of_finite fun c => by
      rw [← (hR c).region.image_eq]
      exact ((isCompact_closedBall 0 1).image_of_continuousOn
        (hR c).region.inv_continuousOn).isClosed
  · obtain ⟨c, hc⟩ := mem_iUnion.1 h
    exact hbot c (hindex c l _ hc (hzeros l).2.1.1 ▸ hc)
  · refine disjoint_left.2 fun q hq hqQ => ?_
    obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    obtain ⟨r, hr, rfl⟩ := hshell c q hc
    exact hQ _ r hr hqQ

end FloerTheory.Slide

end
