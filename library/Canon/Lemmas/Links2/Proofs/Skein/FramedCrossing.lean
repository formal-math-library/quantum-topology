/-
Crossings of bands with named parameters and the official crossings of framed links.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Published2.FramedCrossing.Basic

/-!
# Crossings of framed links with named parameters

`Skein.KCF.IsCrossing` names the parameters of the two pieces of bands that cross in a ball:
their places, speeds and transverse signs.  The official `Published2.FramedCrossing.IsCrossing`
only says that there are such pieces.

## Main results

* `Published2.Links.FramedCrossing.isCrossing_iff`: crossings.
* `Published2.Links.FramedCrossing.isCrossingChange_iff`: crossing changes.
* `Published2.Links.FramedCrossing.smoothingSet_eq`: smoothings.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FramedCrossing

open Skein Skein.KCF

/-- The set swept out by a smoothing of a family of bands is the official smoothing of the framed
link with these bands. -/
theorem smoothingSet_eq {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (s : Bool) :
    smoothingSet φ b (if s then inftySmoothing else zeroSmoothing) =
      Published2.FramedCrossing.smoothing φ s (bandSet b) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- In the ball `φ` the band `b i` passes over the band `b j` in the official sense exactly when
this is so for some parameters of the two pieces. -/
theorem isCrossing_iff {n : ℕ} (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (i j : Fin n) : Published2.FramedCrossing.IsCrossing o b φ i j ↔
      ∃ t₁ c₁ e₁ t₂ c₂ e₂ : ℝ, IsCrossing o φ b i j t₁ c₁ e₁ t₂ c₂ e₂ := by
  constructor
  · rintro ⟨hb, hφ, hi, ⟨_, t₁, c₁, e₁, hc₁, he₁, h₁⟩, _, t₂, c₂, e₂, hc₂, he₂, h₂⟩
    exact ⟨t₁, c₁, e₁, t₂, c₂, e₂, hφ, hb, hc₁, hc₂, he₁, he₂, h₁, h₂, hi⟩
  · rintro ⟨t₁, c₁, e₁, t₂, c₂, e₂, h⟩
    exact ⟨h.bands, h.ball, h.inter, ⟨0, t₁, c₁, e₁, h.speed₁, h.sign₁, h.upper⟩,
      0, t₂, c₂, e₂, h.speed₂, h.sign₂, h.lower⟩

/-- Two families of bands differ by a crossing change in the official sense exactly when, for some
ball and some parameters of the two pieces that cross there, the second family is the first with
this crossing changed. -/
theorem isCrossingChange_iff {n : ℕ} (b b' : Fin n → ℝ × ℝ → M) :
    Published2.FramedCrossing.IsCrossingChange o b b' ↔
      ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (i j : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
        IsCrossing o φ b i j t₁ c₁ e₁ t₂ c₂ e₂ ∧
          IsCrossingChange (I := I) φ b b' i j t₁ c₁ e₁ t₂ c₂ e₂ := by
  have hover : ∀ q : ℝ × ℝ, Knot.mirrorMap (overStrip q) = overStripBar q := fun q => by
    simp [Knot.mirrorMap_apply, overStrip, overStripBar]
  have hunder : ∀ q : ℝ × ℝ, Knot.mirrorMap (underStrip q) = underStripBar q := fun q => by
    simp [Knot.mirrorMap_apply, underStrip, underStripBar]
  have habs : ∀ {e v : ℝ}, |e| = 1 → v ∈ Icc (-1 : ℝ) 1 → |e * v| ≤ 1 := fun he hv => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hv
  have hper : ∀ {a : Fin n → ℝ × ℝ → M}, IsBandFamily I a → ∀ k s u (m : ℤ),
      a k (s + m, u) = a k (s, u) := fun {a} ha k s u m => by
    have h : Function.Periodic (fun s => a k (s, u)) 1 := fun s => ha.2.1 k s u
    simpa only [mul_one] using h.int_mul m s
  constructor
  · rintro ⟨φ, i, j, h, hb', hc⟩
    obtain ⟨t₁, c₁, e₁, t₂, c₂, e₂, h⟩ := (isCrossing_iff o b φ i j).1 h
    refine ⟨φ, i, j, t₁, c₁, e₁, t₂, c₂, e₂, h, hb', fun x hx s hs => ?_, fun y hy s hs => ?_,
      fun k s u hu => (hc k s u hu).1⟩
    · rw [← hover]
      exact (hc _ _ _ (habs h.sign₁ hs)).2 _ (overStrip_mem_standardBall ⟨hx, hs⟩)
        (h.upper x hx s hs)
    · rw [← hunder]
      exact (hc _ _ _ (habs h.sign₂ hs)).2 _ (underStrip_mem_standardBall ⟨hy, hs⟩)
        (h.lower y hy s hs)
  · rintro ⟨φ, i, j, t₁, c₁, e₁, t₂, c₂, e₂, h, hc⟩
    refine ⟨φ, i, j, (isCrossing_iff o b φ i j).2 ⟨_, _, _, _, _, _, h⟩, hc.bands,
      fun k s u hu => ⟨hc.off k s u hu, fun p hp hbp => ?_⟩⟩
    obtain ⟨rfl, x, hx, v, hv, m, rfl, rfl⟩ | ⟨rfl, y, hy, v, hv, m, rfl, rfl⟩ :=
      h.exists_of_mem_ball hu ⟨p, hp, hbp.symm⟩
    · rw [hper h.bands, h.upper x hx v hv] at hbp
      rw [hper hc.bands, hc.upper x hx v hv, ← hover,
        h.ball.2.2 (overStrip_mem_standardBall ⟨hx, hv⟩) hp hbp]
    · rw [hper h.bands, h.lower y hy v hv] at hbp
      rw [hper hc.bands, hc.lower y hy v hv, ← hunder,
        h.ball.2.2 (underStrip_mem_standardBall ⟨hy, hv⟩) hp hbp]

end Published2.Links.FramedCrossing
