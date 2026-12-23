/-
Lemmas only: two classes of triangles at waves in bands differ by a disc and periodic classes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.BandAdjust
import Canon.Lemmas.FloerAnalysis.CLS.Domain

/-!
# Differences of classes at waves

Let the second and third family be two waves in bands.  Two classes of triangles with the same
first two vertices differ, after a periodic class of the bands is added to one of them, by a class
of discs of the first and third family between their last vertices; two with the same last two
vertices by one of the first and second family between their first vertices.  Outside the strips of
the waves the domain of the disc is the difference of the domains.

## Main results

* `FloerTheory.BorderedUniqueness.exists_band_difference_second`,
  `FloerTheory.BorderedUniqueness.exists_band_difference_third`: the discs.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace FloerAnalysis
open Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ} {τ : ℝ}
  {a b c : Fin d → Circle → S} {σ : Equiv.Perm (Fin d)}
  {x x' y z z' : SymmetricProductSpace S d}
  (hG : IsBandFamily K G) (hτ : τ ∈ Ioc (0 : ℝ) 1) (hv : |v.1| + |v.2| < τ)
  (hv' : |v'.1| + |v'.2| < τ) (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) (hbG : b = bandCurve G v ∘ σ)
  (hcG : c = bandCurve G v' ∘ σ) (hy : y ∈ torus (range ∘ b) ∩ torus (range ∘ c))

include hG hτ hv hv' ha hb hc hab hbc hac hbG hcG hy

/-- **The disc at the third vertex.** -/
theorem exists_band_difference_second (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hz' : z' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z'}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (hf : HS.IsTriangleMultiplicities a b c ψ f) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) z z') (g P : S → ℤ)
      (n : Fin d → ℤ), IsDomain (range ∘ a) (range ∘ c) φ g ∧
      IsMaslovIndex (range ∘ a) (range ∘ c) φ (μ - μ₀) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = g p + (P p + f₀ p)) ∧
      (∀ p, p ∉ circleSet b → p ∉ circleSet c →
        (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0) ∧
      (∀ u ∈ offCurves (range ∘ b) (range ∘ c),
        ∀ u' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) u, P u' = P u) ∧
      (∀ k t, b k (Circle.exp t) ∉ circleSet c → HasJump P (b k) t (n k)) ∧
      ∀ k t, c k (Circle.exp t) ∉ circleSet b → HasJump P (c k) t (-n k) := by
  have hba : Crosses b a := Isotopy.crosses_swap hab
  choose t hta htc using HS.exists_angle_notMem_two ha hb hc hba hbc
  choose j₀ hj₀ using fun k => HS.exists_hasJump_second ha hb hc hf₀ (hta k) (htc k)
  choose j hj using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  obtain ⟨ψ₁, P, hμ₁, hf₁, hout, hPk, hPb, hPc⟩ := exists_adjusted_class hG hτ hv hv' ha hb hc hab hbc
    hac σ hbG hcG hy.1 hy.2 hμ₀ hf₀ fun k => j k - j₀ k
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac hx.1 hx.2 hy.1
    hy.2 hz.1 hz.2 hz'.1 hz'.2 hμ₁ hμ hf₁ hf fun k => ⟨t k, j k, hta k, htc k, hj k, by
      simpa only [sub_add_cancel] using (hPb k (t k) (htc k)).add (hj₀ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, g, P, fun k => j k - j₀ k, hg, hφ, fun p h₁ h₂ h₃ => ?_, fun p h₂ h₃ hp => ?_,
    hPk, fun k s hs => hPb k s fun l h => hs (mem_iUnion.2 ⟨l, h⟩),
    fun k s hs => hPc k s fun l h => hs (mem_iUnion.2 ⟨l, h⟩)⟩
  · have h := (hg p (fun h' => h'.elim h₁ h₃) _).1 (hmult p (fun k h' => h₁ (mem_iUnion.2 ⟨k, h'⟩))
      (fun k h' => h₂ (mem_iUnion.2 ⟨k, h'⟩)) fun k h' => h₃ (mem_iUnion.2 ⟨k, h'⟩))
    simp only [Pi.add_apply] at h
    omega
  · exact hout p (fun k h' => h₂ (mem_iUnion.2 ⟨k, h'⟩)) (fun k h' => h₃ (mem_iUnion.2 ⟨k, h'⟩)) hp

/-- **The disc at the first vertex.** -/
theorem exists_band_difference_third (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hx' : x' ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y z}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (hf : HS.IsTriangleMultiplicities a b c ψ f) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') (g P : S → ℤ)
      (n : Fin d → ℤ), IsDomain (range ∘ a) (range ∘ b) φ g ∧
      IsMaslovIndex (range ∘ a) (range ∘ b) φ (μ - μ₀) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = g p + (P p + f₀ p)) ∧
      (∀ p, p ∉ circleSet b → p ∉ circleSet c →
        (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0) ∧
      (∀ u ∈ offCurves (range ∘ b) (range ∘ c),
        ∀ u' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) u, P u' = P u) ∧
      (∀ k t, b k (Circle.exp t) ∉ circleSet c → HasJump P (b k) t (n k)) ∧
      ∀ k t, c k (Circle.exp t) ∉ circleSet b → HasJump P (c k) t (-n k) := by
  have hca : Crosses c a := Isotopy.crosses_swap hac
  have hcb : Crosses c b := Isotopy.crosses_swap hbc
  choose t hta htb using HS.exists_angle_notMem_two ha hc hb hca hcb
  choose j₀ hj₀ using fun k => HS.exists_hasJump_third ha hb hc hf₀ (hta k) (htb k)
  choose j hj using fun k => HS.exists_hasJump_third ha hb hc hf (hta k) (htb k)
  obtain ⟨ψ₁, P, hμ₁, hf₁, hout, hPk, hPb, hPc⟩ := exists_adjusted_class hG hτ hv hv' ha hb hc hab hbc
    hac σ hbG hcG hy.1 hy.2 hμ₀ hf₀ fun k => j₀ k - j k
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_third ha hb hc hab hbc hac hx.1 hx.2 hx'.1
    hx'.2 hy.1 hy.2 hz.1 hz.2 hμ₁ hμ hf₁ hf fun k => ⟨t k, j k, hta k, htb k, hj k, by
      simpa only [neg_sub, sub_add_cancel] using (hPc k (t k) (htb k)).add (hj₀ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, g, P, fun k => j₀ k - j k, hg, hφ, fun p h₁ h₂ h₃ => ?_, fun p h₂ h₃ hp => ?_,
    hPk, fun k s hs => hPb k s fun l h => hs (mem_iUnion.2 ⟨l, h⟩),
    fun k s hs => hPc k s fun l h => hs (mem_iUnion.2 ⟨l, h⟩)⟩
  · have h := (hg p (fun h' => h'.elim h₁ h₂) _).1 (hmult p (fun k h' => h₁ (mem_iUnion.2 ⟨k, h'⟩))
      (fun k h' => h₂ (mem_iUnion.2 ⟨k, h'⟩)) fun k h' => h₃ (mem_iUnion.2 ⟨k, h'⟩))
    simp only [Pi.add_apply] at h
    omega
  · exact hout p (fun k h' => h₂ (mem_iUnion.2 ⟨k, h'⟩)) (fun k h' => h₃ (mem_iUnion.2 ⟨k, h'⟩)) hp

end FloerTheory.BorderedUniqueness

end
