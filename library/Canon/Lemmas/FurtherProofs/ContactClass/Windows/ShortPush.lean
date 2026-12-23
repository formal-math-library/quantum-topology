/-
Circles pushed off themselves for a short time until they are transverse to given curves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Sutured.DiagramOfField.TransverseOff

/-!
# Short pushes

Disjoint circles on a surface are made transverse to given smooth curves by an isotopy that fixes a
closed set, at arbitrarily small times.  The curves may be constant: then the circles are moved off
points.

## Main results

* `FurtherProofs.ContactClass.exists_ambientIsotopy_transverse`: the isotopy.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S}

/-- **Transverse in a short time.**  An isotopy fixing `K` makes disjoint circles off `K`
transverse to given curves, which may be points, at arbitrarily small times. -/
theorem exists_ambientIsotopy_transverse (hK : IsClosed K) {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcK : ∀ k, Disjoint (range (c k)) K) {ι : Type*} [Finite ι] {b : ι → Circle → S}
    (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) K, ∀ ε > (0 : ℝ), ∃ τ ∈ Icc (0 : ℝ) ε, ∀ k j s t,
      b j s = A.map τ (c k t) → (conj (velocity (b j) s) * velocity (A.map τ ∘ c k) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hcd
  set γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ) with hγ
  have hrange : ∀ k, range (γ k) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hG0, hGK, hGsame⟩ := Isotopy.exists_isBand (γ := γ)
    (fun k => (hc k).contMDiff.comp contMDiff_circleExp)
    (fun k θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _)
    (fun k s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by
      show Disjoint (range (γ i)) (range (γ j))
      rw [hrange, hrange]
      exact hcd hij)
    hK (fun k => by rw [hrange]; exact hcK k)
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (2 - 16 * y ^ 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨Φ, hΦ⟩ := Sutured.exists_bandPush hG hGsame (f := fun _ q => 1 / 8 * χ q.2)
    (fun _ => contDiff_const.mul (hχ.comp contDiff_snd)) (fun _ _ _ => rfl)
    (r := 1 / 2) (by norm_num) fun _ q hq => by
      have hq2 : 1 / 4 ≤ q.2 ^ 2 := by
        rw [← sq_abs]; nlinarith
      simp [χ, Real.smoothTransition.zero_of_nonpos (show 2 - 16 * q.2 ^ 2 ≤ 0 by linarith)]
  have hfix : K ⊆ (⋃ i, G i '' ((Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∩
      closure {q : ℝ × ℝ | 1 / 8 * χ q.2 ≠ 0}))ᶜ := fun x hxK hx => by
    obtain ⟨i, p, ⟨⟨-, hp⟩, -⟩, rfl⟩ := mem_iUnion.1 hx
    exact hGK i p ((abs_le.2 hp).trans_lt (by norm_num)) hxK
  refine ⟨Φ.restrict hfix, fun ε hε => ?_⟩
  -- a short time to a height of transverse translates
  have hae := eventually_all.2 fun k => eventually_all.2 fun j =>
    (hG k).ae_transverse_graph_add (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
      ((hb j).comp contMDiff_circleExp)
  have hm : 0 < min ε 1 / 8 := by positivity
  obtain ⟨h, hh, hgood⟩ : (Ioo (0 : ℝ) (min ε 1 / 8) ∩ {h : ℝ | ∀ k j, ∀ t θ, |(0 : ℝ) + h| < 1 →
      (b j ∘ Circle.exp) t = G k (θ, 0 + h) →
        signedArea (curveVelocity (b j ∘ Circle.exp) t)
          (curveVelocity (fun u => G k (u, 0 + h)) θ) ≠ 0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    erw [measure_inter_conull (ae_iff.1 hae)]
    simp [Real.volume_Ioo, hm]
  have hh1 : h < 1 / 8 := hh.2.trans_le (by have := min_le_right ε 1; linarith)
  refine ⟨8 * h, ⟨by linarith [hh.1], by linarith [hh.2, min_le_left ε 1]⟩, fun k j s t hst => ?_⟩
  set e := Φ.map (8 * h)
  change b j s = e (c k t) at hst
  change (conj (velocity (b j) s) * velocity (⇑e ∘ c k) t).im ≠ 0
  have habs : |h| < 1 := abs_lt.2 ⟨by linarith [hh.1], by linarith⟩
  have hmove : ∀ θ, e (c k (Circle.exp θ)) = G k (θ, h) := fun θ => by
    rw [← show G k (θ, 0) = c k (Circle.exp θ) from hG0 k θ,
      hΦ k θ 0 (1 / 8) (fun u hu => ?_) _ ⟨by linarith [hh.1], by linarith⟩]
    · ring_nf
    · have hu2 : (0 + u * (1 / 8)) ^ 2 ≤ 1 / 16 := by nlinarith [hu.1, hu.2]
      refine ⟨abs_lt_of_sq_lt_sq (by linarith) zero_le_one, ?_⟩
      simp only [χ, Real.smoothTransition.one_of_one_le
        (show 1 ≤ 2 - 16 * (0 + u * (1 / 8)) ^ 2 by linarith), mul_one]
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (⇑e ∘ c k) :=
    (hc k).diffeomorph_comp e
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective s
  have h1 := hgood k j τ θ (by rwa [zero_add]) (by
    rw [zero_add, comp_apply, hst]; exact hmove θ)
  rw [← RegionIndex.curveVelocity_comp_exp
      (((hb j).comp contMDiff_circleExp).of_le (by simp)) τ,
    ← RegionIndex.curveVelocity_comp_exp
      ((hemb.contMDiff.comp contMDiff_circleExp).of_le (by simp)) θ]
  rw [show (fun u => (⇑e ∘ c k) (Circle.exp u)) = fun u => G k (u, h) from funext hmove]
  simpa [signedArea, Complex.mul_im, sub_eq_add_neg, add_comm, comp_def] using h1

end FurtherProofs.ContactClass

end
