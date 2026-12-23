/-
Framed points of curves in three-space.
-/
import Canon.Homfly.BallSkein

/-!
# Framed points of curves

## Main results

* `Published2.SkeinPicture.framedPointsOn_comp_mul_add`: the framed points do not depend on the
  parametrisation.
* `Published2.SkeinPicture.framedPointsOn_comp`: the framed points of an image curve.
* `Published2.SkeinPicture.framedPointsOn_subset`: comparison at one point.
* `Published2.SkeinPicture.linearIndependent_vertical`: curves that carry the vertical framing.
-/

open Set
open scoped Topology ContDiff

namespace Published2.SkeinPicture

/-- Framed points do not depend on the parametrisation. -/
theorem framedPointsOn_comp_mul_add (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} (hc : 0 < c)
    (d : ℝ) (s : Set ℝ) :
    Homfly.framedPointsOn (fun t => γ (c * t + d)) (fun t => f (c * t + d)) s =
      Homfly.framedPointsOn γ f ((fun t => c * t + d) '' s) := by
  have hd (t : ℝ) : deriv (fun t => γ (c * t + d)) t = c • deriv γ (c * t + d) := by
    rw [← deriv_comp_add_const, ← deriv_comp_mul_left]
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    refine ⟨c * t + d, ⟨t, ht, rfl⟩, a * c, e, b * c, mul_pos ha hc, he, ?_⟩
    rw [hd, smul_smul, smul_smul]
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, e, b, ha, he, rfl⟩
    refine ⟨t, ht, a / c, e, b / c, div_pos ha hc, he, ?_⟩
    rw [hd, smul_smul, smul_smul, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne']

/-- The image of the framed points of a curve. -/
theorem framedPointsOn_comp {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Differentiable ℝ φ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    Homfly.framedPointsOn (fun t => φ (γ t)) (fun t => fderiv ℝ φ (γ t) (f t)) s =
      (fun q => (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2)) ''
        Homfly.framedPointsOn γ f s := by
  have hd (t : ℝ) : deriv (fun t => φ (γ t)) t = fderiv ℝ φ (γ t) (deriv γ t) :=
    ((hφ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    refine ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, ?_⟩
    simp [hd]
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    refine ⟨t, ht, a, e, b, ha, he, ?_⟩
    simp [hd]

/-- The framed points of a curve over some of its points. -/
theorem framedPointsOn_inter (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    Homfly.framedPointsOn γ f s ∩ Prod.fst ⁻¹' U = Homfly.framedPointsOn γ f (s ∩ γ ⁻¹' U) := by
  ext q
  constructor
  · rintro ⟨⟨t, ht, a, e, b, ha, he, rfl⟩, hq⟩
    exact ⟨t, ⟨ht, hq⟩, a, e, b, ha, he, rfl⟩
  · rintro ⟨t, ⟨ht, hq⟩, a, e, b, ha, he, rfl⟩
    exact ⟨⟨t, ht, a, e, b, ha, he, rfl⟩, hq⟩

/-- Two curves that run in the same direction near a point and have the same vector there have the
same framed points there. -/
theorem framedPointsOn_subset {γ f γ' f' : ℝ → EuclideanSpace ℝ (Fin 3)} {t t' c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ s in 𝓝 t, γ s = γ' (c * (s - t) + t')) (hf : f t = f' t') {s' : Set ℝ}
    (ht' : t' ∈ s') {q} (hq : q ∈ Homfly.framedPointsOn γ f {t}) :
    q ∈ Homfly.framedPointsOn γ' f' s' := by
  have h0 : γ t = γ' t' := by simpa using h.self_of_nhds
  have hd : deriv γ t = c • deriv γ' t' := by
    rw [Filter.EventuallyEq.deriv_eq h]
    have h1 : (fun s => γ' (c * (s - t) + t')) = fun s => γ' (c * s + (t' - c * t)) := by
      ext1 s
      ring_nf
    rw [h1]
    have := deriv_comp_mul_left c (fun x => γ' (x + (t' - c * t))) t
    rw [this, deriv_comp_add_const]
    ring_nf
  obtain ⟨_, rfl, a, e, b, ha, he, rfl⟩ := hq
  exact ⟨t', ht', a * c, e, b * c, mul_pos ha hc, he, by rw [h0, hf, hd, smul_smul, smul_smul]⟩

/-- A curve along which the first two coordinates together grow is nowhere vertical. -/
theorem linearIndependent_vertical {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    {c d : ℝ} (hc : c ≠ 0) (h : ∀ t, γ t 0 + γ t 1 = c * t + d) (t : ℝ) :
    LinearIndependent ℝ ![deriv γ t, Homfly.vertical] := by
  have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
  have hi (a : Fin 3) : HasDerivAt (fun u => γ u a) (deriv γ t a) t :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have h1 : HasDerivAt (fun u : ℝ => c * u + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  have h2 : deriv γ t 0 + deriv γ t 1 = c :=
    ((hi 0).add (hi 1)).unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have e0 : a * deriv γ t 0 = 0 := by
    simpa [Homfly.vertical] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hab
  have e1 : a * deriv γ t 1 = 0 := by
    simpa [Homfly.vertical] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hab
  have e2 : a * deriv γ t 2 + b = 0 := by
    simpa [Homfly.vertical] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hab
  have ha : a = 0 := by
    have : a * c = 0 := by rw [← h2, mul_add, e0, e1, add_zero]
    exact (mul_eq_zero.1 this).resolve_right hc
  exact ⟨ha, by simpa [ha] using e2⟩

end Published2.SkeinPicture
