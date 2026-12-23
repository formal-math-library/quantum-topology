import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Lemmas.Hyperbolic.SiteCells.Horoballs
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Published2.KleinianCusps

/-!
# The horoballs at the ideal points of a symmetric system of sites

A symmetric system of sites has a ball at each of its null sites.  Let a group of isometries of the
upper half-space act through the symmetries of the sites, and let the null sites be at its cusps,
one at each.  Then these balls are an official family of disjoint horoballs at the cusps of the
group.

## Main results

* `Published3.Links.HoroballFamily.exists_horoballVector_eq`: null vectors are vectors of horoballs.
* `Published3.Links.HoroballFamily.isHoroballFamily_ball`: the balls are a family of horoballs.
-/

open Complex ComplexConjugate Hyperbolic Hyperbolic.SiteCells
open scoped MatrixGroups

namespace Published3.Links.HoroballFamily

/-- Every nonzero null vector of the closed cone is the vector of a horoball. -/
theorem exists_horoballVector_eq {v : Space} (hv : v ∈ causal) (h0 : v ≠ 0) (hq : quad v = 0) :
    ∃ g : SL(2, ℂ), horoballVector g = v := by
  obtain ⟨x, y, w⟩ := v
  obtain ⟨hx, hy, -⟩ : 0 ≤ x ∧ 0 ≤ y ∧ _ := hv
  have hq : x * y = normSq w := sub_eq_zero.1 hq
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, eq_comm, normSq_eq_zero] at hq
    have hy0 : y ≠ 0 := fun h => h0 (by simp [h, hq])
    have hs : (√y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero hy).2 hy0
    refine ⟨⟨!![0, -(√y : ℂ)⁻¹; √y, 0], by simp [Matrix.det_fin_two, hs]⟩,
      (horoballVector_eq _).trans ?_⟩
    simp [hq, hy]
  · have hs : (√x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
    refine ⟨⟨!![(√x : ℂ), 0; conj w / √x, (√x : ℂ)⁻¹], by simp [Matrix.det_fin_two, hs]⟩,
      (horoballVector_eq _).trans ?_⟩
    have hy' : normSq w / x = y := by rw [← hq, mul_div_cancel_left₀ _ hx.ne']
    simp [hx.le, hy', hs, mul_div_cancel₀]

/-- A multiple of a null vector has the same point at infinity. -/
theorem nullPoint_smul {c : ℝ} (hc : c ≠ 0) (v : Space) : nullPoint (c • v) = nullPoint v := by
  obtain ⟨x, y, w⟩ := v
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  change (if c * y = 0 then _ else ((((c • w : ℂ) / ((c * y : ℝ) : ℂ)) : ℂ) : OnePoint ℂ)) =
    if y = 0 then _ else _
  simp only [mul_eq_zero, hc, false_or, real_smul, ofReal_mul, mul_div_mul_left _ _ hc']

variable {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι} (ρ : S.Action G)

/-- The ball at a null site is a horoball about the point of the site at infinity. -/
theorem isHoroball_ball (a : ρ.idealSites) :
    Published2.Horoball.IsHoroball (nullPoint (S.site a.1))
      {p | (⟨ofPoint p, ofPoint_mem_future p, quad_ofPoint p⟩ : ρ.Point) ∈
        ρ.ballSystem.ball a} := by
  have h := ρ.height_pos
  obtain ⟨g, hg⟩ := exists_horoballVector_eq
    (smul_mem_causal (inv_pos.2 h).le (S.site_mem a.1)) (smul_ne_zero (inv_pos.2 h).ne'
      (S.site_ne a.1)) (by rw [quad_smul, show quad (S.site a.1) = 0 from a.2, mul_zero])
  refine ⟨g, ?_, Set.ext fun p => ?_⟩
  · rw [← nullPoint_horoballVector, hg, nullPoint_smul (inv_ne_zero h.ne')]
  · rw [← polar_horoballVector_lt_iff, hg, map_smul, LinearMap.smul_apply, smul_eq_mul,
      inv_mul_lt_one₀ h]
    rfl

/-- **The balls are horoballs at the cusps.**  Let the group `Γ` of isometries act through the
symmetries of the sites, and let the points of the null sites be the cusps of `Γ`, one site at each.
Then the balls at the null sites, as sets of points of the upper half-space, are a family of
disjoint horoballs at the cusps of `Γ`. -/
theorem isHoroballFamily_ball {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ γ ∈ Γ, ∃ g, ∀ p, ρ.rep g (ofPoint p) = ofPoint (γ p))
    (e : ρ.idealSites ≃ {p : OnePoint ℂ // IsParabolicFixedPoint Γ p})
    (he : ∀ a, (e a : OnePoint ℂ) = nullPoint (S.site a.1)) :
    Published2.KleinianCusps.IsHoroballFamily Γ fun q =>
      {p | (⟨ofPoint p, ofPoint_mem_future p, quad_ofPoint p⟩ : ρ.Point) ∈
        ρ.ballSystem.ball (e.symm q)} where
  isHoroball q := by
    have h := isHoroball_ball ρ (e.symm q)
    rwa [← he, e.apply_symm_apply] at h
  image_eq := by
    intro γ p q hγ hpq
    obtain ⟨g, hg⟩ := hΓ _ hγ
    have key (a : ρ.idealSites) : moebius γ '' {p | (⟨ofPoint p, ofPoint_mem_future p,
        quad_ofPoint p⟩ : ρ.Point) ∈ ρ.ballSystem.ball a} = {p | (⟨ofPoint p, ofPoint_mem_future p,
        quad_ofPoint p⟩ : ρ.Point) ∈ ρ.ballSystem.ball (g • a)} := by
      ext p
      obtain ⟨q, rfl⟩ := (moebius γ).surjective p
      rw [(moebius γ).injective.mem_set_image]
      refine ((iff_of_eq (congrArg (· ∈ ρ.ballSystem.ball (g • a)) ?_)).trans
        (ρ.ballSystem.smul_mem_ball g a ⟨ofPoint q, ofPoint_mem_future q, quad_ofPoint q⟩)).symm
      exact Sites.Action.Point.vec_injective (hg q).symm
    obtain ⟨A, hA, hA'⟩ := isHoroball_ball ρ (e.symm p)
    obtain ⟨B, hB, hB'⟩ := isHoroball_ball ρ (g • e.symm p)
    have hAB : horoball B = horoball (γ * A) := by
      rw [← hB', ← key, hA', moebius_image_horoball]
    have hpq' : g • e.symm p = e.symm q := by
      refine e.injective (Subtype.ext ?_)
      rw [he, ← hB, moebiusAtInfinity_infty_eq_of_horoball_eq hAB, moebiusAtInfinity_mul, hA, ← he,
        e.apply_symm_apply, e.apply_symm_apply, hpq]
    rw [key, hpq']
  disjoint p q hpq := Set.disjoint_left.2 fun x hp hq =>
    hpq (e.symm.injective (ρ.ballSystem.eq_of_mem hp hq))

end Published3.Links.HoroballFamily
