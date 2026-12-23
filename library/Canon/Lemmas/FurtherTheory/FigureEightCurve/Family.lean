/-
Riley's representations over the elliptic curve of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Charts
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Longitude

/-!
# The family of representations of the figure-eight knot

Over a point `(x, w)` near `x = 1` the representation with meridian eigenvalue `-√x` that
`Knot.FigureEightSurface.pointRep` gives at `(-√x, w)` has the longitude eigenvalue `L (x, w)`.

## Main results

* `FurtherTheory.FigureEightCurve.complete`: the point of the complete structure.
* `FurtherTheory.FigureEightCurve.exists_family`: the family near it.
* `FurtherTheory.FigureEightCurve.aPolynomial_eq_zero`: the equation between the two eigenvalues.
* `FurtherTheory.FigureEightCurve.exists_aPolynomial`: the curve lies over the A-polynomial.
-/

noncomputable section

open Set Topology Filter Matrix
open scoped Manifold OnePoint MatrixGroups

namespace FurtherTheory.FigureEightCurve

open Knot FigureEightPresentation Canon.Models.RiemannSphereOnePoint

/-- The square root with the value `-1` at `1`. -/
def root (x : ℂ) : ℂ := -x ^ (1 / 2 : ℂ)

/-- It is one. -/
theorem root_sq (x : ℂ) : root x ^ 2 = x := by
  rw [root, neg_sq, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
    Complex.cpow_nat_inv_pow _ two_ne_zero]

/-- Its value at `1`. -/
theorem root_one : root 1 = -1 := by rw [root, Complex.one_cpow]

/-- It does not vanish. -/
theorem root_ne_zero {x : ℂ} (h : x ≠ 0) : root x ≠ 0 := fun h0 => h (by
  rw [← root_sq x, h0, zero_pow two_ne_zero])

/-- The point of the genus `3` curve over a point. -/
def lift (c : ℂ × ℂ) : ℂ × ℂ := (root c.1, c.2)

/-- It lies on that curve. -/
theorem lift_sq {c : ℂ × ℂ} (h : c.2 ^ 2 = poly c.1) :
    (lift c).2 ^ 2 = FigureEightSurface.poly (lift c).1 := by
  have e : (lift c).1 ^ 4 = c.1 ^ 2 := by
    rw [lift, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, root_sq]
  rw [FigureEightSurface.poly, e, show (lift c).1 ^ 2 = c.1 from root_sq _]
  exact h

/-- The longitude has the same eigenvalue there. -/
theorem longitudeValue_lift (c : ℂ × ℂ) :
    FigureEightSurface.longitudeValue (lift c) = longitudeValue c := by
  have e : (lift c).1 ^ 4 = c.1 ^ 2 := by
    rw [lift, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, root_sq]
  rw [FigureEightSurface.longitudeValue, longitudeValue, e, show (lift c).1 ^ 2 = c.1 from root_sq _]
  rfl

/-- The square of `i √3` is the value of the polynomial at `1`. -/
theorem sq_sqrtNegThree : FigureEightSurface.sqrtNegThree ^ 2 = poly 1 := by
  rw [FigureEightSurface.sq_sqrtNegThree, FigureEightSurface.poly, poly]
  norm_num

/-- The point of the complete structure. -/
def complete : Surface := point (1, FigureEightSurface.sqrtNegThree) sq_sqrtNegThree

/-- It lies over that of the genus `3` curve. -/
theorem lift_affine_complete :
    lift (affine complete) = FigureEightSurface.affine FigureEightSurface.complete := by
  rw [complete, affine_point, FigureEightSurface.complete, FigureEightSurface.affine_point, lift,
    root_one]

/-- The affine coordinates of a finite point satisfy the equation. -/
theorem affine_sq {p : Surface} (h : proj p ≠ ∞) : (affine p).2 ^ 2 = poly (affine p).1 := by
  obtain ⟨c, hc, rfl⟩ := exists_point h
  rw [affine_point]
  exact hc

open Classical in
/-- The point of the genus `3` surface over a finite point. -/
def cover (p : Surface) : FigureEightSurface.Surface :=
  if h : (affine p).2 ^ 2 = poly (affine p).1 then
    FigureEightSurface.point (lift (affine p)) (lift_sq h) else FigureEightSurface.complete

/-- It is that point. -/
theorem cover_eq {p : Surface} (h : proj p ≠ ∞) :
    cover p = FigureEightSurface.point (lift (affine p)) (lift_sq (affine_sq h)) :=
  dif_pos (affine_sq h)

/-- The complete structures correspond. -/
theorem cover_complete : cover complete = FigureEightSurface.complete := by
  rw [cover_eq (p := complete) (OnePoint.coe_ne_infty _)]
  refine FigureEightSurface.point_congr ?_ _
  rw [complete, affine_point, lift, root_one]

/-- The points where the map to the genus `3` surface is continuous. -/
def domain : Set Surface := {p | proj p ≠ ∞} ∩ affine ⁻¹' {c | c.1 ∈ Complex.slitPlane}

/-- They are an open set. -/
theorem isOpen_domain : IsOpen domain :=
  continuousOn_affine.isOpen_inter_preimage isOpen_finite
    (Complex.isOpen_slitPlane.preimage continuous_fst)

/-- The complete structure is one of them. -/
theorem complete_mem_domain : complete ∈ domain :=
  ⟨OnePoint.coe_ne_infty _, by simp [complete]⟩

/-- The map to the genus `3` surface is continuous there. -/
theorem continuousOn_cover : ContinuousOn cover domain := by
  refine (IsInducing.subtypeVal (t := FigureEightSurface.carrier)).continuousOn_iff.2 ?_
  have h1 : ContinuousOn (fun p => lift (affine p)) domain := by
    have h2 : ContinuousOn affine domain := continuousOn_affine.mono inter_subset_left
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn h2)
    exact ((continuous_fst.comp_continuousOn h2).cpow_const fun p hp => hp.2).neg
  exact (FigureEightSurface.continuous_emb.comp_continuousOn h1).congr fun p hp =>
    congrArg Subtype.val (cover_eq hp.1)

/-- At the complete structure the longitude has the eigenvalue `-1`. -/
theorem longitude_complete : longitude complete = -1 := by
  rw [complete, longitude_point, longitudeValue, longitudePoly]
  norm_num

/-- The family near the point of the complete structure. -/
theorem exists_family :
    ∃ (y : figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup figureEight.toSphere.complement y)
      (ρ : Surface → (FundamentalGroup figureEight.toSphere.complement y →* SL(2, ℂ))),
      IsPeripheralPair figureEight.toSphere μ ℓ ∧
        (∀ γ, ∀ᶠ p in 𝓝 complete, ContinuousAt (fun q => ρ q γ) p) ∧
        FockGoncharov.IsDiscreteFaithful
          ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ complete)) ∧
        (ρ complete μ) 0 0 = -1 ∧ (ρ complete ℓ) 0 0 = -1 ∧
        ∀ᶠ p in 𝓝 complete, (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧
          (ρ p ℓ) 0 0 = longitude p ∧ (ρ p μ) 0 0 ^ 2 = meridianSq p := by
  obtain ⟨y, μ, ℓ, hp, -, ρ, hcont, hdf, hev⟩ := FigureEightSurface.exists_family
  have hc : ∀ᶠ p in 𝓝 complete, p ∈ domain ∧ ContinuousAt cover p := by
    filter_upwards [isOpen_domain.mem_nhds complete_mem_domain] with p hp
    exact ⟨hp, continuousOn_cover.continuousAt (isOpen_domain.mem_nhds hp)⟩
  have ht : Tendsto cover (𝓝 complete) (𝓝 FigureEightSurface.complete) := by
    have := hc.self_of_nhds.2.tendsto
    rwa [cover_complete] at this
  have hev' : ∀ᶠ p in 𝓝 complete, (ρ (cover p) ℓ) 1 0 = 0 ∧ (ρ (cover p) μ) 1 0 = 0 ∧
      (ρ (cover p) ℓ) 0 0 = longitude p ∧ (ρ (cover p) μ) 0 0 ^ 2 = meridianSq p := by
    filter_upwards [ht.eventually hev, hc] with p ⟨h1, h2, h3, h4⟩ ⟨h5, _⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [h3, cover_eq h5.1, FigureEightSurface.longitude_point, longitudeValue_lift]
      exact (longitude_eq (k := false) h5.1).symm
    · rw [h4, cover_eq h5.1, FigureEightSurface.meridian_point]
      refine (root_sq _).trans ?_
      obtain ⟨c, hc, rfl⟩ := exists_point h5.1
      rw [affine_point, meridianSq_point]
  refine ⟨y, μ, ℓ, fun p => ρ (cover p), hp, fun γ => ?_, ?_, ?_, ?_, hev'⟩
  · filter_upwards [ht.eventually (hcont γ), hc] with p h1 h2
    exact ContinuousAt.comp (g := fun q => ρ q γ) h1 h2.2
  · show FockGoncharov.IsDiscreteFaithful (MonoidHom.comp _ (ρ (cover complete)))
    rw [cover_complete]
    exact hdf
  · exact (ht.eventually hev).self_of_nhds.2.2.2.trans (congrArg _ cover_complete)
  · exact hev'.self_of_nhds.2.2.1.trans longitude_complete

/-- The square of the meridian eigenvalue is `1` at no other point near it. -/
theorem eventually_meridianSq_ne : ∀ᶠ p in 𝓝[≠] complete, meridianSq p ≠ 1 := by
  have hr := (neg_sq FigureEightSurface.sqrtNegThree).trans sq_sqrtNegThree
  set q : Surface := point (1, -FigureEightSurface.sqrtNegThree) hr
  have hq : q ≠ complete := fun h => by
    have h1 := congrArg (fun r => (affine r).2) h
    simp only [q, complete, affine_point] at h1
    have h2 : (2 : ℂ) * FigureEightSurface.sqrtNegThree = 0 := by linear_combination -h1
    have h3 : FigureEightSurface.sqrtNegThree ^ 2 = 0 := by
      rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_pow two_ne_zero]
    rw [sq_sqrtNegThree, poly] at h3
    norm_num at h3
  rw [eventually_nhdsWithin_iff]
  filter_upwards [isOpen_domain.mem_nhds complete_mem_domain, isOpen_ne.mem_nhds hq.symm] with
    p hp hpq hne h
  obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_point hp.1
  rw [meridianSq_point] at h
  simp only at h
  subst h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans sq_sqrtNegThree.symm) with e | e
  · exact hne (point_congr (c := (1, b)) (c' := (1, FigureEightSurface.sqrtNegThree))
      (Prod.ext rfl e) hc)
  · exact hpq (point_congr (c := (1, b)) (c' := (1, -FigureEightSurface.sqrtNegThree))
      (Prod.ext rfl e) hc)

/-- The pairs of the curve lie on the factor of the A-polynomial other than `l - 1`, an equation in
the square of the meridian. -/
theorem aPolynomial_eq_zero {p : Surface} (hp : proj p ≠ ∞) (h0 : meridianSq p ≠ 0) :
    meridianSq p ^ 2 + longitude p * (-1 + meridianSq p + 2 * meridianSq p ^ 2 + meridianSq p ^ 3 -
      meridianSq p ^ 4) + longitude p ^ 2 * meridianSq p ^ 2 = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_point hp
  rw [meridianSq_point] at h0 ⊢
  rw [longitude_point, longitudeValue, longitudePoly]
  rw [poly] at hc
  field_simp
  linear_combination (c.1 ^ 2 - 1) ^ 2 * hc

/-- The points over `0` and `∞` are finitely many. -/
theorem eventually_finite_ne_zero : ∀ᶠ p : Surface in cofinite, proj p ≠ ∞ ∧ meridianSq p ≠ 0 := by
  have h1 : (1 : ℂ) ^ 2 = poly 0 := by norm_num [poly]
  have h2 : (-1 : ℂ) ^ 2 = poly 0 := by norm_num [poly]
  set S : Set Surface := {point (0, 1) h1, point (0, -1) h2}
  have hS : ∀ p : Surface, proj p ≠ ∞ → meridianSq p = 0 → p ∈ S := fun p hp h0 => by
    obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_point hp
    rw [meridianSq_point] at h0
    simp only at h0
    subst h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans h1.symm) with e | e
    · exact Or.inl (point_congr (c := (0, b)) (c' := (0, 1)) (Prod.ext rfl e) hc)
    · exact Or.inr (point_congr (c := (0, b)) (c' := (0, -1)) (Prod.ext rfl e) hc)
  refine (S.toFinite.union (S.toFinite.preimage flip.injective.injOn)).subset fun p hp => ?_
  by_cases h : proj p = ∞
  · have e : proj (flip p) = ((0 : ℂ) : OnePoint ℂ) := by rw [proj_flip, h, sphereInv_infty]
    refine Or.inr (hS (flip p) (e ▸ OnePoint.coe_ne_infty _) ?_)
    rw [meridianSq, e]
    rfl
  · exact Or.inl (hS p h (not_not.1 fun h0 => hp ⟨h, h0⟩))

/-- The A-polynomial of the knot vanishes on the curve, off the points over `0` and `∞`. -/
theorem exists_aPolynomial :
    ∃ A, IsAPolynomial figureEight.toSphere A ∧ ∀ᶠ p in cofinite, ∀ m, m ^ 2 = meridianSq p →
      MvPolynomial.aeval ![longitude p, m] A = 0 := by
  refine ⟨_, isAPolynomial_figureEight_toSphere, ?_⟩
  filter_upwards [eventually_finite_ne_zero] with p hp m hm
  have h := aPolynomial_eq_zero hp.1 hp.2
  rw [← hm] at h
  have h' : m ^ 4 * longitude p ^ 2 - (m ^ 8 - m ^ 6 - 2 * m ^ 4 - m ^ 2 + 1) * longitude p +
      m ^ 4 = 0 := by linear_combination h
  simp [h']

end FurtherTheory.FigureEightCurve

end
