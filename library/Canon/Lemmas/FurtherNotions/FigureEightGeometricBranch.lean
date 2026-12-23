/-
The two complex conjugate points of the complete structure of the figure-eight knot.
-/
import Canon.Lemmas.FurtherNotions.FigureEightComplete

/-!
# The geometric branch on the curve of the figure-eight knot

The elliptic curve of the figure-eight knot has two points with `m² = 1`, `ℓ = -1`, namely
`(1, i √3)` and `(1, -i √3)`.  Complex conjugation exchanges them and the discrete faithful
representations over them, so both are points of the complete structure.  They differ in the sign of
the imaginary part of `d log ℓ / d log m`, which is the ratio of the translations of longitude and
meridian in the cusp.

## Main results

* `FurtherNotions.FigureEightGeometricBranch.isDiscreteFaithful_conj`: complex conjugation keeps
  discrete faithful representations.
* `FurtherNotions.FigureEightGeometricBranch.isGeometricCurve`: the curve with the point `(1, -i √3)`.
* `FurtherNotions.FigureEightGeometricBranch.cuspShape`: the value of `dv/du` at both points.
* `FurtherNotions.FigureEightGeometricBranch.exists_determination_pos`: at `(1, i √3)` the sign of the
  volume is reversed.
-/

noncomputable section

open Filter Set TopologicalRecursion Matrix FurtherTheory.FigureEightCurve
open scoped Topology Manifold OnePoint ComplexConjugate MatrixGroups

namespace FurtherNotions.FigureEightGeometricBranch

/-! ### Complex conjugation of representations -/

/-- Complex conjugation of the entries, as an automorphism of `SL(2, ℂ)`. -/
def conjHom : SL(2, ℂ) →* SL(2, ℂ) := SpecialLinearGroup.map (starRingEnd ℂ)

/-- The entries of the conjugate matrix. -/
theorem conjHom_apply (A : SL(2, ℂ)) (i j : Fin 2) : conjHom A i j = conj (A i j) := rfl

/-- Complex conjugation is an involution. -/
theorem conjHom_conjHom (A : SL(2, ℂ)) : conjHom (conjHom A) = A := by
  ext i j
  simp [conjHom_apply]

/-- Complex conjugation is continuous. -/
theorem continuous_conjHom : Continuous conjHom := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  exact Complex.continuous_conj.comp
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

/-- Complex conjugation keeps the centre. -/
theorem center_le_comap :
    Subgroup.center SL(2, ℂ) ≤ (Subgroup.center SL(2, ℂ)).comap conjHom := fun A hA =>
  Subgroup.mem_center_iff.2 fun B => by
    have h := congrArg conjHom (Subgroup.mem_center_iff.1 hA (conjHom B))
    rwa [map_mul, map_mul, conjHom_conjHom] at h

/-- Complex conjugation of `PSL(2, ℂ)`. -/
def conjQuotient :
    SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ) →* SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ) :=
  QuotientGroup.map _ _ conjHom center_le_comap

/-- It is an involution. -/
theorem conjQuotient_conjQuotient (a : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ)) :
    conjQuotient (conjQuotient a) = a := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  exact congrArg _ (conjHom_conjHom A)

/-- It is continuous. -/
theorem continuous_conjQuotient : Continuous conjQuotient :=
  (QuotientGroup.continuous_mk.comp continuous_conjHom).quotient_lift _

/-- The complex conjugate of a representation that is discrete and faithful in `PSL(2, ℂ)` is
discrete and faithful. -/
theorem isDiscreteFaithful_conj {Γ : Type*} [Group Γ] {ρ : Γ →* SL(2, ℂ)}
    (h : FockGoncharov.IsDiscreteFaithful
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ)) :
    FockGoncharov.IsDiscreteFaithful
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (conjHom.comp ρ)) := by
  have hinj : Function.Injective conjQuotient :=
    Function.LeftInverse.injective conjQuotient_conjQuotient
  have e : ∀ g, (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (conjHom.comp ρ) g =
      conjQuotient ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ g) := fun g => rfl
  refine ⟨fun a b hab => h.1 (hinj ((e a).symm.trans (hab.trans (e b)))), ?_⟩
  have := h.2
  have hmem : ∀ a ∈ ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (conjHom.comp ρ)).range,
      conjQuotient a ∈ ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ).range := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g, by rw [e, conjQuotient_conjQuotient]⟩
  exact DiscreteTopology.of_continuous_injective
    ((continuous_conjQuotient.comp continuous_subtype_val).subtype_mk fun a => hmem a a.2)
    fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))

/-! ### Complex conjugation of the curve -/

/-- The polynomial of the curve has real coefficients. -/
theorem poly_conj (s : ℂ) : poly (conj s) = conj (poly s) := by simp [poly, map_ofNat]

/-- So has the eigenvalue of the longitude. -/
theorem longitudeValue_conj (c : ℂ × ℂ) :
    longitudeValue (conj c.1, conj c.2) = conj (longitudeValue c) := by
  simp [longitudeValue, longitudePoly, map_ofNat]

/-- The complex conjugate of a finite point lies on the curve. -/
theorem sq_conj {c : ℂ × ℂ} (h : c.2 ^ 2 = poly c.1) :
    ((conj c.1, conj c.2) : ℂ × ℂ).2 ^ 2 = poly ((conj c.1, conj c.2) : ℂ × ℂ).1 := by
  rw [poly_conj, ← h, map_pow]

open Classical in
/-- The complex conjugate of a finite point. -/
def conjPoint (p : Surface) : Surface :=
  if h : (affine p).2 ^ 2 = poly (affine p).1 then
    point (conj (affine p).1, conj (affine p).2) (sq_conj h) else complete

/-- It has the conjugate coordinates. -/
theorem conjPoint_point {c : ℂ × ℂ} (h : c.2 ^ 2 = poly c.1) :
    conjPoint (point c h) = point (conj c.1, conj c.2) (sq_conj h) := by
  have e : affine (point c h) = c := affine_point c h
  have h' : (affine (point c h)).2 ^ 2 = poly (affine (point c h)).1 := by rwa [e]
  rw [conjPoint, dif_pos h']
  exact point_congr (by rw [e]) _

/-- Complex conjugation is continuous at the finite points. -/
theorem continuousAt_conjPoint {p : Surface} (h : proj p ≠ ∞) : ContinuousAt conjPoint p := by
  refine ContinuousOn.continuousAt ?_ (isOpen_finite.mem_nhds h)
  refine (Topology.IsInducing.subtypeVal (t := carrier)).continuousOn_iff.2 ?_
  have h1 : ContinuousOn (fun q => emb (conj (affine q).1, conj (affine q).2))
      {r : Surface | proj r ≠ ∞} :=
    continuous_emb.comp_continuousOn
      (((Complex.continuous_conj.comp continuous_fst).prodMk
        (Complex.continuous_conj.comp continuous_snd)).comp_continuousOn continuousOn_affine)
  refine h1.congr fun q hq => ?_
  obtain ⟨c, hc, rfl⟩ := exists_point hq
  simp only [affine_point, Function.comp_apply, conjPoint_point]
  rfl

/-- The square of the eigenvalue of the meridian at the conjugate point. -/
theorem meridianSq_conjPoint {p : Surface} (h : proj p ≠ ∞) :
    meridianSq (conjPoint p) = conj (meridianSq p) := by
  obtain ⟨c, hc, rfl⟩ := exists_point h
  rw [conjPoint_point, meridianSq_point, meridianSq_point]

/-- The eigenvalue of the longitude at the conjugate point. -/
theorem longitude_conjPoint {p : Surface} (h : proj p ≠ ∞) :
    longitude (conjPoint p) = conj (longitude p) := by
  obtain ⟨c, hc, rfl⟩ := exists_point h
  rw [conjPoint_point, longitude_point, longitude_point, longitudeValue_conj]

/-- The square of `-i √3` is the value of the polynomial at `1`. -/
theorem sq_neg_sqrtNegThree : (-Knot.FigureEightSurface.sqrtNegThree) ^ 2 = poly 1 :=
  (neg_sq _).trans sq_sqrtNegThree

/-- The other point of the complete structure, `(1, -i √3)`. -/
def completeConj : Surface := point (1, -Knot.FigureEightSurface.sqrtNegThree) sq_neg_sqrtNegThree

/-- It is finite. -/
theorem proj_completeConj : proj completeConj ≠ ∞ := OnePoint.coe_ne_infty _

/-- Complex conjugation exchanges the two points of the complete structure. -/
theorem conjPoint_completeConj : conjPoint completeConj = complete := by
  rw [completeConj, conjPoint_point]
  refine point_congr (Prod.ext (map_one _) ?_) _
  simp [Knot.FigureEightSurface.sqrtNegThree]

/-! ### The other point of the complete structure -/

/-- Complex conjugation leads from the points near the one to those near the other. -/
theorem tendsto_conjPoint : Tendsto conjPoint (𝓝 completeConj) (𝓝 complete) :=
  conjPoint_completeConj ▸ (continuousAt_conjPoint proj_completeConj).tendsto

/-- The points near `(1, -i √3)` are finite. -/
theorem eventually_finite : ∀ᶠ p in 𝓝 completeConj, proj p ≠ ∞ :=
  isOpen_finite.mem_nhds proj_completeConj

/-- The family of the complex conjugate representations. -/
theorem exists_family_conj :
    ∃ (y : Knot.figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup Knot.figureEight.toSphere.complement y)
      (ρ : Surface → (FundamentalGroup Knot.figureEight.toSphere.complement y →* SL(2, ℂ))),
      Knot.IsPeripheralPair Knot.figureEight.toSphere μ ℓ ∧
        (∀ γ, ∀ᶠ p in 𝓝 completeConj, ContinuousAt (fun q => ρ q γ) p) ∧
        FockGoncharov.IsDiscreteFaithful
          ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ completeConj)) ∧
        (ρ completeConj μ) 0 0 = -1 ∧ (ρ completeConj ℓ) 0 0 = -1 ∧
        ∀ᶠ p in 𝓝 completeConj, (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧
          (ρ p ℓ) 0 0 = longitude p ∧ (ρ p μ) 0 0 ^ 2 = meridianSq p := by
  obtain ⟨y, μ, ℓ, ρ, hp, hcont, hdf, hμ, hℓ, hev⟩ := exists_family
  refine ⟨y, μ, ℓ, fun p => conjHom.comp (ρ (conjPoint p)), hp, fun γ => ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [tendsto_conjPoint.eventually (hcont γ), eventually_finite] with p h1 h2
    exact continuous_conjHom.continuousAt.comp
      (ContinuousAt.comp (g := fun q => ρ q γ) h1 (continuousAt_conjPoint h2))
  · simp only [conjPoint_completeConj]
    exact isDiscreteFaithful_conj hdf
  · simp [conjPoint_completeConj, conjHom_apply, hμ]
  · simp [conjPoint_completeConj, conjHom_apply, hℓ]
  · filter_upwards [tendsto_conjPoint.eventually hev, eventually_finite] with p ⟨h1, h2, h3, h4⟩ h5
    simp only [MonoidHom.comp_apply, conjHom_apply, h1, h2, h3, map_zero, ← map_pow, h4,
      longitude_conjPoint h5, meridianSq_conjPoint h5, Complex.conj_conj, true_and]

/-- The conjugate of the conjugate of a finite point is the point. -/
theorem conjPoint_conjPoint {p : Surface} (h : proj p ≠ ∞) : conjPoint (conjPoint p) = p := by
  obtain ⟨c, hc, rfl⟩ := exists_point h
  rw [conjPoint_point, conjPoint_point]
  exact point_congr (by simp) _

/-- The square of the eigenvalue of the meridian is `1` at no other point near `(1, -i √3)`. -/
theorem eventually_meridianSq_ne_conj : ∀ᶠ p in 𝓝[≠] completeConj, meridianSq p ≠ 1 := by
  have h := eventually_meridianSq_ne
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [tendsto_conjPoint.eventually h, eventually_finite] with p h1 h2 hp h3
  refine h1 (fun h4 => hp ?_) (by rw [meridianSq_conjPoint h2, h3, map_one])
  rw [mem_singleton_iff] at h4 ⊢
  rw [← conjPoint_conjPoint h2, h4, ← conjPoint_completeConj,
    conjPoint_conjPoint proj_completeConj]

/-- The curve of the figure-eight knot with the point `(1, -i √3)` is a geometric curve too. -/
theorem isGeometricCurve :
    Knot.IsGeometricCurve Knot.figureEight.toSphere meridianSq longitude completeConj where
  surface := FigureEightComplete.riemannSurface
  compact := inferInstance
  connected := inferInstance
  meromorphic p := ⟨meromorphicNFAt_meridianSq p, meromorphicNFAt_longitude p⟩
  injOn := exists_finite_injOn
  aPolynomial := exists_aPolynomial
  nonconstant := eventually_meridianSq_ne_conj
  deforms_faithful := exists_family_conj

/-! ### The ratio of the differentials -/

/-- At the point `(1, w)` over `m² = 1` the differential of `log ℓ` is `-w` times that of
`log m²`. -/
theorem dlog_longitude {w₀ : ℂ} (h₀ : w₀ ^ 2 = poly 1) :
    dlog longitude (point (1, w₀) h₀) = -w₀ * dlog meridianSq (point (1, w₀) h₀) := by
  set p : Surface := point (1, w₀) h₀ with hp
  have hfin : p ∈ piece false := OnePoint.coe_ne_infty _
  obtain ⟨hs, hw, hev⟩ := analyticAt_coords hfin
  set φ := chartAt ℂ p
  set s : ℂ → ℂ := fun z => (coords false (φ.symm z)).1
  set w : ℂ → ℂ := fun z => (coords false (φ.symm z)).2
  have hφ : φ.symm (φ p) = p := φ.left_inv (mem_chart_source ℂ p)
  have hc : coords false p = (1, w₀) := affine_point _ h₀
  have hs0 : s (φ p) = 1 := by simp only [s, hφ, hc]
  have hw0 : w (φ p) = w₀ := by simp only [w, hφ, hc]
  have hm : meridianSq ∘ φ.symm =ᶠ[𝓝 (φ p)] s := by
    filter_upwards [hev] with z hz
    obtain ⟨c, hc, e⟩ := exists_point (r := φ.symm z) hz
    show meridianSq (φ.symm z) = (affine (φ.symm z)).1
    rw [← e, affine_point, meridianSq_point]
  have hl : longitude ∘ φ.symm =ᶠ[𝓝 (φ p)] fun z => longitudeValue (s z, w z) := by
    filter_upwards [hev] with z hz
    exact longitude_eq (k := false) hz
  have h1 := hs.differentiableAt.hasDerivAt
  have h2 := hw.differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun z => longitudeValue (s z, w z)) (w₀ * deriv s (φ p)) (φ p) := by
    have hn : HasDerivAt (fun z => longitudePoly (s z) + (s z ^ 2 - 1) * w z)
        ((-4 + 2 * w₀) * deriv s (φ p)) (φ p) := by
      refine (((((h1.fun_pow 4).fun_sub (h1.fun_pow 3)).fun_sub
        ((h1.fun_pow 2).const_mul 2)).fun_sub h1).add_const 1 |>.fun_add
          (((h1.fun_pow 2).sub_const 1).fun_mul h2)).congr_deriv ?_
      simp only [hs0, hw0]
      norm_num
      ring
    refine (hn.fun_div ((h1.fun_pow 2).const_mul 2) (by simp [hs0])).congr_deriv ?_
    simp only [hs0, hw0, longitudePoly]
    norm_num
    ring
  have e1 : longitude p = -1 := by
    rw [hp, longitude_point, longitudeValue, longitudePoly]
    norm_num
  have e2 : meridianSq p = 1 := by rw [hp, meridianSq_point]
  show deriv (longitude ∘ φ.symm) (φ p) / longitude (φ.symm (φ p)) =
    -w₀ * (deriv (meridianSq ∘ φ.symm) (φ p) / meridianSq (φ.symm (φ p)))
  rw [hφ, e1, e2, hl.deriv_eq, hm.deriv_eq, h3.deriv]
  ring

/-- The derivative `dv/du` at the points over `m² = 1` is `2 i √3` at `(1, -i √3)` and `-2 i √3` at
`(1, i √3)`. -/
theorem cuspShape {w₀ : ℂ} (h₀ : w₀ ^ 2 = poly 1) :
    dlog longitude (point (1, w₀) h₀) / (dlog meridianSq (point (1, w₀) h₀) / 2) = -2 * w₀ := by
  obtain ⟨-, h1, hd⟩ := FigureEightComplete.point_mem_logRegularSet h₀
  have hne : dlog meridianSq (point (1, w₀) h₀) ≠ 0 := div_ne_zero hd (by simpa using h1)
  rw [dlog_longitude h₀]
  field_simp

/-- At `(1, -i √3)` its imaginary part is positive. -/
theorem cuspShape_im_pos :
    0 < (dlog longitude completeConj / (dlog meridianSq completeConj / 2)).im := by
  rw [completeConj, cuspShape]
  simp [Knot.FigureEightSurface.sqrtNegThree]

/-- At `(1, -i √3)` the number `log m` is a coordinate. -/
theorem completeConj_mem_logRegularSet : completeConj ∈ logRegularSet meridianSq :=
  FigureEightComplete.point_mem_logRegularSet sq_neg_sqrtNegThree

/-- This point lies on a sheet on which `log ℓ dlog m²` has a primitive `W`, with `log ℓ = iπ`
there. -/
theorem exists_determination_completeConj :
    ∃ (D : ColoredJones.Determination meridianSq longitude) (W : Surface → ℂ),
      completeConj ∈ D.sheet ∧ D.logL completeConj = Real.pi * Complex.I ∧ W completeConj = 0 ∧
        ∀ q ∈ D.sheet,
          HasDerivAt (W ∘ (chartAt ℂ q).symm) (D.logL q * dlog meridianSq q) (chartAt ℂ q q) :=
  FigureEightComplete.exists_determination_point sq_neg_sqrtNegThree

/-- The two points are different. -/
theorem complete_ne_completeConj : complete ≠ completeConj := fun h => by
  have h1 := congrArg (fun p => (affine p).2.im) h
  simp only [complete, completeConj, affine_point, Complex.neg_im] at h1
  linarith [show 0 < Knot.FigureEightSurface.sqrtNegThree.im by
    simp [Knot.FigureEightSurface.sqrtNegThree]]

/-- The point `(1, i √3)` lies on a sheet with a primitive `W` of `log ℓ dlog m²` for which
`Im W - log |m²| Im log ℓ` is positive at points near it. -/
theorem exists_determination_pos :
    ∃ (D : ColoredJones.Determination meridianSq longitude) (W : Surface → ℂ),
      complete ∈ D.sheet ∧ D.logL complete = Real.pi * Complex.I ∧ W complete = 0 ∧ (∀ q ∈ D.sheet,
        HasDerivAt (W ∘ (chartAt ℂ q).symm) (D.logL q * dlog meridianSq q) (chartAt ℂ q q)) ∧
      ∃ᶠ q in 𝓝[≠] complete, 0 < (W q).im - Real.log ‖meridianSq q‖ * (D.logL q).im := by
  obtain ⟨D, W, hc, hv, hW, hd⟩ := FigureEightComplete.exists_determination_point sq_sqrtNegThree
  refine ⟨D, W, hc, hv, hW, hd, ?_⟩
  have hs := D.isOpen_sheet.mem_nhds hc
  have hτ : 0 < (-dlog longitude complete / dlog meridianSq complete).im := by
    have h1 : dlog longitude complete / (dlog meridianSq complete / 2) = _ :=
      cuspShape sq_sqrtNegThree
    rw [div_div_eq_mul_div, mul_div_right_comm] at h1
    rw [neg_div, show -(_ / _) = Knot.FigureEightSurface.sqrtNegThree by linear_combination -h1 / 2]
    simp [Knot.FigureEightSurface.sqrtNegThree]
  have h1 := LogCoordinate.eventually_im_sub_lt (L := fun q => -D.logL q) (W := fun q => -W q)
    (L' := fun q => -dlog longitude q) (FigureEightComplete.point_mem_logRegularSet sq_sqrtNegThree)
    (meridianSq_point _ _) (by
      filter_upwards [hs] with q hq
      exact (hd q hq).fun_neg.congr_deriv (by ring)) (by
      filter_upwards [hs] with q hq
      exact (DeterminationPotential.hasDerivAt_log D.isOpen_sheet D.continuousOn_logL D.exp_logL hq
        (CuspShape.analyticAt_longitude isGeometricCurve
          (D.exp_logL q hq ▸ Complex.exp_ne_zero _))).fun_neg) (by simp [hv]) hτ
  have : Nontrivial Surface := ⟨complete, completeConj, complete_ne_completeConj⟩
  refine Eventually.frequently ?_
  filter_upwards [h1] with q h2
  rw [hW, neg_zero, Complex.zero_im, Complex.neg_im, Complex.neg_im] at h2
  linarith

end FurtherNotions.FigureEightGeometricBranch

end
