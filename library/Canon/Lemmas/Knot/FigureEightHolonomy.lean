/-
The holonomy of the figure-eight knot and its deformations along the arc of cone structures.
-/
import Canon.Lemmas.APolynomial.FigureEight
import Canon.Lemmas.APolynomial.FigureEightArtinInverse
import Canon.Lemmas.APolynomial.FigureEightFaithful
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Hyperbolic.DiscreteRealImage
import Canon.Lemmas.Knot.FigureEightCurvePath
import Canon.Lemmas.Knot.FigureEightPeripheral
import Canon.Lemmas.Knot.PeripheralPairInvariance

/-!
# The holonomy of the figure-eight knot

Riley's representation of the group of the figure-eight knot is faithful
(`FigureEightPresentation.Faithful.eq_one_of_eq_one_or_eq_neg_one`) with discrete image in
`PSL(2, ℂ)`, as its entries are Eisenstein integers.  It lies on a continuous arc of
representations, one over each meridian eigenvalue `exp (iφ)` with `|φ| ≤ π/3`, along which the
eigenvalue of the longitude is real.

## Main results

* `Knot.FigureEightHolonomy.exists_deformation`: the arc in the group of the knot
  `Knot.figureEight.toSphere`, with a peripheral pair.
-/

noncomputable section

open Real Matrix FigureEightPresentation
open scoped MatrixGroups Manifold Topology

namespace Knot.FigureEightHolonomy

open FigureEightPresentation.Faithful (nrm hom matA matB coe_matA coe_matB)
open scoped QuadraticAlgebra

/-! ### Riley's representation has discrete image in `PSL(2, ℂ)` -/

/-- The root `-1/2 + i √3/2` of `ω² = -1 - ω`. -/
def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- The inclusion of the Eisenstein integers in `ℂ`. -/
def toComplex : Faithful.EInt →+* ℂ :=
  (QuadraticAlgebra.lift ⟨omega, by
    have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hw : omega * omega = -1 - omega := by
      apply Complex.ext <;> simp [omega] <;> linarith
    rw [hw]; simp [sub_eq_add_neg]⟩).toRingHom

/-- The inclusion in coordinates. -/
theorem toComplex_apply (x : Faithful.EInt) : toComplex x = x.re + x.im * omega := by
  simp [toComplex]

/-- The square of the absolute value is the norm. -/
theorem normSq_toComplex (x : Faithful.EInt) : Complex.normSq (toComplex x) = nrm x := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [toComplex_apply, omega, Complex.normSq_apply, nrm]
  linear_combination (x.im : ℝ) ^ 2 / 4 * h

/-- An embedding of the Eisenstein integers in `ℂ` by numbers of modulus at least one. -/
def IsEmbedding (σ : Faithful.EInt →+* ℂ) : Prop := ∀ x, x ≠ 0 → 1 ≤ ‖σ x‖

/-- The standard inclusion has this property. -/
theorem isEmbedding_toComplex : IsEmbedding toComplex := fun x hx => by
  rw [← Real.sqrt_sq (norm_nonneg (toComplex x)), ← Complex.normSq_eq_norm_sq,
    normSq_toComplex]
  refine Real.one_le_sqrt.2 ?_
  have h0 := FigureEightPresentation.Faithful.nrm_nonneg x
  have h1 : nrm x ≠ 0 := fun e => hx (FigureEightPresentation.Faithful.eq_zero_of_nrm e)
  exact_mod_cast (show (1 : ℤ) ≤ nrm x by omega)

/-- So has its complex conjugate. -/
theorem IsEmbedding.conj {σ : Faithful.EInt →+* ℂ} (h : IsEmbedding σ) :
    IsEmbedding ((starRingEnd ℂ).comp σ) := fun x hx => by
  simpa using h x hx

/-- Matrices with the same class in `PSL(2, ℂ)` differ at most by a sign. -/
theorem eq_or_eq_neg_of_class_eq {A B : SL(2, ℂ)}
    (h : (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = B) : B = A ∨ B = -A := by
  obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  have hsgn : r = 1 ∨ r = -1 := by
    have : r ^ 2 = 1 := by simpa using hr
    exact sq_eq_one_iff.1 this
  rcases hsgn with rfl | rfl
  · left
    have : A⁻¹ * B = 1 := Subtype.ext (by rw [← hs]; simp)
    exact (inv_mul_eq_one.1 this).symm
  · right
    have : A⁻¹ * B = -1 := Subtype.ext (by
      rw [← hs]; ext i k; fin_cases i <;> fin_cases k <;> simp)
    rw [← mul_inv_cancel_left A B, this, mul_neg, mul_one]

variable {σ : Faithful.EInt →+* ℂ}

/-- Such an embedding is injective. -/
theorem IsEmbedding.injective (hσ : IsEmbedding σ) : Function.Injective σ := by
  refine (injective_iff_map_eq_zero σ).2 fun x hx => ?_
  by_contra hne
  have := hσ x hne
  rw [hx, norm_zero] at this
  linarith

/-- Riley's representation, read in `PSL(2, ℂ)` through `σ`. -/
def projectiveHom (σ : Faithful.EInt →+* ℂ) : Grp →* ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
    ((SpecialLinearGroup.map σ).comp hom)

/-- Riley's representation is faithful in `PSL(2, ℂ)`. -/
theorem projectiveHom_injective (hσ : IsEmbedding σ) :
    Function.Injective (projectiveHom σ) := by
  intro g h e
  refine inv_mul_eq_one.1 (FigureEightPresentation.Faithful.eq_one_of_eq_one_or_eq_neg_one ?_)
  rw [map_mul, map_inv]
  rcases eq_or_eq_neg_of_class_eq e with e' | e'
  · left
    rw [inv_mul_eq_one]
    exact (Subtype.ext (Matrix.ext fun i j => hσ.injective
      (congrArg (fun M : SL(2, ℂ) => M i j) e'))).symm
  · right
    rw [show hom h = -hom g from Subtype.ext (Matrix.ext fun i j => hσ.injective (by
      simpa using congrArg (fun M : SL(2, ℂ) => M i j) e'))]
    simp

/-- Riley's representation has discrete image. -/
theorem discreteTopology_range_comp (hσ : IsEmbedding σ) {G : Type*} [Group G] (j : G →* Grp) :
    DiscreteTopology ((projectiveHom σ).comp j).range := by
  refine Hyperbolic.discreteTopology_range _ fun g => ?_
  refine ⟨SpecialLinearGroup.map σ (hom (j g)), rfl, _,
    Hyperbolic.entries_lt_mem_nhds _ one_pos, fun B hB hBr => ?_⟩
  obtain ⟨g', hg'⟩ := hBr
  obtain ⟨X, hX⟩ : ∃ X : SL(2, Faithful.EInt), B = SpecialLinearGroup.map σ X := by
    rcases eq_or_eq_neg_of_class_eq hg' with e | e
    · exact ⟨_, e⟩
    · exact ⟨-(hom (j g')), e.trans (Subtype.ext (Matrix.ext fun i k => by simp))⟩
  subst hX
  refine Subtype.ext (Matrix.ext fun i k => ?_)
  by_contra hne
  have h1 := hB i k
  change ‖σ (X i k) - σ ((hom (j g)) i k)‖ < 1 at h1
  rw [← map_sub] at h1
  refine absurd h1 (not_lt.2 (hσ _ (sub_ne_zero.2 fun e => hne ?_)))
  exact congrArg σ e

/-! ### The arc of representations -/

/-- The number `3 - 2 cos 2φ`: the coefficient of Riley's polynomial over `exp (iφ)`. -/
def coefficient (φ : ℝ) : ℝ := 3 - 2 * cos (2 * φ)

/-- The square root in Riley's root over `exp (iφ)`. -/
def radius (φ : ℝ) : ℝ := √(coefficient φ * (4 - coefficient φ))

/-- The root of Riley's polynomial over `exp (iφ)`. -/
def root (φ : ℝ) : ℂ := ⟨coefficient φ / 2, -(radius φ / 2)⟩

/-- The eigenvalue of the meridian over `φ`. -/
def eigen (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

/-- The eigenvalue of the meridian is not zero. -/
theorem eigen_ne_zero (φ : ℝ) : eigen φ ≠ 0 := Complex.exp_ne_zero _

/-- The eigenvalue of the longitude on the arc. -/
def arcLongitude (φ : ℝ) : ℝ := cos (4 * φ) - cos (2 * φ) - 1 - sin (2 * φ) * radius φ

/-- On the arc the radicand is not negative. -/
theorem radius_sq {φ : ℝ} (h : |φ| ≤ π / 3) :
    radius φ ^ 2 = coefficient φ * (4 - coefficient φ) := by
  refine Real.sq_sqrt ?_
  have := Hyperbolic.FigureEightLongitude.neg_half_le_cos_two_mul h
  have := Real.cos_le_one (2 * φ)
  unfold coefficient
  nlinarith

/-- The square of the eigenvalue of the meridian. -/
theorem eigen_sq (φ : ℝ) :
    eigen φ ^ 2 = cos (2 * φ) + sin (2 * φ) * Complex.I := by
  rw [eigen, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Opposite parameters give inverse eigenvalues of the meridian. -/
theorem eigen_neg (φ : ℝ) : eigen (-φ) = (eigen φ)⁻¹ := by
  rw [eigen, eigen, ← Complex.exp_neg]
  push_cast
  ring_nf

/-- The eigenvalue of the meridian has modulus one. -/
theorem conj_eigen (φ : ℝ) : (starRingEnd ℂ) (eigen φ) = (eigen φ)⁻¹ := by
  rw [eigen, ← Complex.exp_conj, ← Complex.exp_neg]
  simp

/-- The square of the inverse eigenvalue of the meridian. -/
theorem inv_eigen_sq (φ : ℝ) :
    (eigen φ)⁻¹ ^ 2 = cos (2 * φ) - sin (2 * φ) * Complex.I := by
  rw [← eigen_neg, eigen_sq, mul_neg, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The root is a root of Riley's polynomial. -/
theorem riley_root {φ : ℝ} (h : |φ| ≤ π / 3) :
    FigureEightPresentation.riley (eigen φ) (root φ) = 0 := by
  have hr := radius_sq h
  rw [FigureEightPresentation.riley, eigen_sq, inv_eigen_sq,
    show root φ = ((coefficient φ / 2 : ℝ) : ℂ) + ((-(radius φ / 2) : ℝ) : ℂ) * Complex.I from
      (Complex.re_add_im (root φ)).symm]
  unfold coefficient at hr ⊢
  generalize cos (2 * φ) = c at hr ⊢
  generalize sin (2 * φ) = w
  generalize radius φ = r at hr ⊢
  apply Complex.ext <;> simp [pow_two] <;> nlinarith [hr]

/-- Opposite parameters give inverse eigenvalues of the longitude. -/
theorem arcLongitude_mul_neg {φ : ℝ} (h : |φ| ≤ π / 3) :
    arcLongitude φ * arcLongitude (-φ) = 1 := by
  have hr := radius_sq h
  have hs := Real.sin_sq (2 * φ)
  have hk : radius (-φ) = radius φ := by simp [radius, coefficient]
  simp only [arcLongitude, hk, mul_neg, Real.cos_neg, Real.sin_neg,
    Hyperbolic.FigureEightLongitude.coeff_eq]
  unfold coefficient at hr
  linear_combination -(sin (2 * φ) ^ 2) * hr -
    ((3 - 2 * cos (2 * φ)) * (4 - (3 - 2 * cos (2 * φ)))) * hs

/-- Over a root of Riley's polynomial the two matrices satisfy the relation. -/
theorem relation_of_riley {m y : ℂ} (hm : m ≠ 0)
    (hy : FigureEightPresentation.riley m y = 0) :
    (upp m 1 hm)⁻¹ * lop m y hm * upp m 1 hm * (lop m y hm)⁻¹ * upp m 1 hm * lop m y hm =
      lop m y hm * (upp m 1 hm)⁻¹ * lop m y hm * upp m 1 hm := by
  apply Subtype.ext
  rw [coe_relation, one_mul, hy, zero_smul, add_zero]

/-- The representation over `φ`; outside the arc the trivial one. -/
def arcRep (φ : ℝ) : Grp →* SL(2, ℂ) :=
  if h : |φ| ≤ π / 3 then lift _ _ (relation_of_riley (eigen_ne_zero φ) (riley_root h)) else 1

/-- The image of the meridian. -/
theorem arcRep_a {φ : ℝ} (h : |φ| ≤ π / 3) :
    arcRep φ a = upp (eigen φ) 1 (eigen_ne_zero φ) := by
  rw [arcRep, dif_pos h, lift_a]

/-- The image of the second generator. -/
theorem arcRep_b {φ : ℝ} (h : |φ| ≤ π / 3) :
    arcRep φ b = lop (eigen φ) (root φ) (eigen_ne_zero φ) := by
  rw [arcRep, dif_pos h, lift_b]

/-- The arc starts at Riley's representation. -/
theorem arcRep_zero : arcRep 0 = (SpecialLinearGroup.map toComplex).comp hom := by
  have h0 : |(0 : ℝ)| ≤ π / 3 := by rw [abs_zero]; positivity
  refine PresentedGroup.ext fun i => ?_
  fin_cases i
  · show arcRep 0 a = SpecialLinearGroup.map toComplex (hom a)
    rw [arcRep_a h0, show hom a = matA from lift_a _ _ _]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show _ = toComplex (matA i j)
    fin_cases i <;> fin_cases j <;> simp [coe_upp, coe_matA, eigen]
  · show arcRep 0 b = SpecialLinearGroup.map toComplex (hom b)
    rw [arcRep_b h0, show hom b = matB from lift_b _ _ _]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    show _ = toComplex (matB i j)
    fin_cases i <;> fin_cases j <;> simp [coe_lop, coe_matB, eigen]
    apply Complex.ext <;> simp [root, radius, coefficient, toComplex_apply, omega] <;>
      norm_num

/-- The image of the longitude is triangular, with a real eigenvalue. -/
theorem arcRep_longitude {φ : ℝ} (h : |φ| ≤ π / 3) :
    (arcRep φ FigureEightPresentation.longitude) 1 0 = 0 ∧
      (arcRep φ FigureEightPresentation.longitude) 0 0 = (arcLongitude φ : ℂ) := by
  set A := upp (eigen φ) 1 (eigen_ne_zero φ)
  set B := lop (eigen φ) (root φ) (eigen_ne_zero φ)
  have hl : arcRep φ FigureEightPresentation.longitude = B⁻¹ * A * B * A⁻¹ * A⁻¹ * B * A * B⁻¹ := by
    rw [FigureEightPresentation.longitude]
    simp only [map_mul, map_inv, arcRep_a h, arcRep_b h, A, B]
  rw [hl]
  refine ⟨?_, ?_⟩
  · rw [longitude_apply_one_zero, one_mul, riley_root h]
    ring
  · rw [longitude_apply_zero_zero, one_mul, riley_root h, mul_zero, add_zero,
      show (eigen φ)⁻¹ ^ 4 = ((eigen φ)⁻¹ ^ 2) ^ 2 by ring, eigen_sq, inv_eigen_sq,
      show root φ = ((coefficient φ / 2 : ℝ) : ℂ) + ((-(radius φ / 2) : ℝ) : ℂ) * Complex.I from
        (Complex.re_add_im (root φ)).symm]
    have h4 : cos (4 * φ) = 2 * cos (2 * φ) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have hs := Real.sin_sq (2 * φ)
    rw [arcLongitude, h4, coefficient]
    generalize cos (2 * φ) = c at hs ⊢
    generalize sin (2 * φ) = w at hs ⊢
    generalize radius φ = r
    apply Complex.ext <;> simp [pow_two] <;> nlinarith [hs]

/-- The eigenvalue of the meridian is continuous. -/
theorem continuous_eigen : Continuous eigen := by unfold eigen; fun_prop

/-- The root is continuous. -/
theorem continuous_root : Continuous root := by
  have : root = fun φ => ((coefficient φ / 2 : ℝ) : ℂ) + ((-(radius φ / 2) : ℝ) : ℂ) * Complex.I :=
    funext fun φ => (Complex.re_add_im (root φ)).symm
  rw [this]
  unfold radius coefficient
  fun_prop

/-- The arc of representations is continuous. -/
theorem continuousOn_arcRep (g : Grp) :
    ContinuousOn (fun φ => arcRep φ g) {φ | |φ| ≤ π / 3} := by
  have hinv : Continuous fun φ => (eigen φ)⁻¹ := continuous_eigen.inv₀ eigen_ne_zero
  refine Subgroup.closure_induction (p := fun g _ =>
    ContinuousOn (fun φ => arcRep φ g) {φ | |φ| ≤ π / 3}) ?_ ?_ ?_ ?_
    (PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ContinuousOn.congr ?_ fun φ h => arcRep_a h
      refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
      exact continuous_matrix fun i j => by
        fin_cases i <;> fin_cases j <;> simp <;>
          first | exact continuous_eigen | exact hinv | fun_prop
    · refine ContinuousOn.congr ?_ fun φ h => arcRep_b h
      refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
      exact continuous_matrix fun i j => by
        fin_cases i <;> fin_cases j <;> simp <;>
          first | exact continuous_eigen | exact hinv | exact continuous_root | fun_prop
  · simp only [map_one]
    exact continuousOn_const
  · intro g h _ _ hg hh
    simp only [map_mul]
    exact hg.mul hh
  · intro g _ hg
    simp only [map_inv]
    exact hg.inv

/-! ### The deformation in the group of the knot -/

/-- For `0 ≤ φ ≤ π/3` this is the eigenvalue of `Hyperbolic.figureEightVolume.longitude`. -/
theorem arcLongitude_eq_longitude {φ : ℝ} (h0 : 0 ≤ φ) (h : φ ≤ π / 3) :
    (arcLongitude φ : ℂ) = Hyperbolic.figureEightVolume.longitude φ := by
  have habs : |φ| ≤ π / 3 := by rwa [abs_of_nonneg h0]
  have hr := radius_sq habs
  have hs : 0 ≤ sin (2 * φ) * radius φ :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
      (Real.sqrt_nonneg _)
  have key : (cos (4 * φ) - cos (2 * φ) - 1) ^ 2 - 1 = (sin (2 * φ) * radius φ) ^ 2 := by
    rw [mul_pow, hr, Real.sin_sq, Hyperbolic.FigureEightLongitude.coeff_eq, coefficient]
    ring
  rw [Hyperbolic.figureEightVolume.longitude, key,
    Hyperbolic.FigureEightLongitude.sqrt_ofReal, Real.sqrt_sq hs,
    Real.sqrt_eq_zero_of_nonpos (by nlinarith), arcLongitude]
  simp

/-- For `0 ≤ y < π/3` representations of the group of the figure-eight knot, continuous in `t`,
start at one that is faithful with discrete image in `PSL(2, ℂ)` and have the eigenvalues
`l` and `exp (iyt)` on a peripheral pair. -/
theorem exists_deformation {y : ℝ} (hy0 : 0 ≤ y) (hy : y < π / 3) :
    ∃ (x : figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup figureEight.toSphere.complement x),
      IsPeripheralPair figureEight.toSphere μ ℓ ∧
      ∃ ρ : ℝ → (FundamentalGroup figureEight.toSphere.complement x →* SL(2, ℂ)),
        (∀ g, ContinuousOn (fun t => ρ t g) (Set.Icc 0 1)) ∧
        Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)) ∧
        DiscreteTopology ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)).range ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (ρ t ℓ) 1 0 = 0 ∧ (ρ t μ) 1 0 = 0 ∧
          (ρ t ℓ) 0 0 = Hyperbolic.figureEightVolume.longitude (y * t) ∧
          (ρ t μ) 0 0 = Complex.exp (((y * t : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  obtain ⟨x', μ', ℓ', Θ, hp', hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  obtain ⟨x, μ, ℓ, hp⟩ := exists_basePoint_isPeripheralPair figureEight.toSphere
  obtain ⟨e, he1, he2⟩ :=
    (hiso'.symm.trans hiso).toSphere.symm.exists_mulEquiv_of_isPeripheralPair hp hp'
  set j := APolynomial.FigureEightArtin.toTwoGenerator.comp
    (e.trans Θ).toMonoidHom with hj
  have hjinj : Function.Injective j :=
    (Function.LeftInverse.injective ofTwoGenerator_comp_toTwoGenerator).comp
      (e.trans Θ).injective
  have hjμ : j μ = a ∨ j μ = a⁻¹ := by
    show APolynomial.FigureEightArtin.toTwoGenerator (Θ (e μ)) = a ∨ _ = a⁻¹
    rw [he1]
    rcases hμ with h | h <;>
      simp [h, hj, he1, APolynomial.FigureEightArtin.toTwoGenerator_of_zero]
  have hjℓ : j ℓ = FigureEightPresentation.longitude ∨
      j ℓ = FigureEightPresentation.longitude⁻¹ := by
    show APolynomial.FigureEightArtin.toTwoGenerator (Θ (e ℓ)) = FigureEightPresentation.longitude ∨
      _ = FigureEightPresentation.longitude⁻¹
    rw [he2]
    rcases hℓ with h | h <;>
      simp [h, hj, he2, APolynomial.FigureEightArtin.toTwoGenerator_figureEightLongitude]
  have habs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y * t| ≤ π / 3 := fun t ht => by
    rw [abs_of_nonneg (mul_nonneg hy0 ht.1)]
    nlinarith [ht.1, ht.2]
  have hval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (arcLongitude (y * t) : ℂ) = Hyperbolic.figureEightVolume.longitude (y * t) := fun t ht =>
    arcLongitude_eq_longitude (mul_nonneg hy0 ht.1) (by nlinarith [ht.1, ht.2])
  have hvalinv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((arcLongitude (-(y * t)) : ℂ))⁻¹ =
        Hyperbolic.figureEightVolume.longitude (y * t) := fun t ht => by
    rw [← hval t ht, inv_eq_iff_eq_inv]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    exact_mod_cast arcLongitude_mul_neg (habs t ht)
  have hinv : ∀ (A : SL(2, ℂ)) (c : ℂ), A 1 0 = 0 → A 0 0 = c⁻¹ → A⁻¹ 1 0 = 0 ∧ A⁻¹ 0 0 = c :=
    fun A c h1 h2 => (APolynomial.FigureEightArtin.inv_apply_iff A c).2 ⟨h1, h2⟩
  have hstep : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ F : ℂ →+* ℂ, Continuous F →
      IsEmbedding (F.comp toComplex) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (SpecialLinearGroup.map F (arcRep (s * (y * t)) (j ℓ))) 1 0 = 0 ∧
        (SpecialLinearGroup.map F (arcRep (s * (y * t)) (j μ))) 1 0 = 0 ∧
        (SpecialLinearGroup.map F (arcRep (s * (y * t)) (j ℓ))) 0 0 =
          Hyperbolic.figureEightVolume.longitude (y * t) ∧
        (SpecialLinearGroup.map F (arcRep (s * (y * t)) (j μ))) 0 0 = eigen (y * t)) →
      ∃ ρ : ℝ → (FundamentalGroup figureEight.toSphere.complement x →* SL(2, ℂ)),
        (∀ g, ContinuousOn (fun t => ρ t g) (Set.Icc 0 1)) ∧
        Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)) ∧
        DiscreteTopology ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)).range ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (ρ t ℓ) 1 0 = 0 ∧ (ρ t μ) 1 0 = 0 ∧
          (ρ t ℓ) 0 0 = Hyperbolic.figureEightVolume.longitude (y * t) ∧
          (ρ t μ) 0 0 = Complex.exp (((y * t : ℝ) : ℂ) * Complex.I) := by
    intro s hs F hF hemb h
    have h0 : (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
        ((SpecialLinearGroup.map F).comp ((arcRep (s * (y * 0))).comp j)) =
        (projectiveHom (F.comp toComplex)).comp j := by
      rw [mul_zero, mul_zero, arcRep_zero]
      refine MonoidHom.ext fun g => ?_
      refine congrArg (QuotientGroup.mk' _) (Subtype.ext (Matrix.ext fun i k => ?_))
      rfl
    refine ⟨fun t => (SpecialLinearGroup.map F).comp ((arcRep (s * (y * t))).comp j),
      fun g => ?_, ?_, ?_, h⟩
    · have hFc : Continuous (SpecialLinearGroup.map F : SL(2, ℂ) → SL(2, ℂ)) :=
        Continuous.subtype_mk (continuous_subtype_val.matrix_map hF) _
      refine hFc.comp_continuousOn ((continuousOn_arcRep (j g)).comp
        (f := fun t => s * (y * t)) (by fun_prop) fun t ht => ?_)
      show |s * (y * t)| ≤ π / 3
      rcases hs with rfl | rfl <;> simpa using habs t ht
    · rw [h0]
      exact (projectiveHom_injective hemb).comp hjinj
    · rw [h0]
      exact discreteTopology_range_comp hemb j
  refine ⟨x, μ, ℓ, hp, ?_⟩
  have hid : IsEmbedding ((RingHom.id ℂ).comp toComplex) := isEmbedding_toComplex
  have hcj : IsEmbedding ((starRingEnd ℂ).comp toComplex) := isEmbedding_toComplex.conj
  rcases hjμ with hm | hm <;> rcases hjℓ with hl | hl
  · refine hstep 1 (Or.inl rfl) (RingHom.id ℂ) continuous_id hid fun t ht => ?_
    obtain ⟨l1, l2⟩ := arcRep_longitude (habs t ht)
    simp [hm, hl, arcRep_a (habs t ht), coe_upp, l1, l2, hval t ht]
  · refine hstep (-1) (Or.inr rfl) (starRingEnd ℂ) Complex.continuous_conj hcj fun t ht => ?_
    have hab : |-(y * t)| ≤ π / 3 := by rw [abs_neg]; exact habs t ht
    obtain ⟨l1, l2⟩ := arcRep_longitude hab
    obtain ⟨q1, q2⟩ := hinv (arcRep (-(y * t)) FigureEightPresentation.longitude)
      (Hyperbolic.figureEightVolume.longitude (y * t)) l1 (by rw [l2, ← hvalinv t ht, inv_inv])
    have hreal : (starRingEnd ℂ) (Hyperbolic.figureEightVolume.longitude (y * t)) =
        Hyperbolic.figureEightVolume.longitude (y * t) := by
      rw [← hval t ht, Complex.conj_ofReal]
    simp only [neg_one_mul, hm, hl, map_inv (arcRep (-(y * t)))]
    refine ⟨(congrArg (starRingEnd ℂ) q1).trans (map_zero _), ?_,
      (congrArg (starRingEnd ℂ) q2).trans hreal, ?_⟩
    · show (starRingEnd ℂ) (arcRep (-(y * t)) a 1 0) = 0
      simp [arcRep_a hab, coe_upp]
    · show (starRingEnd ℂ) (arcRep (-(y * t)) a 0 0) = eigen (y * t)
      simp [arcRep_a hab, coe_upp, conj_eigen, eigen_neg]
  · refine hstep 1 (Or.inl rfl) (starRingEnd ℂ) Complex.continuous_conj hcj fun t ht => ?_
    obtain ⟨l1, l2⟩ := arcRep_longitude (habs t ht)
    obtain ⟨q1, q2⟩ := hinv (arcRep (y * t) a) (eigen (y * t))⁻¹
      (by simp [arcRep_a (habs t ht), coe_upp]) (by simp [arcRep_a (habs t ht), coe_upp])
    simp only [one_mul, hm, hl, map_inv (arcRep (y * t))]
    refine ⟨(congrArg (starRingEnd ℂ) l1).trans (map_zero _),
      (congrArg (starRingEnd ℂ) q1).trans (map_zero _), ?_,
      (congrArg (starRingEnd ℂ) q2).trans (by rw [map_inv₀, conj_eigen, inv_inv])⟩
    rw [← hval t ht]
    exact (congrArg (starRingEnd ℂ) l2).trans (Complex.conj_ofReal _)
  · refine hstep (-1) (Or.inr rfl) (RingHom.id ℂ) continuous_id hid fun t ht => ?_
    have hab : |-(y * t)| ≤ π / 3 := by rw [abs_neg]; exact habs t ht
    obtain ⟨l1, l2⟩ := arcRep_longitude hab
    obtain ⟨q1, q2⟩ := hinv (arcRep (-(y * t)) FigureEightPresentation.longitude)
      (Hyperbolic.figureEightVolume.longitude (y * t)) l1 (by rw [l2, ← hvalinv t ht, inv_inv])
    obtain ⟨r1, r2⟩ := hinv (arcRep (-(y * t)) a) (eigen (y * t))
      (by simp [arcRep_a hab, coe_upp]) (by simp [arcRep_a hab, coe_upp, eigen_neg])
    simp only [neg_one_mul, hm, hl, map_inv (arcRep (-(y * t)))]
    exact ⟨q1, r1, q2, r2⟩

/-- For `0 ≤ y < π/3` the curve `t ↦ (log |l| + πi, iyt)` in logarithmic coordinates is carried
near its start, and on all of `[0, 1]`, by representations that deform a faithful one with
discrete image. -/
theorem exists_deformation_log {y : ℝ} (hy0 : 0 ≤ y) (hy : y < π / 3) :
    ∃ δ > (0 : ℝ), ∃ (x : figureEight.toSphere.complement)
      (μ ℓ : FundamentalGroup figureEight.toSphere.complement x),
      IsPeripheralPair figureEight.toSphere μ ℓ ∧
      ∃ ρ : ℝ → (FundamentalGroup figureEight.toSphere.complement x →* SL(2, ℂ)),
        (∀ g, ContinuousOn (fun t => ρ t g) (Set.Icc 0 δ)) ∧
        Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)) ∧
        DiscreteTopology ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)).range ∧
        ∀ t ∈ Set.Icc (0 : ℝ) δ, (ρ t ℓ) 1 0 = 0 ∧ (ρ t μ) 1 0 = 0 ∧
          (ρ t ℓ) 0 0 = Complex.exp
            ((Real.log ‖Hyperbolic.figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I) ∧
          (ρ t μ) 0 0 = Complex.exp (((y * t : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨x, μ, ℓ, hp, ρ, hc, hinj, hd, hval⟩ := exists_deformation hy0 hy
  refine ⟨1, one_pos, x, μ, ℓ, hp, ρ, hc, hinj, hd, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hval t ht
  refine ⟨h1, h2, h3.trans (FigureEightCurvePath.exp_log_norm_longitude ?_).symm, h4⟩
  rw [abs_of_nonneg (mul_nonneg hy0 ht.1)]
  nlinarith [ht.2]

end Knot.FigureEightHolonomy

end
