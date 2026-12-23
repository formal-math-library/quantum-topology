/-
The Euler measure of a periodic domain of three families, region by region.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.CurveTurns
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerRegionsSection
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerRegionsTerm

/-!
# The Euler measure of a triply periodic domain by regions

The Euler measure of a domain of three families of circles in general position is the sum over
the regions of the coefficient times the Euler characteristic less a quarter of the number of
corners.  Four times this number is the Euler term of a triply periodic domain, read from a field
transverse to the circles and from a quartic section, in the formula for the Chern pairing.

## Main definitions

* `FurtherNotions.TriangleChern.tripleEulerMeasure a b c f`: the Euler measure by regions.

## Main results

* `FurtherNotions.TriangleChern.tripleEulerMeasure_bot`: for an empty third family it is the Euler
  measure of a domain of two families.
* `FurtherNotions.TriangleChern.eulerValue_eq_tripleEulerMeasure`: the Euler term.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField FloerTheory.NegativeDefinite Manifold3
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

section Defs

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The number of corners of the set `R` for three families of curves without a common point.  A
crossing lies on two of the families, and for both of them it is one with the other two. -/
def tripleCornerCount (a b c : Fin d → Set S) (R : Set S) : ℚ :=
  (cornerCount a (b ⊔ c) R + cornerCount b (a ⊔ c) R + cornerCount c (a ⊔ b) R) / 2

/-- The Euler measure of a domain `f` of three families of curves: the sum over the regions `R`,
the components of the complement of all curves, of the coefficient of `f` on `R` times the Euler
characteristic of `R` less a quarter of the number of its corners. -/
def tripleEulerMeasure (a b c : Fin d → Set S) (f : S → ℤ) : ℚ :=
  ∑ᶠ R ∈ regions a (b ⊔ c), (regionValue f R : ℚ) *
    ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - tripleCornerCount a b c R / 4)

end Defs

section Comm

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}

/-- The regions of two families do not depend on their order. -/
theorem regions_comm : regions a b = regions b a := by
  rw [regions, regions, offCurves, offCurves, union_comm]

/-- A crossing chart turned by a right angle is one for the families in the other order. -/
theorem exists_turnedChart {A B : Set S} {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ A B p c) :
    ∃ c' : OpenPartialHomeomorph (univ : Set S) ℂ, IsCrossingChart univ B A p c' ∧
      ∀ j, quadrantPoint c' (j + 1) = quadrantPoint c j := by
  set H : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero with hH
  have hs : ∀ z, (c.transHomeomorph H).symm z = c.symm (-Complex.I * z) := fun z => by
    show c.symm (H.symm z) = _
    rw [hH, Homeomorph.mulLeft₀_symm_apply, Complex.inv_I]
  refine ⟨c.transHomeomorph H, ⟨?_, ?_, fun z hz => ?_⟩, fun j => ?_⟩
  · ext z
    show H.symm z ∈ c.target ↔ _
    rw [hc.1, hH, Homeomorph.mulLeft₀_symm_apply]
    simp
  · rw [hs, mul_zero, hc.2.1]
  · have h := hc.2.2 (-Complex.I * z) (by simpa using hz)
    rw [hs, h.1, h.2]
    simp
  · rw [quadrantPoint, quadrantPoint, hs]
    congr 2
    have key : ∀ j : ZMod 4, -Complex.I * ((1 + Complex.I) / 2 * Complex.I ^ (j + 1).val) =
        (1 + Complex.I) / 2 * Complex.I ^ j.val := by
      intro j
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [show ((0 : ZMod 4) + 1).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl]
        linear_combination (-(1 + Complex.I) / 2) * Complex.I_mul_I
      · rw [show ((1 : ZMod 4) + 1).val = 2 from rfl, show (1 : ZMod 4).val = 1 from rfl]
        linear_combination (-(1 + Complex.I) / 2 * Complex.I) * Complex.I_mul_I
      · rw [show ((2 : ZMod 4) + 1).val = 3 from rfl, show (2 : ZMod 4).val = 2 from rfl]
        linear_combination (-(1 + Complex.I) / 2 * Complex.I ^ 2) * Complex.I_mul_I
      · rw [show ((3 : ZMod 4) + 1).val = 0 from rfl, show (3 : ZMod 4).val = 3 from rfl]
        linear_combination (-(1 + Complex.I) / 2 * Complex.I ) * Complex.I_mul_I
    exact key j

/-- The crossings of two families do not depend on their order. -/
theorem isCrossing_comm {p : S} : IsCrossing a b p ↔ IsCrossing b a p :=
  ⟨fun ⟨_, hc⟩ => let ⟨c', hc', _⟩ := exists_turnedChart hc; ⟨c', hc'⟩,
    fun ⟨_, hc⟩ => let ⟨c', hc', _⟩ := exists_turnedChart hc; ⟨c', hc'⟩⟩

/-- The number of corners of a region does not depend on the order of the families. -/
theorem cornerCount_comm [ChartedSpace ℂ S] {R : Set S} (hR : R ∈ regions a b) :
    cornerCount b a R = cornerCount a b R := by
  choose c hc hq using fun p : {p : S // IsCrossing b a p} =>
    exists_turnedChart (Classical.choose_spec (isCrossing_comm.1 p.2))
  rw [cornerCount_eq_ncard ((regions_comm (a := a) (b := b)) ▸ hR) c hc,
    cornerCount_eq_ncard_crossings]
  set E := Equiv.prodCongr (Equiv.subtypeEquivRight fun p : S =>
    isCrossing_comm (a := a) (b := b) (p := p)) (Equiv.addRight (1 : ZMod 4)) with hE
  rw [← ncard_image_of_injective _ E.injective]
  congr 1
  ext ⟨p, j⟩
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro h
    refine ⟨(⟨p.1, isCrossing_comm.1 p.2⟩, j - 1), ?_,
      Prod.ext (Subtype.ext rfl) (sub_add_cancel j 1)⟩
    have := hq p (j - 1)
    rw [sub_add_cancel] at this
    exact this ▸ h
  · rintro ⟨⟨p', j'⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hq _ j').symm ▸ h

/-- **For an empty third family** the Euler measure is that of a domain of two families. -/
theorem tripleEulerMeasure_bot [ChartedSpace ℂ S] (f : S → ℤ) :
    tripleEulerMeasure a b ⊥ f = eulerMeasure a b f := by
  have h0 : ∀ R : Set S, cornerCount (⊥ : Fin d → Set S) (a ⊔ b) R = 0 := fun R => by
    have : IsEmpty {p : S // IsCrossing (⊥ : Fin d → Set S) (a ⊔ b) p} := ⟨fun ⟨p, c, hc⟩ => by
      have h := (hc.2.2 0 (Metric.mem_ball_self one_pos)).1.2 rfl
      simp [curveUnion] at h⟩
    rw [cornerCount_eq_ncard_crossings, eq_empty_of_isEmpty {e : _ × ZMod 4 | _}, ncard_empty]
  rw [tripleEulerMeasure, eulerMeasure, sup_bot_eq]
  refine finsum_mem_congr rfl fun R hR => ?_
  rw [tripleCornerCount, sup_bot_eq, sup_bot_eq, h0, cornerCount_comm hR]
  push_cast
  ring

end Comm

section Sum

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}

open scoped Classical in
/-- Let integers at finitely many points off the curves sum to four times a number on every
region.  Then for a function that is constant on the regions the sum of the integers times its
values is four times the sum over the regions of its coefficients times those numbers. -/
theorem sum_mul_eq_finsum_regions {f : S → ℤ}
    (hf : ∀ R ∈ regions a b, ∀ s ∈ R, f s = regionValue f R) {Z : Finset S}
    (hZ : ↑Z ⊆ offCurves a b) {sgn : S → ℤ} {μ : Set S → ℚ}
    (hsum : ∀ R ∈ regions a b, ((∑ q ∈ Z with q ∈ R, sgn q : ℤ) : ℚ) = 4 * μ R) :
    ((∑ q ∈ Z, sgn q * f q : ℤ) : ℚ) =
      4 * ∑ᶠ R ∈ regions a b, (regionValue f R : ℚ) * μ R := by
  set g : S → Set S := connectedComponentIn (offCurves a b)
  have hreg : ∀ q ∈ Z, g q ∈ regions a b := fun q hq => ⟨q, hZ hq, rfl⟩
  have hterm : ∀ R ∈ regions a b, (regionValue f R : ℚ) * μ R =
      ((∑ q ∈ Z with g q = R, sgn q * f q : ℤ) : ℚ) / 4 := by
    intro R hR
    have hfil : {q ∈ Z | g q = R} = {q ∈ Z | q ∈ R} :=
      Finset.filter_congr fun q hq => (mem_region_iff hR (hZ hq)).symm
    have : ∑ q ∈ Z with g q = R, sgn q * f q = (∑ q ∈ Z with q ∈ R, sgn q) * regionValue f R := by
      rw [hfil, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q hq => by rw [hf R hR q (Finset.mem_filter.1 hq).2]
    rw [this, Int.cast_mul, hsum R hR]
    ring
  rw [finsum_mem_congr rfl hterm, finsum_mem_eq_sum_of_subset _ (t := Z.image g) ?_ ?_,
    ← Finset.sum_div, ← Int.cast_sum,
    Finset.sum_fiberwise_of_maps_to fun q hq => Finset.mem_image_of_mem g hq]
  · ring
  · rintro R ⟨-, hR⟩
    rw [Finset.coe_image]
    by_contra hne
    refine hR ?_
    simp only
    rw [Finset.sum_eq_zero fun q hq => ?_]
    · simp
    · obtain ⟨hqZ, hgq⟩ := Finset.mem_filter.1 hq
      exact absurd (hgq ▸ mem_image_of_mem g (Finset.mem_coe.2 hqZ)) hne
  · rw [Finset.coe_image]
    exact image_subset_iff.2 hreg

end Sum

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **A section along a circle up to a phase.**  If a section is the fourth power of the velocity
up to positive factors and a phase that is a function on the surface, a field transverse to the
circle does not turn against it. -/
theorem increment_eq_zero_of_phase {V σ : S → ℂ} (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {e : Circle → S} (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ)) {s : ℝ}
    (hs : ∀ t, 0 < s * (conj (velocity e t) * V (e t)).im) {ψ : S → ℝ} (hψ : Continuous ψ)
    (hphase : ∀ t, ∃ r : ℝ, 0 < r ∧
      σ (e t) = r * velocity e t ^ 4 * Complex.exp (ψ (e t) * Complex.I)) :
    increment (fun θ => V (e (Circle.exp θ)) ^ 4 / σ (e (Circle.exp θ))) 0 (2 * π) = 0 := by
  have hV0 : ∀ t, V (e t) ≠ 0 := fun t h => by simpa [h] using hs t
  have hv0 : ∀ t, velocity e t ≠ 0 := fun t h => by simpa [h] using hs t
  have hσ0 : ∀ t, σ (e t) ≠ 0 := fun t => by
    obtain ⟨r, hr, h⟩ := hphase t
    rw [h]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (pow_ne_zero 4 (hv0 t)))
      (Complex.exp_ne_zero _)
  set f : ℝ → ℂ := fun θ => V (e (Circle.exp θ)) ^ 4 / σ (e (Circle.exp θ)) with hf
  have hfc : Continuous f :=
    (continuousOn_fieldRatio hV hσ (C := {p | σ p ≠ 0}) fun p hp => hp).comp_continuous
      he.continuous fun θ => hσ0 _
  have hf0 : ∀ θ, f θ ≠ 0 := fun θ => div_ne_zero (pow_ne_zero 4 (hV0 _)) (hσ0 _)
  -- the velocity against the field
  have hq : Continuous fun θ : ℝ => velocity e (Circle.exp θ) / V (e (Circle.exp θ)) :=
    SpinPairing.continuous_velocity_div he (O := {p | V p ≠ 0})
      (fun φ hφ => (hV φ hφ).mono inter_subset_left) (fun p hp => hp) fun θ => hV0 _
  set w : ℝ → ℂ := fun θ =>
    s * Complex.I * (velocity e (Circle.exp θ) / V (e (Circle.exp θ))) with hw
  have hwre : ∀ θ, 0 < (w θ).re := fun θ => by
    set A := velocity e (Circle.exp θ)
    set B := V (e (Circle.exp θ))
    have hpos : 0 < Complex.normSq B := Complex.normSq_pos.2 (hV0 _)
    have h : (w θ).re = s * (conj A * B).im / Complex.normSq B := by
      simp only [hw, A, B, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.div_re, Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [h]
    exact div_pos (hs _) hpos
  have hwc : Continuous fun θ => Complex.arg (w θ) := continuous_iff_continuousAt.2 fun θ =>
    (Complex.continuousAt_arg (Or.inl (hwre θ))).comp (continuous_const.mul hq).continuousAt
  set L : ℝ → ℂ := fun θ => Real.log ‖f θ‖ -
    (4 * Complex.arg (w θ) + ψ (e (Circle.exp θ)) : ℝ) * Complex.I with hL
  have hLc : Continuous L := by
    refine (Complex.continuous_ofReal.comp (hfc.norm.log fun θ => (norm_pos_iff.2 (hf0 θ)).ne')).sub
      ((Complex.continuous_ofReal.comp ((continuous_const.mul hwc).add
        (hψ.comp he.continuous))).mul continuous_const)
  have hLe : ∀ θ, Complex.exp (L θ) = f θ := fun θ => by
    obtain ⟨r, hr, hσr⟩ := hphase (Circle.exp θ)
    have hs0 : s ≠ 0 := fun h => by simpa [h] using hs 1
    have hw0 : w θ ≠ 0 := fun h => by simpa [h] using hwre θ
    have hwn := norm_pos_iff.2 hw0
    set x : ℝ := 4 * Complex.arg (w θ) + ψ (e (Circle.exp θ)) with hx
    have hκ : 0 < s ^ 4 / (r * ‖w θ‖ ^ 4) := by positivity
    have h1 : f θ * w θ ^ 4 * Complex.exp (ψ (e (Circle.exp θ)) * Complex.I) = s ^ 4 / r := by
      have hv := hv0 (Circle.exp θ)
      have hV := hV0 (Circle.exp θ)
      have hr' := Complex.ofReal_ne_zero.2 hr.ne'
      have hexp := Complex.exp_ne_zero (ψ (e (Circle.exp θ)) * Complex.I)
      simp only [hf, hw]
      rw [hσr, mul_pow, mul_pow, Complex.I_pow_four]
      field_simp
    have h2 : f θ * Complex.exp (x * Complex.I) = ((s ^ 4 / (r * ‖w θ‖ ^ 4) : ℝ) : ℂ) := by
      have h3 : Complex.exp (x * Complex.I) * (‖w θ‖ : ℂ) ^ 4 =
          w θ ^ 4 * Complex.exp (ψ (e (Circle.exp θ)) * Complex.I) := by
        conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (w θ)]
        rw [mul_pow, ← Complex.exp_nat_mul, mul_right_comm, mul_comm, mul_assoc, ← Complex.exp_add,
          hx]
        push_cast
        ring_nf
      have hwn' := Complex.ofReal_ne_zero.2 hwn.ne'
      push_cast
      rw [← div_div, eq_div_iff (pow_ne_zero 4 hwn'), mul_assoc, h3, ← h1]
      ring
    have h4 : f θ = ((s ^ 4 / (r * ‖w θ‖ ^ 4) : ℝ) : ℂ) * Complex.exp (-(x * Complex.I)) := by
      rw [← h2, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have h5 : ‖f θ‖ = s ^ 4 / (r * ‖w θ‖ ^ 4) := by
      rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le, ← neg_mul,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp only [hL]
    rw [sub_eq_add_neg, Complex.exp_add, h5, ← Complex.ofReal_exp, Real.exp_log hκ, h4]
  rw [increment_eq (L := L) hLc.continuousOn fun θ _ => hLe θ]
  simp only [hL, hf, hw, Circle.exp_two_pi, Circle.exp_zero, sub_self]

open scoped Classical in
/-- **The Euler term by regions.**  The Euler term of a triply periodic domain is four times its
Euler measure, for every transverse field and every quartic section. -/
theorem eulerValue_eq_tripleEulerMeasure {a b c : Fin d → Circle → S} {z : S}
    (h : IsPointedTriple a b c z) {V σ : S → ℂ} (hV : IsContinuousField V) {sa sb sc : Fin d → ℝ}
    (hPa : PointsTo a sa V) (hPb : PointsTo b sb V) (hPc : PointsTo c sc V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    eulerValue a b c V σ Z sgn P ja jb jc =
      ((4 * tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P : ℚ) : ℂ) *
        (2 * π * Complex.I) := by
  have hcompact : CompactSpace S := h.1.compactSpace
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hcross : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun h' i j s t e h0 => h' i j s t e (by simp [crossingSign, h0])
  have hab := hcross h.2.2.2.2.1
  have hac := hcross h.2.2.2.2.2.1
  have hbc := hcross h.2.2.2.2.2.2.1
  have h3 : ∀ x, x ∈ circleSet a → x ∈ circleSet b → x ∈ circleSet c → False :=
    fun x hxa hxb hxc => (h.2.2.2.2.2.2.2 ▸ (⟨⟨hxa, hxb⟩, hxc⟩ :
      x ∈ circleSet a ∩ circleSet b ∩ circleSet c) : x ∈ (∅ : Set S))
  have hsmooth : ∀ {g : Fin d → Circle → S}, IsAttachingFamily g z → ∀ k,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => g k (Circle.exp θ) := fun hg k =>
    (hg.1 k).contMDiff.comp contMDiff_circleExp
  have hswap : ∀ {g g' : Fin d → Circle → S}, Crosses g g' → Crosses g' g :=
    fun hg i j s t e h0 => hg j i t s e.symm (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith)
  have hcurve : ∀ i, IsCurveFamily (![a, b, c] i) := fun i => by fin_cases i <;> assumption
  obtain ⟨σ', Z', sgn', ψ, hσ', hzero', hsgn', hψ, hphase, hreg⟩ := exists_familySection hcurve
    (B := ![range ∘ b ⊔ range ∘ c, range ∘ a ⊔ range ∘ c, range ∘ a ⊔ range ∘ b])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | exact hswap (by assumption))
    (fun i => by
      fin_cases i
      exacts [hsmooth h.2.1, hsmooth h.2.2.1, hsmooth h.2.2.2.1])
    (fun x i j l hi hj hl => by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> first
        | exact (h3 x (by assumption) (by assumption) (by assumption)).elim
        | simp)
    (fun i => by
      ext x
      fin_cases i <;> simp [curveUnion, circleSet, Fin.exists_fin_succ, exists_or])
  have hoff : ∀ q ∈ Z', ∀ i, q ∉ circleSet (![a, b, c] i) := fun q hq i hqi => by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hqi
    obtain ⟨r, hr, h'⟩ := hphase i k t
    rw [(hzero' _).2 hq] at h'
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (pow_ne_zero 4 ((hcurve i).velocity_ne_zero k t))) (Complex.exp_ne_zero _) h'.symm
  have hZoff' : ∀ q ∈ Z', q ∈ offTriple a b c := fun q hq hq' =>
    hq'.elim (fun h' => h'.elim (hoff q hq 0) (hoff q hq 1)) (hoff q hq 2)
  have hunion : offCurves (range ∘ a) (range ∘ b ⊔ range ∘ c) = offTriple a b c := by
    rw [offCurves, offTriple]
    congr 1
    ext x
    simp [curveUnion, circleSet, exists_or, or_assoc]
  have hall : (⋃ i, circleSet (![a, b, c] i))ᶜ = offTriple a b c := by
    rw [offTriple]
    congr 1
    ext x
    simp [circleSet, Fin.exists_fin_succ, or_assoc]
  have hsum := sum_mul_eq_finsum_regions (a := range ∘ a) (b := range ∘ b ⊔ range ∘ c) (f := P)
    (fun R hR s hs => by
      obtain ⟨x, hx, rfl⟩ := hR
      have hconst := fun y hy => hP.1 x (hunion ▸ hx) y (hunion ▸ hy)
      rw [regionValue, dif_pos ⟨s, hs⟩, hconst s hs, hconst _ (Nonempty.some_mem ⟨s, hs⟩)])
    (Z := Z') (fun q hq => hunion ▸ hZoff' q hq) (sgn := sgn')
    (μ := fun R => (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
      tripleCornerCount (range ∘ a) (range ∘ b) (range ∘ c) R / 4)
    (fun R hR => by
      have h2 := hreg R (by rwa [hall, ← hunion])
      rw [Fin.sum_univ_three] at h2
      have h2' := congrArg (Int.cast : ℤ → ℚ) h2
      rw [tripleCornerCount]
      push_cast at h2' ⊢
      linarith)
  rw [eulerValue_eq ha hb hc hab hac hbc hV hPa hPb hPc hσ hσ' hzero hzero' hsgn hsgn' hZoff hZoff'
    hP]
  have hta : turnSum V σ' a ja = 0 := Finset.sum_eq_zero fun k _ => by
    rw [increment_eq_zero_of_phase hV hσ' (ha.contMDiff k) (hPa k) (hψ 0) (hphase 0 k), mul_zero]
  have htb : turnSum V σ' b jb = 0 := Finset.sum_eq_zero fun k _ => by
    rw [increment_eq_zero_of_phase hV hσ' (hb.contMDiff k) (hPb k) (hψ 1) (hphase 1 k), mul_zero]
  have htc : turnSum V σ' c jc = 0 := Finset.sum_eq_zero fun k _ => by
    rw [increment_eq_zero_of_phase hV hσ' (hc.contMDiff k) (hPc k) (hψ 2) (hphase 2 k), mul_zero]
  rw [eulerValue, hta, htb, htc, add_zero, add_zero, add_zero]
  congr 1
  rw [tripleEulerMeasure, ← hsum, Rat.cast_intCast]

end FurtherNotions.TriangleChern

end
