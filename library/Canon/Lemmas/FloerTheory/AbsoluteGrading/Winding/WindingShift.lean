/-
The shift of the windings by a diffeomorphism that fixes the zeros of a section.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.MovedSection
import Canon.Lemmas.Surface.SimpleLoopTwoPoints

/-!
# The shift of the windings by a diffeomorphism

Let a diffeomorphism of positive Jacobian be the identity near the zeros of a quartic section.  The
quotient of the carried section by the section then extends by one to a function without zeros on
the whole surface.  Its turns along loops form an additive function, the shift, by which the turns
of moved curves change.  The shift of a composite is the sum of the shift of the second map and
that of the first, moved back.

## Main definitions

* `FloerTheory.AbsoluteGrading.shiftRatio φ σ`: the function.
* `FloerTheory.AbsoluteGrading.shiftDirection`: its direction, a map to the circle.

## Main results

* `FloerTheory.AbsoluteGrading.circleTurning_comp_eq`: **the law of the turns**.
* `FloerTheory.AbsoluteGrading.loopTurns_shiftRatio_comp`: **the shift of a composite**.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

/-- **The turns of a function are the degree of its direction.** -/
theorem loopTurns_eq_degree {h : C(Circle, ℂ)} (h0 : ∀ t, h t ≠ 0) :
    loopTurns h = Circle.degree (Surface.Disc.directionFrom 0 h h0) := by
  obtain ⟨L, hL', hLe'⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ (𝕜 := ℝ) (E := ℝ)).starConvex (mem_univ 0)) (mem_univ 0)
    (F := fun t : ℝ => h (Circle.exp t)) (h.continuous.comp Circle.exp.continuous).continuousOn
    fun t _ => h0 _
  have hL : Continuous L := continuousOn_univ.1 hL'
  have hLe : ∀ t, Complex.exp (L t) = h (Circle.exp t) := fun t => hLe' t (mem_univ t)
  have e := loopTurns_mul_two_pi h.continuous h0 0
  rw [zero_add, increment_eq hL.continuousOn fun t _ => hLe t] at e
  refine (Circle.degree_eq_of_lift (F := fun t => (L t).im) (Complex.continuous_im.comp hL)
    (fun t => Circle.ext ?_) (t := 0) ?_).symm
  · have he : Complex.exp (L t) = (Real.exp (L t).re : ℂ) * Complex.exp ((L t).im * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have hn : ‖Complex.exp (L t)‖ = Real.exp (L t).re := Complex.norm_exp _
    rw [Circle.coe_exp, Surface.Disc.coe_directionFrom, sub_zero, ← hLe t, hn, he,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  · have := congrArg Complex.im e
    simp at this
    simp
    exact le_antisymm (sub_le_iff_le_add'.1 this.ge) (le_sub_iff_add_le'.1 this.le)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The quotient of the carried section by the section, one at the zeros. -/
def shiftRatio (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (σ : S → ℂ) (q : S) : ℂ :=
  if σ q = 0 then 1 else moveSection φ σ q / σ q

/-- The map is the identity near the zeros of the section. -/
def IsFixedNearZeros (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (σ : S → ℂ) : Prop :=
  ∀ p, σ p = 0 → (φ : S → S) =ᶠ[𝓝 p] id

/-- A composite of maps fixed near the zeros is fixed there. -/
theorem IsFixedNearZeros.trans {φ ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {σ : S → ℂ}
    (hψ : IsFixedNearZeros ψ σ) (hφ : IsFixedNearZeros φ σ) :
    IsFixedNearZeros (ψ.trans φ) σ := fun p hp => by
  filter_upwards [hψ p hp, hφ p hp] with y h₁ h₂
  show φ (ψ y) = y
  rw [h₁, id, h₂, id]

variable [RiemannSurface S] {φ ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {σ : S → ℂ} {c : Circle → S}

omit [RiemannSurface S] in
/-- A zero is where it was. -/
theorem IsFixedNearZeros.symm_ne_zero (h : IsFixedNearZeros φ σ) {q : S} (hq : σ q ≠ 0) :
    σ (φ.symm q) ≠ 0 := fun e => by
  have h' : φ (φ.symm q) = φ.symm q := (h _ e).eq_of_nhds
  rw [φ.apply_symm_apply] at h'
  exact hq (h'.symm ▸ e)

omit [RiemannSurface S] in
/-- A moved point is a zero only if the point is one. -/
theorem IsFixedNearZeros.apply_ne_zero (h : IsFixedNearZeros φ σ) {p : S} (hp : σ p ≠ 0) :
    σ (φ p) ≠ 0 := fun e => by
  have h' : φ (φ p) = φ p := (h _ e).eq_of_nhds
  exact hp (φ.injective h' ▸ e)

variable (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det)

include hdet in
omit [RiemannSurface S] in
/-- The quotient has no zero. -/
theorem shiftRatio_ne_zero (h : IsFixedNearZeros φ σ) (q : S) : shiftRatio φ σ q ≠ 0 := by
  unfold shiftRatio
  split_ifs with hq
  · exact one_ne_zero
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (holFactor_ne_zero (hdet _)))
      (h.symm_ne_zero hq)) hq

omit [RiemannSurface S] in
/-- Where the map is the identity its complex linear part is one. -/
theorem holFactor_eq_one {y : S} (h : (φ : S → S) =ᶠ[𝓝 y] id) : holFactor φ y = 1 := by
  rw [holFactor, h.mfderiv_eq, mfderiv_id]
  have e : clmHol (ContinuousLinearMap.id ℝ ℂ) = 1 := by simp [clmHol]
  exact e

/-- **The quotient is continuous.** -/
theorem continuous_shiftRatio
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (h : IsFixedNearZeros φ σ) : Continuous (shiftRatio φ σ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : σ x = 0
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [eventually_eventuallyEq_nhds.2 (h x hx)] with y hy
    unfold shiftRatio
    split_ifs with h0
    · rfl
    · have e : φ.symm y = y := by
        conv_lhs => rw [← show φ y = y from hy.eq_of_nhds]
        exact φ.symm_apply_apply y
      rw [moveSection, e, holFactor_eq_one hy, one_pow, one_mul, div_self h0]
  · set χ := chartAt ℂ x
    have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    have hs := mem_chart_source ℂ x
    have hn := χ.open_source.mem_nhds hs
    have hd : ∀ p ∈ χ.source, deriv (χ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
      ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hm (mem_chart_source ℂ _) hp
    have hq0 : quarticComponent σ χ x ≠ 0 := mul_ne_zero (pow_ne_zero _ (hd x hs)) hx
    refine (((continuousOn_quarticComponent_moveSection φ hσ hm).continuousAt hn).div
      ((hσ _ hm).continuousAt hn) hq0).congr ?_
    filter_upwards [hn, ((hσ _ hm).continuousAt hn).eventually_ne hq0] with y hy hy0
    have hy1 : σ y ≠ 0 := (mul_ne_zero_iff.1 hy0).2
    simp only [Pi.div_apply, shiftRatio, if_neg hy1, quarticComponent]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (hd _ hy))

variable (φ σ) in
/-- The direction of the quotient, a map of the surface to the circle. -/
def shiftDirection (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det)
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (h : IsFixedNearZeros φ σ) : C(S, Circle) :=
  Surface.Disc.directionFrom 0 ⟨shiftRatio φ σ, continuous_shiftRatio hσ h⟩ (shiftRatio_ne_zero hdet h)

/-- The shift along a loop is the degree of the direction. -/
theorem degree_shiftDirection
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (h : IsFixedNearZeros φ σ) (γ : C(Circle, S)) :
    Circle.degree ((shiftDirection φ σ hdet hσ h).comp γ) = loopTurns (shiftRatio φ σ ∘ γ) := by
  rw [show shiftRatio φ σ ∘ γ =
    ((⟨shiftRatio φ σ, continuous_shiftRatio hσ h⟩ : C(S, ℂ)).comp γ : C(Circle, ℂ)) from rfl,
    loopTurns_eq_degree fun t => shiftRatio_ne_zero hdet h _]
  rfl

include hdet in
/-- **The law of the turns**: a moved curve turns as the curve and the shift along it together. -/
theorem circleTurning_comp_eq
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (h : IsFixedNearZeros φ σ) (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hv : ∀ t, velocity c t ≠ 0) (hσ0 : ∀ t, σ (c t) ≠ 0) :
    circleTurning σ (φ ∘ c) = circleTurning σ c + loopTurns (shiftRatio φ σ ∘ φ ∘ c) := by
  have hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (φ ∘ c) (Circle.exp θ) :=
    ((φ.contMDiff.comp hc).comp contMDiff_circleExp).of_le (by simp)
  have hv' : ∀ t, velocity (φ ∘ c) t ≠ 0 := fun t => by
    rw [MOV.velocity_comp hc φ.contMDiff]
    exact fun e => hv t (MOV.injective_mfderiv φ _ (e.trans (map_zero _).symm))
  have h0' : ∀ t, σ ((φ ∘ c) t) ≠ 0 := fun t => h.apply_ne_zero (hσ0 t)
  have h0'' : ∀ t, moveSection φ σ ((φ ∘ c) t) ≠ 0 := fun t =>
    (moveSection_eq_zero_iff φ hdet (c t)).not.2 (hσ0 t)
  have e := circleTurning_sub hσ (fun χ hχ => continuousOn_quarticComponent_moveSection φ hσ hχ)
    hc' hv' h0' h0''
  have e' : (fun t => moveSection φ σ ((φ ∘ c) t) / σ ((φ ∘ c) t)) = shiftRatio φ σ ∘ φ ∘ c :=
    funext fun t => (if_neg (h0' t)).symm
  rw [circleTurning_moveSection φ hdet hσ hc hv hσ0, e'] at e
  exact le_antisymm (sub_le_iff_le_add'.1 e.le) (le_sub_iff_add_le'.1 e.ge)

omit [RiemannSurface S] in
/-- The complex linear part of a composite is the product of the parts up to less than a quarter
turn. -/
theorem re_clmHol_comp_div_pos {L M : ℂ →L[ℝ] ℂ} (hL : 0 < L.det) (hM : 0 < M.det) :
    0 < (clmHol (L.comp M) / (clmHol L * clmHol M)).re := by
  have hα := clmHol_ne_zero hL
  have hβ := clmHol_ne_zero hM
  have e : clmHol (L.comp M) = clmHol L * clmHol M + clmAnti L * conj (clmAnti M) := by
    rw [clmHol, ContinuousLinearMap.coe_comp, Function.comp_apply, Function.comp_apply,
      clm_apply L, clm_apply L (M Complex.I), clm_apply M 1, clm_apply M Complex.I, map_one,
      Complex.conj_I]
    simp only [map_add, map_mul, map_neg, Complex.conj_I, mul_one]
    linear_combination ((clmHol L * (clmAnti M - clmHol M) +
      clmAnti L * (conj (clmHol M) - conj (clmAnti M))) / 2) * Complex.I_mul_I
  rw [e, add_div, div_self (mul_ne_zero hα hβ), Complex.add_re, Complex.one_re]
  have hlt : ‖clmAnti L * conj (clmAnti M) / (clmHol L * clmHol M)‖ < 1 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_conj,
      div_lt_one (mul_pos (norm_pos_iff.2 hα) (norm_pos_iff.2 hβ))]
    rw [clm_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hL hM
    have l₁ : ‖clmAnti L‖ < ‖clmHol L‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 hL)
    have l₂ : ‖clmAnti M‖ < ‖clmHol M‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 hM)
    exact mul_lt_mul'' l₁ l₂ (norm_nonneg _) (norm_nonneg _)
  exact neg_lt_iff_pos_add'.1 (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hlt)).1

variable (φ ψ) in
/-- The quotient of the complex linear part of a composite by the product of the parts. -/
def compFactor (p : S) : ℂ :=
  holFactor (ψ.trans φ) p / (holFactor φ (ψ p) * holFactor ψ p)

omit [RiemannSurface S] in
/-- The derivative of a composite. -/
theorem mfderiv_trans (p : S) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.trans φ) p =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (ψ p)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p) :=
  mfderiv_comp p (φ.contMDiff.mdifferentiable (by simp) _)
    (ψ.contMDiff.mdifferentiable (by simp) p)

variable (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p : ℂ →L[ℝ] ℂ).det)

include hdet hdet' in
omit [RiemannSurface S] in
/-- The composite has positive Jacobian. -/
theorem det_mfderiv_trans_pos (p : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.trans φ) p : ℂ →L[ℝ] ℂ).det := by
  have hm : ∀ L M : ℂ →L[ℝ] ℂ, (L.comp M).det = L.det * M.det := fun L M =>
    LinearMap.det_comp _ _
  rw [mfderiv_trans]
  exact lt_of_lt_of_eq (mul_pos (hdet _) (hdet' p)) (hm _ _).symm

include hdet hdet' in
omit [RiemannSurface S] in
/-- The quotient lies in the right half plane. -/
theorem re_compFactor_pos (p : S) : 0 < (compFactor φ ψ p).re := by
  rw [compFactor, holFactor, holFactor, holFactor, mfderiv_trans]
  exact re_clmHol_comp_div_pos (hdet (ψ p)) (hdet' p)

include hdet hdet' in
/-- The quotient is continuous. -/
theorem continuous_compFactor : Continuous (compFactor φ ψ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set a := chartAt ℂ x
  set b := chartAt ℂ (ψ x)
  set c := chartAt ℂ (φ (ψ x))
  have ha := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hb := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (ψ x)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (φ (ψ x))
  have hxa := mem_chart_source ℂ x
  have hxb := mem_chart_source ℂ (ψ x)
  have hxc := mem_chart_source ℂ (φ (ψ x))
  have key : ∀ y, y ∈ a.source → ψ y ∈ b.source → φ (ψ y) ∈ c.source →
      clmHol (fderiv ℝ (c ∘ φ ∘ b.symm) (b (ψ y))) * clmHol (fderiv ℝ (b ∘ ψ ∘ a.symm) (a y)) ≠ 0 ∧
      compFactor φ ψ y = clmHol (fderiv ℝ (c ∘ (ψ.trans φ) ∘ a.symm) (a y)) /
        (clmHol (fderiv ℝ (c ∘ φ ∘ b.symm) (b (ψ y))) *
          clmHol (fderiv ℝ (b ∘ ψ ∘ a.symm) (a y))) := fun y hya hyb hyc => by
    have e₁ := clmHol_fderiv_readIn φ.contMDiff hb hc hyb hyc
    have e₂ := clmHol_fderiv_readIn ψ.contMDiff ha hb hya hyb
    have e₃ := clmHol_fderiv_readIn (ψ.trans φ).contMDiff ha hc hya hyc
    have da := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas y) ha
      (mem_chart_source ℂ y) hya
    have db := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas (ψ y)) hb
      (mem_chart_source ℂ (ψ y)) hyb
    have dc := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas (φ (ψ y))) hc
      (mem_chart_source ℂ (φ (ψ y))) hyc
    have hH : clmHol (fderiv ℝ (c ∘ φ ∘ b.symm) (b (ψ y))) *
        clmHol (fderiv ℝ (b ∘ ψ ∘ a.symm) (a y)) *
          deriv (a ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) =
        deriv (c ∘ (chartAt ℂ (φ (ψ y))).symm) (chartAt ℂ (φ (ψ y)) (φ (ψ y))) *
          (holFactor φ (ψ y) * holFactor ψ y) := by
      rw [mul_assoc, e₂, ← mul_assoc, e₁, mul_assoc]
    have hne : holFactor φ (ψ y) * holFactor ψ y ≠ 0 :=
      mul_ne_zero (holFactor_ne_zero (hdet _)) (holFactor_ne_zero (hdet' _))
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, zero_mul] at hH
      exact mul_ne_zero dc hne hH.symm
    · rw [← mul_div_mul_right _ (clmHol (fderiv ℝ (c ∘ φ ∘ b.symm) (b (ψ y))) *
        clmHol (fderiv ℝ (b ∘ ψ ∘ a.symm) (a y))) da, e₃, hH]
      exact (mul_div_mul_left _ _ dc).symm
  refine ((continuousAt_clmHol_readIn (ψ.trans φ).contMDiff hc (x := x) hxc).div
    (((continuousAt_clmHol_readIn φ.contMDiff hc hxc).comp ψ.continuous.continuousAt).mul
      (continuousAt_clmHol_readIn ψ.contMDiff hb hxb))
    (key x hxa hxb hxc).1).congr ?_
  filter_upwards [a.open_source.mem_nhds hxa,
    ψ.continuous.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hxb),
    (φ.continuous.comp ψ.continuous).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hxc)] with y h₁ h₂ h₃
  exact (key y h₁ h₂ h₃).2.symm

include hdet hdet' in
omit [RiemannSurface S] in
/-- The quotient of a composite at a moved point. -/
theorem shiftRatio_comp_apply (hφ : IsFixedNearZeros φ σ) (hψ : IsFixedNearZeros ψ σ) (p : S) :
    shiftRatio (ψ.trans φ) σ (φ (ψ p)) = shiftRatio φ σ (φ (ψ p)) *
      shiftRatio ψ σ (ψ p) * compFactor φ ψ p ^ 4 := by
  by_cases hp : σ p = 0
  · have e₁ : ψ p = p := (hψ p hp).eq_of_nhds
    have e₂ : φ p = p := (hφ p hp).eq_of_nhds
    have e₃ : compFactor φ ψ p = 1 := by
      rw [compFactor, holFactor_eq_one ((hψ.trans hφ) p hp), e₁, holFactor_eq_one (hφ p hp),
        holFactor_eq_one (hψ p hp), mul_one, div_one]
    simp [shiftRatio, e₁, e₂, e₃, hp]
  · have h₁ := hψ.apply_ne_zero hp
    have h₂ := hφ.apply_ne_zero h₁
    have := holFactor_ne_zero (hdet (ψ p))
    have := holFactor_ne_zero (hdet' p)
    have e₁ : moveSection (ψ.trans φ) σ (φ (ψ p)) = holFactor (ψ.trans φ) p ^ 4 * σ p :=
      moveSection_apply (ψ.trans φ) σ p
    simp only [shiftRatio, if_neg h₁, if_neg h₂, e₁, moveSection_apply, compFactor]
    field_simp

include hdet hdet' in
/-- **The shift of a composite.** -/
theorem loopTurns_shiftRatio_comp
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hφ : IsFixedNearZeros φ σ) (hψ : IsFixedNearZeros ψ σ) {γ : Circle → S} (hγ : Continuous γ) :
    loopTurns (shiftRatio (ψ.trans φ) σ ∘ γ) =
      loopTurns (shiftRatio φ σ ∘ γ) + loopTurns (shiftRatio ψ σ ∘ φ.symm ∘ γ) := by
  set w : Circle → ℂ := compFactor φ ψ ∘ ψ.symm ∘ φ.symm ∘ γ with hw
  have hwc : Continuous w := (continuous_compFactor hdet hdet').comp
    (ψ.symm.continuous.comp (φ.symm.continuous.comp hγ))
  have hwre : ∀ t, 0 < (w t).re := fun t => re_compFactor_pos hdet hdet' _
  have hw0 : ∀ t, w t ≠ 0 := fun t e => (hwre t).ne' (by rw [e, Complex.zero_re])
  have hsplit : shiftRatio (ψ.trans φ) σ ∘ γ =
      (shiftRatio φ σ ∘ γ) * (shiftRatio ψ σ ∘ φ.symm ∘ γ) * (w * w * (w * w)) :=
    funext fun t => by
      obtain ⟨p, hp⟩ : ∃ p, φ (ψ p) = γ t := ⟨ψ.symm (φ.symm (γ t)), by simp⟩
      simp only [Pi.mul_apply, Function.comp_apply, hw, ← hp, φ.symm_apply_apply,
        ψ.symm_apply_apply, shiftRatio_comp_apply hdet hdet' hφ hψ]
      ring
  have hc₁ : Continuous (shiftRatio φ σ ∘ γ) := (continuous_shiftRatio hσ hφ).comp hγ
  have hc₂ : Continuous (shiftRatio ψ σ ∘ φ.symm ∘ γ) :=
    (continuous_shiftRatio hσ hψ).comp (φ.symm.continuous.comp hγ)
  rw [hsplit, loopTurns_mul (hc₁.mul hc₂)
      (fun t => mul_ne_zero (shiftRatio_ne_zero hdet hφ _) (shiftRatio_ne_zero hdet' hψ _))
      ((hwc.mul hwc).mul (hwc.mul hwc))
      (fun t => mul_ne_zero (mul_ne_zero (hw0 t) (hw0 t)) (mul_ne_zero (hw0 t) (hw0 t))),
    loopTurns_mul hc₁ (fun t => shiftRatio_ne_zero hdet hφ _) hc₂
      (fun t => shiftRatio_ne_zero hdet' hψ _),
    loopTurns_mul (hwc.mul hwc) (fun t => mul_ne_zero (hw0 t) (hw0 t)) (hwc.mul hwc)
      (fun t => mul_ne_zero (hw0 t) (hw0 t)), loopTurns_mul hwc hw0 hwc hw0,
    loopTurns_eq_zero_of_re_pos hwc hwre]
  simp

end FloerTheory.AbsoluteGrading
