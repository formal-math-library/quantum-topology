/-
The preimage of a plane curve under the map that folds the plane onto a parabola.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CurveComponents
import Canon.Lemmas.Manifold.SubmersiveLevelSet

/-!
# Folding the plane along a parabola

The map `x ↦ |x| ^ 2 - C + x.im i` folds the plane along the imaginary axis onto the points on and
inside a parabola.  If a closed plane curve is bounded in the real direction and vertical far out,
and the parabola is large, then the preimage of the curve is a smooth compact curve with one
component for each component of the curve that is not compact.

## Main definitions

* `FurtherNotions.AnnularCobordism.parabolaFold C`: the map.
* `FurtherNotions.AnnularCobordism.IsVerticalFrom A R`: the condition on the curve.

## Main results

* `FurtherNotions.AnnularCobordism.IsVerticalFrom.isPreconnected_fold`: the preimage of a component is
  connected.
* `FurtherNotions.AnnularCobordism.IsVerticalFrom.fderiv_fold_ne_zero`: the preimage is smooth.
-/

open Set Function Topology Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- The map that folds the plane along the imaginary axis onto the inside of a parabola. -/
def parabolaFold (C : ℝ) (x : ℂ) : ℂ := ⟨x.re ^ 2 + x.im ^ 2 - C, x.im⟩

/-- The map that folds the plane along a parabola is smooth. -/
theorem contDiff_parabolaFold (C : ℝ) : ContDiff ℝ ∞ (parabolaFold C) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (((Complex.reCLM.contDiff.pow 2).add
    (Complex.imCLM.contDiff.pow 2)).sub contDiff_const |>.prodMk Complex.imCLM.contDiff)

/-- The set `A` has real parts of absolute value at most `R`, and is vertical at the heights of
absolute value at least `R`. -/
structure IsVerticalFrom (A : Set ℂ) (R : ℝ) : Prop where
  abs_re_le : ∀ p ∈ A, |p.re| ≤ R
  mem_of_le : ∀ x y y' : ℝ, R ≤ y → R ≤ y' → (⟨x, y⟩ : ℂ) ∈ A → (⟨x, y'⟩ : ℂ) ∈ A
  mem_of_ge : ∀ x y y' : ℝ, y ≤ -R → y' ≤ -R → (⟨x, y⟩ : ℂ) ∈ A → (⟨x, y'⟩ : ℂ) ∈ A

namespace IsVerticalFrom

variable {A : Set ℂ} {R C : ℝ}

/-- **The preimage of a component is connected.** -/
theorem isPreconnected_fold (hA : IsVerticalFrom A R) (hcl : IsClosed A) (hR : 0 ≤ R)
    (hC : R ^ 2 + R ≤ C) {p : ℂ} (hc : ¬ IsCompact (connectedComponentIn A p)) :
    IsPreconnected (parabolaFold C ⁻¹' connectedComponentIn A p) := by
  set B := connectedComponentIn A p
  have hBA : B ⊆ A := connectedComponentIn_subset A p
  have hB : IsPreconnected B := isPreconnected_connectedComponentIn
  -- the parabola
  let w : ℂ → ℝ := fun p => √(p.re + C)
  have hw : ∀ p ∈ A, R ≤ w p ∧ w p ^ 2 = p.re + C := fun p hp => by
    have h1 := (abs_le.1 (hA.abs_re_le p hp)).1
    exact ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sq_sqrt (by nlinarith)⟩
  have hwc : Continuous w := by fun_prop
  -- the component is drawn into the parabola
  let r : ℂ → ℂ := fun p => ⟨p.re, max (-w p) (min p.im (w p))⟩
  have hr : Continuous r := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (by fun_prop))
  have hr1 : ∀ q, |q.im| ≤ w q → r q = q := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_le.1 hq
    refine Complex.ext rfl ?_
    show max (-w q) (min q.im (w q)) = q.im
    rw [min_eq_left h2, max_eq_right h1]
  have hr2 : ∀ q ∈ A, w q ≤ |q.im| → (r q).im ^ 2 = q.re + C := fun q hq h => by
    have h1 := hw q hq
    have h0 : 0 ≤ w q := hR.trans h1.1
    rw [← h1.2]
    rcases le_abs'.1 h with h2 | h2
    · rw [show (r q).im = -w q from max_eq_left ((min_le_left _ _).trans h2), neg_sq]
    · rw [show (r q).im = w q by
        show max (-w q) (min q.im (w q)) = w q
        rw [min_eq_right h2, max_eq_right (by linarith)]]
  have hrB : ∀ q ∈ B, r q ∈ B := fun q hq => by
    obtain ⟨h1, -⟩ := hw q (hBA hq)
    rcases le_total |q.im| (w q) with h2 | h2
    · rwa [hr1 q h2]
    rw [show B = connectedComponentIn A q from connectedComponentIn_eq hq]
    rcases le_abs'.1 h2 with h3 | h3
    · rw [show r q = ⟨q.re, -w q⟩ from Complex.ext rfl (max_eq_left ((min_le_left _ _).trans h3))]
      exact mem_component_of_vertical (isPreconnected_Iic (a := -R)) (mem_Iic.2 (by linarith))
        (fun t ht => hA.mem_of_ge q.re q.im t (by linarith) ht (hBA hq)) (mem_Iic.2 (by linarith))
    · rw [show r q = ⟨q.re, w q⟩ from Complex.ext rfl (by
        show max (-w q) (min q.im (w q)) = w q
        rw [min_eq_right h3, max_eq_right (by linarith)])]
      exact mem_component_of_vertical (isPreconnected_Ici (a := R)) (mem_Ici.2 (by linarith))
        (fun t ht => hA.mem_of_le q.re q.im t (by linarith) ht (hBA hq)) (mem_Ici.2 h1)
  -- the two halves of the preimage
  let σ : ℝ → ℂ → ℂ := fun ε q => ⟨ε * √(q.re + C - q.im ^ 2), q.im⟩
  have hσ : ∀ ε, IsPreconnected (σ ε '' (r '' B)) := fun ε =>
    (hB.image _ hr.continuousOn).image _ (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) Complex.continuous_im)).continuousOn
  have hσf : ∀ ε, ε ^ 2 = 1 → σ ε '' (r '' B) ⊆ parabolaFold C ⁻¹' B := by
    rintro ε hε _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have h1 : (r q).im ^ 2 ≤ (r q).re + C := by
      rcases le_total |q.im| (w q) with h2 | h2
      · rw [hr1 q h2, ← (hw q (hBA hq)).2, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      · exact (hr2 q (hBA hq) h2).le
    have h2 : parabolaFold C (σ ε (r q)) = r q := by
      refine Complex.ext ?_ rfl
      show (ε * √((r q).re + C - (r q).im ^ 2)) ^ 2 + (r q).im ^ 2 - C = (r q).re
      rw [mul_pow, hε, Real.sq_sqrt (by linarith)]
      ring
    rw [mem_preimage, h2]
    exact hrB q hq
  have hU : parabolaFold C ⁻¹' B = σ 1 '' (r '' B) ∪ σ (-1) '' (r '' B) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (hσf 1 (by norm_num))
      (hσf (-1) (by norm_num)))
    have h1 : r (parabolaFold C x) = parabolaFold C x := hr1 _ (by
      refine Real.le_sqrt_of_sq_le ?_
      show |x.im| ^ 2 ≤ x.re ^ 2 + x.im ^ 2 - C + C
      rw [sq_abs]
      nlinarith [sq_nonneg x.re])
    have h2 : √((parabolaFold C x).re + C - (parabolaFold C x).im ^ 2) = |x.re| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      show x.re ^ 2 + x.im ^ 2 - C + C - x.im ^ 2 = x.re ^ 2
      ring
    rcases le_total 0 x.re with h3 | h3
    · refine Or.inl ⟨_, ⟨_, hx, h1⟩, Complex.ext ?_ rfl⟩
      show 1 * √((parabolaFold C x).re + C - (parabolaFold C x).im ^ 2) = x.re
      rw [h2, abs_of_nonneg h3, one_mul]
    · refine Or.inr ⟨_, ⟨_, hx, h1⟩, Complex.ext ?_ rfl⟩
      show -1 * √((parabolaFold C x).re + C - (parabolaFold C x).im ^ 2) = x.re
      rw [h2, abs_of_nonpos h3, neg_mul_neg, one_mul]
  -- they meet, since the component leaves the parabola
  obtain ⟨q, hq, hqw⟩ : ∃ q ∈ B, w q ≤ |q.im| := by
    by_contra! h
    refine hc ((isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
      (isClosed_connectedComponentIn hcl p) fun q hq => ⟨abs_le.1 (hA.abs_re_le q (hBA hq)),
        abs_le.1 ((h q hq).le.trans (Real.sqrt_le_sqrt (?_ : q.re + C ≤ R + C)))⟩)
    linarith [(abs_le.1 (hA.abs_re_le q (hBA hq))).2]
  have h0 : σ 1 (r q) = σ (-1) (r q) := by
    have h1 : √((r q).re + C - (r q).im ^ 2) = 0 := by
      rw [hr2 q (hBA hq) hqw]
      exact Real.sqrt_eq_zero'.2 (sub_self _).le
    refine Complex.ext ?_ rfl
    show 1 * √((r q).re + C - (r q).im ^ 2) = -1 * √((r q).re + C - (r q).im ^ 2)
    rw [h1, mul_zero, mul_zero]
  rw [hU]
  exact (hσ 1).union (σ 1 (r q)) ⟨_, ⟨q, hq, rfl⟩, rfl⟩ (h0 ▸ ⟨_, ⟨q, hq, rfl⟩, rfl⟩) (hσ (-1))

/-- **The preimage is smooth.** -/
theorem fderiv_fold_ne_zero (hA : IsVerticalFrom A R) (hR : 0 ≤ R) (hC : R ^ 2 + R < C) {g : ℂ → ℝ}
    (hg : IsSubmersiveLevelSet A g) {x : ℂ} (hx : g (parabolaFold C x) = 0) :
    fderiv ℝ (fun x => g (parabolaFold C x)) x ≠ 0 := by
  intro h0
  set D := fderiv ℝ g (parabolaFold C x) with hDdef
  have hgx : HasFDerivAt g D (parabolaFold C x) :=
    (hg.contDiff.differentiable (by simp) _).hasFDerivAt
  have hD1 : ∀ a b : ℝ, D ⟨a, b⟩ = a * D 1 + b * D Complex.I := fun a b => by
    have h1 : (⟨a, b⟩ : ℂ) = a • (1 : ℂ) + b • Complex.I := Complex.ext (by simp) (by simp)
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hD2 : D 1 = 0 → D Complex.I = 0 → False := fun h1 h2 => by
    obtain ⟨v, hv⟩ := hg.surjective_fderiv _ ((hg.mem_iff _).2 hx) 1
    have := hD1 v.re v.im
    rw [h1, h2, mul_zero, mul_zero, add_zero] at this
    exact one_ne_zero (hv.symm.trans this)
  -- the derivative of the composition along the axes
  have hfold : ∀ v : ℂ, D ⟨2 * x.re * v.re + 2 * x.im * v.im, v.im⟩ = 0 := fun v => by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add x.re
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add x.im
    have h3 : HasDerivAt (fun t : ℝ => ((x.re + t * v.re) ^ 2 + (x.im + t * v.im) ^ 2 - C,
        x.im + t * v.im)) (2 * x.re * v.re + 2 * x.im * v.im, v.im) 0 := by
      refine HasDerivAt.prodMk ?_ ?_
      · refine (((h1.pow 2).add (h2.pow 2)).sub_const C).congr_deriv ?_
        simp
      · simpa using h2
    have h4 : HasDerivAt (fun t : ℝ => parabolaFold C (x + t • v))
        ⟨2 * x.re * v.re + 2 * x.im * v.im, v.im⟩ 0 := by
      have h5 := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h3
      refine (h5.congr_of_eventuallyEq (.of_forall fun t => ?_))
      exact Complex.ext (by simp [parabolaFold]) (by simp [parabolaFold])
    have h5 := hgx.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
    have h6 : HasFDerivAt (fun x => g (parabolaFold C x)) (0 : ℂ →L[ℝ] ℝ) x := by
      rw [← h0]
      exact ((hg.contDiff.comp (contDiff_parabolaFold C)).differentiable (by simp) x).hasFDerivAt
    have h7 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact h5.unique (h6.comp_hasDerivAt_of_eq (0 : ℝ) h7 (by simp))
  have h1 := hfold 1
  have h2 := hfold Complex.I
  rw [hD1] at h1 h2
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, zero_add, zero_mul, one_mul] at h1 h2
  by_cases hre : x.re = 0
  · -- the curve is vertical at the point
    have hxA : parabolaFold C x ∈ A := (hg.mem_iff _).2 hx
    have h3 := (abs_le.1 (hA.abs_re_le _ hxA)).1
    have h4 : R < |x.im| := by
      have h5 : (parabolaFold C x).re = x.im ^ 2 - C := by
        show x.re ^ 2 + x.im ^ 2 - C = x.im ^ 2 - C
        rw [hre]
        ring
      refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
      rw [sq_abs]
      linarith
    have h5 : D Complex.I = 0 := by
      have h6 : HasDerivAt (fun t : ℝ => parabolaFold C x + t • Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add (parabolaFold C x)
      refine (hgx.comp_hasDerivAt_of_eq (0 : ℝ) h6 (by simp)).unique ((hasDerivAt_const (0 : ℝ)
        (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.2 h4)] with t ht
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at ht
      have h7 : parabolaFold C x + t • Complex.I = ⟨(parabolaFold C x).re, x.im + t⟩ :=
        Complex.ext (by simp) (by simp [parabolaFold])
      rw [comp_apply, h7, ← hg.mem_iff]
      rcases lt_abs.1 h4 with h8 | h8
      · rw [abs_of_pos (hR.trans_lt h8)] at ht
        exact hA.mem_of_le _ x.im _ h8.le (by linarith) hxA
      · rw [abs_of_neg (by linarith)] at ht
        exact hA.mem_of_ge _ x.im _ (by linarith) (by linarith) hxA
    rw [h5, add_zero] at h2
    refine hD2 ((mul_eq_zero.1 h2).resolve_left ?_) h5
    have := hR.trans_lt h4
    simpa using this
  · have h3 : D 1 = 0 := (mul_eq_zero.1 h1).resolve_left (by simpa using hre)
    rw [h3, mul_zero, zero_add] at h2
    exact hD2 h3 h2

/-- **There are at most as many circles as components.** -/
theorem ncard_le_of_fold (hA : IsVerticalFrom A R) (hcl : IsClosed A) (hR : 0 ≤ R)
    (hC : R ^ 2 + R ≤ C) (hc : ∀ p ∈ A, ¬ IsCompact (connectedComponentIn A p))
    (hfin : (connectedComponentIn A '' A).Finite) {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite)
    (hd : 𝒞.PairwiseDisjoint id) (h : ∀ K ∈ 𝒞, IsSmoothCircle K)
    (hU : ⋃₀ 𝒞 = parabolaFold C ⁻¹' A) :
    𝒞.ncard ≤ (connectedComponentIn A '' A).ncard := by
  have hne : ∀ K ∈ 𝒞, ∃ x, x ∈ K := fun K hK => (h K hK).1.nonempty
  choose! x hx using hne
  have hxA : ∀ K ∈ 𝒞, parabolaFold C (x K) ∈ A := fun K hK => hU.le ⟨K, hK, hx K hK⟩
  refine ncard_le_ncard_of_injOn (fun K => connectedComponentIn A (parabolaFold C (x K)))
    (fun K hK => mem_image_of_mem _ (hxA K hK)) (fun K hK L hL hKL => ?_) hfin
  by_contra hne
  have hcK : IsClosed K := (h K hK).1.isCompact.isClosed
  have hcL : IsClosed (⋃₀ (𝒞 \ {K})) :=
    (isCurveAt_sUnion hf.sdiff (hd.subset sdiff_subset) fun M hM => h M hM.1).1.isClosed
  have hKL' : ∀ z ∈ K, z ∉ ⋃₀ (𝒞 \ {K}) := by
    rintro z hz ⟨M, hM, hzM⟩
    exact (hd hM.1 hK hM.2).le_bot ⟨hzM, hz⟩
  have hsub : parabolaFold C ⁻¹' connectedComponentIn A (parabolaFold C (x K)) ⊆
      K ∪ ⋃₀ (𝒞 \ {K}) := by
    rw [← sUnion_insert, insert_sdiff_singleton, insert_eq_of_mem hK, hU]
    exact preimage_mono (connectedComponentIn_subset _ _)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hA.isPreconnected_fold hcl hR hC
    (hc _ (hxA K hK))) K _ hcK hcL hsub (by
      rw [disjoint_iff_inter_eq_empty.1 (disjoint_left.2 hKL'), inter_empty]) with h1 | h1
  · have h2 : x L ∈ K := h1 (by
      rw [mem_preimage, show connectedComponentIn A (parabolaFold C (x K)) = _ from hKL]
      exact mem_connectedComponentIn (hxA L hL))
    exact hKL' _ h2 ⟨L, ⟨hL, fun h => hne h.symm⟩, hx L hL⟩
  · exact hKL' _ (hx K hK) (h1 (mem_connectedComponentIn (hxA K hK)))

end IsVerticalFrom

end FurtherNotions.AnnularCobordism
