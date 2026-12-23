import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.LINK.SpannedPotentials
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GradingAgreement.Proofs.SystemChain

/-!
# Potentials of null combinations of circles

Let no map to the circle turn in total along a combination of embedded circles of a closed
surface.  The product of the powers of the dual maps then has a logarithm, and the difference of
this logarithm and the combination of the principal arguments, divided by `2π`, is an integer
function, constant near every point off the circles, which jumps across each circle by its
coefficient.  Along any partition of the circles in two it splits locally.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.eventually_im_sides`: a dual map on the
  two sides of its circle.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_potential`: the potential. -/

open Set Function Filter Topology Bruschlinsky

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov _root_.FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis _root_.FloerAnalysis.GenusDetection
  FurtherProofs.DInvariant.FloerAnalysis.GenusDetection _root_.FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A dual map has negative imaginary part just left of its circle and positive just right. -/
theorem eventually_im_sides {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {u : C(S, Circle)} (hu : IsDualMap c u)
    (θ : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, (u (sidePoint c θ ε) : ℂ).im < 0 ∧
      0 < (u (sidePoint c θ (-ε)) : ℂ).im := by
  set V := velocity c (Circle.exp θ) with hV
  have hV0 : V ≠ 0 :=
    (Diag.isCurveFamily_of_isSmoothEmbedding (d := 1) (c := fun _ => c) (fun _ => hc)
      fun i j hij => absurd (Subsingleton.elim i j) hij).velocity_ne_zero 0 _
  set x := c (Circle.exp θ) with hx
  set φ := chartAt ℂ x with hφ
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (mem_chart_target ℂ x)
  set r : ℝ := ρ / (2 * ‖V‖) with hr
  have hr0 : 0 < r := by positivity
  have hmem : ∀ v : Circle, φ x + ((r * (v : ℂ).im : ℝ) : ℂ) * (Complex.I * V) ∈ φ.target :=
    fun v => hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, abs_mul, abs_of_pos hr0]
      have h1 : |(v : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe v)
      calc r * |(v : ℂ).im| * ‖V‖ ≤ r * 1 * ‖V‖ := by gcongr
        _ = ρ / 2 := by rw [hr]; field_simp
        _ < ρ := half_lt_self hρ)
  let δ : C(Circle, S) := ⟨fun v => φ.symm (φ x + ((r * (v : ℂ).im : ℝ) : ℂ) * (Complex.I * V)),
    φ.symm.continuousOn.comp_continuous (by fun_prop) hmem⟩
  have hδ : ∀ w : ℝ, δ (Circle.exp w) = sidePoint c θ (r * Real.sin w) := fun w => by
    simp [δ, sidePoint, hφ, hV, hx, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hδ1 : δ 1 = x := by
    rw [← Circle.exp_zero, hδ, Real.sin_zero, mul_zero]
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun w : ℝ => δ (Circle.exp w) := by
    simp only [hδ]
    refine (contMDiffOn_chart_symm (n := 1)).comp_contMDiff ?_ fun w => ?_
    · exact (contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul Real.contDiff_sin)).mul contDiff_const))).contMDiff
    · simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hmem (Circle.exp w)
  have hvel : velocity δ 1 = ((r : ℝ) : ℂ) * (Complex.I * V) := by
    rw [velocity, hδ1]
    refine HasDerivAt.deriv ?_
    have h : ∀ w : ℝ, φ (δ (1 * Circle.exp w)) =
        φ x + ((r * Real.sin w : ℝ) : ℂ) * (Complex.I * V) := fun w => by
      rw [one_mul]
      refine (congrArg φ (show δ (Circle.exp w) = φ.symm _ from rfl)).trans
        ((φ.right_inv (hmem _)).trans ?_)
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    simp only [← hφ, h]
    simpa using ((Complex.ofRealCLM.hasDerivAt.scomp (0 : ℝ)
      ((Real.hasDerivAt_sin 0).const_mul r)).mul_const (Complex.I * V)).const_add (φ x)
  have him : (conj V * velocity δ 1).im ≠ 0 := by
    rw [hvel, show conj V * ((r : ℂ) * (Complex.I * V)) =
      ((r * Complex.normSq V : ℝ) : ℂ) * Complex.I by
        push_cast [Complex.normSq_eq_conj_mul_self]; ring, Complex.mul_I_im, Complex.ofReal_re]
    exact mul_ne_zero hr0.ne' (Complex.normSq_pos.2 hV0).ne'
  have hline : lineSign V (velocity δ 1) = 1 := if_pos (by
    rw [hvel, show (r : ℂ) * (Complex.I * V) / V = (r : ℂ) * Complex.I by field_simp]
    simpa using hr0)
  have hev := hu.sign_change δ hsm (Circle.exp θ) 1 hδ1.symm him 0 Circle.exp_zero
  simp only [← hV, hline, Units.val_one, Int.cast_one, one_mul, hδ, sub_zero] at hev
  -- the side points are points of the curve
  set g : ℝ → ℝ := fun ε => Real.arcsin (ε / r) with hg
  have hgc : Tendsto g (𝓝 0) (𝓝 0) :=
    (Real.continuous_arcsin.comp (continuous_id.div_const r)).tendsto' 0 0 (by simp)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < r :=
    eventually_nhdsWithin_iff.2 ((eventually_lt_nhds hr0).mono fun ε h1 h2 => ⟨h2, h1⟩)
  have hne : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun ε => g (s * ε)) (𝓝[>] 0) (𝓝[≠] 0) := fun s hs => by
    refine tendsto_nhdsWithin_iff.2 ⟨(hgc.comp ((continuous_const.mul continuous_id).tendsto' 0 0
      (by simp))).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hsmall] with ε hε
    simp only [mem_compl_iff, mem_singleton_iff, hg, Real.arcsin_eq_zero_iff, div_eq_zero_iff,
      hr0.ne', or_false]
    rcases hs with rfl | rfl <;> simp [hε.1.ne']
  filter_upwards [(hne 1 (Or.inl rfl)).eventually hev, (hne (-1) (Or.inr rfl)).eventually hev,
    hsmall] with ε h1 h2 hε
  have hsin : ∀ e : ℝ, |e| < r → r * Real.sin (Real.arcsin (e / r)) = e := fun e he => by
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hr0]; linarith [(abs_lt.1 he).1])
      (by rw [div_le_one hr0]; linarith [(abs_lt.1 he).2])]
    field_simp
  simp only [one_mul, neg_one_mul, hg] at h1 h2
  rw [hsin _ (by rw [abs_of_pos hε.1]; exact hε.2)] at h1
  rw [hsin _ (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2)] at h2
  have hp : 0 < Real.arcsin (ε / r) := Real.arcsin_pos.2 (div_pos hε.1 hr0)
  have hn : Real.arcsin (-ε / r) < 0 := Real.arcsin_lt_zero.2
    (div_neg_of_neg_of_pos (neg_neg_of_pos hε.1) hr0)
  exact ⟨(mul_neg_iff.1 h1).elim (fun h => h.2) (fun h => absurd hp h.1.asymm),
    (mul_neg_iff.1 h2).elim (fun h => absurd hn h.1.asymm) (fun h => h.2)⟩

omit [RiemannSurface S] in
/-- The principal argument of a dual map is continuous off its circle. -/
theorem continuousAt_arg_dualMap [CompactSpace S] {c : Circle → S} {u : C(S, Circle)}
    (hu : IsDualMap c u) {x : S} (hx : x ∉ range c) :
    ContinuousAt (fun y => Complex.arg (u y)) x := by
  refine (Complex.continuousAt_arg ?_).comp (f := fun y => (u y : ℂ))
    (continuous_subtype_val.comp u.continuous).continuousAt
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  refine hx ((hu.eq_neg_one_iff x).1 (Circle.ext ?_))
  have h1 := Circle.normSq_coe (u x)
  rw [Complex.normSq_apply, h.2, mul_zero, add_zero] at h1
  refine Complex.ext ?_ (by simp [h.2])
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
  nlinarith [h.1]

/-- An integer valued function is continuous where its real values are. -/
theorem continuousOn_of_cast {X : Type*} [TopologicalSpace X] {f : X → ℤ} {s : Set X}
    (h : ContinuousOn (fun x => (f x : ℝ)) s) : ContinuousOn f s := fun x hx =>
  (Int.isClosedEmbedding_coe_real.isInducing.continuousWithinAt_iff).2 (h x hx)

/-- The exponential of an integral combination. -/
theorem exp_sum_mul {ι : Type*} (s : Finset ι) (n : ι → ℤ) (A : ι → ℝ) :
    Circle.exp (∑ i ∈ s, (n i : ℝ) * A i) = ∏ i ∈ s, Circle.exp (A i) ^ n i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih,
      ← Circle.exp_intCast_mul]

variable [CompactSpace S] {g : ℕ} {a : Fin g → Circle → S} {z : S}

/-- **The potential of a null combination.**  If no map to the circle turns in total along a
combination of embedded circles, some integer function that vanishes at a given point splits
locally along every partition of the circles and jumps across each by its coefficient. -/
theorem exists_potential (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    {ι : Type*} [Fintype ι] {c : ι → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) {n : ι → ℤ}
    (hn : ∀ u : C(S, Circle),
      ∑ i, n i * Circle.degree (u.comp ⟨c i, (hc i).isEmbedding.continuous⟩) = 0) :
    ∃ f : S → ℤ, f z = 0 ∧
      (∀ s : Finset ι, IsSplit (⋃ i ∈ s, range (c i)) (⋃ i ∉ s, range (c i)) f) ∧
      ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump f (c i) θ (n i) := by
  classical
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have := hS.pathConnectedSpace
  choose u hu using fun i => exists_isDualMap (hc i)
  set U : C(S, Circle) := ∏ i, u i ^ n i with hU
  -- the product has degree zero along every loop
  obtain ⟨η, hη, hd⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨Q, hQ, -⟩ := exists_intersectionForm ℚ hS hd ha hη
  have hcls : ∀ s : Finset ι, cls (∏ i ∈ s, u i ^ n i) = ∑ i ∈ s, n i • cls (u i) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, cls_mul, ih, cls_zsmul]
  have hzero : (∑ i, (n i : ℚ) • circleClass ℚ (circleMap (hc i))) = 0 :=
      LinearMap.ext fun y => by
    obtain ⟨v, rfl⟩ := cls_surjective y
    have h := congrArg (Int.cast : ℤ → ℚ) (hn v)
    push_cast at h
    simpa [LinearMap.sum_apply, degree_cls] using h
  have hemb : ∀ {δ : Circle → S} (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ),
      Circle.degree (U.comp (circleMap hδ)) = 0 := fun {δ} hδ => by
    have hdual : ∀ i, IsDualClass (c i) (cls (u i)) := fun i δ' hδ' hx =>
      (degree_cls _ _).trans (degree_eq_algebraicIntersection (hc i) hδ' hx (hu i))
    have h0 : ((degree (circleMap hδ) (cls U) : ℤ) : ℚ) = 0 := by
      rw [hU, hcls, map_sum]
      push_cast [map_zsmul, smul_eq_mul]
      calc _ = Q (∑ i, (n i : ℚ) • circleClass ℚ (circleMap (hc i)))
            (circleClass ℚ (circleMap hδ)) := by
            simp [map_sum, LinearMap.sum_apply, hQ _ _ (hc _) hδ _ (hdual _)]
        _ = 0 := by rw [hzero, map_zero, LinearMap.zero_apply]
    rw [degree_cls] at h0
    exact_mod_cast h0
  obtain ⟨L, hL⟩ := Link.isNull_of_forall_degree (u := U) fun γ => by
    obtain ⟨p, q, hpq⟩ := hd.exists_degree_eq_sum hS ha hη γ
    rw [hpq U]
    simp only [show ∀ k, Circle.degree (U.comp ⟨a k, (ha.1 k).isEmbedding.continuous⟩) = 0
      from fun k => hemb (ha.1 k),
      show ∀ k, Circle.degree (U.comp ⟨η k, (hη.1 k).isEmbedding.continuous⟩) = 0
      from fun k => hemb (hη.1 k), mul_zero, Finset.sum_const_zero, add_zero]
  -- the integer function
  set A : ι → S → ℝ := fun i x => Complex.arg (u i x) with hA
  have hexp : ∀ (s : Finset ι) x,
      Circle.exp (∑ i ∈ s, (n i : ℝ) * A i x) = (∏ i ∈ s, u i ^ n i : C(S, Circle)) x := by
    intro s x
    rw [exp_sum_mul, ContinuousMap.prod_apply]
    simp [hA, Circle.exp_arg]
  have hint : ∀ x, ∃ k : ℤ, L x = (∑ i, (n i : ℝ) * A i x) + k * (2 * π) := fun x =>
    Circle.exp_eq_exp.1 (by rw [hexp, ← hU]; exact (hL x).symm)
  choose k hk using hint
  have hdiv : ∀ x, ((k x - k z : ℤ) : ℝ) = ((L x - ∑ i, (n i : ℝ) * A i x) -
      (L z - ∑ i, (n i : ℝ) * A i z)) / (2 * π) := fun x => by
    rw [hk x, hk z]
    push_cast
    field_simp
    ring
  refine ⟨fun x => k x - k z, sub_self _, fun s p => ?_, fun i θ hi => ?_⟩
  · -- a branch of the logarithm of the first part near a point
    set UA : C(S, Circle) := ∏ i ∈ s, u i ^ n i with hUA
    set ℓ : S → ℝ := fun x => Complex.arg (UA x / UA p : Circle) + Complex.arg (UA p) with hℓ
    set W : Set S := {x | ((UA x / UA p : Circle) : ℂ) ∈ Complex.slitPlane}
    have hWo : IsOpen W := Complex.isOpen_slitPlane.preimage
      (continuous_subtype_val.comp (UA.continuous.div' continuous_const))
    have hℓexp : ∀ x, Circle.exp (ℓ x) = UA x := fun x => by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, div_mul_cancel]
    have hℓc : ∀ x ∈ W, ContinuousAt ℓ x := fun x hx =>
      ((Complex.continuousAt_arg hx).comp (f := fun y => ((UA y / UA p : Circle) : ℂ))
        (continuous_subtype_val.comp (UA.continuous.div' continuous_const)).continuousAt).add
          continuousAt_const
    have hint' : ∀ x, ∃ m : ℤ, ℓ x = (∑ i ∈ s, (n i : ℝ) * A i x) + m * (2 * π) := fun x =>
      Circle.exp_eq_exp.1 (by rw [hexp, hℓexp])
    choose m hm using hint'
    refine ⟨W, hWo, by simp [W], m, fun x => k x - k z - m x, ?_, ?_, fun x _ => by ring⟩
    · refine continuousOn_of_cast fun x hx => ContinuousAt.continuousWithinAt ?_
      have he : (fun y => (m y : ℝ)) = fun y => (ℓ y - ∑ i ∈ s, (n i : ℝ) * A i y) / (2 * π) := by
        funext y
        rw [hm y]
        field_simp
        ring
      rw [he]
      exact ((hℓc x hx.1).sub (tendsto_finsetSum _ fun i hi => ((continuousAt_arg_dualMap (hu i)
        fun h => hx.2 (mem_biUnion (x := i) hi h))).const_mul _)).div_const _
    · refine continuousOn_of_cast fun x hx => ContinuousAt.continuousWithinAt ?_
      have he : (fun y => ((k y - k z - m y : ℤ) : ℝ)) = fun y =>
          (L y - ℓ y - ∑ i ∈ sᶜ, (n i : ℝ) * A i y) / (2 * π) - (k z : ℝ) := by
        funext y
        rw [hm y, hk y, ← Finset.sum_add_sum_compl s]
        push_cast
        field_simp
        ring
      rw [he]
      exact (((L.continuous.continuousAt.sub (hℓc x hx.1)).sub (tendsto_finsetSum _ fun i hi =>
        ((continuousAt_arg_dualMap (hu i) fun h => hx.2 (mem_biUnion (x := i)
          (Finset.mem_compl.1 hi) h))).const_mul _)).div_const _).sub continuousAt_const
  · -- the jump
    set x₀ := c i (Circle.exp θ) with hx₀
    have h0 : Tendsto (sidePoint (c i) θ) (𝓝[>] 0) (𝓝 x₀) :=
      (tendsto_sidePoint (c i) θ).mono_left nhdsWithin_le_nhds
    have h0' : Tendsto (fun ε => sidePoint (c i) θ (-ε)) (𝓝[>] 0) (𝓝 x₀) :=
      (tendsto_sidePoint (c i) θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
    have hm1 : (u i x₀ : ℂ) = -1 := by
      rw [((hu i).eq_neg_one_iff x₀).2 (mem_range_self _)]
      simp
    have hside := eventually_im_sides (hc i) (hu i) θ
    have hcu : Continuous fun y => (u i y : ℂ) := continuous_subtype_val.comp (u i).continuous
    have hiA : Tendsto (fun ε => A i (sidePoint (c i) θ ε) - A i (sidePoint (c i) θ (-ε)))
        (𝓝[>] 0) (𝓝 (-π - π)) := by
      refine Tendsto.sub ?_ ?_
      · refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by norm_num)
          (by norm_num)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, hside.mono fun ε h => h.1⟩)
        exact hm1 ▸ (hcu.tendsto x₀).comp h0
      · refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1)
          (by norm_num) (by norm_num)).comp
            (tendsto_nhdsWithin_iff.2 ⟨?_, hside.mono fun ε h => h.2.le⟩)
        exact hm1 ▸ (hcu.tendsto x₀).comp h0'
    have hjA : ∀ j ∈ Finset.univ, Tendsto
        (fun ε => (n j : ℝ) * (A j (sidePoint (c i) θ ε) - A j (sidePoint (c i) θ (-ε))))
        (𝓝[>] 0) (𝓝 (if j = i then (n j : ℝ) * (-π - π) else 0)) := by
      intro j _
      split_ifs with hji
      · subst hji
        exact hiA.const_mul _
      · have hcA := continuousAt_arg_dualMap (hu j) (hi j hji)
        simpa using ((hcA.tendsto.comp h0).sub (hcA.tendsto.comp h0')).const_mul (n j : ℝ)
    have hreal : Tendsto (fun ε => (((k (sidePoint (c i) θ ε) - k z) -
        (k (sidePoint (c i) θ (-ε)) - k z) : ℤ) : ℝ)) (𝓝[>] 0) (𝓝 (n i : ℝ)) := by
      have h1 := ((((L.continuous.tendsto x₀).comp h0).sub
        ((L.continuous.tendsto x₀).comp h0')).sub (tendsto_finsetSum _ hjA)).div_const (2 * π)
      rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i),
        show (L x₀ - L x₀ - (n i : ℝ) * (-π - π)) / (2 * π) = n i by field_simp; ring] at h1
      refine h1.congr fun ε => ?_
      simp only [Function.comp_apply, hk (sidePoint (c i) θ ε), hk (sidePoint (c i) θ (-ε)),
        mul_sub, Finset.sum_sub_distrib]
      push_cast
      field_simp
      ring
    have hZ := (Int.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff).2 hreal
    rw [nhds_discrete, tendsto_pure] at hZ
    exact hZ

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
