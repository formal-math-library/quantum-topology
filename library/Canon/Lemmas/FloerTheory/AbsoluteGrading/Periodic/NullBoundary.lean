/-
Combinations of whole circles that are null in homology bound triply periodic domains.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian

/-!
# Null combinations of circles

On a closed surface let every map to the circle have total degree zero along a combination of
embedded circles.  The product of the maps dual to the circles then has a logarithm.  Less the
angles of the factors, it is an integral function that is constant next to the points off the
circles and jumps across each of them by its coefficient.  So a combination of whole circles of a
pointed triple that is null in homology is the boundary of a triply periodic domain.

## Main results

* `FloerTheory.AbsoluteGrading.eq_zero_of_forall_degree`: classes of degree zero along all circles.
* `FloerTheory.AbsoluteGrading.exists_isDualClass_cls`: the dual map of a circle.
* `FloerTheory.AbsoluteGrading.exists_hasJump`: the function of a null combination.
* `FloerTheory.AbsoluteGrading.exists_periodicBoundary`: the periodic domain.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **Classes of degree zero.**  A class of maps to the circle that has degree zero along every
embedded circle is zero. -/
theorem eq_zero_of_forall_degree [CompactSpace S] (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) {U : H1 S}
    (h : ∀ δ (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ), degree (circleMap hδ) U = 0) :
    U = 0 := by
  obtain ⟨e, he, u, -, -, hu⟩ := exists_dual_basis ℚ ha
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  have := StableMappingClass.Moduli.isTorsionFree_H1 S
  have hfree : Module.Free ℤ (H1 S) := Module.free_of_finite_type_torsion_free'
  have hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d := by
    rw [Module.finrank_linearMap, finrank_self, mul_one, hrk rfl]
  have hli : LinearIndependent ℚ fun k => circleClass ℚ (circleMap (he k)) :=
    Fintype.linearIndependent_iff.2 fun r hr k => congrFun (hu r fun k => by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hr (u k)) k
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hdim, two_mul])
  have hz : ∀ φ : H1 S →ₗ[ℤ] ℚ, φ U = 0 := fun φ => by
    have hφ : φ ∈ Submodule.span ℚ (range fun k => circleClass ℚ (circleMap (he k))) :=
      hspan ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hφ
    simp [LinearMap.sum_apply, h _ (he _)]
  let B := Module.Free.chooseBasis ℤ (H1 S)
  refine B.ext_elem fun i => ?_
  have := hz ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ B.coord i)
  simpa using this

/-- The intersection number of two transverse circles as a sum over points of the second. -/
theorem exists_algebraicIntersection_eq_sum {γ δ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    ∃ (P : Finset Circle) (σ : Circle → Circle), (∀ v, δ v ∈ range γ ↔ v ∈ P) ∧
      (∀ v ∈ P, γ (σ v) = δ v ∧ (conj (velocity γ (σ v)) * velocity δ v).im ≠ 0) ∧
      algebraicIntersection γ δ =
        ∑ v ∈ P, (ClassMaslov.lineSign (velocity γ (σ v)) (velocity δ v) : ℤ) := by
  have hfγ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have hfδ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
    Subsingleton.pairwise
  have hfin : {p : Circle × Circle | γ p.1 = δ p.2}.Finite :=
    finite_crossings hfγ hfδ (fun _ _ s t e h0 => htr s t e (by simp [crossingSign, h0])) 0 0
  let P : Finset Circle := (hfin.image Prod.snd).toFinset
  have hP : ∀ v, v ∈ P ↔ δ v ∈ range γ := fun v => by
    simp only [P, Set.Finite.mem_toFinset, mem_image, mem_range]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p.1, e ▸ hp⟩, fun ⟨s, hs⟩ => ⟨(s, v), hs, rfl⟩⟩
  let σ : Circle → Circle := fun v => Function.invFun γ (δ v)
  have hσ : ∀ v ∈ P, γ (σ v) = δ v := fun v hv => Function.invFun_eq ((hP v).1 hv)
  have hne : ∀ v ∈ P, (conj (velocity γ (σ v)) * velocity δ v).im ≠ 0 := fun v hv h0 =>
    htr _ _ (hσ v hv) (by simp [crossingSign, h0])
  refine ⟨P, σ, fun v => (hP v).symm, fun v hv => ⟨hσ v hv, hne v hv⟩, ?_⟩
  rw [algebraicIntersection, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (Finset.sum_nbij' (fun v => (σ v, v)) Prod.snd (fun v hv => by simp [hσ v hv])
    (fun p hp => (hP _).2 ⟨p.1, by simpa using hp⟩) (fun v _ => rfl) (fun p hp => ?_)
    fun v hv => ?_).symm
  · have hp' : γ p.1 = δ p.2 := by simpa using hp
    refine Prod.ext (hγ.isEmbedding.injective ?_) rfl
    exact (hσ p.2 ((hP _).2 ⟨p.1, hp'⟩)).trans hp'.symm
  · rw [ClassMaslov.lineSign_eq]
    rcases lt_or_gt_of_ne (hne v hv) with h | h
    · simp only [if_neg (not_lt.2 h.le), crossingSign, sign_neg h]
      rfl
    · simp only [if_pos h, crossingSign, sign_pos h]
      rfl

/-- **The dual map of a circle** is `-1` on the circle only, and its imaginary part is negative on
the left and positive on the right. -/
theorem exists_isDualClass_cls [CompactSpace S] {γ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    ∃ u : C(S, Circle), IsDualClass γ (cls u) ∧ (∀ x, u x = -1 ↔ x ∈ range γ) ∧
      ∀ θ, ∀ᶠ r : ℝ in 𝓝[≠] 0, r * (u (sidePoint γ θ r) : ℂ).im < 0 := by
  obtain ⟨u, hu1, -, hloc, hdeg⟩ := GenusDetection.exists_dualMaps (c := fun _ : Fin 1 => γ)
    (fun _ => hγ) Subsingleton.pairwise
  refine ⟨u 0, fun δ hδ htr => ?_, hu1 0, fun θ => ?_⟩
  · obtain ⟨P, σ, hP, hσ, e⟩ := exists_algebraicIntersection_eq_sum hγ hδ htr
    rw [degree_cls, e]
    exact hdeg 0 (circleMap hδ) (((hδ.comp_circleExp (by simp)).1).of_le (by simp)) P σ hP hσ
  have hfγ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have := SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ (γ (Circle.exp θ)) with hφ
  set V := velocity γ (Circle.exp θ) with hV
  have hV0 : V ≠ 0 := hfγ.velocity_ne_zero 0 _
  set p := φ (γ (Circle.exp θ))
  have hp : p ∈ φ.target := φ.map_source (mem_chart_source ℂ _)
  -- a closed curve runs to and fro on a segment across the circle
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ t ∈ Icc (-ε) ε,
      p + (t : ℝ) * (Complex.I * V) ∈ φ.target := by
    have hc : Continuous fun t : ℝ => p + (t : ℂ) * (Complex.I * V) := by fun_prop
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hc.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds
        (show p + ((0 : ℝ) : ℂ) * _ ∈ _ by simpa using hp)))
    exact ⟨ε, hε, fun t ht => h (by rwa [Real.closedBall_eq_Icc, zero_sub, zero_add])⟩
  have hmem : ∀ w : Circle,
      p + ((ε * (w : ℂ).im : ℝ) : ℂ) * (Complex.I * V) ∈ φ.target := fun w => by
    refine hball _ (abs_le.1 ?_)
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ((Complex.abs_im_le_norm _).trans_eq w.norm_coe)
  have hmem' : ∀ t : ℝ, p + ((ε * Real.sin t : ℝ) : ℂ) * (Complex.I * V) ∈ φ.target := fun t => by
    have := hmem (Circle.exp t)
    rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
  let δ : C(Circle, S) := ⟨fun w => φ.symm (p + ((ε * (w : ℂ).im : ℝ) : ℂ) * (Complex.I * V)),
    φ.continuousOn_symm.comp_continuous (by fun_prop) hmem⟩
  have hexp : ∀ t : ℝ, δ (Circle.exp t) =
      φ.symm (p + ((ε * Real.sin t : ℝ) : ℂ) * (Complex.I * V)) := fun t => by
    simp only [δ, ContinuousMap.coe_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => δ (Circle.exp t) := by
    simp only [hexp]
    refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := 1) (x := γ (Circle.exp θ))).comp_contMDiff
      (f := fun t : ℝ => p + ((ε * Real.sin t : ℝ) : ℂ) * (Complex.I * V)) ?_ hmem'
    exact contMDiff_iff_contDiff.2 (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul Real.contDiff_sin)).mul contDiff_const))
  have hδ0 : δ (Circle.exp 0) = γ (Circle.exp θ) := by
    rw [hexp, Real.sin_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    exact φ.left_inv (mem_chart_source ℂ _)
  have hv : velocity δ (Circle.exp 0) = ε * (Complex.I * V) := by
    refine (hasDerivAt_velocity hδ 0).unique ?_
    rw [hδ0]
    have hd : HasDerivAt (fun t : ℝ => p + ((ε * Real.sin t : ℝ) : ℂ) * (Complex.I * V))
        (((ε * Real.cos 0 : ℝ) : ℂ) * (Complex.I * V)) 0 :=
      (((Real.hasDerivAt_sin 0).const_mul ε).ofReal_comp.mul_const _).const_add _
    rw [Real.cos_zero, mul_one] at hd
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show φ (δ (Circle.exp t)) = _
    rw [hexp, φ.right_inv (hmem' t)]
  have him : (conj V * velocity δ (Circle.exp 0)).im = ε * Complex.normSq V := by
    rw [hv, show conj V * (ε * (Complex.I * V)) = ε * Complex.I * (V * conj V) by ring,
      Complex.mul_conj]
    simp
  have hpos : 0 < ε * Complex.normSq V := mul_pos hε (Complex.normSq_pos.2 hV0)
  have h := hloc 0 δ hδ (Circle.exp θ) (Circle.exp 0) hδ0.symm (him ▸ hpos.ne') 0 rfl
  rw [← hV, ClassMaslov.lineSign_eq, him, if_pos hpos] at h
  have ht : Tendsto (fun r : ℝ => Real.arcsin (r / ε)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [Real.arcsin_eq_zero_iff, hε.ne'] using hr
  filter_upwards [ht.eventually h, nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)]
    with r hr hr'
  have hsin : ε * Real.sin (Real.arcsin (r / ε)) = r := by
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hε]; linarith [hr'.1])
      (by rw [div_le_iff₀ hε]; linarith [hr'.2])]
    field_simp
  rw [hexp, hsin, Units.val_one, Int.cast_one, one_mul, sub_zero] at hr
  rcases lt_trichotomy r 0 with h0 | rfl | h0
  · exact mul_neg_of_neg_of_pos h0 (pos_of_mul_neg_right hr
      (Real.arcsin_lt_zero.2 (div_neg_of_neg_of_pos h0 hε)).le)
  · simp at hr
  · exact mul_neg_of_pos_of_neg h0 (neg_of_mul_neg_right hr (Real.arcsin_pos.2 (div_pos h0 hε)).le)

/-- **Null combinations have jump functions.**  If the total degree along a combination of embedded
circles of every map to the circle is zero, some integral function is constant next to the points
off the circles and jumps across each circle by its coefficient. -/
theorem exists_hasJump [CompactSpace S] {ι : Type*} [Fintype ι] {γ : ι → Circle → S}
    (hγ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ k)) (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) {j : ι → ℤ} (hj : ∑ k, j k • degree (circleMap (hγ k)) = 0) :
    ∃ P : S → ℤ, ContinuousOn P (⋃ k, range (γ k))ᶜ ∧
      ∀ k θ, (∀ l ≠ k, γ k (Circle.exp θ) ∉ range (γ l)) → HasJump P (γ k) θ (j k) := by
  classical
  choose u hu hu1 hloc using fun k => exists_isDualClass_cls (hγ k)
  have hnull : IsNull (∏ k, u k ^ j k) := by
    rw [← cls_eq_zero_iff]
    have hsum : ∀ A : Finset ι, cls (∏ k ∈ A, u k ^ j k) = ∑ k ∈ A, j k • cls (u k) := fun A => by
      induction A using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, cls_one]
      | insert k A hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, cls_mul, cls_zsmul, ih]
    rw [hsum]
    refine eq_zero_of_forall_degree hS ha fun δ hδ => ?_
    obtain ⟨v, hv, -⟩ := exists_isDualClass hδ
    have h := LinearMap.congr_fun hj v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h
    simp only [map_sum, map_zsmul, (hu _).degree_eq_neg hv (hγ _) hδ, smul_neg,
      Finset.sum_neg_distrib, h, neg_zero]
  obtain ⟨F, hF⟩ := hnull
  -- the logarithm of the product less the angles of the factors
  have hex : ∀ x, ∃ m : ℤ, F x - ∑ k, j k * Complex.arg (u k x) = m * (2 * π) := fun x => by
    have h : Circle.exp (F x) = Circle.exp (∑ k, j k * Complex.arg (u k x)) := by
      rw [← hF, ContinuousMap.prod_apply]
      refine (Finset.prod_congr rfl fun k _ => ?_).trans
        (map_sum Circle.expHom (fun k => (j k * Complex.arg (u k x) : ℝ)) Finset.univ).symm
      show (u k x) ^ j k = Circle.exp (j k * Complex.arg (u k x))
      rw [Circle.exp_intCast_mul, Circle.exp_arg]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, by rw [hm, add_sub_cancel_left]⟩
  choose P hP using hex
  have hπ := Real.pi_pos
  have hPr : ∀ x, (P x : ℝ) = (F x - ∑ k, j k * Complex.arg (u k x)) / (2 * π) := fun x => by
    rw [hP]
    field_simp
  have hne : ∀ {z : Circle}, z ≠ -1 → (z : ℂ) ∈ Complex.slitPlane := fun {z} hz => by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hz ?_, z.coe_ne_zero⟩
    rw [← Circle.exp_arg z, h]
    ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rfl
  have huc : ∀ k, Continuous fun x => (u k x : ℂ) := fun k =>
    continuous_subtype_val.comp (u k).continuous
  have hcont : ∀ k x, x ∉ range (γ k) →
      ContinuousAt (fun x => Complex.arg (u k x)) x := fun k x hx =>
    (Complex.continuousAt_arg (hne fun h => hx ((hu1 k x).1 h))).comp
      (f := fun x => ((u k x : Circle) : ℂ)) (huc k).continuousAt
  refine ⟨P, ?_, fun k θ hs => ?_⟩
  · refine Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 fun x hx => ?_
    refine ContinuousAt.continuousWithinAt ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
    show ContinuousAt (fun x => (P x : ℝ)) x
    simp only [hPr]
    exact (F.continuous.continuousAt.sub (tendsto_finsetSum _ fun k _ =>
      (hcont k x (hx k)).const_mul _)).div_const _
  -- the angle of the dual map goes to `-π` on the left and to `π` on the right
  set s := Circle.exp θ with hθ
  set φ := chartAt ℂ (γ k s)
  have hx : Tendsto (sidePoint (γ k) θ) (𝓝 0) (𝓝 (γ k s)) := by
    have h1 : Continuous fun r : ℝ => φ (γ k s) + r * (Complex.I * velocity (γ k) s) := by fun_prop
    have h2 := (φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ (γ k s)))).tendsto.comp
      (h1.tendsto' 0 (φ (γ k s)) (by simp))
    rwa [φ.left_inv (mem_chart_source ℂ (γ k s))] at h2
  have hn : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ neg_zero).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (sidePoint (γ k) θ) (𝓝[>] 0) (𝓝 (γ k s)) := hx.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun r => sidePoint (γ k) θ (-r)) (𝓝[>] 0) (𝓝 (γ k s)) := hx.comp hn
  have hk : (u k (γ k s) : ℂ) = -1 := by
    rw [(hu1 k _).2 (mem_range_self s)]
    rfl
  have hL : Tendsto (fun r => Complex.arg (u k (sidePoint (γ k) θ r))) (𝓝[>] 0) (𝓝 (-π)) := by
    refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := u k (γ k s))
      (by rw [hk]; norm_num) (by rw [hk]; simp)).comp
      (tendsto_nhdsWithin_iff.2 ⟨((huc k).tendsto _).comp hl, ?_⟩)
    filter_upwards [nhdsGT_le_nhdsNE 0 (hloc k θ), self_mem_nhdsWithin] with r h (h0 : 0 < r)
    exact neg_of_mul_neg_right h h0.le
  have hR : Tendsto (fun r => Complex.arg (u k (sidePoint (γ k) θ (-r)))) (𝓝[>] 0) (𝓝 π) := by
    refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := u k (γ k s))
      (by rw [hk]; norm_num) (by rw [hk]; simp)).comp
      (tendsto_nhdsWithin_iff.2 ⟨((huc k).tendsto _).comp hr, ?_⟩)
    have hn' : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hn, by
        filter_upwards [self_mem_nhdsWithin] with r (h0 : 0 < r)
        exact neg_ne_zero.2 h0.ne'⟩
    filter_upwards [hn'.eventually (hloc k θ), self_mem_nhdsWithin] with r h (h0 : 0 < r)
    exact (pos_of_mul_neg_right h (neg_nonpos.2 h0.le)).le
  have hlim : Tendsto (fun r => ((P (sidePoint (γ k) θ r) - P (sidePoint (γ k) θ (-r)) : ℤ) : ℝ))
      (𝓝[>] 0) (𝓝 (j k)) := by
    have h : ∀ l, Tendsto (fun r => j l * Complex.arg (u l (sidePoint (γ k) θ r)) -
        j l * Complex.arg (u l (sidePoint (γ k) θ (-r)))) (𝓝[>] 0)
        (𝓝 (if l = k then -(j k * (2 * π)) else 0)) := fun l => by
      split_ifs with hlk
      · subst hlk
        convert (hL.const_mul (j l : ℝ)).sub (hR.const_mul (j l : ℝ)) using 2
        ring
      · have hc := hcont l _ (hs l hlk)
        simpa using ((hc.tendsto.comp hl).const_mul (j l : ℝ)).sub
          ((hc.tendsto.comp hr).const_mul (j l : ℝ))
    have h1 := (((F.continuous.tendsto _).comp hl).sub ((F.continuous.tendsto _).comp hr)).sub
      (tendsto_finsetSum Finset.univ fun l _ => h l)
    rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), sub_self, zero_sub, neg_neg]
      at h1
    convert h1.div_const (2 * π) using 2
    · simp only [Int.cast_sub, hPr, Function.comp_apply, Finset.sum_sub_distrib]
      ring
    · field_simp
  exact tendsto_pure.1 ((Int.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff.2 hlim).trans
    (nhds_discrete ℤ ▸ le_rfl))

/-- **A combination of whole circles that is null in homology is the boundary of a triply periodic
domain.** -/
theorem exists_periodicBoundary (hT : IsPointedTriple a b c z) {ja jb jc : Fin d → ℤ}
    (hj : circleSum a (fun i => (hT.2.1.1 i).isEmbedding.continuous) ja +
      circleSum b (fun i => (hT.2.2.1.1 i).isEmbedding.continuous) jb +
      circleSum c (fun i => (hT.2.2.2.1.1 i).isEmbedding.continuous) jc = 0) :
    ∃ P, HasPeriodicBoundary a b c z P ja jb jc := by
  have := hT.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -⟩ := id hT
  let γ : Fin d ⊕ Fin d ⊕ Fin d → Circle → S := Sum.elim a (Sum.elim b c)
  have hγ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ k) := by
    rintro (k | k | k)
    exacts [ha.1 k, hb.1 k, hc.1 k]
  obtain ⟨P, hP, hjump⟩ := exists_hasJump hγ hS ha (j := Sum.elim ja (Sum.elim jb jc)) (by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    exact hj)
  have hoff : (⋃ k, range (γ k))ᶜ = offTriple a b c := by
    rw [iUnion_sum, iUnion_sum, ← union_assoc]
    rfl
  rw [hoff] at hP
  have hval : ∀ k {others : Set S}, (∀ l ≠ k, range (γ l) ⊆ others) →
      HasCircleJump (fun p => P p - P z) others (γ k) (Sum.elim ja (Sum.elim jb jc) k) :=
    fun k others hk => hasCircleJump_of_forall_hasJump fun θ hs => by
      have h := (hjump k θ fun l hl h => hs (hk l hl h)).sub (hasJump_const (P z))
      rwa [sub_zero] at h
  have hown : ∀ (g : Fin d → Circle → S) (T : Set S) {i j}, j ≠ i →
      range (g j) ⊆ otherCircles g T i := fun g T i j hij =>
    subset_union_of_subset_right (subset_biUnion_of_mem (u := fun j => range (g j))
      (show j ∈ {j | j ≠ i} from hij)) _
  have hset : ∀ (g : Fin d → Circle → S) i, range (g i) ⊆ Manifold3.circleSet g := fun g i =>
    subset_iUnion (fun i => range (g i)) i
  refine ⟨fun p => P p - P z, fun x hx y hy => congrArg (· - P z) ?_, sub_self _,
    fun i => hval (Sum.inl i) ?_, fun i => hval (Sum.inr (Sum.inl i)) ?_,
    fun i => hval (Sum.inr (Sum.inr i)) ?_⟩
  · exact isPreconnected_connectedComponentIn.constant
      (hP.mono (connectedComponentIn_subset _ _)) hy (mem_connectedComponentIn hx)
  · rintro (l | l | l) hl
    exacts [hown a _ fun e => hl (e ▸ rfl),
      subset_union_of_subset_left ((hset b l).trans subset_union_left) _,
      subset_union_of_subset_left ((hset c l).trans subset_union_right) _]
  · rintro (l | l | l) hl
    exacts [subset_union_of_subset_left ((hset a l).trans subset_union_left) _,
      hown b _ fun e => hl (e ▸ rfl),
      subset_union_of_subset_left ((hset c l).trans subset_union_right) _]
  · rintro (l | l | l) hl
    exacts [subset_union_of_subset_left ((hset a l).trans subset_union_left) _,
      subset_union_of_subset_left ((hset b l).trans subset_union_right) _,
      hown c _ fun e => hl (e ▸ rfl)]

end FloerTheory.AbsoluteGrading
