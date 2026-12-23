/-
Strips in the torus between its coordinate circles are constant.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.OrientedStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusTarget

/-!
# Strips in the torus

A strip in the torus with one edge on each coordinate circle has two angles, one of which vanishes
on each edge.  When its Dirichlet integral is finite and both ends are at the crossing, the
integral of its Jacobian is zero.  So a solution for any positive structure is constant.

## Main results

* `FurtherProofs.FloerNaturality.exists_torus_lift`: the angles.
* `FurtherProofs.FloerNaturality.eq_crossing_of_isStripSolution`: the strips are constant.
-/

open Set Filter MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch
open scoped Manifold ContDiff Topology ENNReal ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The angles of a strip in the torus.** -/
theorem exists_torus_lift {v : ℝ × ℝ → AngleTorus} (hc : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ))
    (h₀ : ∀ t : ℝ, v (0, t) ∈ range torusUpper) (h₁ : ∀ t : ℝ, v (1, t) ∈ range torusLower) :
    ∃ V : ℝ × ℝ → ℂ, ContinuousOn V (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (V z) = v z) ∧
      (∀ t : ℝ, (V (0, t)).re = 0) ∧ ∀ t : ℝ, (V (1, t)).im = 0 := by
  obtain ⟨θ, hθ, hθv, hθ0⟩ := exists_angle (AngleTorus.continuous_fst.comp_continuousOn hc)
    (left_mem_Icc.2 zero_le_one) fun t => by
      obtain ⟨s, hs⟩ := h₀ t
      exact (congrArg Prod.fst hs).symm
  obtain ⟨η, hη, hηv, hη1⟩ := exists_angle (AngleTorus.continuous_snd.comp_continuousOn hc)
    (right_mem_Icc.2 zero_le_one) fun t => by
      obtain ⟨s, hs⟩ := h₁ t
      exact (congrArg Prod.snd hs).symm
  refine ⟨fun z => ⟨θ z, η z⟩, ?_, fun z hz => Prod.ext (hθv z hz) (hηv z hz), hθ0, hη1⟩
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hθ.prodMk hη)

/-- Near a point the angles are the coordinates up to a constant. -/
theorem eventually_torus_lift_eq {v : ℝ × ℝ → AngleTorus} {V : ℝ × ℝ → ℂ} {T : Set (ℝ × ℝ)}
    (hV : ContinuousOn V T) (hVv : ∀ z ∈ T, AngleTorus.proj (V z) = v z) {z : ℝ × ℝ} (hz : z ∈ T) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝[T] z, V w = chartAt ℂ (v z) (v w) + c := by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (v z) (V z)
    (by rw [hVv z hz]; exact mem_chart_source ℂ _)
  refine ⟨-c, ?_⟩
  filter_upwards [(hV z hz).eventually hc, self_mem_nhdsWithin] with w hw hwT
  rw [← hVv w hwT, hw]
  ring

/-- The derivative of the angles is that of the strip. -/
theorem fderiv_torus_lift {v : ℝ × ℝ → AngleTorus} {V : ℝ × ℝ → ℂ} {z : ℝ × ℝ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) v z) {c : ℂ}
    (hV : ∀ᶠ w in 𝓝 z, V w = chartAt ℂ (v z) (v w) + c) (u : ℝ × ℝ) :
    fderiv ℝ V z u = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) v z u := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (chartAt ℂ (v z) ∘ v) z _ :=
    ((mdifferentiable_chart (v z)).mdifferentiableAt
      (mem_chart_source ℂ (v z))).hasMFDerivAt.comp z hv.hasMFDerivAt
  have h1 : HasFDerivAt V _ z := (h.hasFDerivAt.add_const c).congr_of_eventuallyEq hV
  rw [h1.fderiv]
  exact mfderiv_chartAt_torus (mem_chart_source ℂ (v z)) _

section Angles

variable {T₀ T₁ : Set AngleTorus}
  {F : ℝ × ℝ → ∀ x : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}
  {v : ℝ × ℝ → AngleTorus} (hv : IsStripSolution T₀ T₁ F univ v) {V : ℝ × ℝ → ℂ}
  (hVc : ContinuousOn V (Icc (0 : ℝ) 1 ×ˢ univ))
  (hVv : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (V z) = v z)
include hv hVc hVv

/-- The angles of a solution are smooth. -/
theorem contDiffOn_torus_lift : ContDiffOn ℝ ∞ V (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => by
  obtain ⟨c, hc⟩ := eventually_torus_lift_eq hVc hVv hz
  have h := ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (v z)) (mem_chart_source ℂ (v z))).comp_contMDiffWithinAt z
      (hv.contMDiffOn.mono (fun _ h => ⟨mem_univ _, h⟩) z hz)).contDiffWithinAt
  exact (h.add contDiffWithinAt_const).congr_of_eventuallyEq hc (hc.self_of_nhdsWithin hz)

/-- In the open strip a solution is differentiable, with the derivative of its angles. -/
theorem mdifferentiableAt_and_fderiv_torus_lift {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) v z ∧
      ∀ u : ℝ × ℝ, fderiv ℝ V z u = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) v z u := by
  have hT := strip_mem_nhds hz
  obtain ⟨c, hc⟩ := eventually_torus_lift_eq hVc hVv (mem_of_mem_nhds hT)
  have hd := ((hv.contMDiffOn.mono (fun _ h => ⟨mem_univ _, h⟩) z (mem_of_mem_nhds hT)).contMDiffAt
    hT).mdifferentiableAt (by simp)
  exact ⟨hd, fderiv_torus_lift hd (nhdsWithin_eq_nhds.2 hT ▸ hc)⟩

/-- **The Jacobian of the angles** of a solution for structures compatible with the orientation is
nowhere negative, and vanishes only with the derivative. -/
theorem jacobian_torus_lift (hF : ∀ z ∈ openStrip, ∀ (x : AngleTorus) (u : ℂ), u ≠ 0 →
      0 < u.re * Complex.im (F z x u) - u.im * Complex.re (F z x u)) {z : ℝ × ℝ}
    (hz : z ∈ openStrip) : 0 ≤ jacobian V z ∧ (jacobian V z = 0 → fderiv ℝ V z = 0) := by
  obtain ⟨-, hder⟩ := mdifferentiableAt_and_fderiv_torus_lift hv hVc hVv hz
  have heq : fderiv ℝ V z (1, 0) = - F z (v z) (fderiv ℝ V z (0, 1)) := by
    rw [hder, hder]
    exact eq_neg_of_add_eq_zero_left (hv.equation z ⟨mem_univ _, hz⟩)
  have h1 : jacobian V z = (fderiv ℝ V z (0, 1)).re * Complex.im (F z (v z) (fderiv ℝ V z (0, 1))) -
      (fderiv ℝ V z (0, 1)).im * Complex.re (F z (v z) (fderiv ℝ V z (0, 1))) := by
    rw [jacobian, partialS, partialT, heq]
    generalize F z (v z) (fderiv ℝ V z (0, 1)) = a
    rw [show Complex.re (-a) = -Complex.re a from Complex.neg_re a,
      show Complex.im (-a) = -Complex.im a from Complex.neg_im a]
    ring
  rcases eq_or_ne (fderiv ℝ V z (0, 1)) 0 with h0 | h0
  · have h2 : fderiv ℝ V z (1, 0) = 0 := by
      rw [heq, h0]
      exact neg_eq_zero.2 (map_zero _)
    exact ⟨by simp [h1, h0], fun _ =>
      ContinuousLinearMap.prod_ext (by ext; simpa using h2) (by ext; simpa using h0)⟩
  · have h2 := hF z hz (v z) _ h0
    exact ⟨h1 ▸ h2.le, fun h => absurd (h1.symm.trans h) h2.ne'⟩

/-- The angles of a solution of finite Dirichlet integral have finite Dirichlet integral. -/
theorem lintegral_torus_lift_ne_top (hA : dirichletIntegral (torusEmbedding ∘ v) univ ≠ ⊤) :
    ∫⁻ z in openStrip, ENNReal.ofReal (sqLength V z) ≠ ⊤ := by
  have hemb : ∀ z ∈ openStrip, ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 →
      ‖fderiv ℝ V z u‖ ^ 2 ≤ 2 * ‖fderiv ℝ (torusEmbedding ∘ v) z‖ ^ 2 := fun z hz u hu => by
    obtain ⟨hvd, hder⟩ := mdifferentiableAt_and_fderiv_torus_lift hv hVc hVv hz
    have h1 : fderiv ℝ (torusEmbedding ∘ v) z u =
        (((v z).1 : ℂ) * ((fderiv ℝ V z u).re * Complex.I),
          ((v z).2 : ℂ) * ((fderiv ℝ V z u).im * Complex.I)) := by
      rw [hder, ← mfderiv_eq_fderiv, mfderiv_comp z (contMDiff_torusEmbedding.mdifferentiableAt
        (by simp)) hvd]
      exact mfderiv_torusEmbedding (v z) _
    have h2 := (fderiv ℝ (torusEmbedding ∘ v) z).le_of_opNorm_le le_rfl u
    rw [h1, Prod.norm_def] at h2
    simp only [norm_mul, Circle.norm_coe, one_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h2
    have h3 := h2.trans (mul_le_of_le_one_right (norm_nonneg _) hu)
    have h4 := (le_max_left _ _).trans h3
    have h5 := (le_max_right _ _).trans h3
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs (fderiv ℝ V z u).re, sq_abs (fderiv ℝ V z u).im,
      abs_nonneg (fderiv ℝ V z u).re, abs_nonneg (fderiv ℝ V z u).im]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 4)) hA) ?_
  rw [dirichletIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_Ioo.prod MeasurableSet.univ) fun z hz => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sqLength]
  linarith [hemb z hz (1, 0) (by simp [Prod.norm_def]), hemb z hz (0, 1) (by simp [Prod.norm_def])]

end Angles

/-- **Strips in the torus are constant.**  A solution on the whole strip with edges on the two
coordinate circles, for structures compatible with the orientation, with finite Dirichlet integral
and ends at the crossing, is constant. -/
theorem eq_crossing_of_isStripSolution
    {F : ℝ × ℝ → ∀ x : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}
    (hF : ∀ z ∈ openStrip, ∀ (x : AngleTorus) (u : ℂ), u ≠ 0 →
      0 < u.re * Complex.im (F z x u) - u.im * Complex.re (F z x u)) {v : ℝ × ℝ → AngleTorus}
    (hv : IsStripSolution (range torusUpper) (range torusLower) F univ v)
    (hA : dirichletIntegral (torusEmbedding ∘ v) univ ≠ ⊤)
    (hbot : ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (torusEmbedding (v z)) (torusEmbedding (AngleTorus.mk 1 1)) < 1)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (torusEmbedding (v z)) (torusEmbedding (AngleTorus.mk 1 1)) < ε) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z = AngleTorus.mk 1 1 := by
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  obtain ⟨V, hVc, hVv, hV0, hV1⟩ := exists_torus_lift
    (hv.contMDiffOn.continuousOn.mono fun _ h => ⟨mem_univ _, h⟩)
    (fun t => hv.edge_zero t (mem_univ _)) (fun t => hv.edge_one t (mem_univ _))
  have hVs := contDiffOn_torus_lift hv hVc hVv
  -- the angles are bounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ q ∈ T, ‖V q‖ ≤ M := by
    obtain ⟨R₁, hR₁⟩ := hbot
    obtain ⟨R₂, hR₂⟩ := htop 1 one_pos
    have hfar : ∀ z ∈ T, max R₁ R₂ ≤ |z.2| →
        dist (torusEmbedding (v z)) (torusEmbedding (AngleTorus.mk 1 1)) < 1 := fun z hz hR => by
      rcases le_abs.1 hR with h | h
      · exact hR₂ z ⟨hz.1, (le_max_right _ _).trans h⟩
      · exact hR₁ z ⟨hz.1, mem_Iic.2 (le_neg_of_le_neg ((le_max_left _ _).trans h))⟩
    have hne : ∀ u : Circle, dist (u : ℂ) 1 < 1 → u ≠ Circle.exp Real.pi := fun u hu h => by
      rw [h, Circle.coe_exp, Complex.exp_pi_mul_I, dist_eq_norm] at hu
      norm_num at hu
    obtain ⟨b₁, hb₁⟩ := exists_abs_angle_le (Complex.continuous_re.comp_continuousOn hVc)
      fun z hz h => (congrArg Prod.fst (hVv z hz)).trans_ne
        (hne _ ((le_max_left _ _).trans_lt (hfar z hz h)))
    obtain ⟨b₂, hb₂⟩ := exists_abs_angle_le (Complex.continuous_im.comp_continuousOn hVc)
      fun z hz h => (congrArg Prod.snd (hVv z hz)).trans_ne
        (hne _ ((le_max_right _ _).trans_lt (hfar z hz h)))
    exact ⟨b₁ + b₂, fun q hq => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (hb₁ q hq) (hb₂ q hq))⟩
  -- turned by a right angle they have one edge on each axis
  have hG : ∀ z ∈ openStrip, ∀ u, fderiv ℝ (fun z => Complex.I * V z) z u =
      Complex.I * fderiv ℝ V z u := fun z hz u => by
    rw [fderiv_const_mul ((hVs.contDiffAt (strip_mem_nhds hz)).differentiableAt (by simp))]
    rfl
  have hjac : ∀ z ∈ openStrip, jacobian (fun z => Complex.I * V z) z = jacobian V z :=
    fun z hz => by
      rw [jacobian, jacobian, partialS, partialT, hG z hz, hG z hz]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
  have hzero : EqOn (jacobian fun z => Complex.I * V z) 0 openStrip := by
    refine eqOn_jacobian_zero (contDiffOn_const.mul (contDiffOn_infty.1 hVs 2))
      (fun t => by simp [hV0]) (fun t => by simp [hV1]) (fun z hz => by simpa using hM z hz) ?_
      fun z hz => (jacobian_torus_lift hv hVc hVv hF hz).1.trans_eq (hjac z hz).symm
    refine (setLIntegral_congr_fun (isOpen_Ioo.prod isOpen_univ).measurableSet
      fun z hz => ?_).trans_ne (lintegral_torus_lift_ne_top hv hVc hVv hA)
    simp only [sqLength, partialS, partialT, hG z hz, norm_mul, Complex.norm_I, one_mul]
  -- the strip is constant
  have hconst : ∀ z ∈ T, ∀ w ∈ T, V z = V w := fun z hz w hw =>
    strip_eq_of_hasFDerivAt_zero hVc (fun z hz => by
      rw [← (jacobian_torus_lift hv hVc hVv hF hz).2 ((hjac z hz).symm.trans (hzero hz))]
      exact ((hVs.contDiffAt (strip_mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt) hz hw
  refine fun z hz => isStripTarget_torus.isClosedEmbedding.injective
    (eq_of_forall_dist_le fun ε hε => ?_)
  obtain ⟨R, hR⟩ := htop ε hε
  have hw : ((0, R) : ℝ × ℝ) ∈ T := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have h := hR (0, R) ⟨left_mem_Icc.2 zero_le_one, mem_Ici.2 le_rfl⟩
  rw [← hVv _ hw, hconst _ hw z hz, hVv z hz] at h
  exact h.le

end FurtherProofs.FloerNaturality
