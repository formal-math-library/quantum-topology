/-
Frames that a spin structure carries along the edges of strips exist.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.FrameReadings
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.TurnedFrames

/-!
# Frames along the edges of strips

A strip ends at common points of two submanifolds with spin structures.  Along each edge there are
frames of the submanifold that the spin structure carries from a given frame at the one end to a
given frame at the other.  They are smooth, with limits at the ends, because they differ from
smooth real frames of the strip by a smooth path of matrices.

## Main results

* `SpinFloer.exists_smoothPath`
* `SpinFloer.exists_isSpinEdge`
-/

open Set Function Matrix Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open unitInterval (sigmoid tendsto_sigmoid_atBot tendsto_sigmoid_atTop)
open Supplements (linePath linePath_sigmoid eq_or_eq_or_exists_sigmoid)
open SeidelSmith (realMap realMap_mul)
open SeidelSmith.StripIndex (tendsto_map)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SpinFloer

variable {d : ℕ}

/-- Invertible matrices that depend continuously on a parameter have determinants of one sign. -/
theorem det_mul_det_pos {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {K : X → Matrix (Fin d) (Fin d) ℝ} (hK : Continuous K) (h : ∀ s, (K s).det ≠ 0) (a s : X) :
    0 < (K a).det * (K s).det := by
  by_contra! hs
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge
    (continuous_const.mul hK.matrix_det : Continuous fun s => (K a).det * (K s).det) ⟨s, hs⟩
    ⟨a, mul_self_nonneg _⟩
  exact (mul_ne_zero (h a) (h u)) hu

/-- **A smooth path of matrices** with the ends of a continuous one, the right end changed by a
matrix of positive determinant. -/
theorem exists_smoothPath {N N' Q : Matrix (Fin d) (Fin d) ℝ} (K : Path N N')
    (hK : ∀ s, (K s).det ≠ 0) (hQ : 0 < Q.det) :
    ∃ p : ℝ → Matrix (Fin d) (Fin d) ℝ, (∀ i j, ContDiff ℝ ∞ fun u => p u i j) ∧ p 0 = N ∧
      p 1 = N' * Q ∧ ∀ s u, 0 < ((K s)⁻¹ * p u).det := by
  have hd {A B : Matrix (Fin d) (Fin d) ℝ} (h : 0 < A.det * B.det) : 0 < (A⁻¹ * B).det := by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', mul_comm, ← div_eq_mul_inv]
    exact div_pos_iff.2 (mul_pos_iff.1 (mul_comm A.det _ ▸ h))
  have hK' := det_mul_det_pos K.continuous hK
  have hN : IsUnit N.det := isUnit_iff_ne_zero.2 (K.source ▸ hK 0)
  have h1 : 0 < (N⁻¹ * N' * Q).det := by
    have h := hd (hK' 0 1)
    rw [K.source, K.target] at h
    exact det_mul (N⁻¹ * N') Q ▸ mul_pos h hQ
  obtain ⟨γ, hγ, h0, h2, hγd⟩ := exists_smoothPath_of_det_pos h1
  refine ⟨fun u => N * γ u, contDiff_mul_entries (fun i j => contDiff_const) hγ,
    (congrArg (N * ·) h0).trans (mul_one N), (congrArg (N * ·) h2).trans ?_, fun s u => ?_⟩
  · rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ hN]
  · have h3 := det_mul_det_pos (continuous_matrix fun i j => (hγ i j).continuous) hγd 0 u
    rw [h0, det_one, one_mul] at h3
    have h := hd (hK' s 0)
    rw [K.source] at h
    exact mul_assoc (K s)⁻¹ N (γ u) ▸ det_mul ((K s)⁻¹ * N) (γ u) ▸ mul_pos h h3

/-- The matrices that turn a plane depend smoothly on the angle. -/
theorem contDiff_planeRotation_exp (i j a b : Fin d) :
    ContDiff ℝ ∞ fun t : ℝ => planeRotation i j (Circle.exp t) a b := by
  simp only [planeRotation_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  split_ifs <;> fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {T : Set M}
  {A : SpinSubmanifold d T} {f g : A.Frame} {T₀ T₁ : Set M} {x y : M} {φ : WhitneyClass T₀ T₁ x y}
  {r : StripRep d M} {c : ℝ}

/-- **Frames that the spin structure carries** exist along the edges of every strip. -/
theorem exists_isSpinEdge (hd : 2 ≤ d) (hr : r.IsOver φ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hT : ∀ t, r.map (c, t) ∈ T ∧
      r.frame (c, t) '' realVectors d = tangentVectors T (r.map (c, t)))
    (hb : ∀ f : A.Frame, Bijective (A.complexFrame f)) (hf : A.incl f.1.1 = x)
    (hg : A.incl g.1.1 = y) :
    ∃ e : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ e ∧
      (∀ t, IsUnit (e t) ∧ frameStructure r (c, t) * e t = e t * Gauge.mulI d) ∧
      A.IsSpinEdge f g (fun t => r.map (c, t)) (fun t v => r.frame (c, t) (e t v)) ∧
      EndLimit (fun p => r.frameInChart x (c, p.2) * e p.2)
        (fun _ => (A.complexFrame f).restrictScalars ℝ) (-1) ∧
      EndLimit (fun p => r.frameInChart y (c, p.2) * e p.2)
        (fun _ => (A.complexFrame g).restrictScalars ℝ) 1 ∧
      ∀ R, r.IsStaticBeyond R → ∀ t,
        (max R 1 ≤ -t → r.frameInChart x (c, t) * e t = (A.complexFrame f).restrictScalars ℝ) ∧
        (max R 1 ≤ t → r.frameInChart y (c, t) * e t = (A.complexFrame g).restrictScalars ℝ) := by
  have hst (t : ℝ) : (c, t) ∈ HeegaardFloer.strip := ⟨hc, mem_univ _⟩
  have hm : Continuous fun t => r.map (c, t) :=
    (continuousOn_map hr).comp_continuous (Continuous.prodMk_right c) hst
  have hx : Tendsto (fun t => r.map (c, t)) atBot (𝓝 (A.incl f.1.1)) := by
    obtain ⟨R, -, hR, -, h, -⟩ := exists_rep_end hr hr.2.2.2.2.2.1
    simpa [hf, comp_def] using (tendsto_map hc h ⟨R, hR⟩).1.comp tendsto_neg_atBot_atTop
  have hy : Tendsto (fun t => r.map (c, t)) atTop (𝓝 (A.incl g.1.1)) := by
    obtain ⟨R, -, hR, -, h, -⟩ := exists_rep_end hr hr.2.2.2.2.2.2
    simpa [hg] using (tendsto_map hc h ⟨R, hR⟩).1
  obtain ⟨l, h0, h1, hl⟩ := A.exists_frames hm (fun t => (hT t).1) hx hy
  have hT' t := (hT t).2
  obtain ⟨N, E, hN, hNl, hE, hEN⟩ := exists_frameRead_end hr hc hl hT' hr.2.2.2.2.2.1 (s := 0)
    (by simpa using tendsto_sigmoid_atBot) (h0 ▸ hf) (hb _)
  obtain ⟨N', E', hN', hNl', hE', hEN'⟩ := exists_frameRead_end hr hc hl hT' hr.2.2.2.2.2.2 (s := 1)
    (by simpa using tendsto_sigmoid_atTop) (h1 ▸ hg) (hb _)
  -- the frames read along the edge, as a path of invertible matrices
  have hF := continuous_frameRead hr hc hl
  have hbF (t : ℝ) : Bijective (frameRead A r c l t) := by
    obtain ⟨a, b⟩ := hr.2.1 _ (hst t)
    exact (ContinuousLinearMap.isUnit_iff_bijective.1
      ⟨⟨r.coframe (c, t), r.frame (c, t), b, a⟩, rfl⟩).comp (hb _)
  let K : Path N N' := linePath (continuous_realMatrix.comp hF)
    (by simpa [comp_def] using hNl.comp tendsto_neg_atBot_atTop) (by simpa [comp_def] using hNl')
  have hKt (t : ℝ) : K (sigmoid t) = realMatrix (frameRead A r c l t) := linePath_sigmoid _ _ _ t
  have hreal (t : ℝ) (v) (hv : v ∈ realVectors d) : frameRead A r c l t v ∈ realVectors d :=
    frameRead_mem hr hc hl hT' t hv
  have hK (s) : (K s).det ≠ 0 := by
    obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
    · rwa [K.source]
    · rwa [K.target]
    · exact hKt t ▸ det_realMatrix_ne_zero (hreal t) (hbF t).1
  -- the path of matrices that changes the frames
  obtain ⟨p, hps, hp0, hp1, hp⟩ := exists_smoothPath K hK (A.det_toMatrix_pos h1.symm)
  let φ : Path (0 : unitInterval) 1 := linePath
    (f := fun t => ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t,
      Real.smoothTransition.le_one t⟩) (Real.smoothTransition.continuous.subtype_mk _)
    (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => Subtype.ext
      (Real.smoothTransition.zero_of_nonpos ht).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => Subtype.ext
      (Real.smoothTransition.one_of_one_le ht).symm))
  have hφ (t : ℝ) : (φ (sigmoid t) : ℝ) = Real.smoothTransition t :=
    congrArg Subtype.val (linePath_sigmoid _ _ _ t)
  have hpc : Continuous p := continuous_matrix fun i j => (hps i j).continuous
  let Q : C(unitInterval, ↥(DetPos (Fin d))) := ⟨fun s => ⟨(K s)⁻¹ * p (φ s), hp s _⟩, by
    refine Continuous.subtype_mk (Continuous.mul (continuous_iff_continuousAt.2 fun s => ?_)
      (by fun_prop)) _
    refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_) K.continuous.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hK s)⟩
  have hQ0 : (Q 0).1 = 1 := by
    show (K 0)⁻¹ * p (φ 0) = 1
    rw [K.source, φ.source, Icc.coe_zero, hp0, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hN)]
  have hQ1 (v) : A.complexFrame g v = A.complexFrame (l 1) (realMap (Q 1).1 v) := by
    show _ = A.complexFrame (l 1) (realMap ((K 1)⁻¹ * p (φ 1)) v)
    rw [K.target, φ.target, Icc.coe_one, hp1,
      nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hN')]
    exact A.complexFrame_eq h1.symm v
  obtain ⟨i, j, n, γ, hij, hγ, hγl⟩ := A.exists_path hd h0 h1 hQ0 hQ1 φ
  -- the frames of the edge
  let P (u : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    p u * planeRotation i j (Circle.exp (n * (2 * Real.pi * u)))
  have hPs : ∀ i j, ContDiff ℝ ∞ fun u => P u i j := contDiff_mul_entries hps fun a b =>
    (contDiff_planeRotation_exp i j a b).comp (by fun_prop)
  have hP0 : P 0 = N := by simp [P, hp0, planeRotation_one]
  have hP1 : P 1 = N' * (A.basis (l 1)).toMatrix (A.basis g) := by
    simp [P, hp1, planeRotation_one]
  let e (t : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := Gauge.edgeMap (frameStructure r (c, t)) *
    (realMap (P (Real.smoothTransition t))).restrictScalars ℝ
  have he (t : ℝ) : e t = frameRead A r c l t * (realMap ((K (sigmoid t))⁻¹ *
      P (Real.smoothTransition t))).restrictScalars ℝ := by
    ext v : 1
    refine Eq.trans ?_ (edgeMap_realMap (hreal t) (frameStructure_mul_frameRead hr hc l t)
      (realMap ((K (sigmoid t))⁻¹ * P (Real.smoothTransition t)) v))
    rw [← hKt, ← realMap_mul, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 (hK _))]
    rfl
  have hφP (t : ℝ) : (Q (sigmoid t)).1 * planeRotation i j
      (Circle.exp (n * (2 * Real.pi * φ (sigmoid t)))) =
        (K (sigmoid t))⁻¹ * P (Real.smoothTransition t) := by
    show (K (sigmoid t))⁻¹ * p (φ (sigmoid t)) * _ = _
    rw [hφ, mul_assoc]
  have hPd (t : ℝ) : ((K (sigmoid t))⁻¹ * P (Real.smoothTransition t)).det ≠ 0 := by
    rw [← hφP, det_mul]
    exact mul_ne_zero (hp _ _).ne' (det_planeRotation_pos hij _).ne'
  have hex : EndLimit (fun p => r.frameInChart x (c, p.2) * e p.2)
      (fun _ => (A.complexFrame f).restrictScalars ℝ) (-1) := by
    refine ((hE.mul (EndLimit.const ((realMap N).restrictScalars ℝ) (-1))).congr (T₀ := 0)
      fun p _ hp => ?_).congr_limit fun s _ => ContinuousLinearMap.ext fun v => ?_
    · show r.frameInChart x (c, p.2) * (Gauge.edgeMap _ * (realMap (P _)).restrictScalars ℝ) = _
      rw [Real.smoothTransition.zero_of_nonpos (by simpa using hp), hP0, mul_assoc]
    · exact (congrArg (fun f => A.complexFrame f v) h0).symm.trans (hEN v).symm
  have hey : EndLimit (fun p => r.frameInChart y (c, p.2) * e p.2)
      (fun _ => (A.complexFrame g).restrictScalars ℝ) 1 := by
    refine ((hE'.mul (EndLimit.const ((realMap (P 1)).restrictScalars ℝ) 1)).congr (T₀ := 1)
      fun p _ hp => ?_).congr_limit fun s _ => ContinuousLinearMap.ext fun v => ?_
    · show r.frameInChart y (c, p.2) * (Gauge.edgeMap _ * (realMap (P _)).restrictScalars ℝ) = _
      rw [Real.smoothTransition.one_of_one_le (by simpa using hp), mul_assoc]
    · show A.complexFrame g v = E' (realMap (P 1) v)
      rw [hP1, realMap_mul, hEN', A.complexFrame_eq h1.symm]
  refine ⟨e, ?_, fun t => ⟨?_, ?_⟩, ⟨γ, hγ, fun t => ⟨?_, fun v => ?_⟩⟩, hex, hey, fun R hR t => ?_⟩
  · have hE : ContDiff ℝ ∞ (Gauge.edgeMap (d := d)) :=
      contDiff_const.add (contDiff_id.clm_comp contDiff_const)
    exact (hE.comp ((contDiffOn_frameStructure hr).comp_contDiff
      (contDiff_const.prodMk contDiff_id) hst)).clm_comp
        ((contDiff_ofMatrix (CR.contDiff_ofReal_matrix hPs)).comp Real.smoothTransition.contDiff)
  · rw [he]
    exact (ContinuousLinearMap.isUnit_iff_bijective.2 (hbF t)).mul
      (ContinuousLinearMap.isUnit_iff_bijective.2 (SeidelSmith.bijective_realMap (hPd t)))
  · rw [he, ← mul_assoc, frameStructure_mul_frameRead hr hc, mul_assoc, mul_assoc]
    exact congrArg (frameRead A r c l t * ·) (ContinuousLinearMap.ext fun v =>
      (map_smul (realMap _) Complex.I v).symm)
  · rw [(hγl _).1, hl]
  · rw [(hγl _).2, hφP, ← frame_frameRead hr hc]
    exact congrArg (r.frame (c, t)) (DFunLike.congr_fun (he t) v)
  · have key {z : M} {t t' : ℝ} (h : 0 ≤ t * t') (ht : R ≤ |t|) (ht' : R ≤ |t'|)
        (hs : Real.smoothTransition t = Real.smoothTransition t') :
        r.frameInChart z (c, t) * e t = r.frameInChart z (c, t') * e t' := by
      obtain ⟨e1, e2, -⟩ := hR c t t' h ht ht'
      have e3 : r.coframe (c, t) = r.coframe (c, t') := left_inv_eq_right_inv
        (a := r.frame (c, t')) (e2 ▸ (hr.2.1 _ (hst t)).2) (hr.2.1 _ (hst t')).1
      simp only [e, frameInChart_eq, frameStructure, e1, e2, e3, hs]
    have h1 := le_max_right R 1
    have h2 := le_max_left R 1
    refine ⟨fun ht => hex.eq_of_static (s := c) (R := max R 1) hc (fun t t' h h' => ?_) ?_,
      fun ht => hey.eq_of_static (s := c) (R := max R 1) hc (fun t t' h h' => ?_) ?_⟩
    · show r.frameInChart x (c, t) * e t = r.frameInChart x (c, t') * e t'
      simp at h h'
      refine key (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (by linarith [neg_le_abs t]) (by linarith [neg_le_abs t']) ?_
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    · simpa using ht
    · show r.frameInChart y (c, t) * e t = r.frameInChart y (c, t') * e t'
      simp at h h'
      refine key (mul_nonneg (by linarith) (by linarith))
        (by linarith [le_abs_self t]) (by linarith [le_abs_self t']) ?_
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    · simpa using ht

end SpinFloer
