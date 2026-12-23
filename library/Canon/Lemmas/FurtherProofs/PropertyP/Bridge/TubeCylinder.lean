/-
The tube around a circle contains the cylinder with one hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubePiece
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# The cylinder in a tube

A tube which joins two holes of a cut cylinder contains the cylinder over the closed three-manifold
with one hole.  Next to the hole this cylinder is pushed away from the fibre, so that a
neighbourhood of the fibre remains free.

## Main results

* `FurtherProofs.PropertyP.holeFunction_div_mem_slitPlane`: along the rays the function which
  vanishes at a hole has a root.
* `FurtherProofs.PropertyP.exists_cylinderMap`: the cylinder is contained in the tube.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

private theorem mul_sin_pos {x : ℝ} (h0 : x ≠ 0) (h : |x| < Real.pi) : 0 < x * Real.sin x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases lt_or_gt_of_ne h0 with h3 | h3
  · exact mul_pos_of_neg_of_neg h3 (Real.sin_neg_of_neg_of_neg_pi_lt h3 h1)
  · exact mul_pos h3 (Real.sin_pos_of_pos_of_lt_pi h3 h2)

/-- The function which vanishes at a hole, at two points of the plane on one ray. -/
theorem holeFunction_div_mem_slitPlane {w w' : ℂ} {c : ℝ} (hc : 0 < c) (hw' : w' = c • w)
    (hw : w ≠ 0) (h1 : |w.im| ≤ Real.pi) (h2 : |w'.im| ≤ Real.pi) (h3 : |w'.re| < Real.pi)
    (h4 : |w'.im - w.im| ≤ Real.pi) :
    holeFunction (Real.sin w'.re) (Complex.exp (w'.im * Complex.I)) /
      holeFunction w.re (Complex.exp (w.im * Complex.I)) ∈ Complex.slitPlane := by
  have hre : w'.re = c * w.re := by rw [hw', Complex.smul_re, smul_eq_mul]
  have him : w'.im = c * w.im := by rw [hw', Complex.smul_im, smul_eq_mul]
  have hπ := Real.pi_pos
  have hcos : ∀ x : ℝ, |x| ≤ Real.pi → 0 ≤ Real.cos (x / 2) := fun x hx => by
    obtain ⟨h5, h6⟩ := abs_le.1 hx
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have key : 0 < Real.sin w'.re * w.re * (Real.cos (w'.im / 2) * Real.cos (w.im / 2)) +
      Real.sin (w'.im / 2) * Real.sin (w.im / 2) := by
    have h5 : w.re ≠ 0 → 0 < Real.sin w'.re * w.re := fun h => by
      have h5 := mul_sin_pos (x := w'.re) (by rw [hre]; positivity) h3
      rw [hre, mul_assoc, mul_comm w.re] at h5
      rw [hre]
      exact pos_of_mul_pos_right h5 hc.le
    have h6 : w.im ≠ 0 → 0 < Real.sin (w'.im / 2) * Real.sin (w.im / 2) := fun h => by
      have hd : ∀ x : ℝ, |x| ≤ Real.pi → |x / 2| < Real.pi := fun x hx => by
        rw [abs_div, abs_two]
        linarith
      have h6 := mul_pos (mul_sin_pos (x := w'.im / 2) (by rw [him]; positivity) (hd _ h2))
        (mul_sin_pos (x := w.im / 2) (by positivity) (hd _ h1))
      have h7 : w'.im / 2 * Real.sin (w'.im / 2) * (w.im / 2 * Real.sin (w.im / 2)) =
          c * (w.im / 2) ^ 2 * (Real.sin (w'.im / 2) * Real.sin (w.im / 2)) := by
        conv_lhs => rw [show w'.im / 2 * Real.sin (w'.im / 2) =
          c * w.im / 2 * Real.sin (w'.im / 2) by rw [him]]
        ring
      rw [h7] at h6
      exact pos_of_mul_pos_right h6 (by positivity)
    by_cases h7 : w.im = 0
    · have h8 : w.re ≠ 0 := fun h8 => hw (Complex.ext h8 h7)
      have h9 := h5 h8
      rw [him, h7]
      simpa using h9
    · refine add_pos_of_nonneg_of_pos (mul_nonneg ?_ (mul_nonneg (hcos _ h2) (hcos _ h1))) (h6 h7)
      by_cases h8 : w.re = 0
      · simp [h8]
      · exact (h5 h8).le
  rw [holeFunction_exp, holeFunction_exp, Complex.mem_slitPlane_iff_not_le_zero]
  set T : ℂ := ⟨w.re * Real.cos (w.im / 2), Real.sin (w.im / 2)⟩ with hT
  set T' : ℂ := ⟨Real.sin w'.re * Real.cos (w'.im / 2), Real.sin (w'.im / 2)⟩ with hT'
  have h5 : 0 < T'.re * T.re + T'.im * T.im := by
    simp only [hT, hT']
    linarith
  have h6 : 0 < (T' / T).re := by
    rw [Complex.div_re, ← add_div]
    exact div_pos h5 (Complex.normSq_pos.2 fun h => by simp [h] at h5)
  have h7 : T' / T = -2 * Complex.exp (w'.im / 2 * Complex.I) * T' /
      (-2 * Complex.exp (w.im / 2 * Complex.I) * T) *
        Complex.exp (((w.im - w'.im) / 2 : ℝ) * Complex.I) := by
    have h7 : Complex.exp (((w.im - w'.im) / 2 : ℝ) * Complex.I) =
        Complex.exp (w.im / 2 * Complex.I) / Complex.exp (w'.im / 2 * Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    have h8 : T ≠ 0 := fun h => by simp [h] at h5
    rw [h7]
    field_simp
  intro h
  obtain ⟨h8, h9⟩ := Complex.le_def.1 h
  rw [h7, Complex.mul_re, h9, Complex.zero_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re] at h6
  exact h6.not_ge (mul_nonpos_of_nonpos_of_nonneg h8 (hcos _ (abs_sub_comm w'.im w.im ▸ h4)))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {r δ : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  (H : IsStack a b [(0, E)])
  {e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p}
  (he : IsLocalFrameOn ((𝓡 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    ∞ e univ)
  (hev : ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1))
    (fun p => (Circle.exp p.1, p.2)) p)
  {S : Type} [TopologicalSpace S] [Nonempty S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {J : S × ℝ → N} {n : Fin 3 → S → ℝ}
  {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s} (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
  (h : IsProductCollar J r n u f v a b) (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hvs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv : ∀ y, v y * v y = -1)

include hev hJ hr h hδ hδr hvs hv

/-- **The tube contains the cylinder** with one hole. -/
theorem exists_cylinderMap : ∃ m : (H.cylinder hf).piece →
      (isLabelling_tube H δ).piece finrank_tube he,
    (∀ x, δ / 2 ≤ ‖timeAngle E ((H.cylinder hf).base x)‖ →
      (isLabelling_tube H δ).base finrank_tube he (m x) =
        (Circle.exp ((H.cylinder hf).base x).1, ((H.cylinder hf).base x).2)) ∧
    (∀ x, δ / 8 < ‖timeAngle E (Complex.arg ((isLabelling_tube H δ).base finrank_tube he (m x)).1,
      ((isLabelling_tube H δ).base finrank_tube he (m x)).2)‖) ∧ Piece.IsPart m ∧
    Piece.CarriesField m (fun x => v ((H.cylinder hf).base x).2)
      fun x => v ((isLabelling_tube H δ).base finrank_tube he x).2 := by
  have hE := H.isCircleMap
  have hδ0 := hδ.1
  have hδ1 := hδ.2
  have hπ := Real.two_le_pi
  obtain ⟨q, hq⟩ := hJ.exists_projection hr
  obtain ⟨γ, hγ, hγi, hγo, hγR⟩ := exists_push (μ := δ / 8) (R := δ / 2) (by linarith)
    (by linarith)
  have hτ : ∀ w : ℂ, δ / 2 < |w.im| → γ w = (id w.re : ℝ) + w.im * Complex.I := fun w hw => by
    rw [hγo w (hw.le.trans (Complex.abs_im_le_norm w))]
    exact (Complex.re_add_im w).symm
  let U : Opens (ℝ × N) := (H.cylinder hf).part
  let A : Fin 2 → ℝ × N → ℂ := (H.cylinder hf).label
  have hA : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A U := (H.cylinder hf).isLabelling
  -- the values of the push
  have hexp : ∀ p : ℝ × N, Complex.exp ((timeAngle E p).im * Complex.I) = E p.2 := fun p => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (E p.2)
    rwa [hE.norm_eq_one, Complex.ofReal_one, one_mul, ← timeAngle_im p] at h1
  have h0 : ∀ p ∈ U, holeFunction p.1 (E p.2) ≠ 0 ∧ timeAngle E p ≠ 0 := fun p hp => by
    have h0 : holeFunction p.1 (E p.2) ≠ 0 := fun h0 => hp.2 ((stackHole_singleton p).trans h0)
    refine ⟨h0, fun h1 => h0 ?_⟩
    rw [← hexp, ← timeAngle_re (E := E) p, h1]
    simp [holeFunction]
  have h1 : ∀ p ∈ U, |(γ (timeAngle E p)).re| < 1 ∧
      (γ (timeAngle E p)).im ∈ Ioc (-Real.pi) Real.pi ∧
      (|Complex.arg (E p.2)| < r → |(γ (timeAngle E p)).im| < r) ∧
      |(γ (timeAngle E p)).im - (timeAngle E p).im| ≤ Real.pi := fun p hp => by
    rcases le_or_gt (δ / 2) ‖timeAngle E p‖ with h2 | h2
    · rw [hγo _ h2, sub_self, abs_zero, timeAngle_re, timeAngle_im]
      exact ⟨abs_lt.2 hp.1.1, Complex.arg_mem_Ioc _, id, by linarith⟩
    · have h3 := hγR _ h2
      have h4 := (Complex.abs_re_le_norm _).trans_lt h3
      have h5 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h3)
      have h6 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h2)
      exact ⟨by linarith, ⟨by linarith, by linarith⟩, fun _ => abs_lt.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h2 := fun p (hp : p ∈ U) => h.apply_collarMap hE hJ hq (γ := γ) (τ := id) (r' := δ / 2)
    (by linarith) hτ (p := p) (h1 p hp).2.2.1
  have h3 : ∀ p ∈ U, holeFunction (Real.sin (collarMap E J q r γ p).1)
      (E (collarMap E J q r γ p).2) / holeFunction p.1 (E p.2) ∈ Complex.slitPlane :=
    fun p hp => by
      obtain ⟨c, hc, hc'⟩ := (hγ _ (h0 p hp).2).2.2.1
      obtain ⟨h3, h4, -, h5⟩ := h1 p hp
      have h6 := holeFunction_div_mem_slitPlane hc hc' (h0 p hp).2 ?_
        (abs_le.2 ⟨h4.1.le, h4.2⟩) (by linarith) h5
      · rwa [hexp, timeAngle_re, ← (h2 p hp).1] at h6
      · rw [timeAngle_im]
        exact Complex.abs_arg_le_pi _
  -- the map
  let g : ℝ × N → Circle × N :=
    fun p => (Circle.exp (collarMap E J q r γ p).1, (collarMap E J q r γ p).2)
  let c : ℝ × N → ℂ := fun p => Complex.exp (((collarMap E J q r γ p).1 / 2 : ℝ) * Complex.I)
  have h4 : ∀ p ∈ U, IsPlaneAt (cylinderFrame f) (cylinderFrame f) (v p.2)
      (planeDeriv γ (timeAngle E p)) (collarMap E J q r γ) p := fun p hp =>
    h.isPlaneAt_collarMap hE hJ hr hq (γ := γ) (τ := id) (r' := δ / 2) (by linarith)
      hτ (p := p) (h1 p hp).2.2.1 (hγ _ (h0 p hp).2).1
  have h5 : ∀ p ∈ U, IsPlaneAt (cylinderFrame f) e (v p.2) (planeDeriv γ (timeAngle E p) *
      complexMatrix (Circle.exp (collarMap E J q r γ p).1)) g p := fun p hp =>
    IsPlaneAt.comp (hv _) ((h2 p hp).2.1 ▸ hev (collarMap E J q r γ p)) (h4 p hp)
  have hcs : ∀ p ∈ U, ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ c p := fun p hp => by
    have h6 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((t / 2 : ℝ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul contDiff_const).cexp
    exact h6.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.comp p (h4 p hp).contMDiffAt)
  have hc2 : ∀ p, c p * c p = Circle.exp (collarMap E J q r γ p).1 := fun p => by
    rw [← Complex.exp_add, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have him : ∀ p, ((g p).1 : ℂ).im = Real.sin (collarMap E J q r γ p).1 := fun p => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hg : MapsTo g U (tubeRegion H.isCircleMap δ) := fun p hp => by
    refine ⟨Or.inl ?_, fun h6 => Complex.slitPlane_ne_zero (h3 p hp) ?_⟩
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have h6 : _ < (collarMap E J q r γ p).1 ∧ (collarMap E J q r γ p).1 < _ :=
        abs_lt.1 (h1 p hp).1
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · rw [← him, h6, zero_div]
  have hw : ∀ p ∈ U, timeAngle E (Complex.arg (g p).1, (g p).2) = γ (timeAngle E p) :=
    fun p hp => by
      obtain ⟨h6, h7, -⟩ := h1 p hp
      have h8 : -1 < (collarMap E J q r γ p).1 ∧ (collarMap E J q r γ p).1 < 1 := abs_lt.1 h6
      refine Complex.ext ?_ ?_
      · rw [timeAngle_re]
        exact Circle.arg_exp (by linarith) (by linarith)
      · rw [timeAngle_im]
        refine (congrArg Complex.arg (h2 p hp).1).trans ?_
        rw [← Circle.coe_exp]
        exact Circle.arg_exp h7.1 h7.2
  have hgi : InjOn g U := fun p hp p' hp' hpp => by
    have h6 : timeAngle E p = timeAngle E p' :=
      hγi (h0 p hp).2 (h0 p' hp').2 (by rw [← hw p hp, ← hw p' hp', hpp])
    refine Prod.ext (by rw [← timeAngle_re (E := E) p, h6, timeAngle_re]) ?_
    refine hJ.eq_of_collarMap_eq hq (γ := γ) (τ := id) (r' := δ / 2) (by linarith) hτ (p := p)
      (p' := p') (h1 p hp).2.2.1 (h1 p' hp').2.2.1 (Prod.ext ?_ (Prod.ext_iff.1 hpp).2) ?_
    · exact congrArg (fun w => (γ w).re) h6
    · rw [← timeAngle_im (E := E) p, h6, timeAngle_im]
  let ρ : ℝ × N → ℂ := fun p => (holeFunction (Real.sin (collarMap E J q r γ p).1)
    (E (collarMap E J q r γ p).2) / holeFunction p.1 (E p.2)) ^ (2⁻¹ : ℂ) * c p
  have hρ : ContinuousOn ρ U := fun p hp => by
    have h6 : Continuous fun x : ℝ × N => holeFunction x.1 (E x.2) := by
      have := hE.contMDiff.continuous
      unfold holeFunction
      fun_prop
    have h7 : ContinuousAt (fun p : ℝ × N => (Real.sin (collarMap E J q r γ p).1,
        (collarMap E J q r γ p).2)) p :=
      ContinuousAt.comp (g := fun x : ℝ × N => (Real.sin x.1, x.2)) (by fun_prop)
        (h4 p hp).contMDiffAt.continuousAt
    exact (((continuousAt_cpow_const (h3 p hp)).comp (f := fun p : ℝ × N =>
      holeFunction (Real.sin (collarMap E J q r γ p).1) (E (collarMap E J q r γ p).2) /
        holeFunction p.1 (E p.2)) ((h6.continuousAt.comp h7).div h6.continuousAt (h0 p hp).1)).mul
          (hcs p hp).continuousAt).continuousWithinAt
  have hρA : ∀ p ∈ U, tubeLabel a b E 0 (g p) = ρ p ^ 2 * A 0 p := fun p hp => by
    have h6 : A 0 p = a p.2 * holeFunction p.1 (E p.2) :=
      congrArg (a p.2 * ·) (stackHole_singleton p)
    have h7 : tubeLabel a b E 0 (g p) =
      a (g p).2 * holeFunction ((g p).1 : ℂ).im (E (g p).2) * (g p).1 := rfl
    have h8 : ∀ w : ℂ, (w ^ (2⁻¹ : ℂ)) ^ 2 = w := fun w => Complex.cpow_nat_inv_pow w two_ne_zero
    have h9 := (h0 p hp).1
    rw [h6, h7, him, show a (g p).2 = a p.2 from (h2 p hp).2.2.1, mul_pow, sq (c p), hc2, h8]
    field_simp
    rfl
  obtain ⟨m, hm, hmp, hmf⟩ := IsLabelling.exists_map_of_plane (hA := hA)
    (hA' := isLabelling_tube H δ) (hE := HoledCylinder.finrank_cylinder) (hE' := finrank_tube)
    (he := isLocalFrameOn_cylinderFrame hf) (he' := he) (s' := fun p => v p.2) hg
    (fun p _ => ((hvs p.2).comp p contMDiffAt_snd).contMDiffWithinAt) (fun p _ => hv p.2) h5 hgi
    (fun p hp => by
      rw [Matrix.det_mul, det_complexMatrix, Circle.norm_coe, one_pow, mul_one]
      exact (hγ _ (h0 p hp).2).2.2.2.1)
    (c := c) (fun p hp => (hcs p hp).contMDiffWithinAt) (fun p _ => Complex.exp_ne_zero _)
    (fun p hp => by
      rw [hc2, mul_assoc, ← complexMatrix_mul, Complex.mul_conj, Circle.normSq_coe,
        Complex.ofReal_one, complexMatrix_one, mul_one]
      exact (hγ _ (h0 p hp).2).2.2.2.2)
    (fun p hp => (h2 p hp).2.1)
    (a := ![ρ, fun _ => 1]) (Fin.forall_fin_two.2 ⟨hρ, continuousOn_const⟩)
    (Fin.forall_fin_two.2 ⟨fun p hp => by
      show 0 < (tubeLabel a b E 0 (g p) * conj (ρ p ^ 2 * A 0 p)).re
      rw [← hρA p hp, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 ((isLabelling_tube H δ).ne_zero 0 _ (hg hp)), fun p hp => by
      have h6 : tubeLabel a b E 1 (g p) = A 1 p := (h2 p hp).2.2.2
      show 0 < (tubeLabel a b E 1 (g p) * conj ((1 : ℂ) ^ 2 * A 1 p)).re
      rw [← h6, one_pow, one_mul, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 ((isLabelling_tube H δ).ne_zero 1 _ (hg hp))⟩)
  refine ⟨m, fun x hx => (hm x).trans ?_, fun x => ?_, hmp, hmf⟩
  · have h6 : ∀ p : ℝ × N, δ / 2 ≤ ‖timeAngle E p‖ → g p = (Circle.exp p.1, p.2) := fun p hp => by
      have h6 : collarMap E J q r γ p = p := by
        rw [collarMap, hγo _ hp, timeAngle_re, timeAngle_im]
        refine Prod.ext rfl ?_
        show ite _ _ _ = _
        split_ifs with h7
        · exact (hq.2 p.2 h7).1
        · rfl
      simp only [g, h6]
    exact h6 _ hx
  · rw [hm x]
    exact (hγ _ (h0 _ (IsLabelling.base_mem x)).2).2.1.trans_eq
      (congrArg norm (hw _ (IsLabelling.base_mem x)).symm)

end FurtherProofs.PropertyP
