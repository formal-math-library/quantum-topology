/-
Perturbations by the holonomies through a disc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.SliceTerm
import Canon.Lemmas.FurtherProofs.SplitCircles.DiscLoops
import Canon.Lemmas.FurtherProofs.SplitCircles.LoopMean
import Canon.Lemmas.FurtherProofs.SplitCircles.SheetForms
import Canon.Lemmas.FurtherProofs.SplitCircles.Slice

/-!
# Holonomies through a disc

Let a flat sheet repeat after a turn of the first angle, over a disc.  Then the means of the real
parts of the holonomies of the loops through the disc are perturbations of the Chern-Simons
function.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.exists_sliceTerm`: their gradients.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Metric
open FurtherProofs.SplitCircles FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {F : QuaternionBundle T} {s : Set (ℝ × ℝ × ℝ)} {q : ℝ × ℝ × ℝ → N}
  {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c ρ : ℝ} (h : F.IsFlatSheet s q U) (hρ : 0 < ρ)
  (hs : ∀ t, ∀ x ∈ disc c (ρ * 2), (t, x) ∈ s)
  (hq : ∀ t, ∀ x ∈ disc c (ρ * 2), q (t + 2 * Real.pi, x) = q (t, x))
  (hU : ∀ t, ∀ x ∈ disc c (ρ * 2), ∀ a, U (t + 2 * Real.pi, x) a = U (t, x) a)
  {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [BoundarylessManifold I N]

/-- The holonomies around the loops are those along the first angle. -/
theorem loopSystem_turned (hA : F.IsConnection A) {p : ℝ × Plane} (hp : ‖p.2‖ < 1)
    (ht : p.1 ∈ Icc 0 (2 * Real.pi)) :
    (h.loopSystem hρ hs hq hU).turned () A p =
      let u := angleTransport (T.pullForm q U A) (discPoint c ρ p.2)
      u p.1 * u (2 * Real.pi) * star (u p.1) := by
  set S := h.loopSystem hρ hs hq hU
  set x := discPoint c ρ p.2
  have h1 (t : ℝ) : (t, x) ∈ s :=
    hs t x ((discPoint_mem_disc hρ two_pos).2 (hp.trans one_lt_two))
  have h2 : Continuous fun t => T.pullForm q U A (t, x) (1, 0) :=
    ((h.contDiffOn_pullForm hA.1).continuousOn.comp_continuous (by fun_prop) h1).clm_apply
      continuous_const
  have h3 {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) : transport (fun s => S.form () A (s, p.2)) t =
      angleTransport (T.pullForm q U A) x t := by
    have h4 := (S.isImaginaryPath_form () hA p.2).eq_transport_mul_of_mem (convex_Icc 0 _)
      (u := angleTransport (T.pullForm q U A) x) ⟨le_rfl, Real.two_pi_pos.le⟩ (fun t ht => by
        rw [h.loopSystem_form hρ hs hq hU (p := (t, p.2)) hp ht]
        exact hasDerivAt_transport h2 t) ht
    rw [h4, angleTransport, transport_zero h2, mul_one]
  simp only [LoopSystem.turned, LoopSystem.holonomy, h3 ht, h3 ⟨Real.two_pi_pos.le, le_rfl⟩]
  rw [h.loopSystem_monodromy hρ hs hq hU hp.le, one_mul]

omit [BoundarylessManifold I N] in
/-- The mean of the real parts of the holonomies is greatest for the flat connection. -/
private theorem integral_re_loopSystem_le {ψ : Plane → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (h0 : ∀ y, 0 ≤ ψ y) (hψS : tsupport ψ ⊆ ball 0 1)
    (hA : F.IsConnection A) :
    ∫ y, ψ y * ((h.loopSystem hρ hs hq hU).holonomy A y ()).re ≤
      ∫ y, ψ y * ((h.loopSystem hρ hs hq hU).holonomy 0 y ()).re := by
  set S := h.loopSystem hρ hs hq hU
  have h1 {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
      Integrable fun y => ψ y * (S.holonomy A y ()).re := by
    have h2 : Continuous fun y => S.holonomy A y () :=
      (continuous_apply ()).comp ((S.contDiff_holonomy hA.path).continuous.comp
        (f := fun y : Plane => ((0 : ℝ), y)) (by fun_prop))
    exact (hψ.mul (Quaternion.continuous_re.comp h2)).integrable_of_hasCompactSupport hψc.mul_right
  refine integral_mono (h1 hA) (h1 F.isConnection_zero) fun y => ?_
  by_cases hy : y ∈ tsupport ψ
  · have h2 := mem_ball_zero_iff.1 (hψS hy)
    have h3 : S.holonomy 0 y () = 1 := by
      rw [LoopSystem.holonomy, h.loopSystem_monodromy hρ hs hq hU h2.le, one_mul]
      have h4 : (fun t => S.form () 0 (t, y)) = 0 := funext fun t => by
        simp [LoopSystem.form, LoopGauge.along_apply]
      rw [h4, transport_const_zero]
    rw [h3]
    refine mul_le_mul_of_nonneg_left (((le_abs_self _).trans (abs_re_le_norm _)).trans_eq ?_) (h0 y)
    exact S.norm_holonomy () hA (mem_ball_zero_iff.2 h2)
  · simp [image_eq_zero_of_notMem_tsupport hy]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [SigmaCompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {φ : ℝ × ℝ → ℝ}

/-- The orthonormal basis of the space of the times and parameters. -/
private def timeBasis : Module.Basis (Fin 3) ℝ (ℝ × Plane) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex finSumFinEquiv

private theorem addHaar_timeBasis : timeBasis.addHaar = volume :=
  (Module.Basis.addHaar_reindex _ _).trans ((Module.Basis.prod_addHaar _ _).trans
    (congrArg₂ Measure.prod (OrthonormalBasis.addHaar_eq_volume _)
      (OrthonormalBasis.addHaar_eq_volume _)))

private theorem timeBasis_apply (ρ : ℝ) (i : Fin 3) :
    ((timeBasis i).1, ρ * (timeBasis i).2 0, ρ * (timeBasis i).2 1) =
      (![1, ρ, ρ] i) • ![((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] i := by
  have h1 : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have h2 : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := rfl
  have h3 : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := rfl
  fin_cases i <;> simp [timeBasis, h1, h2, h3]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I N] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N] [SigmaCompactSpace N] in
/-- Two-forms along a sheet which are given by a vector. -/
private theorem smul_pullArea {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {d : ℝ} {p u : ℝ × ℝ × ℝ}
    {w : ℍ[ℝ]} (hb : ∀ i, d • b (q p) i =
      T.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p u) • (U p).symm w) (v v' : ℝ × ℝ × ℝ) :
    d • T.pullArea q U b p v v' = Matrix.det (.of fun i j : Fin 3 =>
      T.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p (![u, v, v'] j))) • w := by
  rw [MetricFrame.pullArea, ← map_smul, Finset.smul_sum]
  simp only [smul_comm d, hb, smul_smul]
  rw [← Finset.sum_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  have h1 : (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧
    (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 := by decide
  simp only [Matrix.det_fin_three, Fin.sum_univ_three, Matrix.of_apply, h1, Matrix.cons_val]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [BoundarylessManifold I N] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N] [SigmaCompactSpace N] in
/-- The determinant of the derivative of the loops. -/
private theorem det_loopSystem (h : F.IsFlatSheet s q U) (hρ : 0 < ρ)
    (hs : ∀ t, ∀ x ∈ disc c (ρ * 2), (t, x) ∈ s)
    (hq : ∀ t, ∀ x ∈ disc c (ρ * 2), q (t + 2 * Real.pi, x) = q (t, x))
    (hU : ∀ t, ∀ x ∈ disc c (ρ * 2), ∀ a, U (t + 2 * Real.pi, x) a = U (t, x) a)
    {p : ℝ × Plane} (hp : ‖p.2‖ ≤ 1) :
    Matrix.det (.of fun i j : Fin 3 => T.coeff j ((h.loopSystem hρ hs hq hU).loop () p)
        (mfderiv 𝓘(ℝ, ℝ × Plane) I ((h.loopSystem hρ hs hq hU).loop ()) p (timeBasis i))) =
      ρ ^ 2 * Matrix.det (.of fun i j : Fin 3 => T.coeff i (q (p.1, discPoint c ρ p.2))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q (p.1, discPoint c ρ p.2)
          (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j))) := by
  have h1 := Matrix.det_mul_column ![1, ρ, ρ] (Matrix.transpose (.of fun i j : Fin 3 =>
    T.coeff i (q (p.1, discPoint c ρ p.2)) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q (p.1, discPoint c ρ p.2)
      (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j))))
  rw [Matrix.det_transpose, Fin.prod_univ_three] at h1
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) (h1.trans (congrArg (· * _) ?_))
  · refine (h.coeff_loopSystem hρ hs hq hU hp j (timeBasis i)).trans ?_
    refine (congrArg (fun v => T.coeff j (q (p.1, discPoint c ρ p.2))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q (p.1, discPoint c ρ p.2) v)) (timeBasis_apply ρ i)).trans ?_
    refine (congrArg (T.coeff j (q (p.1, discPoint c ρ p.2))) (map_smul _ _ _)).trans ?_
    exact map_smul _ _ _
  · simp [sq]

/-- **Perturbations by the holonomies through a disc.** -/
theorem exists_sliceTerm (h : F.IsFlatSheet s q U) (hρ : 0 < ρ)
    (hs : ∀ t, ∀ x ∈ disc c (ρ * 2), (t, x) ∈ s)
    (hq : ∀ t, ∀ x ∈ disc c (ρ * 2), q (t + 2 * Real.pi, x) = q (t, x))
    (hU : ∀ t, ∀ x ∈ disc c (ρ * 2), ∀ a, U (t + 2 * Real.pi, x) a = U (t, x) a)
    (hinj : InjOn q (Ioo 0 (2 * Real.pi) ×ˢ disc c (ρ * 2)))
    (hdet : ∀ p ∈ s, 0 < Matrix.det (.of fun i j : Fin 3 => T.coeff i (q p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j))))
    (hφ : ContDiff ℝ ∞ φ) (hφc : tsupport φ ⊆ disc c ρ) :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧ ∃ C, IsCompact C ∧ DependsOn P.majorant.toFun C) ∧
      ((∀ x, 0 ≤ φ x) → ∀ A, F.IsConnection A → P.function 0 ≤ P.function A) ∧
      ∀ A, F.IsConnection A → (∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ disc c ρ,
        (∀ v, T.pullArea q U (P.toFun A) (t, x) (1, 0) v = 0) ∧
        let u := angleTransport (T.pullForm q U A) x
        T.pullArea q U (P.toFun A) (t, x) (0, 1, 0) (0, 0, 1) =
          -(φ x • (u t * u (2 * Real.pi) * star (u t)).im)) ∧
        ∀ y ∉ q '' univ ×ˢ tsupport φ, P.toFun A y = 0 := by
  set S := h.loopSystem hρ hs hq hU
  have hd {y : Plane} {x : ℝ × ℝ} (hx : discPoint c ρ y = x) : x ∈ disc c ρ ↔ ‖y‖ < 1 := by
    rw [← hx, ← discPoint_mem_disc hρ one_pos, mul_one]
  have hd2 {x : ℝ × ℝ} (hx : x ∈ disc c ρ) : x ∈ disc c (ρ * 2) := by
    obtain ⟨y, rfl⟩ := exists_discPoint_eq c hρ x
    exact (discPoint_mem_disc hρ two_pos).2 (((hd rfl).1 hx).trans one_lt_two)
  -- the weight
  set ψ : Plane → ℝ := fun y => ρ ^ 2 * φ (discPoint c ρ y)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul (hφ.comp (contDiff_discPoint c ρ))
  have h1 : tsupport ψ ⊆ discPoint c ρ ⁻¹' tsupport φ := tsupport_mul_subset_right.trans
    (tsupport_comp_subset_preimage φ (contDiff_discPoint c ρ).continuous)
  have hψS : tsupport ψ ⊆ ball 0 1 := fun y hy => mem_ball_zero_iff.2 ((hd rfl).1 (hφc (h1 hy)))
  have hψc : HasCompactSupport ψ := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport _) (hψS.trans ball_subset_closedBall)
  have hinj' : InjOn (S.loop ()) (Ioo 0 (2 * Real.pi) ×ˢ S.core) := fun p hp p' hp' he => by
    have h2 := mem_ball_zero_iff.1 hp.2
    have h3 := mem_ball_zero_iff.1 hp'.2
    rw [h.loopSystem_loop hρ hs hq hU h2.le, h.loopSystem_loop hρ hs hq hU h3.le] at he
    have h4 := hinj ⟨hp.1, hd2 ((hd rfl).2 h2)⟩ ⟨hp'.1, hd2 ((hd rfl).2 h3)⟩ he
    exact Prod.ext (Prod.ext_iff.1 h4).1 (injective_discPoint c hρ (Prod.ext_iff.1 h4).2)
  obtain ⟨P, ⟨hP, hPS⟩, hPf, hPA⟩ :=
    S.exists_sliceTerm_re isOpen_ball hinj' hψ hψc hψS addHaar_timeBasis
  refine ⟨P, ⟨hP, _, S.isCompact_tori, hPS⟩, fun h0 A hA => ?_, fun A hA =>
    ⟨fun t ht x hx => ?_, fun x hx => (hPA A hA).2 x fun h' => hx ?_⟩⟩
  · rw [hPf, hPf, neg_le_neg_iff]
    exact h.integral_re_loopSystem_le hρ hs hq hU hψ.continuous hψc
      (fun y => mul_nonneg (sq_nonneg ρ) (h0 _)) hψS hA
  · obtain ⟨y, rfl⟩ := exists_discPoint_eq c hρ x
    have hy := (hd rfl).1 hx
    set p : ℝ × ℝ × ℝ := (t, discPoint c ρ y)
    set D := Matrix.det (.of fun i j : Fin 3 => T.coeff i (q p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j)))
    have hD : 0 < D := hdet p (hs t _ (hd2 hx))
    set u := angleTransport (T.pullForm q U A) (discPoint c ρ y)
    set w := -(φ (discPoint c ρ y) • (u t * u (2 * Real.pi) * star (u t)).im)
    have h2 (i : Fin 3) : D • P.toFun A (q p) i =
        T.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p (1, 0)) • (U p).symm w := by
      have h3 := congrArg (fun a => a i) ((hPA A hA).1 (t, y) ⟨ht, mem_ball_zero_iff.2 hy⟩)
      rw [h.det_loopSystem hρ hs hq hU (p := (t, y)) hy.le,
        h.loopSystem_loop hρ hs hq hU (p := (t, y)) hy.le, LoopGauge.dual_apply,
        h.loopSystem_turn hρ hs hq hU (p := (t, y)) hy.le,
        h.loopSystem_turned hρ hs hq hU hA (p := (t, y)) hy (Ioo_subset_Icc_self ht),
        abs_of_pos (mul_pos (pow_pos hρ 2) hD)] at h3
      have h4 : T.coeff i (S.loop () (t, y)) (velocity I (S.loop ()) (t, y)) =
          T.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p (1, 0)) := by
        refine (h.coeff_loopSystem hρ hs hq hU (p := (t, y)) hy.le i (1, 0)).trans ?_
        simp only [PiLp.zero_apply, mul_zero]
        rfl
      refine smul_right_injective _ (pow_pos hρ 2).ne' ?_
      show ρ ^ 2 • (D • _) = ρ ^ 2 • (_ • _)
      rw [smul_smul, smul_comm (ρ ^ 2), ← map_smul, smul_neg, smul_smul, ← h4]
      exact h3
    have h3 := smul_pullArea h2
    refine ⟨fun v => (smul_eq_zero_iff_right hD.ne').1 ((h3 (1, 0) v).trans ?_),
      smul_right_injective _ hD.ne' (h3 (0, 1, 0) (0, 0, 1))⟩
    rw [Matrix.det_zero_of_column_eq zero_ne_one fun k => rfl, zero_smul]
  · obtain ⟨p, hp, rfl⟩ := h'
    exact ⟨(p.1, discPoint c ρ p.2), ⟨mem_univ _, h1 hp.2⟩,
      (h.loopSystem_loop hρ hs hq hU (mem_ball_zero_iff.1 (hψS hp.2)).le).symm⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet
