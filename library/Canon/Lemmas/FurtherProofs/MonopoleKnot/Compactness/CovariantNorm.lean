/-
The covariant norms of tame perturbations and the Sobolev norms on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabTwist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Kato
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra

/-!
# Covariant norms on a cylinder

The estimates of tame perturbations bound the values in the covariant norm of order one over
`[0, 1] × Y`, for the connection of the argument.  If the argument is bounded in the Sobolev norm of
order one, then so are the values, over compact sets inside: by the inequalities of Kato and Sobolev
they are bounded in `L⁴`, and the covariant derivatives differ from the derivatives by a product of
two functions in `L⁴`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_covariantNormSq_add_le`: the norms of the argument.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_le_of_covariantNormSq_le`: the norms of the
  values.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The covariant norm by the covariant derivatives along the frame of the cylinder. -/
theorem covariantNormSq_eq {c : ℝ → Y → ℝ} {a : ℝ → Y → Fin 3 → ℝ}
    {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) {A : ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ}
    (hc : ∀ t y, A (t, y) 0 = c t y) (ha : ∀ t y i, A (t, y) (Fin.succ i) = a t y i) :
    covariantNormSq he u c a v = cylinderIntegral e fun p => ‖slabField 0 v p‖ ^ 2 +
      ∑ k, ‖frameDeriv (cylinderFrame e) k (slabField 0 v) p +
        slabTwist he u (A p) p.2 (slabField 0 v p) k‖ ^ 2 := by
  have hV := contMDiff_slabField (c := 0) contMDiff_const hv
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun y => ?_))
  have h1 (k : Fin 4) := (frameDeriv_pairSpace (e := e) hV k (t, y)).1
  have h2 (k : Fin 4) := (frameDeriv_pairSpace (e := e) hV k (t, y)).2
  have h3 (k : Fin 4) : frameDeriv (cylinderFrame e) k (fun q => (slabField 0 v q).fst 0) (t, y) =
    0 := frameDeriv_fun_const _ k 0 _
  have h4 (j : Fin 3) : frameDeriv (cylinderFrame e) 0 (fun q => (slabField 0 v q).fst j.succ)
      (t, y) = deriv (fun s => (v s).1 y j) t :=
    PropertyP.frameDeriv_cylinderFrame_zero ((hv.form_apply j).mdifferentiableAt (by simp))
  have h5 (i j : Fin 3) : frameDeriv (cylinderFrame e) i.succ
      (fun q => (slabField 0 v q).fst j.succ) (t, y) = frameDeriv e i (fun y => (v t).1 y j) y :=
    PropertyP.frameDeriv_cylinderFrame_succ ((hv.form_apply j).mdifferentiableAt (by simp)) i
  have h6 : frameDeriv (cylinderFrame e) 0 (fun q => (slabField 0 v q).snd)
      (t, y) = deriv (fun s => (v s).2 y) t :=
    PropertyP.frameDeriv_cylinderFrame_zero (hv.2.mdifferentiableAt (by simp))
  have h7 (i : Fin 3) : frameDeriv (cylinderFrame e) i.succ
      (fun q => (slabField 0 v q).snd) (t, y) = frameDeriv e i (v t).2 y :=
    PropertyP.frameDeriv_cylinderFrame_succ (hv.2.mdifferentiableAt (by simp)) i
  simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3),
    WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, h1, h2, h3, h4, h5, h6, h7]
  simp only [spinorSMul_I, spinorDeriv_eq_covariantJet, covariantJet, slabTwist, slabField, hc, ha]
  rw [Finset.sum_comm (γ := Fin 3)]
  simp [Finset.sum_add_distrib, add_assoc]
  ring

/-- The norm of the time component by the derivatives along the frame of the cylinder. -/
theorem functionNormSq_eq {c : ℝ → Y → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    functionNormSq e c = cylinderIntegral e fun p => ‖c p.1 p.2‖ ^ 2 +
      ∑ k, ‖frameDeriv (cylinderFrame e) k (fun p : ℝ × Y => c p.1 p.2) p‖ ^ 2 := by
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun y => ?_))
  have h := hc.mdifferentiableAt (x := (t, y)) (by simp)
  simp only [Fin.sum_univ_succ (n := 3), PropertyP.frameDeriv_cylinderFrame_zero h,
    PropertyP.frameDeriv_cylinderFrame_succ h, Real.norm_eq_abs, sq_abs, add_assoc]

variable [T2Space Y] [CompactSpace Y]

include he in
/-- Bounds in square mean are bounds of the integral. -/
theorem cylinderIntegral_le_iff {V : Type*} [NormedAddCommGroup V] {f : ℝ × Y → V}
    (hf : Continuous f) (D : ℝ≥0) :
    eLpNorm f 2 ((frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ)) ≤ D ↔
      cylinderIntegral e (fun p => ‖f p‖ ^ 2) ≤ D ^ 2 := by
  rw [eLpNorm_eq_cylinderIntegral (he := he) hf, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff D.coe_nonneg, Real.sqrt_le_left D.coe_nonneg]

include he in
/-- The integral of the squares of a function and its derivatives. -/
theorem cylinderIntegral_jet_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) {D : ℝ≥0}
    (hD : sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) 1 f ≤ D) :
    cylinderIntegral e (fun p => ‖f p‖ ^ 2 + ∑ k, ‖frameDeriv (cylinderFrame e) k f p‖ ^ 2) ≤
      5 * D ^ 2 := by
  let g : Option (Fin 4) → ℝ × Y → V := fun o => o.elim f fun k => frameDeriv (cylinderFrame e) k f
  have hg : ∀ o, Continuous (g o) := Option.rec hf.continuous fun k => (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) k) hf).continuous
  have hgD : ∀ o, cylinderIntegral e (fun p => ‖g o p‖ ^ 2) ≤ D ^ 2 := fun o =>
    (cylinderIntegral_le_iff (he := he) (hg o) D).1 (by
      cases o with
      | none => exact sobolevSize_le_succ.trans hD
      | some k => exact (sobolevSize_frameDeriv_le (k := 0) k).trans hD)
  calc _ = ∑ o, cylinderIntegral e fun p => ‖g o p‖ ^ 2 := by
        rw [← cylinderIntegral_sum he _ (G := fun o p => ‖g o p‖ ^ 2) fun o _ => (hg o).norm.pow 2]
        simp [g, Fintype.sum_option]
    _ ≤ ∑ _o : Option (Fin 4), (D : ℝ) ^ 2 := Finset.sum_le_sum fun o _ => hgD o
    _ = _ := by simp

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
include hdir

/-- **The official norms of a path** are bounded by the Sobolev norm. -/
theorem exists_covariantNormSq_add_le (D : ℝ≥0) :
    ∃ R : ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily z →
      sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) 1 (slabField c z) ≤ D →
      covariantNormSq he u 0 0 z + functionNormSq e c ≤ R := by
  obtain ⟨C, hC⟩ := exists_norm_slabTwist_le (he := he) hdir
  refine ⟨(2 + 8 * C ^ 2) * (5 * D ^ 2) + 5 * D ^ 2, fun c z hc hz hD => ?_⟩
  have hF := contMDiff_slabField hc hz
  have hV := contMDiff_slabField (c := 0) contMDiff_const hz
  have hT (k : Fin 4) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × Y → W}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ f) :
      Continuous (frameDeriv (cylinderFrame e) k f) := (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) k) hf).continuous
  have h1 (p : ℝ × Y) : ‖slabField 0 z p‖ ≤ ‖slabField c z p‖ :=
    norm_fieldToPair_pairToField_le (slabField c z p)
  have h2 (k : Fin 4) (p : ℝ × Y) : ‖frameDeriv (cylinderFrame e) k (slabField 0 z) p‖ ≤
      ‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ := by
    have h := frameDeriv_clm_apply (cylinderFrame e) k (fieldToPair.comp pairToField)
      (hF.mdifferentiableAt (x := p) (by simp))
    exact (congrArg norm h).trans_le (norm_fieldToPair_pairToField_le _)
  have h3 (k : Fin 4) (p : ℝ × Y) :
      ‖frameDeriv (cylinderFrame e) k (fun p : ℝ × Y => c p.1 p.2) p‖ ≤
      ‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ :=
    (congrArg norm ((frameDeriv_pairSpace hF k p).1 0)).symm.trans_le
      ((PiLp.norm_apply_le _ 0).trans (WithLp.norm_fst_le _ _))
  have h4 := cylinderIntegral_jet_le (he := he) hF hD
  have h5 : Continuous fun p => ‖slabField c z p‖ ^ 2 +
      ∑ k, ‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ ^ 2 :=
    (hF.continuous.norm.pow 2).add (continuous_finsetSum _ fun k _ => (hT k hF).norm.pow 2)
  have h6 : covariantNormSq he u 0 0 z = cylinderIntegral e fun p => ‖slabField 0 z p‖ ^ 2 +
      ∑ k, ‖frameDeriv (cylinderFrame e) k (slabField 0 z) p +
        slabTwist he u 0 p.2 (slabField 0 z p) k‖ ^ 2 :=
    covariantNormSq_eq hz (A := fun _ => 0) (fun _ _ => rfl) fun _ _ _ => rfl
  have h7 (k : Fin 4) (p : ℝ × Y) : ‖frameDeriv (cylinderFrame e) k (slabField 0 z) p +
      slabTwist he u 0 p.2 (slabField 0 z p) k‖ ^ 2 ≤
      2 * ‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ ^ 2 +
        2 * C ^ 2 * ‖slabField c z p‖ ^ 2 := by
    have h8 : ‖slabTwist he u 0 p.2 (slabField 0 z p) k‖ ≤ C * ‖slabField c z p‖ := by
      refine (hC _ _ _ k).trans ?_
      rw [norm_zero, add_zero, mul_one]
      gcongr
      exact h1 p
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (h2 k p) h8))
      2).trans ?_
    nlinarith [sq_nonneg (‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ -
      C * ‖slabField c z p‖)]
  refine add_le_add ?_ ?_
  · rw [h6]
    refine (cylinderIntegral_mono he (G' := fun p => (2 + 8 * (C : ℝ) ^ 2) *
      (‖slabField c z p‖ ^ 2 + ∑ k, ‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ ^ 2))
        ((hV.continuous.norm.pow 2).add (continuous_finsetSum _
      fun k _ => ((hT k hV).add (continuous_slabTwist hdir continuous_const hV.continuous
        k)).norm.pow 2)) (h5.const_mul _) fun p => ?_).trans ?_
    · refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h1 p) 2)
        (Finset.sum_le_sum fun k _ => h7 k p)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      set S := ∑ k, ‖frameDeriv (cylinderFrame e) k (slabField c z) p‖ ^ 2
      have hS : 0 ≤ S := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg ‖slabField c z p‖, mul_nonneg (sq_nonneg (C : ℝ)) hS]
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by positivity))
      simp only [cylinderIntegral, integral_const_mul]
  · rw [functionNormSq_eq hc]
    refine (cylinderIntegral_mono he ((hc.continuous.norm.pow 2).add (continuous_finsetSum _
      fun k _ => (hT k hc).norm.pow 2)) h5 fun p => ?_).trans h4
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _)
      ((PiLp.norm_apply_le _ 0).trans (WithLp.norm_fst_le _ (slabField c z p))) 2)
      (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h3 k p) 2)

/-- A bound of the covariant norm bounds the covariant derivatives in square mean. -/
theorem eLpNorm_le_of_covariantNormSq_le {c : ℝ → Y → ℝ}
    {z v : ℝ → MonopoleFloer.Field Y} (hF : Continuous (slabField c z)) (hv : IsSmoothFamily v)
    {r : ℝ≥0} (hr : covariantNormSq he u c (fun t => (z t).1) v ≤ r ^ 2) :
    eLpNorm (slabField 0 v) 2 ((frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ)) ≤ r ∧
      ∀ k, eLpNorm (fun p => frameDeriv (cylinderFrame e) k (slabField 0 v) p +
        slabTwist he u (slabField c z p).fst p.2 (slabField 0 v p) k) 2
          ((frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ)) ≤ r := by
  have hV := contMDiff_slabField (c := 0) contMDiff_const hv
  set g : Fin 4 → ℝ × Y → PairSpace := fun k p =>
    frameDeriv (cylinderFrame e) k (slabField 0 v) p +
      slabTwist he u (slabField c z p).fst p.2 (slabField 0 v p) k
  have hg (k : Fin 4) : Continuous (g k) := (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) k) hV).continuous.add
      (continuous_slabTwist hdir ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
        ℍ[ℝ]).continuous.comp hF) hV.continuous k)
  have hR : cylinderIntegral e (fun p => ‖slabField 0 v p‖ ^ 2 + ∑ k, ‖g k p‖ ^ 2) ≤ (r : ℝ) ^ 2 :=
    (covariantNormSq_eq hv (A := fun p => (slabField c z p).fst) (fun _ _ => rfl)
      fun _ _ _ => rfl).symm.trans_le hr
  have hS : Continuous fun p => ‖slabField 0 v p‖ ^ 2 + ∑ k, ‖g k p‖ ^ 2 :=
    (hV.continuous.norm.pow 2).add (continuous_finsetSum _ fun k _ => (hg k).norm.pow 2)
  refine ⟨(cylinderIntegral_le_iff (he := he) hV.continuous r).2 ((cylinderIntegral_mono he
      (hV.continuous.norm.pow 2) hS fun p => le_add_of_nonneg_right (by positivity)).trans hR),
    fun k => (cylinderIntegral_le_iff (he := he) (hg k) r).2 ((cylinderIntegral_mono he
      ((hg k).norm.pow 2) hS fun p => le_add_of_nonneg_of_le (sq_nonneg _) (Finset.single_le_sum
        (f := fun k => ‖g k p‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k))).trans hR)⟩

/-- **Covariant bounds give bounds** inside the piece, if the connection is bounded. -/
theorem exists_sobolevSize_le_of_covariantNormSq_le
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {K : Set (ℝ × Y)} (hK : IsCompact K) (hK1 : K ⊆ Ioo 0 1 ×ˢ univ) (D r : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (c : ℝ → Y → ℝ) (z v : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily z →
      IsSmoothFamily v → sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) 1 (slabField c z) ≤ D →
      covariantNormSq he u c (fun t => (z t).1) v ≤ r ^ 2 →
      sobolevSize (cylinderFrame e) K 1 (slabField 0 v) ≤ C := by
  have hT := isLocalFrameOn_cylinderFrame he
  have hE : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hKQ : K ⊆ interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) := by
    rwa [interior_prod_eq, interior_Icc, interior_univ]
  have := isLocallyFiniteMeasure_frameVolume hT
  have : IsFiniteMeasure ((frameVolume (cylinderFrame e)).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_four_le PairSpace hE hT hK hQ hKQ
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_four_le_of_inner_eq PairSpace hE hT hK hQ hKQ
  obtain ⟨C₃, hC₃⟩ := exists_eLpNorm_slabTwist_le (he := he) hdir
    ((frameVolume (cylinderFrame e)).restrict K)
  set w := (eLpNorm (fun _ : ℝ × Y => (1 : ℝ)) 4
    ((frameVolume (cylinderFrame e)).restrict K)).toNNReal
  have hw : eLpNorm (fun _ : ℝ × Y => (1 : ℝ)) 4 ((frameVolume (cylinderFrame e)).restrict K) = w :=
    (ENNReal.coe_toNNReal (memLp_const 1).2.ne).symm
  refine ⟨r + 4 * (r + C₃ * ((w + C₁ * D) * (C₂ * (1 + r + 4 * r)))),
    fun c z v hc hz hv hD hR => ?_⟩
  have hF := contMDiff_slabField hc hz
  have hV := contMDiff_slabField (c := 0) contMDiff_const hv
  obtain ⟨h1, h2⟩ := eLpNorm_le_of_covariantNormSq_le hdir hF.continuous hv hR
  have h3 : eLpNorm (slabField 0 v) 4 ((frameVolume (cylinderFrame e)).restrict K) ≤
      C₂ * (1 + r + 4 * r) := by
    refine (hC₂ (slabField 0 v) _ hV fun k p => ?_).trans (mul_le_mul_right (add_le_add
      (add_le_add le_rfl h1) ((Finset.sum_le_sum fun k _ => h2 k).trans_eq (by simp))) _)
    rw [inner_add_right, inner_slabTwist hdir hn, add_zero]
  have h4 : eLpNorm (fun p => 1 + ‖slabField c z p‖) 4
      ((frameVolume (cylinderFrame e)).restrict K) ≤ w + C₁ * D := by
    refine (eLpNorm_add_le aestronglyMeasurable_const
      hF.continuous.norm.aestronglyMeasurable (by norm_num)).trans (add_le_add hw.le ?_)
    rw [eLpNorm_norm]
    exact (hC₁ _ hF).trans (mul_le_mul_right hD _)
  have h5 (k : Fin 4) : eLpNorm (frameDeriv (cylinderFrame e) k (slabField 0 v)) 2
      ((frameVolume (cylinderFrame e)).restrict K) ≤
      r + C₃ * ((w + C₁ * D) * (C₂ * (1 + r + 4 * r))) := by
    have h6 : Continuous fun p => slabTwist he u (slabField c z p).fst p.2 (slabField 0 v p) k :=
      continuous_slabTwist hdir ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
        ℍ[ℝ]).continuous.comp hF.continuous) hV.continuous k
    have h7 := (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hT k) hV).continuous
    have h8 := eLpNorm_sub_le (p := 2) (h7.add h6).aestronglyMeasurable h6.aestronglyMeasurable
      (μ := (frameVolume (cylinderFrame e)).restrict K) one_le_two
    rw [add_sub_cancel_right] at h8
    exact h8.trans (add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono
      (hKQ.trans interior_subset) le_rfl)).trans (h2 k)) ((hC₃ _ _ k hF.continuous
        hV.continuous).trans (mul_le_mul_right (mul_le_mul' h4 h3) _)))
  rw [sobolevSize_succ]
  refine (add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono (hKQ.trans interior_subset)
    le_rfl)).trans h1) (Finset.sum_le_sum fun k _ => h5 k)).trans_eq ?_
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

end FurtherProofs.MonopoleKnot
