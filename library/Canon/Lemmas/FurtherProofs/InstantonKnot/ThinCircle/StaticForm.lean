/-
One-forms on a cylinder which are static off a box.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Laplacian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClosedGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Trace
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ParallelExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CylinderForm

/-!
# Forms which are static off a box

Let `B` be a connection without parallel sections over a closed three-manifold.  A one-form `a` on
the cylinder whose covariant exterior derivative has no component in the direction of the time
changes in time by covariant derivatives.  If `a` is square integrable, then it is exact far out,
since its slices have constant products with the coclosed forms.  If it is static off a
neighbourhood of the core of a solid torus at the time zero, then the primitives at both ends fit
together there, provided that `B` is flat near the solid torus.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_covForm_eq_of_static`: the primitive.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
  {B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ × Y → FormSpace} {g η : ℝ × Y → ℍ[ℝ]}

/-- A static form changes by the covariant derivative of its component in time. -/
private theorem deriv_timeSlice (ha : F.cylinder.IsConnection a) {q : ℝ × Y} (h : ∀ i : Fin 3,
      F.cylinder.covExtDeriv (fun q => liftForm (B q.2)) a 0 i.succ q = 0) :
    F.forms.cylinder.deriv 0 (fun q => timeSlice a q.1 q.2) q =
      F.covForm B (fun y => a (q.1, y) 0) q.2 := by
  ext i : 1
  have hd := ha.1.isDiffAt q
  have h1 := h i
  have h2 : F.cylinder.extDeriv a 0 i.succ q = F.forms.cylinder.deriv 0 (fun q =>
      timeSlice a q.1 q.2) q i - F.deriv i (fun y => a (q.1, y) 0) q.2 :=
    congrArg₂ (· - ·) (MetricBundle.deriv_forms_cylinder_right hd 0 i)
      ((MetricBundle.deriv_forms_cylinder_left hd i.succ).trans
        (MetricBundle.cylinder_deriv_succ (MetricBundle.isDiffAt_forms_cylinder hd).1 i))
  rw [QuaternionBundle.covExtDeriv, h2, show liftForm (B q.2) 0 = 0 from rfl, Ring.lie_def 0,
    zero_mul, mul_zero, sub_zero, add_zero, sub_sub, sub_eq_zero] at h1
  exact h1

/-- The covariant derivatives of the slices of a section. -/
private theorem hasDerivAt_covForm (hB : F.IsConnection B) (hη : F.cylinder.IsSmooth η)
    (h : ∀ p, HasDerivAt (fun t => η (t, p.2)) (g p) p.1) (q : ℝ × Y) :
    HasDerivAt (fun t => F.covForm B (fun y => η (t, y)) q.2)
      (F.covForm B (fun y => g (q.1, y)) q.2) q.1 := by
  have h1 : F.IsSmoothFamily univ fun t y => η (t, y) := fun k => (hη k).mono fun z hz => hz.2
  have h2 := (QuaternionBundle.isSmoothFamily_covForm isOpen_univ (hB.1.isSmoothFamily (P := ℝ))
    h1).contDiffOn q.2 |>.contDiffAt (x := q.1) univ_mem |>.differentiableAt (by simp)
  refine h2.hasFDerivAt.hasDerivAt.congr_deriv (PiLp.ext fun i =>
    (QuaternionBundle.fderiv_covForm isOpen_univ (hB.1.isSmoothFamily (P := ℝ)) h1 (mem_univ q.1) 1
      q.2 i).trans ?_)
  simp [fun y => (h (q.1, y)).hasFDerivAt.fderiv, Ring.lie_def]

/-- A primitive of a form on a slice is one on the lines on which the form is static. -/
private theorem covForm_eq_of_static (hB : F.IsConnection B) (ha : F.cylinder.IsConnection a)
    (hη : F.cylinder.IsSmooth η) (hη' : ∀ p, HasDerivAt (fun t => η (t, p.2)) (a p 0) p.1) {y : Y}
    {S : Set ℝ} (hS : Convex ℝ S) (h : ∀ t ∈ S, ∀ i : Fin 3,
      F.cylinder.covExtDeriv (fun q => liftForm (B q.2)) a 0 i.succ (t, y) = 0) {s t : ℝ}
    (hs : s ∈ S) (ht : t ∈ S) (h0 : F.covForm B (fun y => η (s, y)) y = timeSlice a s y) :
    F.covForm B (fun y => η (t, y)) y = timeSlice a t y := by
  have hu := (MetricBundle.isSmooth_forms_cylinder_iff.1 ha.1).2
  have h1 := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f := fun t => F.covForm B (fun y => η (t, y)) y - timeSlice a t y) (f' := fun _ => 0)
    (fun r hr => (((hasDerivAt_covForm hB hη hη' (r, y)).sub (MetricBundle.hasDerivAt_cylinder
      (hu.isDiffAt (r, y)))).congr_deriv (sub_eq_zero.2
        (deriv_timeSlice ha (h r hr)).symm)).hasDerivWithinAt) (fun _ _ => norm_zero.le) hs ht
  rw [h0, sub_self, sub_zero, zero_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

variable [T2Space Y] {τ : Circle × ℂ → Y} {b b' : ℝ}

/-- Two primitives of a form agree off the solid torus. -/
private theorem eq_off_torus (hτ : IsTube τ) (hb : 0 < b) (hb' : b < b') (hB : F.IsConnection B)
    (hirr : F.IsIrreducible B) (hB' : ∀ p, ‖p.2‖ < b' → ∀ i j, F.curvature B i j (τ p) = 0)
    {f₁ f₂ : Y → ℍ[ℝ]} (h₁ : F.IsSmooth f₁) (h₂ : F.IsSmooth f₂) (h₁' : ∀ y, (f₁ y).re = 0)
    (h₂' : ∀ y, (f₂ y).re = 0)
    (h : ∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → F.covForm B f₁ y = F.covForm B f₂ y) {y : Y}
    (hy : ∀ p, ‖p.2‖ ≤ b → τ p ≠ y) : f₁ y = f₂ y := by
  have h0 (f : Y → ℍ[ℝ]) (y : Y) (i : Fin 3) : (F.recentre hB.1).deriv i f y = F.covForm B f y i :=
    QuaternionBundle.deriv_recentre hB.1 i f y
  obtain ⟨f, hf, hf1, hf0⟩ := QuaternionBundle.exists_parallel_extension hτ hb hb' hB hB'
    (ξ := fun y => f₁ y - f₂ y) fun y hy => ⟨(h₁.sub h₂).isSmoothAt y, PiLp.ext fun i => by
      have h1 := MetricBundle.deriv_sub (F := (F.recentre hB.1).toMetricBundle) (i := i)
        (h₁.isDiffAt y) (h₂.isDiffAt y)
      rw [h0, h0, h0, h y hy, sub_self] at h1
      exact h1⟩
  have h4 := hirr _ (F.isParallel_im.isSmooth hf) (fun _ => rfl) <| funext fun y =>
    PiLp.ext fun i => by
      have h1 := (F.recentre hB.1).isParallel_im.deriv (hf.isDiffAt y) i
      rw [h0, h0, hf0] at h1
      exact h1.trans (map_zero _)
  exact sub_eq_zero.1 ((PropertyP.eq_im (by simp [h₁', h₂'])).symm.trans
    ((congrArg Quaternion.im (hf1 y hy)).symm.trans (congrFun h4 y)))

variable [CompactSpace Y]

/-- A smooth section over a cylinder is a derivative in the direction of the line. -/
private theorem exists_hasDerivAt_line (hg : F.cylinder.IsSmooth g) :
    ∃ G : ℝ × Y → ℍ[ℝ], F.cylinder.IsSmooth G ∧
      ∀ p, HasDerivAt (fun t => G (t, p.2)) (g p) p.1 := by
  have hc (y : Y) : Continuous fun t => g (t, y) := continuous_iff_continuousAt.2 fun t =>
    (MetricBundle.hasDerivAt_cylinder (F := F.toMetricBundle) (hg.isDiffAt (t, y))).continuousAt
  refine ⟨fun p => ∫ s in (0 : ℝ)..p.1, g (s, p.2), MetricBundle.isSmooth_iff.2 fun p => ?_,
    fun p => ((hc p.2).integral_hasStrictDerivAt 0 p.1).hasDerivAt⟩
  set k := T.index p.2
  have hk : p.2 ∈ T.source k := T.mem_source_index p.2
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (T.isOpen_source k).isClosed_compl isClosed_singleton
      (disjoint_singleton_right.2 fun h => h hk)
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℝ × Y => χ q.2 • F.turn k q.2 (g q) := fun q => by
    by_cases hq : q.2 ∈ T.source k
    · exact (χ.contMDiff.comp contMDiff_snd).contMDiffAt.smul
        ((hg k).contMDiffAt ((T.cylinder.isOpen_source k).mem_nhds hq))
    · refine contMDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (h0.filter_mono (nhds_le_nhdsSet hq))] with r hr
      rw [hr, zero_smul]
  refine (MetricBundle.isSmoothAt_iff (F := F.cylinder.toMetricBundle) (k := k) hk).2
    ((PropertyP.contMDiff_integral_time h2 p).congr_of_eventuallyEq ?_)
  rw [nhdsSet_singleton] at h1
  filter_upwards [continuousAt_snd.eventually h1] with q hq
  simp only [hq, one_smul]
  exact ((F.turn k q.2).toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
    ((hc q.2).intervalIntegrable 0 q.1)).symm

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A form which is static on an end and square integrable is exact on the slices of the end. -/
private theorem exists_covForm_eq_timeSlice (hB : F.IsConnection B) (hirr : F.IsIrreducible B)
    (ha : F.cylinder.IsConnection a) (ha' : MemLp a 2 T.cylinder.volume) {ε : ℝ}
    (hε : ε * ε = 1) (h : ∀ t, b < ε * t → ∀ y, ∀ i : Fin 3,
      F.cylinder.covExtDeriv (fun q => liftForm (B q.2)) a 0 i.succ (t, y) = 0) {t : ℝ}
    (ht : b < ε * t) :
    ∃ ζ, F.IsSmooth ζ ∧ (∀ y, (ζ y).re = 0) ∧ F.covForm B ζ = timeSlice a t := by
  borelize Y
  have hu : F.forms.cylinder.IsSmooth fun p => timeSlice a p.1 p.2 :=
    (MetricBundle.isSmooth_forms_cylinder_iff.1 ha.1).2
  have hut := hu.slice t
  obtain ⟨ζ, hζ, hζ0, hd⟩ := QuaternionBundle.exists_covDivergence_covForm_eq hB.1 hirr
    (QuaternionBundle.isSmooth_covDivergence hB.1 hut) fun y =>
      QuaternionBundle.re_covDivergence (hut.isDiffAt y) fun y i => ha.2 (t, y) i.succ
  refine ⟨ζ, hζ, hζ0, ?_⟩
  let D {φ : Y → ℍ[ℝ]} (hφ : F.IsSmooth φ) : SmoothSection F.forms :=
    .mk _ _ (QuaternionBundle.isSmooth_covForm hB.1 hφ)
  set v := hu.path t - D hζ
  -- the difference is orthogonal to the covariant derivatives
  have h1 {φ : Y → ℍ[ℝ]} (hφ : F.IsSmooth φ) : ⟪v, D hφ⟫ = 0 := by
    have h2 := MetricBundle.integral_inner_divergence (F.recentre hB.1).toMetricBundle hφ
      v.isSmooth (.inl (.of_compactSpace φ))
    have h3 (y : Y) : (F.recentre hB.1).divergence v y = 0 := by
      rw [QuaternionBundle.divergence_recentre]
      refine (QuaternionBundle.covDivergence_sub (hut.isDiffAt y)
        ((QuaternionBundle.isSmooth_covForm hB.1 hζ).isDiffAt y)).trans ?_
      rw [hd, sub_self]
    simp only [h3, inner_zero_right, integral_zero, QuaternionBundle.gradient_recentre] at h2
    rw [real_inner_comm, SmoothSection.inner_def]
    exact neg_eq_zero.1 h2.symm
  -- its products with the slices do not depend on the time
  have h2 (s : ℝ) (hs : b < ε * s) : ‖v‖ ≤ ‖hu.path s‖ := by
    have h3 := (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul ε) b)
      |>.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f := fun s => ⟪v, hu.path s⟫)
        (f' := fun _ => 0) (fun r hr => (((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt r
          (hu.hasDerivAt_path r)).congr_deriv ?_).hasDerivWithinAt) (fun _ _ => norm_zero.le) ht hs
    · have h4 : ⟪v, hu.path s⟫ = ‖v‖ ^ 2 := by
        rw [sub_eq_zero.1 (norm_le_zero_iff.1 (h3.trans_eq (zero_mul _))),
          ← sub_add_cancel (hu.path t) (D hζ), inner_add_right, h1 hζ, add_zero,
          real_inner_self_eq_norm_sq]
      exact le_of_not_gt fun h5 => by
        nlinarith [real_inner_le_norm v (hu.path s), norm_nonneg (hu.path s)]
    · refine Eq.trans ?_ (h1 ((MetricBundle.isSmooth_forms_cylinder_iff.1 ha.1).1.slice r))
      exact congrArg (innerSL ℝ v) (DFunLike.ext _ _ fun y => deriv_timeSlice ha (h r hr y))
  have h3 : ‖v‖ₑ ^ 2 = 0 := by
    refine (T.cylinderEnd ε hε).eq_zero_of_le_lintegral (t := |b|) (f := fun q => ‖a q‖ₑ ^ 2)
      (abs_nonneg b) (ha'.1.enorm.pow_const 2) ?_ fun s hs => ?_
    · rw [← eLpNorm_two_sq]
      exact ENNReal.pow_lt_top ha'.2
    · have h4 : b < ε * (s + ε) := by
        rw [mul_add, hε]
        linarith [le_abs_self b, show |b| < ε * s from hs]
      refine (pow_le_pow_left' (enorm_le_iff_norm_le.2 (h2 _ h4)) 2).trans ?_
      rw [← (SmoothSection.toLp F.forms).enorm_map, Lp.enorm_def,
        eLpNorm_congr_ae (SmoothSection.coeFn_toLp _), eLpNorm_two_sq]
      exact lintegral_mono fun y => pow_le_pow_left' (enorm_le_iff_norm_le.2
        (norm_tailForm_le (a (s + ε, y)) : ‖timeSlice a (s + ε) y‖ ≤ ‖a (s + ε, y)‖)) 2
  rw [pow_eq_zero_iff two_ne_zero, enorm_eq_zero, sub_eq_zero] at h3
  exact (congrArg DFunLike.coe h3).symm

/-- A form which is static off a box and square integrable is exact on one of the ends and off the
solid torus, with a primitive which is smooth everywhere. -/
private theorem exists_primitive (hB : F.IsConnection B) (hirr : F.IsIrreducible B)
    (ha : F.cylinder.IsConnection a) (ha' : MemLp a 2 T.cylinder.volume)
    (h : ∀ q ∉ tubeBox τ b, ∀ i : Fin 3,
      F.cylinder.covExtDeriv (fun q => liftForm (B q.2)) a 0 i.succ q = 0) {ε : ℝ}
    (hε : ε * ε = 1) : ∃ η : ℝ × Y → ℍ[ℝ], F.cylinder.IsSmooth η ∧ (∀ q, (η q).re = 0) ∧
      (∀ p, HasDerivAt (fun t => η (t, p.2)) (a p 0) p.1) ∧ ∀ t y,
        (b < ε * t ∨ ∀ p, ‖p.2‖ ≤ b → τ p ≠ y) →
          F.covForm B (fun y => η (t, y)) y = timeSlice a t y := by
  have h1 {t : ℝ} (ht : b < ε * t) (y : Y) : (t, y) ∉ tubeBox τ b := fun h => by
    have h2 : |t| ≤ b := h.1
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> linarith [le_abs_self t, neg_abs_le t]
  have h2 : b < ε * (ε * (b + 1)) := by
    rw [← mul_assoc, hε]
    linarith
  obtain ⟨ζ, hζ, hζ0, hζa⟩ := exists_covForm_eq_timeSlice hB hirr ha ha' hε
    (fun t ht y => h _ (h1 ht y)) h2
  obtain ⟨G, hG, hG'⟩ := exists_hasDerivAt_line (MetricBundle.isSmooth_forms_cylinder_iff.1 ha.1).1
  set t₀ := ε * (b + 1)
  have hη : F.cylinder.IsSmooth fun p => ζ p.2 + (G p - G (t₀, p.2)).im :=
    hζ.comp_snd.add (F.cylinder.isParallel_im.isSmooth (hG.sub (hG.slice t₀).comp_snd))
  have hη' (p : ℝ × Y) :
      HasDerivAt (fun t => ζ p.2 + (G (t, p.2) - G (t₀, p.2)).im) (a p 0) p.1 := by
    refine ((PropertyP.imaginaryPart.hasFDerivAt.comp_hasDerivAt p.1
      ((hG' p).sub_const (G (t₀, p.2)))).const_add (ζ p.2)).congr_deriv ?_
    exact (Quaternion.sub_re_self (a p 0)).symm.trans (by simp [ha.2 p 0])
  refine ⟨_, hη, fun q => by simp [hζ0], hη', fun t y hty => ?_⟩
  have h3 : F.covForm B (fun y => ζ y + (G (t₀, y) - G (t₀, y)).im) y = timeSlice a t₀ y := by
    simpa using congrFun hζa y
  rcases hty with ht | hy
  · exact covForm_eq_of_static hB ha hη hη' (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul ε) b)
      (fun t ht => h _ (h1 ht y)) h2 ht h3
  · exact covForm_eq_of_static hB ha hη hη' convex_univ
      (fun t _ => h _ fun ⟨_, p, hp, hpy⟩ => hy p hp hpy) (mem_univ _) (mem_univ _) h3

/-- **A form which is static off a box is exact there.**  The connection `B` on the slices has no
parallel sections, and it is flat near the solid torus of the box. -/
theorem QuaternionBundle.exists_covForm_eq_of_static (hτ : IsTube τ) (hb : 0 < b) (hb' : b < b')
    {B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.IsConnection B) (hirr : F.IsIrreducible B)
    (hB' : ∀ p, ‖p.2‖ < b' → ∀ i j, F.curvature B i j (τ p) = 0) {a : ℝ × Y → FormSpace}
    (ha : F.cylinder.IsConnection a) (ha' : MemLp a 2 T.cylinder.volume)
    (h : ∀ q ∉ tubeBox τ b, ∀ i : Fin 3,
      F.cylinder.covExtDeriv (fun q => liftForm (B q.2)) a 0 i.succ q = 0) :
    ∃ η : ℝ × Y → ℍ[ℝ], (∀ q ∉ tubeBox τ b, F.cylinder.IsSmoothAt η q ∧ (η q).re = 0 ∧
        F.cylinder.covForm (fun q => liftForm (B q.2)) η q = a q) ∧
      MemLp ({q | b < |q.1|}.indicator η) 2 T.cylinder.volume := by
  obtain ⟨η₁, hη₁, h1re, h1', h1⟩ := exists_primitive hB hirr ha ha' h (mul_one 1)
  obtain ⟨η₂, hη₂, h2re, h2', h2⟩ := exists_primitive hB hirr ha ha' h (ε := -1) (by norm_num)
  have h3 (t : ℝ) (y : Y) (hy : ∀ p, ‖p.2‖ ≤ b → τ p ≠ y) : η₁ (t, y) = η₂ (t, y) :=
    eq_off_torus hτ hb hb' hB hirr hB' (hη₁.slice t) (hη₂.slice t) (fun _ => h1re _)
      (fun _ => h2re _) (fun y hy => (h1 t y (.inr hy)).trans (h2 t y (.inr hy)).symm) hy
  set η : ℝ × Y → ℍ[ℝ] := fun q => if 0 < q.1 then η₁ q else η₂ q
  have ho : IsOpen {y | ∀ p : Circle × ℂ, ‖p.2‖ ≤ b → τ p ≠ y} := by
    have h4 : IsCompact (τ '' (univ ×ˢ Metric.closedBall 0 b)) := (isCompact_univ.prod
      (isCompact_closedBall 0 b)).image hτ.isLocalDiffeomorph.contMDiff.continuous
    refine (congrArg IsOpen (ext fun y => ?_)).mp h4.isClosed.isOpen_compl
    simp
  have hpos {q : ℝ × Y} (hq : b < q.1) : η =ᶠ[𝓝 q] η₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (hb.trans hq)] with r hr
    exact if_pos hr
  have hneg {q : ℝ × Y} (hq : q.1 < -b) : η =ᶠ[𝓝 q] η₂ := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (hq.trans (neg_neg_of_pos hb))] with r hr
    exact if_neg (not_lt.2 (le_of_lt hr))
  refine ⟨η, fun q hq => ?_, ?_⟩
  · obtain ⟨φ, hφ, hφ0, hφ', hφq, hηφ⟩ : ∃ φ, F.cylinder.IsSmooth φ ∧ (∀ q, (φ q).re = 0) ∧
        (∀ p, HasDerivAt (fun t => φ (t, p.2)) (a p 0) p.1) ∧
          F.covForm B (fun y => φ (q.1, y)) q.2 = timeSlice a q.1 q.2 ∧ η =ᶠ[𝓝 q] φ := by
      by_cases hy : ∀ p : Circle × ℂ, ‖p.2‖ ≤ b → τ p ≠ q.2
      · refine ⟨η₁, hη₁, h1re, h1', h1 _ _ (.inr hy), ?_⟩
        filter_upwards [(ho.preimage continuous_snd).mem_nhds hy] with r hr
        exact ite_eq_left_iff.2 fun _ => (h3 r.1 r.2 hr).symm
      · push Not at hy
        rcases lt_abs.1 (not_le.1 fun h4 => hq ⟨h4, hy⟩) with h4 | h4
        · exact ⟨η₁, hη₁, h1re, h1', h1 _ _ (.inl (by simpa)), hpos h4⟩
        · exact ⟨η₂, hη₂, h2re, h2', h2 _ _ (.inl (by simpa)), hneg (lt_neg_of_lt_neg h4)⟩
    have hd := hφ.isDiffAt q
    refine ⟨(hφ.isSmoothAt q).congr_of_eventuallyEq hηφ, (congrArg _ hηφ.eq_of_nhds).trans (hφ0 q),
      PiLp.ext fun i => ?_⟩
    rw [covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq hηφ, hηφ.eq_of_nhds]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show liftForm (B q.2) 0 = 0 from rfl, Ring.lie_def 0, zero_mul, mul_zero, sub_zero,
        add_zero]
      exact (MetricBundle.hasDerivAt_cylinder hd).unique (hφ' q)
    · exact (congrArg (· + _) (MetricBundle.cylinder_deriv_succ hd i)).trans (congrArg (· i) hφq)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, hC⟩ := hB.exists_hasGap fun φ hφ h => hirr φ hφ.isSmooth hφ.re_eq_zero h
  have hs {φ : ℝ × Y → ℍ[ℝ]} (hφ : F.cylinder.IsSmooth φ) (hφ0 : ∀ q, (φ q).re = 0) {t : ℝ}
      (hφt : ∀ y, F.covForm B (fun y => φ (t, y)) y = timeSlice a t y) :
      ∫⁻ y, ‖φ (t, y)‖ₑ ^ 2 ∂T.volume ≤ C ^ 2 * ∫⁻ y, ‖a (t, y)‖ₑ ^ 2 ∂T.volume := by
    rw [← eLpNorm_two_sq, ← eLpNorm_two_sq, ← mul_pow]
    refine pow_le_pow_left' ((hC _ ⟨hφ.slice t, .of_compactSpace _, fun _ => hφ0 _⟩).trans
      (mul_le_mul_right (eLpNorm_mono fun y => ?_) _)) 2
    exact (congrArg norm (hφt y)).trans_le (norm_tailForm_le (a (t, y)))
  have hS : MeasurableSet {q : ℝ × Y | b < |q.1|} :=
    (isOpen_lt continuous_const continuous_fst.abs).measurableSet
  have hm : StronglyMeasurable η := .ite (isOpen_lt continuous_const continuous_fst).measurableSet
    hη₁.stronglyMeasurable hη₂.stronglyMeasurable
  have hfin : (C : ENNReal) ^ 2 * eLpNorm a 2 T.cylinder.volume ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (ENNReal.pow_lt_top ha'.2)
  refine ⟨(hm.indicator hS).aestronglyMeasurable, ((ENNReal.pow_lt_top_iff (n := 2)).1
    (lt_of_le_of_lt ?_ hfin)).resolve_right two_ne_zero⟩
  have ha'' := ha'.1.enorm.pow_const 2
  rw [eLpNorm_two_sq, eLpNorm_two_sq]
  rw [T.volume_cylinder] at ha'' ⊢
  rw [lintegral_prod _ ha'', lintegral_prod _ ((hm.indicator hS).enorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul'' _ ha''.lintegral_prod_right']
  refine lintegral_mono fun t => ?_
  by_cases ht : b < |t|
  · simp only [fun y => indicator_of_mem (show (t, y) ∈ {q : ℝ × Y | b < |q.1|} from ht) η]
    rcases lt_abs.1 ht with h5 | h5
    · simp only [fun y => (hpos (q := (t, y)) h5).eq_of_nhds]
      exact hs hη₁ h1re fun y => h1 t y (.inl (by simpa))
    · simp only [fun y => (hneg (q := (t, y)) (lt_neg_of_lt_neg h5)).eq_of_nhds]
      exact hs hη₂ h2re fun y => h2 t y (.inl (by simpa))
  · simp [fun y => indicator_of_notMem (show (t, y) ∉ {q : ℝ × Y | b < |q.1|} from ht) η]

end FurtherProofs.InstantonKnot
