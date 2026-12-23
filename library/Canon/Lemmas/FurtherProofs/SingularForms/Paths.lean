/-
Paths of singular forms as sections over the cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Orders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Path
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.SingularForms.OfSection
import Canon.Lemmas.FurtherProofs.SingularForms.PathReading

/-!
# Paths of singular forms

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The smooth
paths of pairs on the complement of the link and an arc whose derivatives are bounded by a weight of
the time are the smooth sections over the cylinder over this orbifold with this property.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isSmooth_cylinder_of_cover`: sections over the cover.
* `FurtherProofs.Orbifold.IsSphere.isSmooth_cylinder_toSection`: paths as sections.
* `FurtherProofs.Orbifold.IsSphere.contDiffOn_ofSection`,
  `FurtherProofs.Orbifold.IsSphere.exists_pairNorm_ofSection_le`: sections as paths.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open SingularInstanton Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : ℝ × N → V}

/-- Iterated derivatives in the direction of the line are derivatives in time. -/
private theorem iterate_deriv_zero_apply (hf : F.cylinder.IsSmooth f) (j : ℕ) (p : ℝ × N) :
    (F.cylinder.deriv 0)^[j] f p = iteratedDeriv j (fun t => f (t, p.2)) p.1 := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', cylinder_deriv_zero ((hf.iterate_deriv_zero j).isDiffAt p),
      iteratedDeriv_succ]
    exact congrArg (fun g : ℝ → V => _root_.deriv g p.1) (funext fun t => ih (t, p.2))

/-- The covariant derivatives of the derivatives in the direction of the line. -/
private theorem orderSize_iterate_deriv_zero_le [BoundarylessManifold I N]
    (hf : F.cylinder.IsSmooth f) (m j : ℕ) (p : ℝ × N) :
    F.cylinder.orderSize m ((F.cylinder.deriv 0)^[j] f) p ≤ F.cylinder.orderSize (m + j) f p := by
  induction j generalizing m with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine (F.orderSize_deriv_zero_le m (hf.iterate_deriv_zero j) p).trans
      ((ih (m + 1)).trans_eq ?_)
    rw [add_right_comm, add_assoc]

/-- The iterates of an operator of first order on the derivatives in the direction of the line. -/
theorem exists_iterate_symbolOperator_slice_le [BoundarylessManifold I N] {γ : Fin n → V →L[ℝ] V}
    (h : IsParallelSymbol F F γ) (j l : ℕ) : ∃ C : ℝ≥0, ∀ f : ℝ × N → V, F.cylinder.IsSmooth f →
      ∀ t x, ‖(F.symbolOperator γ)^[l] (fun y => iteratedDeriv j (fun s => f (s, y)) t) x‖ₑ ≤
        C * F.cylinder.orderSize (l + j) f (t, x) := by
  obtain ⟨C, hC⟩ := exists_iterate_symbolOperator_le γ h l
  refine ⟨C, fun f hf t x => ?_⟩
  have h1 := hf.iterate_deriv_zero j
  simp only [← iterate_deriv_zero_apply hf j (t, _)]
  exact (hC _ (h1.slice t) x).trans (mul_le_mul' le_rfl ((F.orderSize_slice_le l h1 t x).trans
    (orderSize_iterate_deriv_zero_le hf l j (t, x))))

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace
open FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : Orbifold.MetricFrame I X 3} {F : Orbifold.QuaternionBundle T}
  {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]} {x : X}
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

/-- A path of pairs which extends to a smooth section over the cylinder over the cover is the lift
of a smooth section over the cylinder over the orbifold. -/
theorem isSmooth_cylinder_of_cover (h : IsSphere V G A₀ R F r) {u : PairPath}
    {v : ℝ × Cover I X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hv : (F.onCover.prod F.onCover.forms).cylinder.IsSmooth v)
    (hvu : ∀ t, ∀ y ∉ ((r ∘ proj : Cover I X → _) ⁻¹' V)ᶜ,
      v (t, y) = readPair R (r ∘ proj) (u t) y) :
    (F.prod F.forms).cylinder.IsSmooth (fun p : ℝ × X => toSection V R r F (u p.1) p.2) ∧
      (fun p : ℝ × X => toSection V R r F (u p.1) p.2) ∘
        (proj : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) → ℝ × X) = v := by
  have h3 (t : ℝ) : toSection V R r F (u t) ∘ proj = fun y : Cover I X => v (t, y) := by
    obtain ⟨f, hf, hfv⟩ := Orbifold.MetricBundle.exists_isSmooth_of_dense (F := F.prod F.forms)
      h.isThin.dense_compl (hv.slice t) fun y hy z hz => by
        rw [hvu t y hy, hvu t z (by rwa [mem_compl_iff, mem_preimage, Function.comp_apply, ← hz])]
        exact congrArg (readPair R r (u t)) hz
    rw [h.toSection_eq hf fun x hx => ?_, hfv]
    rw [← proj_lift (I := I) x] at hx ⊢
    exact (congrFun hfv (lift x)).trans (hvu t (lift x) (not_not.2 hx))
  have h4 : (fun p : ℝ × X => toSection V R r F (u p.1) p.2) ∘
      (proj : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) → ℝ × X) = v :=
    funext fun p => congrFun (h3 p.1) p.2
  refine ⟨?_, h4⟩
  rw [← h4] at hv
  exact hv

section Iterate

variable {u : PairPath}
  (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V})
  (h2 : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
    {p | ‖p.2‖⁻¹ • p.2 ∈ V})
include h1 h2

/-- The iterates on the derivatives in time of a path. -/
private theorem norm_iterate_path (h : IsSphere V G A₀ R F r) (j l : ℕ) (t : ℝ) {y : Cover I X}
    (hy : r (proj y) ∈ V) :
    ‖((F.onCover.prod F.onCover.forms).symbolOperator (hessianSymbol ℍ[ℝ]))^[l]
      (fun y => iteratedDeriv j (fun s => readPair R (r ∘ proj) (u s) y) t) y‖ =
        pairNorm G ((extendedHessian G A₀)^[l] (timeDeriv^[j] u t)) (r (proj y)) := by
  have hR := h.isReading
  have hu := IsReading.contDiffOn_iterate_timeDeriv h1 h2 hR j
  have h3 : (fun y => iteratedDeriv j (fun s => readPair R (r ∘ proj) (u s) y) t) =ᶠ[𝓝 y]
      readPair R (r ∘ proj) (timeDeriv^[j] u t) := by
    filter_upwards [h.isThin.isClosed.isOpen_compl.mem_nhds (not_not.2 hy)] with z hz using
      IsReading.iteratedDeriv_readPair h1 h2 hR (not_not.1 hz) j t
  have h4 : SmoothOn (timeDeriv^[j] u t).1 V :=
    hu.1.comp (contDiff_prodMk_right t).contDiffOn fun x hx => hx
  have h5 (a) : SmoothOn ((timeDeriv^[j] u t).2 a) V :=
    (hu.2 a).comp (contDiff_prodMk_right t).contDiffOn fun x hx => hx
  rw [(InstantonKnot.MetricBundle.iterate_symbolOperator_congr h3 l).eq_of_nhds,
    hR.iterate_symbolOperator_readPair h.smoothOn h4 h5 l hy, hR.norm_readPair _ hy]
  rfl

variable [CompactSpace (Cover I X)]

/-- **Smooth paths with bounded derivatives** are smooth sections over the cylinder. -/
theorem isSmooth_cylinder_toSection (h : IsSphere V G A₀ R F r) {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hwb : ∀ K, ∃ C, ∀ t ∈ Icc (-K) K, w t ≤ C)
    (hb : ∀ j l : ℕ, ∃ C : ℝ, ∀ t, ∀ q ∈ V,
      pairNorm G ((extendedHessian G A₀)^[l] (timeDeriv^[j] u t)) q ≤ C * w t) :
    (F.prod F.forms).cylinder.IsSmooth (fun p : ℝ × X => toSection V R r F (u p.1) p.2) ∧
      ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, (F.prod F.forms).cylinder.orderSize m
        (fun p : ℝ × X => toSection V R r F (u p.1) p.2) p ≤ C * ENNReal.ofReal (w p.1) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨v, hv, hvu, hvb⟩ := h.isThin.exists_isSmooth_cylinder_of_iterate
    (isParallelSymbol_hessianSymbol F.onCover.toMetricBundle) inner_hessianMap hessianMap_hessianMap
    hw hwb (u := fun t y => readPair R (r ∘ proj) (u t) y)
    (fun t y hy => IsReading.isSmoothAt_readPair_path h1 h2 h.isReading t (not_not.1 hy))
    (fun j l => (hb j l).imp fun C hC t y hy =>
      (norm_iterate_path h1 h2 h j l t (not_not.1 hy)).trans_le (hC t _ (not_not.1 hy)))
  obtain ⟨h3, h4⟩ := h.isSmooth_cylinder_of_cover hv hvu
  refine ⟨h3, fun m => (hvb m).imp fun C hC p => ?_⟩
  rw [h3.orderSize_eq, h4]
  exact hC _

end Iterate

variable (h : IsSphere V G A₀ R F r) {v : ℝ → X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
  (hv : (F.prod F.forms).cylinder.IsSmooth fun p : ℝ × X => v p.1 p.2)
include h hv

/-- **Smooth sections over the cylinder** are smooth paths of pairs. -/
theorem contDiffOn_ofSection :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (ofSection V R r (v p.1)).1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V} ∧ ∀ a, ContDiffOn ℝ ∞
        (fun p : ℝ × ℍ[ℝ] => (ofSection V R r (v p.1)).2 a (‖p.2‖⁻¹ • p.2))
          {p | ‖p.2‖⁻¹ • p.2 ∈ V} := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR := h.isReading
  have hV : V ⊆ range (r ∘ (proj : Cover I X → X)) := fun q hq => by
    obtain ⟨x, rfl⟩ := h.subset_range hq
    exact ⟨lift x, congrArg r (proj_lift x)⟩
  have h1 (t : ℝ) (y : Cover I X) (hy : (r ∘ proj) y ∈ V) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∞
        (fun q : ℝ × Cover I X => v q.1 (proj q.2)) (t, y) :=
    (hR.isSmoothAt_cylinder_iff hy).1 (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hv (t, y))
  have h2 (t : ℝ) (y : Cover I X) (hy : (r ∘ proj) y ∈ V) :
      ∀ᶠ q : ℝ × Cover I X in 𝓝 (t, y), r (proj q.2) ∈ V := by
    filter_upwards [continuousAt_snd.eventually
      (h.isThin.isClosed.isOpen_compl.mem_nhds (not_not.2 hy))] with q hq using not_not.1 hq
  refine ⟨hR.contDiffOn_of_contMDiffAt hV (g := fun s => (ofSection V R r (v s)).1)
    fun t y hy => ?_, fun a => hR.contDiffOn_of_contMDiffAt hV
      (g := fun s => (ofSection V R r (v s)).2 a) fun t y hy => ?_⟩
  · refine ((WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).contDiff.contMDiff.contMDiffAt
      |>.comp (t, y) (h1 t y hy)).congr_of_eventuallyEq ?_
    filter_upwards [h2 t y hy] with q hq using h.ofSection_fst hq
  · have h4 := (smoothOn_sqrt_det hR.smoothOn fun q hq => hR.det_pos hq).2.2
    have h3 (j : Fin 3) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun q : ℝ × Cover I X => (R (r (proj q.2)))⁻¹ a j • (v q.1 (proj q.2)).snd j) (t, y) :=
      ContMDiffAt.smul ((hR.contMDiffAt_comp (h4 a j) hy).comp (t, y) contMDiffAt_snd)
        (((PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) j).comp (WithLp.sndL 2 ℝ ℍ[ℝ]
          (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))).contDiff.contMDiff.contMDiffAt.comp (t, y) (h1 t y hy))
    refine (contMDiffAt_finsetSum (t := .univ) fun j _ => h3 j).congr_of_eventuallyEq ?_
    filter_upwards [h2 t y hy] with q hq using h.ofForm_apply a hq

/-- **Bounds of the covariant derivatives over the cylinder** are bounds of paths of pairs. -/
theorem exists_pairNorm_ofSection_le [CompactSpace (Cover I X)] {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, (F.prod F.forms).cylinder.orderSize m
      (fun p : ℝ × X => v p.1 p.2) p ≤ C * ENNReal.ofReal (w p.1)) (j l : ℕ) :
    ∃ C : ℝ, ∀ t, ∀ q ∈ V, pairNorm G ((extendedHessian G A₀)^[l]
      (timeDeriv^[j] (fun s => ofSection V R r (v s)) t)) q ≤ C * w t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC⟩ := hb (l + j)
  obtain ⟨D, hD⟩ := InstantonKnot.MetricBundle.exists_iterate_symbolOperator_slice_le
    (isParallelSymbol_hessianSymbol F.onCover.toMetricBundle) j l
  refine ⟨D * C, fun t q hq => ?_⟩
  obtain ⟨x, rfl⟩ := h.subset_range hq
  obtain ⟨h1, h2⟩ := h.contDiffOn_ofSection hv
  rw [← proj_lift (I := I) x] at hq ⊢
  rw [← norm_iterate_path h1 h2 h j l t hq]
  have h3 : (fun y : Cover I X => iteratedDeriv j (fun s =>
      readPair R (r ∘ proj) (ofSection V R r (v s)) y) t) =ᶠ[𝓝 (lift x)]
        fun y => iteratedDeriv j (fun s => v s (proj y)) t := by
    filter_upwards [h.isThin.isClosed.isOpen_compl.mem_nhds (not_not.2 hq)] with z hz using
      congrArg (fun g => iteratedDeriv j g t)
        (funext fun s => h.readPair_ofSection (v s) (not_not.1 hz))
  have h4 := (hD _ hv t (lift x)).trans (mul_le_mul' le_rfl ((MetricBundle.IsSmooth.orderSize_proj
    hv (l + j) (t, lift x)).symm.trans_le (hC _)))
  rw [(InstantonKnot.MetricBundle.iterate_symbolOperator_congr h3 l).eq_of_nhds]
  rw [← ofReal_norm, ← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) (hw t))).1 h4

end FurtherProofs.Orbifold.IsSphere
