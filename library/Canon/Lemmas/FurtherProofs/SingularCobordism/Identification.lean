/-
Two manifolds over a cobordism with the same data.
-/
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Regauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularCobordism.Sections

/-!
# Manifolds over a cobordism with the same data

Over an open part of `ℝ × S³` the frames and the bundles of two manifolds are given by matrices and
a connection form.  If these agree, up to a translation of the line, then a partial diffeomorphism
over `ℝ × S³` identifies the bundles.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.isIdentification`: identifications.
* `FurtherProofs.InstantonKnot.IsCobordismReading.regauge`,
  `FurtherProofs.Orbifold.IsCobordism.regauge`: the frames and the fibres over the rest do not
  matter.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Filter SingularInstanton

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.IsCobordismReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W W' : ℝ → Set ℍ[ℝ]} {G R G' R' : Gram4} {A A' : PairPath}
  {p : M → ℝ × ℍ[ℝ]} {p' : N → ℝ × ℍ[ℝ]} {e : OpenPartialHomeomorph N M} {a : ℝ}

/-- Tangent vectors of `ℝ × S³` have unique components. -/
private theorem eq_of_frame_eq {q : ℍ[ℝ]} (hq : ‖q‖ = 1) {v w : Fin 4 → ℝ}
    (h : (v 0, ∑ a : Fin 3, v a.succ • (q * imUnit a)) =
      (w 0, ∑ a : Fin 3, w a.succ • (q * imUnit a))) : v = w := by
  funext μ
  refine Fin.cases (congrArg Prod.fst h) (fun a => ?_) μ
  rw [← inner_sum_smul_mul_imUnit hq (fun a => v a.succ) a,
    ← inner_sum_smul_mul_imUnit hq (fun a => w a.succ) a]
  exact congrArg (inner ℝ · (q * imUnit a)) (congrArg Prod.snd h)

/-- Combinations of tangent vectors of `ℝ × S³`. -/
private theorem sum_smul_frame (B R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (q : ℍ[ℝ]) :
    ∑ ν, B μ ν • ((R ν 0, ∑ a : Fin 3, R ν a.succ • (q * imUnit a)) : ℝ × ℍ[ℝ]) =
      ((B * R) μ 0, ∑ a : Fin 3, (B * R) μ a.succ • (q * imUnit a)) := by
  refine Prod.ext (by simp [Prod.fst_sum, Matrix.mul_apply]) ?_
  simp only [Prod.snd_sum, Prod.smul_snd, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- The derivative of a map over the translation of the line by `a`, in the frames. -/
theorem derivMatrix_mul_eq (h : IsCobordismReading W G A R F p)
    (h' : IsCobordismReading W' G' A' R' F' p') {f : N → M} {z : N}
    (hf : MDifferentiableAt I' I f z)
    (hp : ∀ᶠ y in 𝓝 z, p (f y) = (a + (p' y).1, (p' y).2)) (hW : (p (f z)).2 ∈ W (p (f z)).1)
    (hW' : (p' z).2 ∈ W' (p' z).1) :
    T'.derivMatrix T f z * R (p (f z)).1 (p (f z)).2 = R' (p' z).1 (p' z).2 := by
  have hpz : (p (f z)).2 = (p' z).2 := by rw [hp.self_of_nhds]
  have h0 (v : TangentSpace I' z) : mfderiv I' 𝓘(ℝ, ℝ × ℍ[ℝ]) p' z v =
      mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p (f z) (mfderiv I' I f z v) := by
    have h1 : p ∘ f =ᶠ[𝓝 z] fun y => (a, (0 : ℍ[ℝ])) + p' y :=
      hp.mono fun y hy => hy.trans (by ext <;> simp)
    have h2 := ((hasMFDerivAt_const (I := I') (a, (0 : ℍ[ℝ])) z).add
      (h'.contMDiff.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt).mfderiv
    have h3 := mfderiv_comp_apply z (h.contMDiff.mdifferentiable (by simp) (f z)) hf v
    rw [← h3, h1.mfderiv_eq]
    exact congrArg (fun L : TangentSpace I' z →L[ℝ] ℝ × ℍ[ℝ] => L v) (h2.trans (zero_add _)).symm
  refine funext fun ν => eq_of_frame_eq (h'.norm_eq_one z) (Eq.symm ?_)
  refine (h'.mfderiv_frame ν hW').symm.trans ?_
  rw [h0, T'.mfderiv_frame_eq_sum T f z ν, map_sum]
  simp only [map_smul, h.mfderiv_frame _ hW]
  simp only [hpz]
  exact sum_smul_frame _ _ _ _

/-- **Readings of the same data** are identified: the partial diffeomorphism `e` lies over the
translation of the line by `a`, and there the matrices and the connection forms agree. -/
theorem isIdentification (h : IsCobordismReading W G A R F p)
    (h' : IsCobordismReading W' G' A' R' F' p') (he : ContMDiffOn I' I ∞ e e.source)
    (he' : ContMDiffOn I I' ∞ e.symm e.target)
    (hp : ∀ z ∈ e.source, p (e z) = (a + (p' z).1, (p' z).2))
    (hW : ∀ z ∈ e.source, (p (e z)).2 ∈ W (p (e z)).1)
    (hW' : ∀ z ∈ e.source, (p' z).2 ∈ W' (p' z).1)
    (hR : ∀ z ∈ e.source, R (p (e z)).1 (p (e z)).2 = R' (p' z).1 (p' z).2)
    (hA : ∀ z ∈ e.source, ∀ μ, component A μ (p (e z)).1 (p (e z)).2 =
      component A' μ (p' z).1 (p' z).2) :
    F'.toMetricBundle.IsIdentification F.toMetricBundle e := by
  have hframe (μ : Fin 4) (z : N) (hz : z ∈ e.source) :
      mfderiv I' I e z (T'.frame μ z) = T.frame μ (e z) := by
    have h1 := h.derivMatrix_mul_eq h'
      ((he.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
      (by filter_upwards [e.open_source.mem_nhds hz] with y hy using hp y hy) (hW z hz) (hW' z hz)
    have h2 : T'.derivMatrix T e z = 1 := by
      have h3 : IsUnit (R' (p' z).1 (p' z).2) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (h'.det_pos (hW' z hz)).ne'.isUnit
      rw [hR z hz] at h1
      exact h3.mul_right_cancel (h1.trans (one_mul _).symm)
    rw [T'.mfderiv_frame_eq_sum T e z μ, h2]
    simp [Matrix.one_apply]
  refine MetricBundle.isIdentification_of_forall ⟨he, he', hframe⟩ fun φ x hx hφ => ?_
  obtain ⟨k, hk, h1⟩ := h.exists_gauge (hW x hx)
  obtain ⟨l, hl, h2⟩ := h'.exists_gauge (hW' x hx)
  have h3 : F'.read l (φ ∘ e) =ᶠ[𝓝 x] φ ∘ e := by
    filter_upwards [(T'.isOpen_source l).mem_nhds hl] with z hz using (h2 z hz).2.2.1 _
  have h4 : F.read k φ =ᶠ[𝓝 (e x)] φ := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h5 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ φ (e x) :=
    ((MetricBundle.isSmoothAt_iff hk).1 hφ).congr_of_eventuallyEq h4.symm
  have h6 := h5.comp x (he.contMDiffAt (e.open_source.mem_nhds hx))
  have h7 : F'.IsSmoothAt (φ ∘ e) x :=
    (MetricBundle.isSmoothAt_iff hl).2 (h6.congr_of_eventuallyEq h3)
  refine ⟨h7, fun i => ?_⟩
  have h8 := MetricBundle.turn_deriv hl h7.isDiffAt i
  have h9 := MetricBundle.turn_deriv hk hφ.isDiffAt i
  rw [(h2 x hl).2.2.1, F'.form_apply, (h2 x hl).2.2.2, h3.eq_of_nhds] at h8
  rw [(h1 _ hk).2.2.1, F.form_apply, (h1 _ hk).2.2.2, h4.eq_of_nhds] at h9
  have h10 : readPath R' p' A' x i = readPath R p A (e x) i := by
    simp only [readPath, hR x hx, hA x hx]
  have h11 : Manifold.frameDeriv T'.frame i (F'.read l (φ ∘ e)) x =
      Manifold.frameDeriv T'.frame i (φ ∘ e) x :=
    congrArg (fun L : TangentSpace I' x →L[ℝ] ℍ[ℝ] => L (T'.frame i x)) h3.mfderiv_eq
  have h12 : Manifold.frameDeriv T.frame i (F.read k φ) (e x) =
      Manifold.frameDeriv T.frame i φ (e x) :=
    congrArg (fun L : TangentSpace I (e x) →L[ℝ] ℍ[ℝ] => L (T.frame i (e x))) h4.mfderiv_eq
  rw [h8, h9, h10, h11, h12, MetricFrame.IsIdentification.frameDeriv_comp (T := T) ⟨he, he', hframe⟩
    hx i (h5.mdifferentiableAt (by simp)), Function.comp_apply]

/-- Changes of the frames and of the fibres over the rest do not matter. -/
theorem regauge {S : M → Matrix (Fin 4) (Fin 4) ℝ}
    {hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ}
    {hm : ∀ μ ν, Measurable[borel M] fun y => S y μ ν} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {hU : ∀ k q, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((U y).symm q)}
    {hmul : ∀ y q q', U y (q * q') = U y q * U y q'} (h : IsCobordismReading W G A R F p)
    (h1 : ∀ y, (p y).2 ∈ W (p y).1 → S y = 1 ∧ U y = .refl ℝ ℍ[ℝ]) :
    IsCobordismReading W G A R (F.regauge hS hm U hU hmul) p where
  contMDiff := h.contMDiff
  norm_eq_one := h.norm_eq_one
  isOpen := h.isOpen
  isSmoothOver := h.isSmoothOver
  mul_mul_transpose := h.mul_mul_transpose
  det_pos := h.det_pos
  apply_zero_succ := h.apply_zero_succ
  mfderiv_frame {y} μ hy := by
    have h2 : (T.regauge S hS hm).frame μ y = T.frame μ y := by
      show ∑ ν, S y μ ν • T.frame ν y = _
      simp [(h1 y hy).1, Matrix.one_apply]
    rw [h2, h.mfderiv_frame μ hy]
  exists_gauge {y} hy := by
    obtain ⟨k, hk, h2⟩ := h.exists_gauge hy
    refine ⟨k, hk, fun z hz => ⟨(h2 z hz).1, ?_, fun q => ?_, fun μ => ?_⟩⟩
    · show T.turn k z * (S z).transpose = 1
      rw [(h2 z hz).2.1, (h1 z (h2 z hz).1).1, Matrix.transpose_one, one_mul]
    · show F.turn k z ((U z).symm q) = q
      rw [(h1 z (h2 z hz).1).2]
      exact (h2 z hz).2.2.1 q
    · rw [QuaternionBundle.potential_regauge, (h1 z (h2 z hz).1).1]
      simp [Matrix.one_apply, (h2 z hz).2.2.2]

end InstantonKnot.IsCobordismReading

namespace Orbifold

open OrbifoldSpace

/-- The frames and the fibres over the singular set do not matter. -/
theorem IsCobordism.regauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X 4} {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4}
    {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} (hF : IsCobordism W G A₀ R F r)
    {S : X → Matrix (Fin 4) (Fin 4) ℝ} {hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ}
    {hm : ∀ i l, Measurable[borel X] fun y => S y i l} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((U (proj y)).symm p)} {hmul : ∀ y p q, U y (p * q) = U y p * U y q}
    (h : ∀ y, (r y).2 ∈ W (r y).1 → S y = 1 ∧ U y = .refl ℝ ℍ[ℝ]) :
    IsCobordism W G A₀ R (F.regauge hS hm U hU hmul) r where
  isReading := hF.isReading.regauge (hmul := fun y => hmul (proj y)) fun y hy => h (proj y) hy
  injective := hF.injective
  mem_range := hF.mem_range
  isThin hK := (hF.isThin hK).regauge (hS := fun y => hS (proj y)) (hm := fun i l => by
    borelize X (Cover I X)
    exact (hm i l).comp continuous_proj.measurable)
  isSmoothOver := hF.isSmoothOver
  re_eq_zero := hF.re_eq_zero

end Orbifold

end FurtherProofs
