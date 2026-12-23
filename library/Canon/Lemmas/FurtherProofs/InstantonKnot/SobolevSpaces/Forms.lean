/-
Linear forms on sections over a cylinder that integrate against smooth functions with compact
support.
-/
import Canon.InstantonFloer.Admissible.Orientation.SobolevSections
import Canon.Lemmas.Calculus.SecondFactor
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Affine
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WeightedSubmodule
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Forms that integrate against smooth functions

The framings of the elliptic operators over the cylinder on a closed 3-manifold use linear forms
which integrate a section against smooth functions with compact support over the charts.  These are
the integrals of linear forms in the values with smooth coefficients, so they are preserved by maps
which act linearly on the values at each point.

## Main results

* `FurtherProofs.InstantonKnot.Official.testForms_eq_span`: linear forms in the values.
* `FurtherProofs.InstantonKnot.Official.isLinearMap_testForms`: the forms are linear on the
  sections of the orientation operators.
* `FurtherProofs.InstantonKnot.Official.eq_zero_of_testForms`: the forms separate these sections.
* `FurtherProofs.InstantonKnot.Official.ActsOnValues.comp_mem_testForms`: the forms after maps of
  the values.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Module InstantonWeb GaugeAnalysis InstantonFloer.Admissible

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

section TestMaps

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set E} {φ : E → V →L[ℝ] ℝ}

/-- The linear forms `φ` depend smoothly on a point, and they have compact support in `s`. -/
structure IsTestMap (s : Set E) (φ : E → V →L[ℝ] ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  hasCompactSupport : HasCompactSupport φ
  tsupport_subset : tsupport φ ⊆ s

namespace IsTestMap

/-- The values on a continuous function are integrable. -/
theorem integrable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (h : IsTestMap s φ) (hs : IsOpen s) {f : E → V} (hf : ContinuousOn f s) :
    Integrable (fun p => φ p (f p)) μ := by
  have h0 : Function.support (fun p => φ p (f p)) ⊆ Function.support φ :=
    fun p hp h => hp (by simp [h])
  exact ((h.contDiff.continuous.continuousOn.clm_apply hf).continuous_of_tsupport_subset hs
    ((closure_mono h0).trans h.tsupport_subset)).integrable_of_hasCompactSupport
      (h.hasCompactSupport.mono h0)

theorem comp_add_right (h : IsTestMap s φ) {v : E} (hv : ∀ p, p + v ∈ s → p ∈ s) :
    IsTestMap s fun p => φ (p + v) where
  contDiff := h.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport := h.hasCompactSupport.comp_homeomorph (Homeomorph.addRight v)
  tsupport_subset p hp := hv p (h.tsupport_subset
    ((continuous_id.add continuous_const).closure_preimage_subset (Function.support φ) hp))

/-- Linear forms after linear maps which depend smoothly on the point. -/
theorem comp {φ : E → W →L[ℝ] ℝ} (h : IsTestMap s φ) (hs : IsOpen s) {T : E → V →L[ℝ] W}
    (hT : ContDiffOn ℝ ∞ T s) : IsTestMap s fun p => (φ p).comp (T p) := by
  have h0 : Function.support (fun p => (φ p).comp (T p)) ⊆ Function.support φ :=
    fun p hp h => hp (by simp [h])
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, h.hasCompactSupport.mono h0,
    (closure_mono h0).trans h.tsupport_subset⟩
  by_cases hp : p ∈ tsupport φ
  · exact h.contDiff.contDiffAt.clm_comp (hT.contDiffAt (hs.mem_nhds (h.tsupport_subset hp)))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hp).mono fun q hq => by simp [hq])

/-- Functions with values in a space which is isomorphic to that of its linear forms. -/
theorem iff_exists (e : V ≃L[ℝ] (V →L[ℝ] ℝ)) {p : (E → V →L[ℝ] ℝ) → Prop} :
    (∃ φ, IsTestMap s φ ∧ p φ) ↔ ∃ η : E → V, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ s ∧ p fun x => e (η x) := by
  constructor
  · rintro ⟨φ, h, hp⟩
    exact ⟨fun x => e.symm (φ x), e.symm.contDiff.comp h.contDiff,
      h.hasCompactSupport.comp_left e.symm.map_zero,
      (closure_mono (Function.support_comp_subset e.symm.map_zero φ)).trans h.tsupport_subset,
      by simpa only [e.apply_symm_apply] using hp⟩
  · rintro ⟨η, h1, h2, h3, hp⟩
    exact ⟨_, ⟨e.contDiff.comp h1, h2.comp_left e.map_zero,
      (closure_mono (Function.support_comp_subset e.map_zero η)).trans h3⟩, hp⟩

end IsTestMap

/-- A continuous function that integrates to zero against smooth functions is zero. -/
theorem eqOn_zero_of_integral [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [CompleteSpace V]
    (hs : IsOpen s) {f : E → V} (hf : ContinuousOn f s)
    (h : ∀ φ : E → V →L[ℝ] ℝ, IsTestMap s φ → ∫ p, φ p (f p) ∂μ = 0) : EqOn f 0 s := by
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ((ae_restrict_iff' hs.measurableSet).2
    (hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hs.measurableSet)
      fun η h1 h2 h3 => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ψ => ?_))
        hs hf continuousOn_const
  have h4 : Function.support (fun p => η p • f p) ⊆ Function.support η :=
    Function.support_smul_subset_left η f
  have h5 : Continuous fun p => η p • f p :=
    (h1.continuous.continuousOn.smul hf).continuous_of_tsupport_subset hs
      ((closure_mono h4).trans h3)
  rw [← ψ.integral_comp_comm (h5.integrable_of_hasCompactSupport (h2.mono h4))]
  exact (integral_congr_ae (.of_forall fun p => map_smul ψ (η p) (f p))).trans
    (h (fun p => η p • ψ) ⟨h1.smul contDiff_const, h2.smul_right,
      (tsupport_smul_subset_left η _).trans h3⟩)

end TestMaps

/-- Linear forms in a pair of endomorphisms are inner products. -/
private theorem exists_innerEnd_pair : ∃ e : (End3 × (Fin 3 → End3)) ≃L[ℝ]
    (End3 × (Fin 3 → End3) →L[ℝ] ℝ),
      ∀ a v, e a v = innerEnd v.1 a.1 + ∑ μ, innerEnd (v.2 μ) (a.2 μ) := by
  let b : (End3 × (Fin 3 → End3)) →ₗ[ℝ] (End3 × (Fin 3 → End3)) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a v => innerEnd v.1 a.1 + ∑ μ, innerEnd (v.2 μ) (a.2 μ))
    (fun a b v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, innerEnd_comm v.1,
        innerEnd_comm (v.2 _), innerEnd_add_left, Finset.sum_add_distrib]
      ring)
    (fun c a v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, innerEnd_smul_right, Finset.mul_sum,
        mul_add, smul_eq_mul])
    (fun a v w => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, innerEnd_add_left,
        Finset.sum_add_distrib]
      ring)
    fun c a v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, innerEnd_smul_left, Finset.mul_sum,
        mul_add, smul_eq_mul]
  have hb : Function.Injective b := (injective_iff_map_eq_zero b).2 fun a ha => by
    have h : innerEnd a.1 a.1 + ∑ μ, innerEnd (a.2 μ) (a.2 μ) = 0 := DFunLike.congr_fun ha a
    have h' := (add_eq_zero_iff_of_nonneg (innerEnd_self_nonneg _)
      (Finset.sum_nonneg fun μ _ => innerEnd_self_nonneg (a.2 μ))).1 h
    exact Prod.ext (innerEnd_self_eq_zero h'.1) (funext fun μ => innerEnd_self_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun μ _ => innerEnd_self_nonneg (a.2 μ)).1 h'.2 μ
        (Finset.mem_univ μ)))
  exact ⟨((b.linearEquivOfInjective hb Subspace.dual_finrank_eq.symm).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv, fun a v => rfl⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {g : BifoldMetric A} {q : FramePairPath A → ℝ} {u v : FramePairPath A}

/-- **The forms** integrate linear forms in the values with smooth coefficients. -/
theorem testForms_eq_span : testForms A = Submodule.span ℝ {q | ∃ (i : A.Index) (φ : _),
    IsTestMap (V := End3 × (Fin 3 → End3)) (univ ×ˢ A.domain i) φ ∧
      q = fun u => ∫ p, φ p (valueAt u i p)} := by
  obtain ⟨e, he⟩ := exists_innerEnd_pair
  refine congrArg _ (ext fun q => exists_congr fun i => ?_)
  rw [IsTestMap.iff_exists e]
  simp only [he]

/-- Properties of the forms are proved for the integrals over one chart. -/
theorem testForms_induction {p : (FramePairPath A → ℝ) → Prop}
    (mem : ∀ (i : A.Index) (φ : _), IsTestMap (V := End3 × (Fin 3 → End3)) (univ ×ˢ A.domain i) φ →
      p fun u => ∫ x, φ x (valueAt u i x))
    (zero : p 0) (add : ∀ q r, p q → p r → p (q + r)) (smul : ∀ (c : ℝ) q, p q → p (c • q))
    (hq : q ∈ testForms A) : p q := by
  rw [testForms_eq_span] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, φ, h, rfl⟩ := hq
    exact mem i φ h
  | zero => exact zero
  | add q r _ _ hq hr => exact add q r hq hr
  | smul c q _ hq => exact smul c q hq

/-- The values of a section of the orientation operators are smooth in each chart. -/
theorem contDiffOn_valueAt (hu : u ∈ weightedSections P) (i : A.Index) :
    ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i) :=
  (hu.2.1 i).1.prodMk (contDiffOn_pi.2 (hu.2.1 i).2)

/-- The forms are linear on the sections of the orientation operators. -/
theorem isLinearMap_testForms (hq : q ∈ testForms A) :
    IsLinearMap ℝ fun u : weightedSubmodule (P := P) => q u := by
  refine testForms_induction (p := fun q => IsLinearMap ℝ fun u : weightedSubmodule (P := P) => q u)
    (fun i φ h => ⟨fun u v => ?_, fun c u => ?_⟩)
    ⟨fun _ _ => (add_zero _).symm, fun c _ => (smul_zero c).symm⟩
    (fun q r hq hr => ⟨fun u v => ?_, fun c u => ?_⟩)
    (fun c q hq => ⟨fun u v => ?_, fun d u => ?_⟩) hq
  · have hi (u : weightedSubmodule (P := P)) := h.integrable (μ := volume)
      (isOpen_univ.prod (A.isOpen_domain i)) (contDiffOn_valueAt u.2 i).continuousOn
    rw [← integral_add (hi u) (hi v)]
    exact integral_congr_ae (.of_forall fun p => map_add (φ p) (valueAt u.1 i p) (valueAt v.1 i p))
  · rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun p => map_smul (φ p) c (valueAt u.1 i p))
  · exact (congrArg₂ (· + ·) (hq.map_add u v) (hr.map_add u v)).trans (add_add_add_comm _ _ _ _)
  · exact (congrArg₂ (· + ·) (hq.map_smul c u) (hr.map_smul c u)).trans (smul_add _ _ _).symm
  · exact (congrArg (c • ·) (hq.map_add u v)).trans (smul_add _ _ _)
  · exact (congrArg (c • ·) (hq.map_smul d u)).trans (smul_comm _ _ _)

/-- The forms separate the sections of the orientation operators. -/
theorem eq_zero_of_testForms (hu : u ∈ weightedSections P) (h : ∀ q ∈ testForms A, q u = 0) :
    u = 0 := by
  have key (i : A.Index) : EqOn (valueAt u i) 0 (univ ×ˢ A.domain i) :=
    eqOn_zero_of_integral (μ := volume) (isOpen_univ.prod (A.isOpen_domain i))
      (contDiffOn_valueAt hu i).continuousOn fun φ hφ => h (fun u => ∫ p, φ p (valueAt u i p)) <| by
        rw [testForms_eq_span]
        exact Submodule.subset_span ⟨i, φ, hφ, rfl⟩
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => ?_)
  · by_cases hx : x ∈ A.domain i
    · exact congrArg Prod.fst (key i (mk_mem_prod (mem_univ t) hx))
    · exact (hu.1 t).1.2.1 i x hx
  · by_cases hx : x ∈ A.domain i
    · exact congrArg Prod.snd (key i (mk_mem_prod (mem_univ t) hx))
    · exact (hu.1 t).2.2.1 i x hx

/-- The forms do not see null sets. -/
theorem testForms_congr (hq : q ∈ testForms A) (h : u - v ∈ nullPaths A) : q u = q v := by
  refine testForms_induction (p := fun q => q u = q v) (fun i φ _ => integral_congr_ae ?_) rfl
    (fun q r hq hr => congrArg₂ (· + ·) hq hr) (fun c q hq => congrArg (c • ·) hq) hq
  filter_upwards [h i] with p hp
  exact congrArg (φ p) (sub_eq_zero.1 hp)

theorem comp_shift_mem_testForms (hq : q ∈ testForms A) (r : ℝ) :
    (fun u => q (shift r u)) ∈ testForms A := by
  refine testForms_induction (p := fun q => (fun u => q (shift r u)) ∈ testForms A)
    (fun i φ h => ?_) (zero_mem _) (fun q r hq hr => add_mem hq hr)
    (fun c q hq => Submodule.smul_mem _ c hq) hq
  rw [testForms_eq_span]
  refine Submodule.subset_span ⟨i, _, h.comp_add_right (v := (r, 0))
    fun p hp => ⟨mem_univ _, by simpa using hp.2⟩, funext fun u => ?_⟩
  have : (volume : Measure (ℝ × Coord 3)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine (integral_add_right_eq_self (fun p => φ p (valueAt (shift r u) i p))
    ((r, 0) : ℝ × Coord 3)).symm.trans ?_
  simp [valueAt, shift]

/-- The linear maps `T` depend smoothly on the time and on the point of `U`, with derivatives that
are bounded for all times. -/
structure AreBoundedMaps {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (U : Set (Coord 3)) (T : ℝ × Coord 3 → V →L[ℝ] W) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ T (univ ×ˢ U)
  exists_norm_le {C : Set (Coord 3)} (hC : IsCompact C) (hCU : C ⊆ U) (j : ℕ) :
    ∃ c : ℝ, ∀ p ∈ (univ : Set ℝ) ×ˢ C, ‖iteratedFDeriv ℝ j T p‖ ≤ c

namespace AreBoundedMaps

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set (Coord 3)}

/-- Maps which do not depend on the time. -/
theorem of_coord [FiniteDimensional ℝ V] (hU : IsOpen U) {T : Coord 3 → V →ₗ[ℝ] W}
    (hT : ∀ v, ContDiffOn ℝ ∞ (fun x => T x v) U) :
    AreBoundedMaps U fun p => (T p.2).toContinuousLinearMap := by
  have h : ContDiffOn ℝ ∞ (fun x => (T x).toContinuousLinearMap) U := contDiffOn_clm_apply.2 hT
  exact ⟨h.comp contDiffOn_snd fun _ hp => hp.2,
    fun hC hCU => hC.exists_norm_iteratedFDeriv_comp_snd_le hU hCU h⟩

end AreBoundedMaps

/-- The contraction of pairs with a vector, and the star of their product with a covector. -/
private def starMap {V : Type*} [AddCommGroup V] [Module ℝ V] (t f : Fin 3 → ℝ) (s : ℝ)
    (G : Fin 3 → Fin 3 → ℝ) : V × (Fin 3 → V) →ₗ[ℝ] V × (Fin 3 → V) where
  toFun v := (-∑ μ, t μ • v.2 μ, fun μ => f μ • v.1 +
    s • ∑ d, G μ d • (f (d + 1) • v.2 (d + 2) - f (d + 2) • v.2 (d + 1)))
  map_add' v w := by
    refine Prod.ext ?_ (funext fun μ => ?_) <;> simp [Fin.sum_univ_three] <;> module
  map_smul' c v := by
    refine Prod.ext ?_ (funext fun μ => ?_) <;> simp [Fin.sum_univ_three] <;> module

private theorem contDiffOn_starMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (Coord 3)} {t f : Coord 3 → Fin 3 → ℝ} {s : Coord 3 → ℝ}
    {G : Coord 3 → Fin 3 → Fin 3 → ℝ} (ht : ∀ μ, ContDiffOn ℝ ∞ (fun x => t x μ) U)
    (hf : ∀ μ, ContDiffOn ℝ ∞ (fun x => f x μ) U) (hs : ContDiffOn ℝ ∞ s U)
    (hG : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => G x μ ν) U) (v : V × (Fin 3 → V)) :
    ContDiffOn ℝ ∞ (fun x => starMap (t x) (f x) (s x) (G x) v) U :=
  (ContDiffOn.sum fun μ _ => (ht μ).smul contDiffOn_const).neg.prodMk
    (contDiffOn_pi.2 fun μ => ((hf μ).smul contDiffOn_const).add
      (hs.smul (ContDiffOn.sum fun d _ => (hG μ d).smul
        (((hf _).smul contDiffOn_const).sub ((hf _).smul contDiffOn_const)))))

/-- The map `F` of paths of pairs acts on the values at each time and each point of each chart by a
linear map which depends smoothly on them, with derivatives that are bounded for all times. -/
def ActsOnValues (F : FramePairPath A → FramePairPath A) : Prop :=
  ∃ T : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3),
    (∀ i, AreBoundedMaps (A.domain i) (T i)) ∧ ∀ u i p, valueAt (F u) i p = T i p (valueAt u i p)

theorem ActsOnValues.contDiffOn {F : FramePairPath A → FramePairPath A} (hF : ActsOnValues F)
    {i : A.Index} (hu : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i)) :
    ContDiffOn ℝ ∞ (valueAt (F u) i) (univ ×ˢ A.domain i) := by
  obtain ⟨T, hT, hF⟩ := hF
  exact ((hT i).contDiffOn.clm_apply hu).congr fun p _ => hF u i p

theorem ActsOnValues.apply_eq_zero {F : FramePairPath A → FramePairPath A} (hF : ActsOnValues F)
    {t : ℝ} (hu : u t = 0) : F u t = 0 := by
  obtain ⟨T, -, hF⟩ := hF
  have h (i : A.Index) (x : Coord 3) : valueAt (F u) i (t, x) = 0 := by
    rw [hF, valueAt, hu]
    exact map_zero (T i (t, x))
  exact Prod.ext (funext fun i => funext fun x => congrArg Prod.fst (h i x))
    (funext fun i => funext fun x => congrArg Prod.snd (h i x))

/-- **The forms after a map** which acts linearly on the values. -/
theorem ActsOnValues.comp_mem_testForms {F : FramePairPath A → FramePairPath A}
    (hF : ActsOnValues F) (hq : q ∈ testForms A) : (fun u => q (F u)) ∈ testForms A := by
  obtain ⟨T, hT, hF⟩ := hF
  refine testForms_induction (p := fun q => (fun u => q (F u)) ∈ testForms A)
    (fun i φ h => ?_) (zero_mem _) (fun q r hq hr => add_mem hq hr)
    (fun c q hq => Submodule.smul_mem _ c hq) hq
  rw [testForms_eq_span]
  exact Submodule.subset_span ⟨i, _, h.comp (isOpen_univ.prod (A.isOpen_domain i))
    (hT i).contDiffOn, funext fun u =>
      integral_congr_ae (.of_forall fun p => congrArg (φ p) (hF u i p))⟩

/-- Rotations of the frames act on the values. -/
theorem actsOnValues_conjugate {τ : FrameZeroForm A}
    (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i)) :
    ActsOnValues (InstantonFloer.Admissible.conjugate τ) := by
  let c (i : A.Index) (x : Coord 3) : End3 →ₗ[ℝ] End3 := ⟨⟨fun v => τ i x * v * star (τ i x),
    fun v w => by rw [mul_add, add_mul]⟩,
    fun r v => ContinuousLinearMap.ext fun z => map_smul (τ i x) r _⟩
  have hc (i : A.Index) (v : End3) : ContDiffOn ℝ ∞ (fun x => c i x v) (A.domain i) :=
    ((hτ i).clm_comp contDiffOn_const).clm_comp
      (BifoldConnection.contDiff_star.comp_contDiffOn (hτ i))
  exact ⟨_, fun i => .of_coord (A.isOpen_domain i)
    (T := fun x => (c i x).prodMap (.pi fun μ => c i x ∘ₗ .proj μ)) fun v =>
      (hc i v.1).prodMk (contDiffOn_pi.2 fun μ => hc i (v.2 μ)), fun u i p => rfl⟩

/-- The complex structure of a field acts on the values. -/
theorem actsOnValues_pairI (ξ : UnitField g) :
    ActsOnValues fun (u : FramePairPath A) t => ξ.pairI (u t) := by
  have ht (i μ) : ContDiffOn ℝ ∞ (fun x => ξ.toFun i x μ) (A.domain i) :=
    contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) μ
  have hf (i μ) : ContDiffOn ℝ ∞ (fun x => ξ.flat i x μ) (A.domain i) :=
    .sum fun ν _ => (g.contDiffOn_gram i μ ν).mul (ht i ν)
  exact ⟨_, fun i => .of_coord (A.isOpen_domain i) (T := fun x => starMap (fun μ => ξ.toFun i x μ)
    (ξ.flat i x) (Real.sqrt (g.gram i x).det)⁻¹ (g.gram i x)) <| contDiffOn_starMap (ht i) (hf i)
      ((contDiffOn_sqrt_det g i).inv fun x hx => (sqrt_det_pos g hx).ne') (g.contDiffOn_gram i),
    fun u i p => rfl⟩

theorem comp_conjugate_mem_testForms {τ : FrameZeroForm A}
    (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i)) (hq : q ∈ testForms A) :
    (fun u => q (InstantonFloer.Admissible.conjugate τ u)) ∈ testForms A :=
  (actsOnValues_conjugate hτ).comp_mem_testForms hq

theorem neg_comp_pairI_mem_testForms (ξ : UnitField g) (hq : q ∈ testForms A) :
    (fun u => -q fun t => ξ.pairI (u t)) ∈ testForms A :=
  neg_mem ((actsOnValues_pairI ξ).comp_mem_testForms hq)

end FurtherProofs.InstantonKnot.Official
