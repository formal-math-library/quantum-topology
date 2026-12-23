/-
The walls of the charts as faces.
-/
import Canon.Lemmas.Jacobi.Invariance.ChartStokes
import Canon.Lemmas.Jacobi.Invariance.FaceChange

/-!
# The walls of a chart as parts of faces

An integral over a wall of a chart is the sum, over the sets of vertices that can run together,
of integrals over parts of the windows of faces, if the form on the wall vanishes at infinity.

## Main results

* `Jacobi.Invariance.EdgeChart.wallTerm_eq_sum`
* `Jacobi.Invariance.Face.setIntegral_chartWindow`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)
open Compactification (BlowupSpace pole)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ} {V : Variation Γ u₀} {D : Diagram (Fin t) (Fin s)}
  {T : Finset (HalfEdge (Fin t) (Fin s))}

namespace EdgeChart

variable (K : EdgeChart V D) (hT : D.IsEdgeDirection T)

theorem wallDomain_ae_eq (j : HalfEdge (Fin t) (Fin s)) :
    (orthant {i // i ≠ j} ∩ (fun y => insertAt j 0 y) ⁻¹' K.U : Set ({i // i ≠ j} → ℝ)) =ᵐ[volume]
      (K.wallPoints j : Set ({i // i ≠ j} → ℝ)) := by
  refine ae_eq_set_inter ?_ (Eventually.of_forall fun _ => rfl)
  refine ae_eq_set.2 ⟨measure_mono_null (t := ⋃ h, {x | x h = 0}) (fun x hx => ?_) ?_, ?_⟩
  · obtain ⟨h, hh⟩ := not_forall.1 hx.2
    exact mem_iUnion.2 ⟨h, le_antisymm (not_lt.1 hh) (hx.1 h)⟩
  · refine measure_iUnion_null fun h => ?_
    exact Measure.pi_hyperplane (fun _ => volume) h 0
  · exact measure_mono_null (fun x hx => (hx.2 fun h => (hx.1 h).le).elim) measure_empty

/-- The weighted form is integrable on a wall. -/
theorem integrableOn_wall {P : BlowupSpace t s → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPO : tsupport P ⊆ K.O) (j : HalfEdge (Fin t) (Fin s)) :
    IntegrableOn (fun y => P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y))
      (orthant {i // i ≠ j} ∩ (fun y => insertAt j 0 y) ⁻¹' K.U) := by
  obtain ⟨Pc, δ, hδ, hPc, hPcc, hPcU, hbox, -, hPce⟩ := K.exists_cutoff hP hPO
  have hcont : Continuous fun x => Pc x * K.flux hT j (u₀, x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport Pc
    · exact hPc.continuous.continuousAt.mul (((K.contDiffOn_flux hT j).continuousOn.continuousAt
        (K.isOpen_nonsingular.mem_nhds (hbox ⟨Metric.mem_closedBall_self hδ.le, hx⟩))).comp
          (Continuous.prodMk continuous_const continuous_id).continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport Pc).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hins : Continuous fun y : {i // i ≠ j} → ℝ => insertAt j 0 y :=
    (continuous_insertAt j).comp (continuous_const.prodMk continuous_id)
  have hsupp : HasCompactSupport fun y : {i // i ≠ j} → ℝ =>
      Pc (insertAt j 0 y) * K.flux hT j (u₀, insertAt j 0 y) := by
    refine HasCompactSupport.intro (K := (fun x i => x i.1) '' tsupport Pc)
      (hPcc.isCompact.image (continuous_pi fun i => continuous_apply i.1)) fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, funext fun i => insertAt_of_ne j 0 y i⟩,
      zero_mul]
  have hmeas : MeasurableSet (orthant {i // i ≠ j} ∩ (fun y => insertAt j 0 y) ⁻¹' K.U) :=
    measurableSet_orthant.inter (hins.measurable K.isOpen_U.measurableSet)
  refine (((hcont.comp hins).integrable_of_hasCompactSupport hsupp).integrableOn).congr_fun
    (fun y hy => ?_) hmeas
  simp only [Function.comp_apply,
    ((hPce _ ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, hy.1⟩)).1 hy.2).eq_of_nhds]

/-- **An integral over a wall by the sets that run together.** -/
theorem wallTerm_eq_sum {P : BlowupSpace t s → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPO : tsupport P ⊆ K.O) (j : HalfEdge (Fin t) (Fin s))
    (hpole : ∀ y ∈ K.wallPoints j, (∃ v, (K.e (insertAt j 0 y)).1 (some v) = pole) →
      K.flux hT j (u₀, insertAt j 0 y) = 0) :
    (∀ A, IntegrableOn
      (fun y => P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y)) (K.stratum j A)) ∧
    K.wallTerm hT P j = ∑ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card},
      ∫ y in K.stratum j A.1,
        P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y) := by
  have hint := K.integrableOn_wall hT hP hPO j
  rw [integrableOn_congr_set_ae (K.wallDomain_ae_eq j)] at hint
  refine ⟨fun A => hint.mono_set inter_subset_left, ?_⟩
  rw [wallTerm, setIntegral_congr_set (K.wallDomain_ae_eq j),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (K.isOpen_wallPoints j).measurableSet
      (s := ⋃ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card}, K.stratum j A.1)
      (iUnion_subset fun A => inter_subset_left) fun y hy => ?_]
  · exact integral_iUnion_fintype (fun A => K.measurableSet_stratum j A.1)
      (fun A B hAB => disjoint_left.2 fun y hyA hyB =>
        hAB (Subtype.ext (K.eq_of_mem_stratum A.2 B.2 hyA hyB)))
      fun A => hint.mono_set inter_subset_left
  · rcases K.mem_stratum_or_pole hy.1 with h | ⟨A, hA, hyA⟩
    · rw [hpole y hy.1 h, mul_zero]
    · exact absurd (mem_iUnion.2 ⟨⟨A, hA⟩, hyA⟩) hy.2

end EdgeChart

namespace Face

variable (F : Face t s) (K : EdgeChart V D)

/-- **The walls of a chart in the window of a face.** -/
theorem setIntegral_chartWindow (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T)
    {ρ : Config t s → ℝ} (hρ : F.IsGauge (Γ.curve u₀) ρ) {q : (Fin s → ℝ) → ℝ}
    {qA : Config t s → ℝ} (hqA : F.HasWeight (Γ.curve u₀) q qA) {v : ℝ}
    (hv : ∀ c ∈ chartConfigs K.toCornerChart, q c.1 = v)
    {P : BlowupSpace t s → ℝ} (hP : ContDiff ℝ ∞ P) (hPO : tsupport P ⊆ K.O)
    (hpole : ∀ j, ∀ y ∈ K.wallPoints j, (∃ w, (K.e (insertAt j 0 y)).1 (some w) = pole) →
      K.flux hT j (u₀, insertAt j 0 y) = 0) :
    IntegrableOn (fun c => P (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c))
        (F.window (Γ.curve u₀) ρ) ∧
      ∫ c in F.window (Γ.curve u₀) ρ,
          P (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c) =
        ∑ j, K.ε * v * ∫ y in K.stratum j F.A,
          P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y) := by
  have hqv : ∀ c ∈ F.chartPoints K.toCornerChart, qA c = v := fun c hc => by
    obtain ⟨r, hr, hr'⟩ := ((eventually_config hc).and (hqA c hc.1)).exists
    obtain ⟨hinj, he⟩ := F.point_eq_blow Γ u₀ hr.2.1 hr.1
    exact hr'.symm.trans (hv _ ⟨hinj, (congrArg (· ∈ K.O) he).mp hr.2.2⟩)
  have hj : ∀ j, IntegrableOn (fun c => P (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c))
        (F.wallWindow K ρ j) ∧
      ∫ c in F.wallWindow K ρ j, P (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c) =
        K.ε * v * ∫ y in K.stratum j F.A,
          P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y) := fun j => by
    obtain ⟨h1, h2⟩ := setIntegral_stratum (F := F) hD hT hρ P j
      ((K.wallTerm_eq_sum hT hP hPO j (hpole j)).1 F.A)
    have hcongr : ∀ c ∈ F.wallWindow K ρ j,
        v * (P (F.point Γ u₀ (0, c)) * F.density V D hT ρ c) =
          P (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c) := fun c hc => by
      rw [hqv c hc.2.1]
      ring
    refine ⟨IntegrableOn.congr_fun (h1.const_mul v) hcongr (measurableSet_wallWindow hρ j), ?_⟩
    rw [← setIntegral_congr_fun (measurableSet_wallWindow hρ j) hcongr, integral_const_mul, h2]
    ring
  have hunion : ⋃ j, F.wallWindow K ρ j =
      F.window (Γ.curve u₀) ρ ∩ F.chartPoints K.toCornerChart := by
    ext c
    simp only [mem_iUnion, wallWindow, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨j, h⟩ => ⟨h.1, h.2.1⟩, fun h => ?_⟩
    obtain ⟨j, hj, -⟩ := exists_wall h.2
    exact ⟨j, h.1, h.2, hj⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun j => F.wallWindow K ρ j) :=
    fun i j hij => disjoint_left.2 fun c hi hj' => by
      obtain ⟨j₀, -, hpos⟩ := exists_wall hi.2.1
      have h : ∀ k, F.coordinates K.toCornerChart c k = 0 → k = j₀ := fun k hk =>
        by_contra fun hne => (hpos k hne).ne' hk
      exact hij ((h i hi.2.2).trans (h j hj'.2.2).symm)
  have hout : ∀ c ∈ F.window (Γ.curve u₀) ρ \ ⋃ j, F.wallWindow K ρ j,
      P (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c) = 0 := fun c hc => by
    have hnot : F.point Γ u₀ (0, c) ∉ tsupport P := fun h => hc.2 (by
      rw [hunion]
      exact ⟨hc.1, hc.1.1, hPO h⟩)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hW := measurableSet_window (F.isOpen_domain Γ u₀) hρ
  refine ⟨IntegrableOn.of_forall_sdiff_eq_zero (integrableOn_finite_iUnion.2 fun j => (hj j).1)
    hW hout, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := ⋃ j, F.wallWindow K ρ j) hW
      (iUnion_subset fun j => inter_subset_left) hout,
    integral_iUnion_fintype (fun j => measurableSet_wallWindow hρ j) hdisj fun j => (hj j).1]
  exact Finset.sum_congr rfl fun j _ => (hj j).2

end Face

end Jacobi.Invariance
