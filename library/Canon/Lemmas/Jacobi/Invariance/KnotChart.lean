/-
Oriented charts of the compactified configurations.
-/
import Canon.Lemmas.Jacobi.Compactification.Corner
import Canon.Lemmas.Jacobi.Invariance.Coordinates
import Canon.Lemmas.Jacobi.Invariance.CornerChart
import Canon.Lemmas.Jacobi.Invariance.Moved
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Oriented charts of the compactified configurations

The corner parametrisations with convex domains have their configurations exactly at the positive
coordinates, and the Jacobian from the configurations has one sign on each.  An integral over the
orthant in a chart is an integral over configurations.

## Main definitions

* `Jacobi.Invariance.KnotChart`

## Main results

* `Jacobi.Invariance.exists_knotChart`
* `Jacobi.Invariance.KnotChart.setIntegral_chart`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config velocity)
open Compactification (BlowupSpace IsBlowupPoint)

variable {Γ : CurveFamily} {u₀ : ℝ} {t s : ℕ}

/-- The blow-up of the configurations on a curve of the family. -/
abbrev blow (Γ : CurveFamily) (u₀ : ℝ) (c : Config t s) : BlowupSpace t s :=
  knotBlowupMap (Γ.curve u₀) c

/-- The compactified configurations on a curve of the family. -/
abbrev compactified (Γ : CurveFamily) (u₀ : ℝ) (t s : ℕ) : Set (BlowupSpace t s) :=
  knotCompactification t s (Γ.curve u₀)

theorem contDiffAt_blow {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition (Γ.curve u₀) c)) :
    ContDiffAt ℝ ∞ (blow Γ u₀) c :=
  Compactification.contDiffAt_knotBlowupMap (Γ.contDiff_curve u₀) hc

theorem isBlowupPoint_blow {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition (Γ.curve u₀) c)) :
    IsBlowupPoint (Γ.curve u₀) (blow Γ u₀ c) := by
  rw [blow, Compactification.knotBlowupMap_eq]
  exact ⟨Compactification.allowed_spherePosition c,
    Compactification.injective_spherePosition c hc, rfl⟩

theorem blow_mem {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition (Γ.curve u₀) c)) :
    blow Γ u₀ c ∈ compactified Γ u₀ t s :=
  subset_closure ((Compactification.mem_blowup_image_iff (Γ.periodic u₀)).2
    (isBlowupPoint_blow hc))

theorem injective_fderiv_blow {c : Config t s}
    (hc : Function.Injective (Diagram.knotPosition (Γ.curve u₀) c)) :
    Function.Injective (fderiv ℝ (blow Γ u₀) c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have hvel : ∀ v, velocity (Γ.curve u₀) c v a = 0 := fun v => by
    have h3 : (blow Γ u₀ c).1 (some v) 3 ≠ 1 := Knot.stereoInv_apply_three_ne_one _
    have hg : DifferentiableAt ℝ (fun z : BlowupSpace t s => Knot.stereoProj (z.1 (some v)))
        (blow Γ u₀ c) :=
      (((Compactification.contDiffOn_stereoProj.contDiffAt
        ((isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous
          continuous_const).mem_nhds h3)).comp (blow Γ u₀ c)
        (((contDiff_apply ℝ Compactification.Ambient (some v)).comp
          contDiff_fst).contDiffAt))).differentiableAt (by simp)
    have h := hg.hasFDerivAt.comp c ((contDiffAt_blow hc).differentiableAt (by simp)).hasFDerivAt
    have he : (fun z : BlowupSpace t s => Knot.stereoProj (z.1 (some v))) ∘ blow Γ u₀ =
        fun c => Diagram.knotPosition (Γ.curve u₀) c v :=
      funext fun x => Knot.stereoProj_stereoInv _
    rw [he] at h
    rw [(Convergence.hasFDerivAt_knotPosition (Γ.contDiff_curve u₀) c v).unique h,
      ContinuousLinearMap.comp_apply, ha, map_zero]
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · have h := hvel (Sum.inr l)
    simpa [velocity, Γ.immersion u₀ (c.1 l)] using h
  · simpa [velocity] using hvel (Sum.inl i)

/-- Shifts of the parameters by periods. -/
theorem blow_periodic (k : Fin s → ℤ) :
    (fun c : Config t s => blow Γ u₀ (c + ((fun l => k l * (2 * Real.pi)), 0))) = blow Γ u₀ := by
  funext c
  have hpos : Diagram.knotPosition (Γ.curve u₀)
      (c + (((fun l => k l * (2 * Real.pi)) : Fin s → ℝ), (0 : Fin t → Space))) =
      Diagram.knotPosition (Γ.curve u₀) c := funext fun v => by
    rcases v with v | l
    · exact congrFun (add_zero c.2) v
    · exact ((Γ.periodic u₀).int_mul (k l)) (c.1 l)
  simp only [blow, Compactification.knotBlowupMap_eq]
  have hsp : spherePosition (Γ.curve u₀)
      (c + (((fun l => k l * (2 * Real.pi)) : Fin s → ℝ), (0 : Fin t → Space))) =
      spherePosition (Γ.curve u₀) c := funext fun o => by
    rcases o with _ | v
    · rfl
    · exact congrArg (fun x : Space => (Knot.stereoInv x : Compactification.Ambient))
        (congrFun hpos v)
  rw [hsp]

/-- Equal blow-ups come from shifts by periods. -/
theorem exists_shift_of_blow_eq {c c' : Config t s} (h : blow Γ u₀ c = blow Γ u₀ c') :
    ∃ k : Fin s → ℤ, c' = c + ((fun l => k l * (2 * Real.pi)), 0) := by
  have hp : ∀ v, Diagram.knotPosition (Γ.curve u₀) c v =
      Diagram.knotPosition (Γ.curve u₀) c' v := fun v =>
    Knot.stereoInv_injective (Subtype.ext (congrFun (congrArg Prod.fst h) (some v)))
  choose k hk using fun l => Γ.embedded u₀ _ _ (hp (Sum.inr l)).symm
  refine ⟨k, Prod.ext (funext fun l => ?_) (funext fun i => ?_)⟩
  · simp [← hk l]
  · simpa [Diagram.knotPosition] using (hp (Sum.inl i)).symm

/-- The Jacobian of the coordinates of a parametrisation with respect to a configuration. -/
def chartJacobian (Γ : CurveFamily) (u₀ : ℝ)
    (g : BlowupSpace t s → HalfEdge (Fin t) (Fin s) → ℝ) (c : Config t s) : ℝ :=
  (fderiv ℝ (fun c => configVec.symm (g (blow Γ u₀ c))) c).det

/-- A corner chart with its orientation. -/
structure KnotChart (Γ : CurveFamily) (u₀ : ℝ) (t s : ℕ)
    extends CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s) where
  interior_iff : ∀ x ∈ U, x ∈ orthant (HalfEdge (Fin t) (Fin s)) →
    ((∀ h, 0 < x h) ↔ Function.Injective (e x).1)
  /-- The orientation. -/
  ε : ℝ
  ε_eq : ε = 1 ∨ ε = -1
  sign : ∀ c : Config t s, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
    blow Γ u₀ c ∈ O → 0 < ε * chartJacobian Γ u₀ g c

/-- A centred chart. -/
theorem exists_centred_chart {z : BlowupSpace t s} (hz : z ∈ compactified Γ u₀ t s) :
    ∃ K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s), z ∈ K.O ∧
      ((∀ h, 0 < K.g z h) ↔ Function.Injective z.1) := by
  obtain ⟨S, hS⟩ := Compactification.exists_cornerSlice (Γ.contDiff_curve u₀) (Γ.periodic u₀)
    (Γ.immersion u₀) (Γ.embedded u₀) hz
  obtain ⟨K, hzK, -, hg⟩ := CornerChart.exists_chart hz S Diagram.halfEdgeIndex
  refine ⟨K, hzK, Iff.trans ⟨fun h i => ?_, fun h i => ?_⟩ hS⟩
  · simpa [hg] using h (Diagram.halfEdgeIndex.symm i)
  · simpa [hg] using h _

/-- In every chart the configurations are at the positive coordinates. -/
theorem chart_interior_iff (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))
    {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x ∈ K.U)
    (hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s))) :
    (∀ h, 0 < x h) ↔ Function.Injective (K.e x).1 := by
  obtain ⟨hC, -⟩ := (K.e_mem x hx hxp).1
  obtain ⟨L, hzL, hL⟩ := exists_centred_chart hC
  rw [← hL]
  have hcard := K.card_zero_eq L hx hxp hzL
  have hzero : ∀ y : HalfEdge (Fin t) (Fin s) → ℝ, y ∈ orthant (HalfEdge (Fin t) (Fin s)) →
      ((∀ h, 0 < y h) ↔ (Finset.univ.filter fun i => y i = 0).card = 0) := fun y hy => by
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    exact ⟨fun h i => (h i).ne', fun h i => (hy i).lt_of_ne (Ne.symm (@h i))⟩
  rw [hzero x hxp, hzero _ (L.g_mem _ ⟨hC, hzL⟩).2, ← hcard]
  rfl

variable (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s))

/-- The configurations of a chart, the parameters of any period. -/
def chartConfigs : Set (Config t s) :=
  {c | Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) ∧ blow Γ u₀ c ∈ K.O}

theorem isOpen_chartConfigs : IsOpen (chartConfigs K) := by
  refine isOpen_iff_mem_nhds.2 fun c hc => ?_
  exact inter_mem (Compactification.eventually_injective (Γ.contDiff_curve u₀) hc.1)
    ((contDiffAt_blow hc.1).continuousAt.preimage_mem_nhds (K.isOpen_O.mem_nhds hc.2))

theorem chart_derivative {c : Config t s} (hc : c ∈ chartConfigs K) :
    ContDiffAt ℝ ∞ (fun c => configVec.symm (K.g (blow Γ u₀ c))) c ∧
      Function.Injective (fderiv ℝ (fun c => configVec.symm (K.g (blow Γ u₀ c))) c) := by
  have hf : ContDiffAt ℝ ∞ (fun c => configVec.symm (K.g (blow Γ u₀ c))) c :=
    configVec.symm.contDiff.contDiffAt.comp c
      ((K.contDiffOn_g.contDiffAt (K.isOpen_O.mem_nhds hc.2)).comp c (contDiffAt_blow hc.1))
  refine ⟨hf, (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  obtain ⟨hU, hpos⟩ := K.g_mem _ ⟨blow_mem hc.1, hc.2⟩
  set y := configVec.symm (K.g (blow Γ u₀ c)) with hy
  have he : DifferentiableAt ℝ (fun x => K.e (configVec x)) y :=
    (ContDiffAt.comp y (K.contDiffOn_e.contDiffAt (K.isOpen_U.mem_nhds
      (show configVec y ∈ K.U by rwa [hy, ContinuousLinearEquiv.apply_symm_apply])))
      configVec.contDiff.contDiffAt).differentiableAt (by simp)
  have heq : (fun x => K.e (configVec x)) ∘ (fun c => configVec.symm (K.g (blow Γ u₀ c))) =ᶠ[𝓝 c]
      blow Γ u₀ := by
    filter_upwards [(isOpen_chartConfigs K).mem_nhds hc] with x hx
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact K.e_g _ ⟨blow_mem hx.1, hx.2⟩
  have h := (he.hasFDerivAt.comp c (hf.differentiableAt (by simp)).hasFDerivAt
    ).congr_of_eventuallyEq heq.symm
  refine (injective_iff_map_eq_zero _).1 (injective_fderiv_blow hc.1) a ?_
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ha, map_zero]

theorem chartJacobian_ne_zero {c : Config t s} (hc : c ∈ chartConfigs K) :
    chartJacobian Γ u₀ K.g c ≠ 0 := fun h =>
  (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 (chart_derivative K hc).2)

/-- The open positive part of a chart consists of the coordinates of configurations. -/
theorem exists_config {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x ∈ K.U) (hpos : ∀ h, 0 < x h) :
    ∃ c ∈ knotTupleDomain (Γ.curve u₀), c ∈ chartConfigs K ∧ K.g (blow Γ u₀ c) = x := by
  have hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s)) := fun h => (hpos h).le
  obtain ⟨⟨hC, hO⟩, hg⟩ := K.e_mem x hx hxp
  obtain ⟨c, hc, hce⟩ := (Compactification.mem_blowup_image_iff_injective (Γ.contDiff_curve u₀)
    (Γ.periodic u₀) hC).2 ((chart_interior_iff K hx hxp).1 hpos)
  refine ⟨c, hc, ⟨hc.2, ?_⟩, ?_⟩
  · rwa [blow, hce]
  · rw [blow, hce, hg]

theorem pos_of_config {c : Config t s} (hc : c ∈ chartConfigs K) (h : HalfEdge (Fin t) (Fin s)) :
    0 < K.g (blow Γ u₀ c) h := by
  obtain ⟨hU, hpos⟩ := K.g_mem _ ⟨blow_mem hc.1, hc.2⟩
  refine (chart_interior_iff K hU hpos).2 ?_ h
  rw [K.e_g _ ⟨blow_mem hc.1, hc.2⟩]
  exact (isBlowupPoint_blow hc.1).2.1

theorem chartJacobian_shift {c c' : Config t s} (hc : c ∈ chartConfigs K)
    (hc' : c' ∈ chartConfigs K) (h : K.g (blow Γ u₀ c) = K.g (blow Γ u₀ c')) :
    chartJacobian Γ u₀ K.g c = chartJacobian Γ u₀ K.g c' := by
  have hb : blow Γ u₀ c = blow Γ u₀ c' := by
    rw [← K.e_g _ ⟨blow_mem hc.1, hc.2⟩, h, K.e_g _ ⟨blow_mem hc'.1, hc'.2⟩]
  obtain ⟨k, rfl⟩ := exists_shift_of_blow_eq hb
  set F : Config t s → Config t s := fun c => configVec.symm (K.g (blow Γ u₀ c))
  set d : Config t s := (((fun l => k l * (2 * Real.pi)) : Fin s → ℝ), (0 : Fin t → Space))
  have hF : (fun x => F (x + d)) = F := funext fun x =>
    congrArg (fun z => configVec.symm (K.g z)) (congrFun (blow_periodic k) x)
  show (fderiv ℝ F c).det = (fderiv ℝ F (c + d)).det
  rw [← fderiv_comp_add_right, hF]

/-- A locally constant property of the configurations of a chart, the same for configurations
with equal coordinates, holds for all or for none. -/
theorem chart_dichotomy (p : Config t s → Prop)
    (hp : ∀ c ∈ chartConfigs K, ∀ᶠ c' in 𝓝 c, p c' ↔ p c)
    (hshift : ∀ c ∈ chartConfigs K, ∀ c' ∈ chartConfigs K,
      K.g (blow Γ u₀ c) = K.g (blow Γ u₀ c') → (p c ↔ p c')) :
    (∀ c ∈ chartConfigs K, p c) ∨ ∀ c ∈ chartConfigs K, ¬p c := by
  set P : Set (HalfEdge (Fin t) (Fin s) → ℝ) := K.U ∩ {x | ∀ h, 0 < x h}
  have hQ : Convex ℝ {x : HalfEdge (Fin t) (Fin s) → ℝ | ∀ h, 0 < x h} := by
    intro x hx y hy a b ha hb hab h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simpa [show b = 1 by linarith] using hy h
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx h))
        (mul_nonneg hb (hy h).le)
  have hP : IsPreconnected P := (K.convex_U.inter hQ).isPreconnected
  let S : (Config t s → Prop) → Set (HalfEdge (Fin t) (Fin s) → ℝ) := fun r =>
    (fun c => K.g (blow Γ u₀ c)) '' {c | c ∈ chartConfigs K ∧ r c}
  have hSo : ∀ r, (∀ c ∈ chartConfigs K, r c → ∀ᶠ c' in 𝓝 c, r c') → IsOpen (S r) := by
    intro r hr
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨c, ⟨hc, hpos⟩, rfl⟩
    obtain ⟨hf, hinj⟩ := chart_derivative K hc
    have hstrict := hf.hasStrictFDerivAt (by simp)
    have hrange : (fderiv ℝ (fun c => configVec.symm (K.g (blow Γ u₀ c))) c).range = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)
    have hopen := hstrict.map_nhds_eq_of_surj hrange
    have hnhds : {c | c ∈ chartConfigs K ∧ r c} ∈ 𝓝 c :=
      inter_mem ((isOpen_chartConfigs K).mem_nhds hc) (hr c hc hpos)
    have himg := image_mem_map (m := fun c => configVec.symm (K.g (blow Γ u₀ c))) hnhds
    rw [hopen] at himg
    have := configVec.toHomeomorph.isOpenMap.image_mem_nhds himg
    simp only [ContinuousLinearEquiv.coe_toHomeomorph, image_image,
      ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  have himage : ∀ c ∈ chartConfigs K, K.g (blow Γ u₀ c) ∈ P := fun c hc =>
    ⟨(K.g_mem _ ⟨blow_mem hc.1, hc.2⟩).1, pos_of_config K hc⟩
  by_contra! hboth
  obtain ⟨⟨c₀, hc₀, hn₀⟩, c₁, hc₁, hp₁⟩ := hboth
  have hcover : P ⊆ S p ∪ S fun c => ¬p c := fun x hx => by
    obtain ⟨c, -, hc, rfl⟩ := exists_config K hx.1 hx.2
    by_cases h : p c
    · exact Or.inl ⟨c, ⟨hc, h⟩, rfl⟩
    · exact Or.inr ⟨c, ⟨hc, h⟩, rfl⟩
  obtain ⟨x, -, ⟨c, ⟨hc, h⟩, rfl⟩, c', ⟨hc', h'⟩, he⟩ :=
    hP _ _ (hSo p fun c hc h => (hp c hc).mono fun c' e => e.2 h)
      (hSo _ fun c hc h => (hp c hc).mono fun c' e he => h (e.1 he)) hcover
      ⟨_, himage c₁ hc₁, c₁, ⟨hc₁, hp₁⟩, rfl⟩ ⟨_, himage c₀ hc₀, c₀, ⟨hc₀, hn₀⟩, rfl⟩
  exact h' ((hshift c' hc' c hc he).2 h)

/-- The sign of the Jacobian is constant on a chart. -/
theorem exists_sign : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ c ∈ chartConfigs K,
    0 < ε * chartJacobian Γ u₀ K.g c := by
  have hp : ∀ c ∈ chartConfigs K, ∀ᶠ c' in 𝓝 c,
      0 < chartJacobian Γ u₀ K.g c' ↔ 0 < chartJacobian Γ u₀ K.g c := fun c hc => by
    have hcont : ContinuousAt (chartJacobian Γ u₀ K.g) c :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (((chart_derivative K hc).1.fderiv_right (m := 0) (by simp)).continuousAt)
    rcases lt_or_gt_of_ne (chartJacobian_ne_zero K hc) with h | h
    · filter_upwards [hcont.eventually (isOpen_Iio.mem_nhds h)] with c' hc'
      exact ⟨fun e => absurd e (not_lt.2 hc'.le), fun e => absurd e (not_lt.2 h.le)⟩
    · filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds h)] with c' hc'
      exact iff_of_true hc' h
  rcases chart_dichotomy K (fun c => 0 < chartJacobian Γ u₀ K.g c) hp
    (fun c hc c' hc' he => by simp only [chartJacobian_shift K hc hc' he]) with h | h
  · exact ⟨1, Or.inl rfl, fun c hc => by simpa using h c hc⟩
  · exact ⟨-1, Or.inr rfl, fun c hc => by
      simpa using (not_lt.1 (h c hc)).lt_of_ne (chartJacobian_ne_zero K hc)⟩

/-- **Oriented charts exist.** -/
theorem exists_knotChart {z : BlowupSpace t s} (hz : z ∈ compactified Γ u₀ t s) :
    ∃ K : KnotChart Γ u₀ t s, z ∈ K.O := by
  obtain ⟨K, hzK, -⟩ := exists_centred_chart hz
  obtain ⟨ε, hε, hsign⟩ := exists_sign K
  exact ⟨⟨K, fun x hx hxp => chart_interior_iff K hx hxp, ε, hε,
    fun c hc hO => hsign c ⟨hc, hO⟩⟩, hzK⟩

namespace KnotChart

variable (K : KnotChart Γ u₀ t s)

/-- The configurations with parameters in the period that a chart describes. -/
def domain : Set (Config t s) := knotTupleDomain (Γ.curve u₀) ∩ blow Γ u₀ ⁻¹' K.O

theorem domain_subset : K.domain ⊆ chartConfigs K.toCornerChart := fun _ hc => ⟨hc.1.2, hc.2⟩

theorem measurableSet_domain : MeasurableSet K.domain := by
  have h : K.domain = knotTupleDomain (Γ.curve u₀) ∩ chartConfigs K.toCornerChart := by
    ext c
    exact ⟨fun hc => ⟨hc.1, hc.1.2, hc.2⟩, fun hc => ⟨hc.1, hc.2.2⟩⟩
  rw [h]
  exact (Variation.measurableSet_tupleDomain u₀).inter
    (isOpen_chartConfigs K.toCornerChart).measurableSet

theorem abs_chartJacobian {c : Config t s} (hc : c ∈ K.domain) :
    |chartJacobian Γ u₀ K.g c| = K.ε * chartJacobian Γ u₀ K.g c := by
  have h := K.sign c hc.1.2 hc.2
  rcases K.ε_eq with e | e <;> rw [e] at h ⊢
  · rw [one_mul] at h ⊢
    exact abs_of_pos h
  · rw [neg_one_mul] at h ⊢
    exact abs_of_neg (by linarith)

theorem injOn_coordinates :
    InjOn (fun c => configVec.symm (K.g (blow Γ u₀ c))) K.domain := by
  intro c hc c' hc' h
  have h' : K.g (blow Γ u₀ c) = K.g (blow Γ u₀ c') := configVec.symm.injective h
  exact Compactification.injOn_knotBlowupMap (Γ.embedded u₀) hc.1 hc'.1
    ((K.e_g _ ⟨blow_mem hc.1.2, hc.2⟩).symm.trans
      ((congrArg K.e h').trans (K.e_g _ ⟨blow_mem hc'.1.2, hc'.2⟩)))

theorem image_coordinates :
    (fun c => configVec.symm (K.g (blow Γ u₀ c))) '' K.domain =
      configVec ⁻¹' (K.U ∩ {x | ∀ h, 0 < x h}) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro y ⟨c, hc, rfl⟩
    rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨(K.g_mem _ ⟨blow_mem hc.1.2, hc.2⟩).1, pos_of_config _ (K.domain_subset hc)⟩
  · obtain ⟨c, hc, hcK, he⟩ := exists_config K.toCornerChart hy.1 hy.2
    exact ⟨c, ⟨hc, hcK.2⟩, by simp only [he, ContinuousLinearEquiv.symm_apply_apply]⟩

theorem orthant_ae_eq :
    (K.U ∩ orthant (HalfEdge (Fin t) (Fin s)) : Set (HalfEdge (Fin t) (Fin s) → ℝ)) =ᵐ[volume]
      (K.U ∩ {x | ∀ h, 0 < x h} : Set (HalfEdge (Fin t) (Fin s) → ℝ)) := by
  refine ae_eq_set_inter (Eventually.of_forall fun _ => rfl) ?_
  refine ae_eq_set.2 ⟨measure_mono_null (t := ⋃ h, {x | x h = 0}) (fun x hx => ?_) ?_, ?_⟩
  · obtain ⟨h, hh⟩ := not_forall.1 hx.2
    exact mem_iUnion.2 ⟨h, le_antisymm (not_lt.1 hh) (hx.1 h)⟩
  · refine measure_iUnion_null fun h => ?_
    exact Measure.pi_hyperplane (fun _ => volume) h 0
  · exact measure_mono_null (fun x hx => (hx.2 fun h => (hx.1 h).le).elim) measure_empty

/-- **Integrals in a chart are integrals over configurations.** -/
theorem setIntegral_chart (f : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ) :
    ∫ x in K.U ∩ orthant (HalfEdge (Fin t) (Fin s)), f x =
      ∫ c in K.domain, K.ε * chartJacobian Γ u₀ K.g c * f (K.g (blow Γ u₀ c)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [setIntegral_congr_set K.orthant_ae_eq,
    ← measurePreserving_configVec.setIntegral_preimage_emb measurableEmbedding_configVec,
    ← K.image_coordinates, integral_image_eq_integral_abs_det_fderiv_smul volume
      K.measurableSet_domain
      (fun c hc => ((chart_derivative _ (K.domain_subset hc)).1.differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) K.injOn_coordinates]
  refine setIntegral_congr_fun K.measurableSet_domain fun c hc => ?_
  simp only [smul_eq_mul, ContinuousLinearEquiv.apply_symm_apply, ← K.abs_chartJacobian hc]
  rfl

/-- Integrability in a chart gives integrability over configurations. -/
theorem integrableOn_chart {f : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ}
    (hf : IntegrableOn f (K.U ∩ orthant (HalfEdge (Fin t) (Fin s)))) :
    IntegrableOn (fun c => K.ε * chartJacobian Γ u₀ K.g c * f (K.g (blow Γ u₀ c))) K.domain := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [integrableOn_congr_set_ae K.orthant_ae_eq,
    ← measurePreserving_configVec.integrableOn_comp_preimage measurableEmbedding_configVec,
    ← K.image_coordinates, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      K.measurableSet_domain
      (fun c hc => ((chart_derivative _ (K.domain_subset hc)).1.differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) K.injOn_coordinates] at hf
  refine hf.congr_fun (fun c hc => ?_) K.measurableSet_domain
  simp only [smul_eq_mul, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
    ← K.abs_chartJacobian hc]
  rfl

end KnotChart

end Jacobi.Invariance
