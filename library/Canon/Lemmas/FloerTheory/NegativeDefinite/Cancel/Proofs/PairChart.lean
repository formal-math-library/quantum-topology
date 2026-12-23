/-
A chart about the orbit from a zero of index one to one of index two.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.PairCoordinates
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Transit

/-!
# A chart about a connecting orbit

Linear charts at two zeros of index one and two which see the orbits between two sections linearly
in each other, but for the time between the sections, give one map along the connecting orbit in
the coordinates of a pair.  The time between the sections is absorbed in the middle, so that the
map takes the field of the pair to a positive multiple of the field.

## Main definitions

* `FloerTheory.NegativeDefinite.IsCrossing`: the two charts and their sections.
* `FloerTheory.NegativeDefinite.pairMap`, `FloerTheory.NegativeDefinite.pairDomain`: the map and its
  domain.

## Main results

* `FloerTheory.NegativeDefinite.IsCrossing.differential_pairMap`: the field in the coordinates.
* `FloerTheory.NegativeDefinite.IsCrossing.isLocalDiffeomorphAt_axis`: it is a chart near the axis.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The time by which the chart at index one is carried along. -/
def lowerTime : ℝ := -Real.log 10

/-- The time by which the chart at index two is carried along. -/
def upperTime (T : ℝ) : ℝ := max T 0

/-- Linear charts at zeros `p` and `q` of index one and two, in whose cubes the sections `x₁ = ρ`
and `x₀ = r` are carried into one another by the flow in the time `T + δ`, linearly in the other
coordinates. -/
structure IsCrossing (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (p q : M)
    (χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (Rp Rq ρ r a c T : ℝ)
    (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (η : ℝ) : Prop where
  pseudo : IsPseudoGradient f X
  isFlowOf : IsFlowOf φ X
  contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  lower : IsLinearChart X p 1 χp
  upper : IsLinearChart X q 2 χq
  lower_cube : coordBox Rp ⊆ χp.target
  upper_cube : coordBox Rq ⊆ χq.target
  lower_lt : |ρ| < Rp
  upper_lt : |r| < Rq
  lower_ne : ρ ≠ 0
  upper_ne : r ≠ 0
  falling_ne : a ≠ 0
  rising_ne : c ≠ 0
  radius_pos : 0 < η
  delay_zero : δ 0 = 0
  delay_smooth : ∀ z ∈ Metric.ball 0 η, ContDiffAt ℝ ∞ δ z
  section_mem : ∀ z ∈ Metric.ball 0 η, lowerSection ρ z ∈ coordBox Rp ∧
    linFlow 1 lowerTime (lowerSection ρ z) ∈ openBox Rp ∧ upperSection r a c z ∈ coordBox Rq ∧
    linFlow 2 (upperTime T) (upperSection r a c z) ∈ openBox Rq
  transit : ∀ z ∈ Metric.ball 0 η,
    φ (T + δ z) (χp.symm (lowerSection ρ z)) = χq.symm (upperSection r a c z)

/-- The delay in the middle of the orbit. -/
def delay (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ramp (-(2 / 3)) (-(1 / 3)) (y 0) * δ (acrossFlow y)

/-- The rate of the delay along an orbit of the pair. -/
def delayRate (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  deriv (ramp (-(2 / 3)) (-(1 / 3))) (y 0) * axisSpeed (y 0) * δ (acrossFlow y)

/-- The map along the connecting orbit. -/
def pairMap (φ : ℝ → M → M) (χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (ρ r a c T : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 4)) : M :=
  if y 0 < -(1 / 5) then longChart χp φ 1 lowerTime (lowerCoords ρ (delay δ y) y)
  else longChart χq φ 2 (upperTime T) (upperCoords r T a c y)

/-- The points below zero where the delay is defined. -/
def delayDomain (η : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | y 0 < 0 ∧ y 0 < -(3 / 4)} ∪
    ({y | y 0 ∈ Ioo (-1 : ℝ) 0} ∩ acrossFlow ⁻¹' Metric.ball 0 η)

/-- The points read in the chart at index one. -/
def lowerDomain (Rp ρ η : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  delayDomain η ∩ (fun y => (linFlow 1 lowerTime (lowerCoords ρ (delay δ y) y), delayRate δ y)) ⁻¹'
    (openBox Rp ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))

/-- The points read in the chart at index two. -/
def upperDomain (Rq r a c T : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | -(1 / 2) < y 0} ∩
    (fun y => linFlow 2 (upperTime T) (upperCoords r T a c y)) ⁻¹' openBox Rq

/-- The domain of the map: the middle is read in both charts. -/
def pairDomain (Rp Rq ρ r a c T : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  (lowerDomain Rp ρ η δ ∩ {y | y 0 ∈ Ioo (-(7 / 4) : ℝ) (-(1 / 5))}) ∪
    (lowerDomain Rp ρ η δ ∩ upperDomain Rq r a c T ∩
      {y | y 0 ∈ Ioo (-(2 / 7) : ℝ) (-(1 / 7))}) ∪
    (upperDomain Rq r a c T ∩ {y | y 0 ∈ Ioo (-(1 / 5) : ℝ) (3 / 4)})

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p q : M}
  {χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {Rp Rq ρ r a c T η u k : ℝ}
  {δ : EuclideanSpace ℝ (Fin 3) → ℝ} {y : EuclideanSpace ℝ (Fin 4)}

/-- The part across the flow is smooth between the zeros. -/
theorem contDiffAt_acrossFlow (hy : y 0 ∈ Ioo (-1) 0) : ContDiffAt ℝ ∞ acrossFlow y := by
  have h0 : ∀ l : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z l) y := fun l =>
    (contDiff_euclidean.1 contDiff_id l).contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => riseCoord (z 0)) y :=
    (contDiffAt_const.add (h0 0)).div (h0 0).neg (neg_ne_zero.2 hy.2.ne)
  have hne : riseCoord (y 0) ≠ 0 := (riseCoord_pos hy).ne'
  refine (contDiffAt_piLp (p := 2)).2 fun l => ?_
  fin_cases l
  · exact hg.mul (h0 1)
  · exact (h0 2).div hg hne
  · exact (h0 3).div hg hne

/-- The part across the flow vanishes on the axis. -/
theorem acrossFlow_axis : acrossFlow (EuclideanSpace.single 0 u) = 0 := by
  ext l
  fin_cases l <;> simp [acrossFlow]

/-- There is no delay on the axis. -/
theorem delay_axis (h0 : δ 0 = 0) : delay δ (EuclideanSpace.single 0 u) = 0 := by
  simp [delay, acrossFlow_axis, h0]

/-- The coordinates at index one of a point of the axis. -/
theorem lowerCoords_axis : lowerCoords ρ 0 (EuclideanSpace.single 0 u) =
    !₂[0, ρ * riseCoord u, 0, 0] := by
  ext l
  fin_cases l <;> simp [lowerCoords]

/-- The coordinates at index two of a point of the axis. -/
theorem upperCoords_axis : upperCoords r T a c (EuclideanSpace.single 0 u) =
    !₂[r * Real.exp T * fallCoord u, 0, 0, 0] := by
  ext l
  fin_cases l <;> simp [upperCoords]

/-- Where the delay is defined it is smooth, and so is its rate. -/
theorem contDiffAt_delay (h : ∀ z ∈ Metric.ball 0 η, ContDiffAt ℝ ∞ δ z)
    (hy : y ∈ delayDomain η) :
    ContDiffAt ℝ ∞ (delay δ) y ∧ ContDiffAt ℝ ∞ (delayRate δ) y := by
  have h0 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have hd : ContDiff ℝ ∞ (deriv (ramp (-(2 / 3)) (-(1 / 3)))) :=
    (contDiff_infty_iff_deriv.1 contDiff_ramp).2
  by_cases hu : y 0 < -(2 / 3)
  · have hr : ∀ v : ℝ, v < -(2 / 3) → ramp (-(2 / 3)) (-(1 / 3)) v = 0 ∧
        deriv (ramp (-(2 / 3)) (-(1 / 3))) v = 0 := fun v hv => by
      refine ⟨ramp_eq_zero (by norm_num) hv.le, ?_⟩
      have e : ramp (-(2 / 3)) (-(1 / 3)) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hv] with w hw
        exact ramp_eq_zero (by norm_num) (le_of_lt hw)
      rw [e.deriv_eq, deriv_const]
    have hev : ∀ᶠ z in 𝓝 y, z 0 < -(2 / 3) :=
      (isOpen_lt h0.continuous continuous_const).mem_nhds hu
    exact ⟨contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ))
        (hev.mono fun z hz => by simp only [delay, (hr _ hz).1, zero_mul]),
      contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ))
        (hev.mono fun z hz => by simp only [delayRate, (hr _ hz).2, zero_mul])⟩
  rcases hy with ⟨-, hy⟩ | ⟨hy, hz⟩
  · linarith [not_lt.1 hu]
  have hδ : ContDiffAt ℝ ∞ (fun z => δ (acrossFlow z)) y :=
    (h _ hz).comp y (contDiffAt_acrossFlow hy)
  refine ⟨((contDiff_ramp.comp h0).contDiffAt).mul hδ, ContDiffAt.mul (ContDiffAt.mul
    (hd.comp h0).contDiffAt ?_) hδ⟩
  unfold axisSpeed
  exact (h0.mul (contDiff_const.add h0)).neg.contDiffAt

/-- The coordinates at index one are smooth where the delay is. -/
theorem contDiffAt_lowerCoords (h : ∀ z ∈ Metric.ball 0 η, ContDiffAt ℝ ∞ δ z)
    (hy : y ∈ delayDomain η) :
    ContDiffAt ℝ ∞ (fun z => lowerCoords ρ (delay δ z) z) y := by
  have h0 : ∀ l : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z l) y := fun l =>
    (contDiff_euclidean.1 contDiff_id l).contDiffAt
  have hk := (contDiffAt_delay h hy).1
  have hlt : y 0 < 0 := by rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩ <;> [exact hy; exact hy.2]
  have hg : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => ρ * riseCoord (z 0)) y :=
    contDiffAt_const.mul ((contDiffAt_const.add (h0 0)).div (h0 0).neg (neg_ne_zero.2 hlt.ne))
  refine (contDiffAt_piLp (p := 2)).2 fun l => ?_
  fin_cases l
  · exact hk.neg.exp.mul (h0 1)
  · exact hk.exp.mul hg
  · exact hk.exp.mul (h0 2)
  · exact hk.exp.mul (h0 3)

/-- The coordinates at index two are smooth above minus one. -/
theorem contDiffAt_upperCoords (hy : -1 < y 0) : ContDiffAt ℝ ∞ (upperCoords r T a c) y := by
  have h0 : ∀ l : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z l) y := fun l =>
    (contDiff_euclidean.1 contDiff_id l).contDiffAt
  refine (contDiffAt_piLp (p := 2)).2 fun l => ?_
  fin_cases l
  · exact contDiffAt_const.mul ((h0 0).neg.div (contDiffAt_const.add (h0 0)) (by linarith))
  · exact contDiffAt_const.mul (h0 1)
  · exact contDiffAt_const.mul (h0 2)
  · exact contDiffAt_const.mul (h0 3)

/-- The delay domain is open. -/
theorem isOpen_delayDomain : IsOpen (delayDomain η) := by
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
  refine ((isOpen_lt h0 continuous_const).inter (isOpen_lt h0 continuous_const)).union ?_
  exact ContinuousOn.isOpen_inter_preimage
    (fun y hy => (contDiffAt_acrossFlow hy).continuousAt.continuousWithinAt)
    (isOpen_Ioo.preimage h0) Metric.isOpen_ball

omit [IsManifold (𝓡 4) ∞ M] in
/-- A map which carries a curve to an orbit run with some speed carries its velocity to that
multiple of the field. -/
theorem differential_eq_smul_of_curve [IsManifold (𝓡 4) ∞ M] (hF : IsFlowOf φ X)
    {Θ : EuclideanSpace ℝ (Fin 4) → M} (hΘ : MDifferentiableAt (𝓡 4) (𝓡 4) Θ y)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {v : EuclideanSpace ℝ (Fin 4)} (hγ : HasDerivAt γ v 0)
    (hγ0 : γ 0 = y) {s : ℝ → ℝ} {s' : ℝ} (hs : HasDerivAt s s' 0) (hs0 : s 0 = 0)
    (hev : ∀ᶠ t in 𝓝 0, Θ (γ t) = φ (s t) (Θ y)) :
    differential (𝓡 4) (𝓡 4) Θ y v = s' • X (Θ y) := by
  subst hγ0
  have h1 := hΘ.hasMFDerivAt.comp (0 : ℝ) hγ.hasFDerivAt.hasMFDerivAt
  have h2 := ((hF.isIntegralCurve (Θ (γ 0)) (s 0)).comp (0 : ℝ)
    hs.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hev
  have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (1 : ℝ)
  change mfderiv (𝓡 4) (𝓡 4) Θ (γ 0) ((1 : ℝ) • v) =
    ((1 : ℝ) • s') • X (φ (s 0) (Θ (γ 0))) at h3
  simp only [one_smul, hs0, hF.map_zero] at h3
  exact h3

/-- The delay stops above the middle. -/
theorem deriv_ramp_of_gt {v : ℝ} (hv : -(1 / 3) < v) :
    deriv (ramp (-(2 / 3)) (-(1 / 3))) v = 0 := by
  have e : ramp (-(2 / 3)) (-(1 / 3)) =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact ramp_eq_one (by norm_num) (le_of_lt hw)
  rw [e.deriv_eq, deriv_const]

namespace IsCrossing

variable (h : IsCrossing f X φ p q χp χq Rp Rq ρ r a c T δ η)

include h

/-- The domain at index one is open. -/
theorem isOpen_lowerDomain : IsOpen (lowerDomain Rp ρ η δ) := by
  refine ContinuousOn.isOpen_inter_preimage (fun y hy => ContinuousAt.continuousWithinAt ?_)
    isOpen_delayDomain (isOpen_openBox.prod isOpen_Ioo)
  exact (((contDiff_linFlow (i := 1)).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousAt.comp
      (contDiffAt_lowerCoords h.delay_smooth hy).continuousAt).prodMk
    (contDiffAt_delay h.delay_smooth hy).2.continuousAt

omit h in
/-- The domain at index two is open. -/
theorem isOpen_upperDomain : IsOpen (upperDomain Rq r a c T) := by
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
  exact ContinuousOn.isOpen_inter_preimage (fun y hy => ContinuousAt.continuousWithinAt <|
    ((contDiff_linFlow (i := 2)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt.comp
      (contDiffAt_upperCoords (by
        have : -(1 / 2) < y 0 := hy
        linarith)).continuousAt) (isOpen_lt continuous_const h0) isOpen_openBox

/-- The domain is open. -/
theorem isOpen_pairDomain : IsOpen (pairDomain Rp Rq ρ r a c T δ η) := by
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
  exact ((h.isOpen_lowerDomain.inter (isOpen_Ioo.preimage h0)).union
    ((h.isOpen_lowerDomain.inter isOpen_upperDomain).inter (isOpen_Ioo.preimage h0))).union
      (isOpen_upperDomain.inter (isOpen_Ioo.preimage h0))

variable [T2Space M]

/-- Between the zeros the chart at index one flows the section for the time read off. -/
theorem lower_eq_flow (hu : y 0 ∈ Ioo (-1) 0) (hz : acrossFlow y ∈ Metric.ball 0 η)
    (hdom : linFlow 1 lowerTime (lowerCoords ρ k y) ∈ openBox Rp) :
    longChart χp φ 1 lowerTime (lowerCoords ρ k y) =
      φ (Real.log (riseCoord (y 0)) + k) (χp.symm (lowerSection ρ (acrossFlow y))) := by
  obtain ⟨h1, h2, -, -⟩ := h.section_mem _ hz
  rw [lowerCoords_eq_linFlow hu] at hdom ⊢
  rw [longChart_linFlow h.lower h.isFlowOf h.pseudo.contMDiff_field h.lower_cube h2 hdom,
    longChart_eq_symm h.lower h.isFlowOf h.pseudo.contMDiff_field h.lower_cube h1 h2]

/-- The chart at index two does the same, the transit included. -/
theorem upper_eq_flow (hu : y 0 ∈ Ioo (-1) 0) (hz : acrossFlow y ∈ Metric.ball 0 η)
    (hdom : linFlow 2 (upperTime T) (upperCoords r T a c y) ∈ openBox Rq) :
    longChart χq φ 2 (upperTime T) (upperCoords r T a c y) =
      φ (Real.log (riseCoord (y 0)) + δ (acrossFlow y))
        (χp.symm (lowerSection ρ (acrossFlow y))) := by
  obtain ⟨-, -, h1, h2⟩ := h.section_mem _ hz
  rw [upperCoords_eq_linFlow hu] at hdom ⊢
  rw [longChart_linFlow h.upper h.isFlowOf h.pseudo.contMDiff_field h.upper_cube h2 hdom,
    longChart_eq_symm h.upper h.isFlowOf h.pseudo.contMDiff_field h.upper_cube h1 h2,
    ← h.transit _ hz, ← h.isFlowOf.map_add]
  congr 1
  ring

/-- Near a point of the domain the map is one of the two charts. -/
theorem pairMap_eventuallyEq (hy : y ∈ pairDomain Rp Rq ρ r a c T δ η) :
    (y ∈ lowerDomain Rp ρ η δ ∧ y 0 < -(1 / 7) ∧ pairMap φ χp χq ρ r a c T δ =ᶠ[𝓝 y]
        fun z => longChart χp φ 1 lowerTime (lowerCoords ρ (delay δ z) z)) ∨
      (y ∈ upperDomain Rq r a c T ∧ -(1 / 5) < y 0 ∧ pairMap φ χp χq ρ r a c T δ =ᶠ[𝓝 y]
        fun z => longChart χq φ 2 (upperTime T) (upperCoords r T a c z)) := by
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
  rcases lt_or_ge (-(1 / 5) : ℝ) (y 0) with hu | hu
  · refine Or.inr ⟨?_, hu, ?_⟩
    · rcases hy with (⟨-, hy⟩ | ⟨⟨-, hy⟩, -⟩) | ⟨hy, -⟩
      · linarith [hy.2]
      · exact hy
      · exact hy
    · filter_upwards [(isOpen_lt continuous_const h0).mem_nhds hu] with z hz
      exact if_neg (not_lt.2 (le_of_lt hz))
  rcases hy with (⟨hl, hy⟩ | ⟨⟨hl, hup⟩, hy⟩) | ⟨-, hy⟩
  · refine Or.inl ⟨hl, by linarith [hy.2], ?_⟩
    filter_upwards [(isOpen_lt h0 continuous_const).mem_nhds hy.2] with z hz
    exact if_pos hz
  · refine Or.inl ⟨hl, hy.2, ?_⟩
    filter_upwards [h.isOpen_lowerDomain.mem_nhds hl, isOpen_upperDomain.mem_nhds hup,
      (isOpen_Ioo.preimage h0).mem_nhds (show y 0 ∈ Ioo (-(2 / 7) : ℝ) (-(1 / 7)) from hy)]
      with z hzl hzu hz'
    by_cases hlt : z 0 < -(1 / 5)
    · exact if_pos hlt
    have hz0 : z 0 ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    have hball : acrossFlow z ∈ Metric.ball 0 η := by
      rcases hzl.1 with ⟨-, h'⟩ | h'
      · linarith [hz'.1]
      · exact h'.2
    have hd : delay δ z = δ (acrossFlow z) := by
      rw [delay, ramp_eq_one (by norm_num) (by linarith [hz'.1]), one_mul]
    rw [show pairMap φ χp χq ρ r a c T δ z = _ from if_neg hlt, h.upper_eq_flow hz0 hball hzu.2,
      h.lower_eq_flow hz0 hball hzl.2.1, hd]
  · linarith [hy.1]

/-- **The field in the coordinates of the pair** is a positive multiple of the field. -/
theorem differential_pairMap (hy : y ∈ pairDomain Rp Rq ρ r a c T δ η)
    (hd : MDifferentiableAt (𝓡 4) (𝓡 4) (pairMap φ χp χq ρ r a c T δ) y) :
    differential (𝓡 4) (𝓡 4) (pairMap φ χp χq ρ r a c T δ) y
        (pairVel axisSpeed pairRate y) =
      (1 + delayRate δ y) • X (pairMap φ χp χq ρ r a c T δ y) := by
  have hX := h.pseudo.contMDiff_field
  rcases h.pairMap_eventuallyEq hy with ⟨hl, hu, heq⟩ | ⟨hup, hu, heq⟩
  · have hu0 : y 0 ≠ 0 := by linarith
    obtain ⟨hγ0, hγ⟩ := hasDerivAt_riseOrbit hu0
    set k₀ := delay δ y
    set s : ℝ → ℝ := fun t =>
      t + (ramp (-(2 / 3)) (-(1 / 3)) (riseOrbit y t 0) * δ (acrossFlow y) - k₀)
    have hs : HasDerivAt s (1 + delayRate δ y) 0 := by
      have h0 : HasDerivAt (fun t => riseOrbit y t 0) (axisSpeed (y 0)) 0 := by
        rw [← pairVel_apply_zero (σ := axisSpeed) (ε := pairRate)]
        exact (EuclideanSpace.proj (0 : Fin 4) : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
      have hr : HasDerivAt (ramp (-(2 / 3)) (-(1 / 3)))
          (deriv (ramp (-(2 / 3)) (-(1 / 3))) (y 0)) (riseOrbit y 0 0) := by
        rw [hγ0]
        exact (contDiff_ramp.differentiable (by simp) _).hasDerivAt
      exact (hasDerivAt_id 0).add (((HasDerivAt.comp (h := fun t => riseOrbit y t 0) 0 hr h0).mul_const _).sub_const k₀)
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), 1 + riseCoord (y 0) * Real.exp t ≠ 0 :=
      (show Continuous fun t => 1 + riseCoord (y 0) * Real.exp t by fun_prop).continuousAt
        |>.eventually_ne (by simp [one_add_riseCoord hu0, hu0])
    refine differential_eq_smul_of_curve h.isFlowOf hd hγ hγ0 hs
      (by simp only [s, hγ0, k₀, delay]; ring) ?_
    have hT : Tendsto (riseOrbit y) (𝓝 0) (𝓝 y) := by
      simpa [hγ0] using hγ.continuousAt.tendsto
    filter_upwards [hne, hT.eventually heq, hT.eventually (h.isOpen_lowerDomain.mem_nhds hl)]
      with t ht he hm
    have hk : delay δ (riseOrbit y t) =
        ramp (-(2 / 3)) (-(1 / 3)) (riseOrbit y t 0) * δ (acrossFlow y) := by
      rw [delay, (acrossFlow_riseOrbit ht).1]
    have e := lowerCoords_riseOrbit (ρ := ρ) (k := k₀) ht (delay δ (riseOrbit y t))
    have hm1 : linFlow 1 lowerTime (lowerCoords ρ (delay δ (riseOrbit y t)) (riseOrbit y t)) ∈
        openBox Rp := hm.2.1
    rw [e] at hm1
    rw [he, heq.eq_of_nhds, e, longChart_linFlow h.lower h.isFlowOf hX h.lower_cube hl.2.1 hm1, hk]
  · have hr : delayRate δ y = 0 := by
      simp only [delayRate, deriv_ramp_of_gt (show -(1 / 3) < y 0 by linarith), zero_mul]
    have hu0 : 1 + y 0 ≠ 0 := by linarith
    obtain ⟨hγ0, hγ⟩ := hasDerivAt_fallOrbit hu0
    rw [hr, add_zero]
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), 1 + fallCoord (y 0) * Real.exp (-t) ≠ 0 :=
      (show Continuous fun t => 1 + fallCoord (y 0) * Real.exp (-t) by fun_prop).continuousAt
        |>.eventually_ne (by simp [one_add_fallCoord hu0, hu0])
    refine differential_eq_smul_of_curve h.isFlowOf hd hγ hγ0 (hasDerivAt_id 0) rfl ?_
    have hT : Tendsto (fallOrbit y) (𝓝 0) (𝓝 y) := by
      simpa [hγ0] using hγ.continuousAt.tendsto
    filter_upwards [hne, hT.eventually heq,
      hT.eventually (isOpen_upperDomain.mem_nhds hup)] with t ht he hm
    have e := upperCoords_fallOrbit (r := r) (T := T) (a := a) (c := c) ht
    have hm1 := hm.2
    rw [mem_preimage, e] at hm1
    rw [he, heq.eq_of_nhds, e, longChart_linFlow h.upper h.isFlowOf hX h.upper_cube hup.2 hm1]
    rfl

omit [T2Space M] in
/-- A segment of the axis about the two zeros lies in the domain. -/
theorem axis_mem (hu : u ∈ Icc (-(3 / 2)) (1 / 2)) :
    (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 4)) ∈ pairDomain Rp Rq ρ r a c T δ η := by
  have e0 : (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 4)) 0 = u := by simp
  have hTp : Real.exp lowerTime = 1 / 10 := by
    rw [lowerTime, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hlow : u < -(1 / 7) →
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 4)) ∈ lowerDomain Rp ρ η δ := fun h7 => by
    refine ⟨?_, ?_, ?_⟩
    · by_cases h4 : u < -(3 / 4)
      · exact Or.inl ⟨by rw [e0]; linarith, by rw [e0]; exact h4⟩
      · exact Or.inr ⟨by
          show _ ∈ Ioo (-1 : ℝ) 0
          rw [e0]
          constructor <;> linarith, by
          show acrossFlow _ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η
          rw [acrossFlow_axis]
          exact Metric.mem_ball_self h.radius_pos⟩
    · show linFlow 1 lowerTime (lowerCoords ρ (delay δ _) _) ∈ openBox Rp
      rw [delay_axis h.delay_zero, lowerCoords_axis, linFlow_one]
      have hg : |riseCoord u| < 10 := by
        rw [riseCoord, abs_div, abs_of_pos (show 0 < -u by linarith), div_lt_iff₀ (by linarith),
          abs_lt]
        constructor <;> linarith [hu.1]
      have hpos := (abs_nonneg ρ).trans_lt h.lower_lt
      intro l
      fin_cases l <;> simp [hpos, hTp]
      nlinarith [abs_nonneg ρ, abs_nonneg (riseCoord u), h.lower_lt]
    · show delayRate δ _ ∈ Ioo _ _
      simp [delayRate, acrossFlow_axis, h.delay_zero]
  have hupp : -(2 / 7) < u →
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 4)) ∈ upperDomain Rq r a c T := fun h7 => by
    refine ⟨show -(1 / 2 : ℝ) < (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 4)) 0 by
      rw [e0]; linarith, ?_⟩
    show linFlow 2 _ (upperCoords r T a c _) ∈ openBox Rq
    rw [upperCoords_axis, linFlow_two]
    have hg : |fallCoord u| < 1 := by
      rw [fallCoord, abs_div, abs_of_pos (show 0 < 1 + u by linarith), div_lt_one (by linarith),
        abs_lt]
      constructor <;> linarith
    have hle : Real.exp (-upperTime T) * Real.exp T ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff, upperTime]
      linarith [le_max_left T 0]
    have hpos := (abs_nonneg r).trans_lt h.upper_lt
    intro l
    fin_cases l <;> simp [hpos]
    calc _ = Real.exp (-upperTime T) * Real.exp T * |fallCoord u| * |r| := by
          ring
      _ ≤ 1 * 1 * |r| := by gcongr
      _ < Rq := by simpa using h.upper_lt
  rcases lt_or_ge u (-(1 / 5)) with h5 | h5
  · exact Or.inl (Or.inl ⟨hlow (by linarith), by
      show _ ∈ Ioo _ _
      rw [e0]
      exact ⟨by linarith [hu.1], h5⟩⟩)
  rcases lt_or_ge u (-(1 / 7)) with h7 | h7
  · exact Or.inl (Or.inr ⟨⟨hlow h7, hupp (by linarith)⟩, by
      show _ ∈ Ioo _ _
      rw [e0]
      exact ⟨by linarith, h7⟩⟩)
  · exact Or.inr ⟨hupp (by linarith), by
      show _ ∈ Ioo _ _
      rw [e0]
      exact ⟨by linarith, by linarith [hu.2]⟩⟩

omit [T2Space M] in
/-- Near the axis the coordinates at index one are coordinates. -/
theorem bijective_fderiv_lowerCoords (hu : u < 0)
    (hy : (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 4)) ∈ delayDomain η) :
    Bijective (fderiv ℝ (fun z => lowerCoords ρ (delay δ z) z) (EuclideanSpace.single 0 u)) := by
  set F := fun z => lowerCoords ρ (delay δ z) z
  set y₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 u
  have hF := ((contDiffAt_lowerCoords (ρ := ρ) h.delay_smooth hy).differentiableAt
    (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ F y₀) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hl : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have hD : ∀ l, HasDerivAt (fun t : ℝ => F (y₀ + t • v) l) 0 0 := fun l => by
      have := hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      rw [hv] at this
      simpa [comp_def] using
        (EuclideanSpace.proj l : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 this
    obtain ⟨κ, hκ⟩ : ∃ κ, HasDerivAt (fun t : ℝ => delay δ (y₀ + t • v)) κ 0 :=
      ⟨_, ((contDiffAt_delay h.delay_smooth hy).1.differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)⟩
    have hk0 : delay δ y₀ = 0 := delay_axis h.delay_zero
    have hval : ∀ t : ℝ, ∀ l : Fin 4, l ≠ 0 → (y₀ + t • v) l = t * v l := fun t l hl => by
      simp [y₀, hl]
    have hzero : ∀ (s : ℝ) (l : Fin 4), l ≠ 0 →
        HasDerivAt (fun t : ℝ => Real.exp (s * delay δ (y₀ + t • v)) * (y₀ + t • v) l) 0 0 →
        v l = 0 := fun s l hl h' => by
      have h1 := (hκ.const_mul s).exp.mul ((hasDerivAt_id (0 : ℝ)).mul_const (v l))
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (s * delay δ (y₀ + t • v)) * (y₀ + t • v) l) (v l) 0 :=
        (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp [hval t l hl])).congr_deriv (by simp [hk0])
      exact h2.unique h'
    have hv1 := hzero (-1) 1 (by decide) (by simpa [F, lowerCoords] using hD 0)
    have hv2 := hzero 1 2 (by decide) (by simpa [F, lowerCoords] using hD 2)
    have hv3 := hzero 1 3 (by decide) (by simpa [F, lowerCoords] using hD 3)
    have hline : ∀ t : ℝ, y₀ + t • v = EuclideanSpace.single 0 (u + t * v 0) := fun t => by
      ext l
      fin_cases l <;> simp [y₀, hv1, hv2, hv3]
    have h0 : v 0 = 0 := by
      have h1 := hD 1
      simp only [F, hline, delay_axis h.delay_zero, lowerCoords_axis] at h1
      have hg : HasDerivAt riseCoord (1 / u ^ 2) (u + 0 * v 0) := by
        rw [zero_mul, add_zero]
        exact (((hasDerivAt_id u).const_add 1).fun_div (hasDerivAt_neg u)
          (neg_ne_zero.2 hu.ne)).congr_deriv (by simp [id_eq])
      have h2 := (hg.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add u)).const_mul ρ
      have h3 := HasDerivAt.unique h2 (by simpa using h1)
      simpa [h.lower_ne, hu.ne] using h3
    ext l
    fin_cases l <;> simp [h0, hv1, hv2, hv3]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ F y₀).toLinearMap) hinj⟩

omit [T2Space M] in
/-- Near the axis the coordinates at index two are coordinates. -/
theorem bijective_fderiv_upperCoords (hu : -1 < u) :
    Bijective (fderiv ℝ (upperCoords r T a c) (EuclideanSpace.single 0 u)) := by
  set y₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 u
  have hF := ((contDiffAt_upperCoords (r := r) (T := T) (a := a) (c := c) (y := y₀)
    (by simpa [y₀] using hu)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ (upperCoords r T a c) y₀) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
    have hl : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have hD : ∀ l, HasDerivAt (fun t : ℝ => upperCoords r T a c (y₀ + t • v) l) 0 0 := fun l => by
      have := hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      rw [hv] at this
      simpa [comp_def] using
        (EuclideanSpace.proj l : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 this
    have hlin : ∀ (A : ℝ) (l : Fin 4), l ≠ 0 →
        HasDerivAt (fun t : ℝ => A * (y₀ + t • v) l) 0 0 → A * v l = 0 := fun A l hl h' => by
      have h1 : HasDerivAt (fun t : ℝ => A * (y₀ + t • v) l) (A * v l) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_mul A).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [y₀, hl]) |>.congr_deriv (by simp)
      exact h1.unique h'
    have hv1 := hlin (a * Real.exp T) 1 (by decide) (by simpa [upperCoords] using hD 1)
    have hv2 := hlin (c * Real.exp (-T)) 2 (by decide) (by simpa [upperCoords] using hD 2)
    have hv3 := hlin (c * Real.exp (-T)) 3 (by decide) (by simpa [upperCoords] using hD 3)
    simp [h.falling_ne, h.rising_ne, Real.exp_ne_zero] at hv1 hv2 hv3
    have h0 : v 0 = 0 := by
      have h1 := hD 0
      simp only [upperCoords] at h1
      have hg : HasDerivAt fallCoord (-(1 / (1 + u) ^ 2)) (u + 0 * v 0) := by
        rw [zero_mul, add_zero]
        exact ((hasDerivAt_neg u).fun_div ((hasDerivAt_id u).const_add 1) (by simp; linarith)
          ).congr_deriv (by simp [id_eq]; ring)
      have h2 := (hg.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add u)).const_mul
        (r * Real.exp T)
      have h3 := HasDerivAt.unique h2 (by simpa [y₀, comp_def] using h1)
      simpa [h.upper_ne, Real.exp_ne_zero, show 1 + u ≠ 0 by linarith] using h3
    ext l
    fin_cases l <;> simp [h0, hv1, hv2, hv3]
  exact ⟨hinj,
    LinearMap.surjective_of_injective (f := (fderiv ℝ (upperCoords r T a c) y₀).toLinearMap) hinj⟩

/-- **Near the axis the map is a chart.** -/
theorem isLocalDiffeomorphAt_axis (hu : u ∈ Icc (-(3 / 2)) (1 / 2)) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (pairMap φ χp χq ρ r a c T δ)
      (EuclideanSpace.single 0 u) := by
  rcases h.pairMap_eventuallyEq (h.axis_mem hu) with ⟨hl, hlt, heq⟩ | ⟨hup, hlt, heq⟩
  · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ heq
    refine (isLocalDiffeomorphAt_of_bijective_mfderiv (isOpen_delayDomain (η := η))
      (fun z hz => (contDiffAt_lowerCoords (ρ := ρ) h.delay_smooth hz).contMDiffAt.contMDiffWithinAt)
      hl.1 ?_).comp (𝓡 4) M (isLocalDiffeomorphAt_longChart h.lower h.isFlowOf h.lower_cube hl.2.1)
    rw [mfderiv_eq_fderiv]
    exact h.bijective_fderiv_lowerCoords (by simp at hlt; linarith) hl.1
  · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ heq
    refine (isLocalDiffeomorphAt_of_bijective_mfderiv
      (isOpen_lt continuous_const (show Continuous fun z : EuclideanSpace ℝ (Fin 4) => z 0 by
        fun_prop)) (fun z hz => (contDiffAt_upperCoords (r := r) (T := T) (a := a) (c := c)
          (show (-1 : ℝ) < z 0 from hz)).contMDiffAt.contMDiffWithinAt)
      (show (-1 : ℝ) < _ by linarith) ?_).comp (𝓡 4) M
        (isLocalDiffeomorphAt_longChart h.upper h.isFlowOf h.upper_cube hup.2)
    rw [mfderiv_eq_fderiv]
    exact h.bijective_fderiv_upperCoords (by simp at hlt; linarith)

end IsCrossing

end FloerTheory.NegativeDefinite
