/-
Disks in the torus of two angles with boundary on a meridian and a longitude: lifts to the plane,
homotopy classes, and holomorphic disks.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.HeegaardFloer.PlaneDisk
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Disks in the torus between a meridian and a longitude

The torus of two angles is the quotient of the complex plane by the lattice of the numbers
`2π (m + i n)`.  The circle of the points with a given second angle (a meridian) and the circle
of the points with a given first angle (a longitude) cross once; they are the two circles of
the Heegaard diagram of genus one of the three-sphere.  A disk in the torus lifts to the plane,
because the disk is simply connected, and a Whitney disk between the two circles lifts to a
Whitney disk between a horizontal and a vertical line.

## Main results

* `HeegaardFloer.TorusDisk.exists_lift`: a continuous map of the closed disk to the torus
  lifts to the plane.
* `HeegaardFloer.TorusDisk.exists_lift_of_isWhitneyDisk`: a Whitney disk between the meridian
  and the longitude lifts to a disk that sends the right half of the unit circle to a horizontal
  line and the left half to a vertical line.
* `HeegaardFloer.TorusDisk.subsingleton_whitneyClass`: any two Whitney disks between the
  meridian and the longitude are homotopic through Whitney disks.
* `HeegaardFloer.TorusDisk.isHolomorphicDisk_iff`: a disk in the torus is holomorphic for the
  complex structure of the torus exactly when a lift of it is complex differentiable in the
  open disk.
* `HeegaardFloer.TorusDisk.eq_const_of_isHolomorphicDisk`: a holomorphic Whitney disk between
  the meridian and the longitude is constant.
-/

open scoped Manifold ContDiff Real Topology

open Complex Metric Set

namespace HeegaardFloer

namespace TorusDisk

open AngleTorus ModelDisk

/-- A continuous map of the closed unit disk to the circle has a continuous argument, with a
prescribed value at one point. -/
theorem exists_lift_circle (f : C(closedBall (0 : ℂ) 1, Circle)) (z₀ : closedBall (0 : ℂ) 1)
    (t₀ : ℝ) (h : Circle.exp t₀ = f z₀) :
    ∃ θ : C(closedBall (0 : ℂ) 1, ℝ), θ z₀ = t₀ ∧ ∀ z, Circle.exp (θ z) = f z := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨θ, ⟨h0, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f z₀ t₀ h
  exact ⟨θ, h0, fun z => congrFun hθ z⟩

/-- A continuous map of the closed unit disk to the torus of two angles lifts to the plane,
with a prescribed value at one point. -/
theorem exists_lift (u : C(closedBall (0 : ℂ) 1, AngleTorus)) (z₀ : closedBall (0 : ℂ) 1)
    (w₀ : ℂ) (h : proj w₀ = u z₀) :
    ∃ v : C(closedBall (0 : ℂ) 1, ℂ), v z₀ = w₀ ∧ ∀ z, proj (v z) = u z := by
  obtain ⟨θ₁, h1, hθ₁⟩ := exists_lift_circle
    ⟨fun z => (u z).1, AngleTorus.continuous_fst.comp u.continuous⟩ z₀ w₀.re
    (congrArg Prod.fst h)
  obtain ⟨θ₂, h2, hθ₂⟩ := exists_lift_circle
    ⟨fun z => (u z).2, AngleTorus.continuous_snd.comp u.continuous⟩ z₀ w₀.im
    (congrArg Prod.snd h)
  refine ⟨⟨fun z => (θ₁ z : ℂ) + (θ₂ z : ℂ) * I, by fun_prop⟩, ?_, fun z => ?_⟩
  · apply Complex.ext <;> simp [h1, h2]
  · have e1 : ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).re = θ₁ z := by simp
    have e2 : ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).im = θ₂ z := by simp
    change AngleTorus.mk (Circle.exp ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).re)
      (Circle.exp ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).im) = u z
    rw [e1, e2, hθ₁, hθ₂]
    rfl

/-- A continuous real function on the closed disk whose exponential is constant along an arc of
the unit circle is constant along that arc. -/
theorem apply_circlePt_eq (θ : C(closedBall (0 : ℂ) 1, ℝ)) {c : Circle} {t₀ t₁ : ℝ}
    (h : ∀ t ∈ Icc t₀ t₁, Circle.exp (θ (circlePt t)) = c) {t t' : ℝ} (ht : t ∈ Icc t₀ t₁)
    (ht' : t' ∈ Icc t₀ t₁) : θ (circlePt t) = θ (circlePt t') := by
  have : PreconnectedSpace (Icc t₀ t₁) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  exact Circle.isCoveringMap_exp.const_of_comp (g := fun s : Icc t₀ t₁ => θ (circlePt s))
    (θ.continuous.comp (continuous_circlePt.comp continuous_subtype_val))
    (fun a a' => (h a a.2).trans (h a' a'.2).symm) ⟨t, ht⟩ ⟨t', ht'⟩

/-- The point of the unit circle of angle `3π / 2` is the point of angle `-π / 2`. -/
theorem circlePt_three_pi_div_two : circlePt (3 * π / 2) = circlePt (-(π / 2)) := by
  refine Subtype.ext ?_
  rw [coe_circlePt, coe_circlePt]
  have h : ((3 * π / 2 : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I + 2 * π * I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The extension of a disk in the torus is the projection of the extension of a lift of it. -/
theorem diskExtension_eq_proj {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {v : C(closedBall (0 : ℂ) 1, ℂ)} (hv : ∀ z, proj (v z) = u z) (z : ℂ) :
    diskExtension u z = proj (diskExtension v z) := by
  unfold diskExtension
  split_ifs
  · exact (hv _).symm
  · exact (hv _).symm

/-- A Whitney disk in the torus of two angles between the meridian of second angle `y₀` and the
longitude of first angle `x₀` lifts to a disk in the plane that sends the half of the unit
circle of non-negative real part into the horizontal line of height `y₀` and the half of
non-positive real part into the vertical line of abscissa `x₀`. -/
theorem exists_lift_of_isWhitneyDisk {x₀ y₀ : ℝ} {x y : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u) :
    ∃ v : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, proj (v z) = u z) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (v z).im = y₀) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (v z).re = x₀ := by
  obtain ⟨-, -, h3, h4⟩ := hu
  have hI : ‖((circlePt (-(π / 2)) : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := norm_circlePt _
  have hre : ((circlePt (-(π / 2)) : closedBall (0 : ℂ) 1) : ℂ).re = 0 := by
    rw [coe_circlePt_neg_pi_div_two]
    simp
  have hα : (u (circlePt (-(π / 2)))).2 = Circle.exp y₀ := h3 _ hI hre.ge
  have hβ : (u (circlePt (-(π / 2)))).1 = Circle.exp x₀ := h4 _ hI hre.le
  obtain ⟨θ₁, h1, hθ₁⟩ := exists_lift_circle
    ⟨fun z => (u z).1, AngleTorus.continuous_fst.comp u.continuous⟩ (circlePt (-(π / 2))) x₀
    hβ.symm
  obtain ⟨θ₂, h2, hθ₂⟩ := exists_lift_circle
    ⟨fun z => (u z).2, AngleTorus.continuous_snd.comp u.continuous⟩ (circlePt (-(π / 2))) y₀
    hα.symm
  have e1 : ∀ z, ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).re = θ₁ z := fun z => by simp
  have e2 : ∀ z, ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).im = θ₂ z := fun z => by simp
  refine ⟨⟨fun z => (θ₁ z : ℂ) + (θ₂ z : ℂ) * I, by fun_prop⟩, fun z => ?_,
    fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · change AngleTorus.mk (Circle.exp ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).re)
      (Circle.exp ((θ₁ z : ℂ) + (θ₂ z : ℂ) * I).im) = u z
    rw [e1, e2, hθ₁, hθ₂]
    rfl
  · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonneg hz hz'
    change ((θ₁ (circlePt t) : ℂ) + (θ₂ (circlePt t) : ℂ) * I).im = y₀
    rw [e2, ← h2]
    refine apply_circlePt_eq θ₂ (c := Circle.exp y₀) (t₀ := -(π / 2)) (t₁ := π / 2)
      (fun s hs => ?_) ht ⟨le_rfl, by linarith [Real.pi_pos]⟩
    rw [hθ₂]
    refine h3 _ (norm_circlePt s) ?_
    rw [re_circlePt]
    exact Real.cos_nonneg_of_mem_Icc hs
  · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hz'
    change ((θ₁ (circlePt t) : ℂ) + (θ₂ (circlePt t) : ℂ) * I).re = x₀
    rw [e1, ← h1, ← circlePt_three_pi_div_two]
    refine apply_circlePt_eq θ₁ (c := Circle.exp x₀) (t₀ := π / 2) (t₁ := 3 * π / 2)
      (fun s hs => ?_) ht ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [hθ₁]
    refine h4 _ (norm_circlePt s) ?_
    rw [re_circlePt]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])

/-- The ends of a Whitney disk in the torus of two angles between the meridian of second angle
`y₀` and the longitude of first angle `x₀` are the point where the two circles cross. -/
theorem eq_proj_of_isWhitneyDisk {x₀ y₀ : ℝ} {x y : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u) :
    x = proj (x₀ + y₀ * I) ∧ y = proj (x₀ + y₀ * I) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have key : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      u z = proj (x₀ + y₀ * I) := by
    intro z hz hre
    have ha : (u z).2 = Circle.exp y₀ := h3 z hz hre.ge
    have hb : (u z).1 = Circle.exp x₀ := h4 z hz hre.le
    have e1 : ((x₀ : ℂ) + (y₀ : ℂ) * I).re = x₀ := by simp
    have e2 : ((x₀ : ℂ) + (y₀ : ℂ) * I).im = y₀ := by simp
    change u z = AngleTorus.mk (Circle.exp ((x₀ : ℂ) + (y₀ : ℂ) * I).re)
      (Circle.exp ((x₀ : ℂ) + (y₀ : ℂ) * I).im)
    rw [e1, e2, ← ha, ← hb]
    rfl
  have hmI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  exact ⟨(h1 ⟨-I, hmI⟩ rfl).symm.trans (key ⟨-I, hmI⟩ (by simp) (by simp)),
    (h2 ⟨I, hI⟩ rfl).symm.trans (key ⟨I, hI⟩ (by simp) (by simp))⟩

/-- Any two Whitney disks in the torus of two angles between a meridian and a longitude, with
the same ends, are homotopic through such Whitney disks: their lifts to the plane are joined by
straight segments.  So there is at most one class. -/
theorem subsingleton_whitneyClass (x₀ y₀ : ℝ) (x y : AngleTorus) :
    Subsingleton (WhitneyClass {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ u => ?_
  induction b using Quot.ind with | _ v => ?_
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  obtain ⟨hx, hy⟩ := eq_proj_of_isWhitneyDisk hu
  obtain ⟨u', hu', hu3, hu4⟩ := exists_lift_of_isWhitneyDisk hu
  obtain ⟨v', hv', hv3, hv4⟩ := exists_lift_of_isWhitneyDisk hv
  have key : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      proj (((1 : ℝ) - t) • u' z + (t : ℝ) • v' z) = proj (x₀ + y₀ * I) := by
    intro t z hz hre
    have e : ((1 : ℝ) - t) • u' z + (t : ℝ) • v' z = x₀ + y₀ * I := by
      apply Complex.ext
      · simp only [add_re, smul_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          sub_self, add_zero]
        rw [hu4 z hz hre.le, hv4 z hz hre.le]
        ring
      · simp only [add_im, smul_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
          zero_add, add_zero]
        rw [hu3 z hz hre.ge, hv3 z hz hre.ge]
        ring
    rw [e]
  refine Quot.sound ⟨{ toFun := fun p => proj (((1 : ℝ) - p.1) • u' p.2 + (p.1 : ℝ) • v' p.2)
                       continuous_toFun := continuous_proj.comp (by fun_prop)
                       map_zero_left := fun z => by simp [hu']
                       map_one_left := fun z => by simp [hv']
                       prop' := fun t => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
                         fun z hz hre => ?_⟩ }⟩
  · simp only [ContinuousMap.coe_mk]
    rw [hx]
    exact key t z (by rw [hz]; simp) (by rw [hz]; simp)
  · simp only [ContinuousMap.coe_mk]
    rw [hy]
    exact key t z (by rw [hz]; simp) (by rw [hz]; simp)
  · simp only [ContinuousMap.coe_mk]
    change Circle.exp (((1 : ℝ) - t) • u' z + (t : ℝ) • v' z).im = Circle.exp y₀
    congr 1
    simp only [add_im, smul_im]
    rw [hu3 z hz hre, hv3 z hz hre]
    simp only [smul_eq_mul]
    ring
  · simp only [ContinuousMap.coe_mk]
    change Circle.exp (((1 : ℝ) - t) • u' z + (t : ℝ) • v' z).re = Circle.exp x₀
    congr 1
    simp only [add_re, smul_re]
    rw [hu4 z hz hre, hv4 z hz hre]
    simp only [smul_eq_mul]
    ring

/-- The projection to the torus of two angles of a map of the plane that is differentiable at a
point is differentiable there, with the same derivative: the charts of the torus are
translations after the projection. -/
theorem hasMFDerivAt_proj_comp {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z₀ : ℂ} (hg : HasFDerivAt g L z₀) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => proj (g z)) z₀ L := by
  obtain ⟨c, hc⟩ := eventually_chartAt_proj (proj (g z₀)) (g z₀) (mem_chart_source ℂ _)
  refine ⟨continuous_proj.continuousAt.comp hg.continuousAt, ?_⟩
  have h2 : HasFDerivAt (fun z => chartAt ℂ (proj (g z₀)) (proj (g z))) L z₀ :=
    (hg.add_const c).congr_of_eventuallyEq (hg.continuousAt.eventually hc)
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, Function.comp_id, Function.id_comp, range_id]
  exact hasFDerivWithinAt_univ.2 h2

/-- A disk in the torus of two angles is holomorphic for the complex structure of the torus,
multiplication by `i` in its charts, exactly when a lift of it to the plane is complex
differentiable in the open disk. -/
theorem isHolomorphicDisk_iff
    {J : ℝ → ∀ p : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∀ (s : ℝ) (p : AngleTorus) (w : ℂ), J s p w = I * w)
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)} {v : C(closedBall (0 : ℂ) 1, ℂ)}
    (hv : ∀ z, proj (v z) = u z) :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) J u ↔ DifferentiableOn ℂ (diskExtension v) (ball 0 1) := by
  have hfg : diskExtension u = fun z => proj (diskExtension v z) :=
    funext (diskExtension_eq_proj hv)
  constructor
  · intro h z₀ hz₀
    have hopen : ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
    have hgc : ContinuousAt (diskExtension v) z₀ :=
      (PlaneModel.continuousOn_diskExtension v).continuousAt
        (Filter.mem_of_superset hopen ball_subset_closedBall)
    obtain ⟨c, hc⟩ := eventually_chartAt_proj (diskExtension u z₀) (diskExtension v z₀)
      (by rw [hfg]; exact mem_chart_source ℂ _)
    have hev : ∀ᶠ z in 𝓝 z₀, diskExtension v z =
        chartAt ℂ (diskExtension u z₀) (diskExtension u z) - c := by
      filter_upwards [hgc.eventually hc] with z hz
      rw [congrFun hfg z, hz]
      ring
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z₀ :=
      ((h.1 z₀ hz₀).contMDiffAt hopen).mdifferentiableAt (by simp)
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z₀ with hL
    have h2 : HasFDerivAt (fun z => chartAt ℂ (diskExtension u z₀) (diskExtension u z)) L z₀ := by
      have := hmd.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_symm, Function.comp_id, Function.id_comp, range_id] at this
      exact hasFDerivWithinAt_univ.1 this
    have h3 : HasFDerivAt (diskExtension v) L z₀ := (h2.sub_const c).congr_of_eventuallyEq hev
    have hCR : L I = I * L 1 := (h.2 z₀ hz₀).trans (hJ _ _ _)
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨h3.differentiableAt, ?_⟩).differentiableWithinAt
    rw [h3.fderiv]
    exact hCR
  · intro h
    have hd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (diskExtension v) z := fun z hz =>
      h.differentiableAt (isOpen_ball.mem_nhds hz)
    have hm : ∀ z ∈ ball (0 : ℂ) 1, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension u) z
        (fderiv ℝ (diskExtension v) z) := fun z hz => by
      rw [hfg]
      exact hasMFDerivAt_proj_comp ((hd z hz).restrictScalars ℝ).hasFDerivAt
    refine ⟨fun z₀ hz₀ => ContMDiffAt.contMDiffWithinAt ?_, fun z hz => ?_⟩
    · have hsm : ContDiffAt ℝ ∞ (diskExtension v) z₀ :=
        ((h.contDiffOn isOpen_ball).restrict_scalars ℝ).contDiffAt (isOpen_ball.mem_nhds hz₀)
      obtain ⟨c, hc⟩ := eventually_chartAt_proj (proj (diskExtension v z₀)) (diskExtension v z₀)
        (mem_chart_source ℂ _)
      rw [hfg, contMDiffAt_iff]
      refine ⟨continuous_proj.continuousAt.comp hsm.continuousAt, ?_⟩
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, modelWithCornersSelf_coe, range_id, id]
      refine ContDiffAt.contDiffWithinAt
        ((hsm.add (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
      filter_upwards [hsm.continuousAt.eventually hc] with w hw
      exact hw
    · rw [(hm z hz).mfderiv]
      refine Eq.trans ?_ (hJ _ _ _).symm
      have h2 : fderiv ℝ (diskExtension v) z I = I * fderiv ℝ (diskExtension v) z 1 := by
        simpa using (differentiableAt_complex_iff_differentiableAt_real.1 (hd z hz)).2
      exact h2

/-- **On the torus, a holomorphic disk between a meridian and a longitude is constant.**  For
the complex structure of the torus of two angles, a holomorphic Whitney disk between the
meridian of second angle `y₀` and the longitude of first angle `x₀` is the constant disk at
the point where they cross: its lift to the plane is real on one half of the unit circle and
imaginary on the other, up to a translation. -/
theorem eq_const_of_isHolomorphicDisk
    {J : ℝ → ∀ p : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∀ (s : ℝ) (p : AngleTorus) (w : ℂ), J s p w = I * w) {x₀ y₀ : ℝ} {x y : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp y₀}
      {p : AngleTorus | p.1 = Circle.exp x₀} x y u)
    (h : IsHolomorphicDisk 𝓘(ℝ, ℂ) J u) : u = ContinuousMap.const _ (proj (x₀ + y₀ * I)) := by
  obtain ⟨v, hv, hv3, hv4⟩ := exists_lift_of_isWhitneyDisk hu
  have hd := (isHolomorphicDisk_iff hJ hv).1 h
  have key := eqOn_zero_of_im_eq_zero_of_re_eq_zero
    (f := fun z => diskExtension v z - (x₀ + y₀ * I))
    ((PlaneModel.continuousOn_diskExtension v).sub continuousOn_const)
    (hd.sub (differentiableOn_const _))
    (fun z hz hre => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      rw [PlaneModel.diskExtension_of_mem v hz', sub_im, hv3 ⟨z, hz'⟩ hz hre]
      simp)
    (fun z hz hre => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      rw [PlaneModel.diskExtension_of_mem v hz', sub_re, hv4 ⟨z, hz'⟩ hz hre]
      simp)
  ext z : 1
  have hz := key z z.2
  rw [PlaneModel.diskExtension_of_mem v z.2, sub_eq_zero] at hz
  rw [← hv z, hz]
  rfl

end TorusDisk

end HeegaardFloer
