/-
Disks in the torus of two angles with boundary on a meridian and a longitude: lifts to the plane,
homotopy classes, and holomorphic disks.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Disks in the torus between a meridian and a longitude

The torus of two angles is the quotient of the complex plane by the lattice of the numbers
`2π (m + i n)`.  The circle of the points with a given second angle (a meridian) and the circle
of the points with a given first angle (a longitude) cross once; they are the two circles of
the Heegaard diagram of genus one of the three-sphere.  A disk in the torus lifts to the plane,
because the disk is simply connected, and a Whitney disk between the two circles lifts to a
Whitney disk between a horizontal and a vertical line.

## Main results

* `HeegaardFloer.TorusDisk.exists_lift_of_isWhitneyDisk`: a Whitney disk between the meridian
  and the longitude lifts to a disk that sends the right half of the unit circle to a horizontal
  line and the left half to a vertical line.
* `HeegaardFloer.TorusDisk.subsingleton_whitneyClass`: any two Whitney disks between the
  meridian and the longitude are homotopic through Whitney disks.
-/

open scoped Manifold ContDiff Real Topology
open Complex Metric Set

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open _root_.HeegaardFloer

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

end TorusDisk

end FurtherProofs.RationalSurgery.HeegaardFloer
