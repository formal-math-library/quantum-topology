/-
Rotations of a closed 3-manifold with a torus of orbits on which the bundle is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Direction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products
import Canon.Lemmas.Surface.DiscType

/-!
# Rotations with a twisted bundle

A closed 3-manifold with a rotation has a height, which grows along the orbits, and a map to the
circle that is constant on them, whose fibre is a torus.  One circle crosses the torus and one orbit
crosses the surface of constant height.  The bundle dual to the two is odd on the surface and on the
torus.

## Main definitions

* `InstantonKnot.IsTwistedRotation g σ τ act c y₀`: such a rotation.

## Main results

* `InstantonKnot.isTransverseCurve_range`: circles that are embedded by a map to the circle.
* `InstantonKnot.IsTwistedRotation.isOddSurface_height`: the bundle is odd on the surface of
  constant height.
* `InstantonKnot.IsTwistedRotation.isOddSurface_turn`: it is odd on the torus.
-/

open scoped Manifold ContDiff
open Set Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {g : ℕ} {σ τ : Y → Circle} {act : Circle → Y → Y} {c : Circle → Y} {y₀ : Y}

/-- The circle acts freely on `Y`, with the height `σ` and a torus of orbits as the fibre of `τ`.
The circle `c` crosses the torus once, and the orbit of `y₀` crosses the surface of height `1`. -/
structure IsTwistedRotation (g : ℕ) (σ τ : Y → Circle) (act : Circle → Y → Y) (c : Circle → Y)
    (y₀ : Y) : Prop extends IsFreeCircleAction act univ where
  contMDiff_height : ContMDiff (𝓡 3) (𝓡 1) ∞ σ
  contMDiff_turn : ContMDiff (𝓡 3) (𝓡 1) ∞ τ
  contMDiff_circle : ContMDiff (𝓡 1) (𝓡 3) ∞ c
  height_act : ∀ b y, σ (act b y) = b * σ y
  turn_act : ∀ b y, τ (act b y) = τ y
  height_circle : ∀ ζ, σ (c ζ) = -1
  turn_circle : ∀ ζ, τ (c ζ) = ζ
  height_point : σ y₀ = 1
  turn_point : τ y₀ ≠ 1
  act_ne : ∀ b ζ, act b y₀ ≠ c ζ
  mfderiv_ne_zero : ∀ y, τ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => (τ y : ℂ)) y ≠ 0
  isOfType_height : Surface.IsOfType {y | σ y = 1} g 0 0
  isOfType_turn : Surface.IsOfType {y | τ y = 1} 1 0 0

theorem neg_one_ne_one_circle : (-1 : Circle) ≠ 1 := fun h => by
  have h1 := congrArg ((↑) : Circle → ℂ) h
  norm_num at h1

theorem setOf_coe_eq_one {X : Type*} (θ : X → Circle) : {x | (θ x : ℂ) = 1} = {x | θ x = 1} :=
  ext fun _ => ⟨fun h => Circle.ext h, fun h => congrArg _ h⟩

/-- The speed of a power of the coordinate of the circle. -/
theorem deriv_mul_circleExp_zpow (b : Circle) (n : ℤ) (t : ℝ) :
    deriv (fun s : ℝ => ((b * Circle.exp s ^ n : Circle) : ℂ)) t =
      (b * Circle.exp t ^ n : Circle) * (n * Complex.I) := by
  have h : ∀ s : ℝ, ((b * Circle.exp s ^ n : Circle) : ℂ) = b * Complex.exp (s * (n * Complex.I)) :=
    fun s => by
      rw [Circle.coe_mul, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
      ring_nf
  simp only [h]
  refine ((((hasDerivAt_id t).ofReal_comp.mul_const (n * Complex.I)).cexp).const_mul
    (b : ℂ)).deriv.trans ?_
  simp only [id, Complex.ofReal_one, one_mul, mul_assoc]

/-- The speed of a circle over `1`, if the map to the circle is a power on it. -/
theorem angularForm_circle_zpow (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c) {θ : Y → Circle}
    (hθ : ContMDiff (𝓡 3) (𝓡 1) ∞ θ) {b : Circle} {n : ℤ} (hθc : ∀ ζ, θ (c ζ) = b * ζ ^ n) {t : ℝ}
    (h1 : θ (c (Circle.exp t)) = 1) :
    Manifold.angularForm (𝓡 3) (fun y => (θ y : ℂ)) (c (Circle.exp t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) =
        (2 * Real.pi)⁻¹ * n := by
  refine (angularForm_circle_eq (Manifold.contMDiff_circle_coe.comp hθ) ⟨c, hc⟩
    (congrArg _ h1)).trans ?_
  have h2 := deriv_mul_circleExp_zpow b n t
  simp only [← hθc, h1] at h2
  exact congrArg _ ((congrArg Complex.im h2).trans (by simp))

/-- A map to the circle is regular where it is a power on a circle. -/
theorem mfderiv_ne_zero_of_circle (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c) {θ : Y → Circle}
    (hθ : ContMDiff (𝓡 3) (𝓡 1) ∞ θ) {b : Circle} {n : ℤ} (hn : n ≠ 0)
    (hθc : ∀ ζ, θ (c ζ) = b * ζ ^ n) {ζ : Circle} (h1 : θ (c ζ) = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => (θ y : ℂ)) (c ζ) ≠ 0 := fun h0 => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  have h2 : (2 * Real.pi)⁻¹ * (n : ℝ) = 0 := (angularForm_circle_zpow hc hθ hθc h1).symm.trans <|
    (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => (2 * Real.pi)⁻¹ *
      (starRingEnd ℂ (θ (c (Circle.exp t)) : ℂ) * L (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ))).im) h0).trans <| by
          change (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (c (Circle.exp t)) : ℂ) * 0).im = 0
          simp
  exact mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hn) h2

/-- The speed of a circle on which a map to the circle is the identity. -/
theorem mfderiv_circle_ne_zero (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c) {φ : Y → Circle}
    (hφ : ContMDiff (𝓡 3) (𝓡 1) ∞ φ) (h : ∀ ζ, φ (c ζ) = ζ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) ≠ 0 := fun h0 => by
  have h1 := angularForm_circle_zpow hc (θ := fun y => (Circle.exp t)⁻¹ * φ y)
    (contMDiff_const.mul hφ) (n := 1) (fun ζ => by rw [h, zpow_one]) (t := t)
      (by rw [h, inv_mul_cancel])
  have h2 := (congrArg (fun v => Manifold.angularForm (𝓡 3)
    (fun y => (((Circle.exp t)⁻¹ * φ y : Circle) : ℂ)) (c (Circle.exp t)) fun _ => v) h0).symm
  rw [ContinuousAlternatingMap.map_coord_zero _ 0 rfl] at h2
  have h3 := h2.trans h1
  simp at h3

/-- A circle on which a map to the circle is the identity is a closed curve.  It is transverse to
the fibre over `1` of another map if that map is a power on it, or constant and not `1`. -/
theorem isTransverseCurve_range (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c) {φ θ : Y → Circle}
    (hφ : ContMDiff (𝓡 3) (𝓡 1) ∞ φ) (h : ∀ ζ, φ (c ζ) = ζ) (hθ : ContMDiff (𝓡 3) (𝓡 1) ∞ θ)
    {b : Circle} {n : ℤ} (hn : n = 0 → b ≠ 1) (hθc : ∀ ζ, θ (c ζ) = b * ζ ^ n) :
    IsTransverseCurve (𝓡 3) (fun y => (θ y : ℂ)) (range c) := by
  refine ⟨1, fun _ => ⟨c, hc⟩, fun _ => LeftInverse.isEmbedding h hφ.continuous hc.continuous,
    fun k l hkl => absurd (Subsingleton.elim k l) hkl, (iUnion_const _).symm,
    fun _ t => ⟨mfderiv_circle_ne_zero hc hφ h t, fun h1 => ?_⟩⟩
  have h2 : θ (c (Circle.exp t)) = 1 := Circle.ext h1
  have hn' : n ≠ 0 := fun h3 => hn h3 (by simpa [h3, hθc] using h2)
  exact (angularForm_circle_zpow hc hθ hθc h2).trans_ne
    (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hn'))

/-- A closed curve that crosses a surface once can be directed so that it crosses it in the positive
direction. -/
theorem hasDirection_one [IsManifold (𝓡 3) ∞ Y] {w : Set Y} {θ : Y → ℂ} {g : ℕ}
    (h : IsOddSurface w θ g) (h1 : (w ∩ {y | θ y = 1}).ncard = 1) : HasDirection w θ 1 := by
  obtain ⟨a, ha⟩ := ncard_eq_one.1 h1
  have h2 : ∀ y ∈ w, θ y = 1 → y = a := fun y hy hy1 => by
    have h3 : y ∈ w ∩ {y | θ y = 1} := ⟨hy, hy1⟩
    rwa [ha] at h3
  exact hasDirection_of_forall_eq h.contMDiff h.isTransverseCurve (fun c hc hcw x y hx hy =>
    hc.injective ((h2 _ (hcw ⟨x, rfl⟩) hx).trans (h2 _ (hcw ⟨y, rfl⟩) hy).symm))
      fun _ _ _ => one_ne_zero

namespace IsTwistedRotation

theorem contMDiff_act (h : IsTwistedRotation g σ τ act c y₀) :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × Y => act p.1 p.2 := by
  simpa [univ_prod_univ, contMDiffOn_univ] using h.contMDiffOn

/-- The orbits are smooth. -/
theorem contMDiff_orbit (h : IsTwistedRotation g σ τ act c y₀) (y : Y) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ fun b => act b y :=
  h.contMDiff_act.comp (contMDiff_id.prodMk contMDiff_const)

/-- The surface of height `1` is regular. -/
theorem mfderiv_height_ne_zero (h : IsTwistedRotation g σ τ act c y₀) {y : Y} (hy : σ y = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => (σ y : ℂ)) y ≠ 0 := by
  have h1 := mfderiv_ne_zero_of_circle (h.contMDiff_orbit y) h.contMDiff_height (b := 1) one_ne_zero
    (fun ζ => by rw [h.height_act, hy, mul_one, one_mul, zpow_one]) (ζ := 1)
    (by rw [h.height_act, hy, mul_one])
  rwa [h.one y trivial] at h1

/-- The bundle dual to the circle and the orbit is odd on the surface of height `1`. -/
theorem isOddSurface_height (h : IsTwistedRotation g σ τ act c y₀) :
    IsOddSurface (range c ∪ range fun b => act b y₀) (fun y => (σ y : ℂ)) g where
  contMDiff := Manifold.contMDiff_circle_coe.comp h.contMDiff_height
  norm_eq_one _ := Circle.norm_coe _
  mfderiv_ne_zero _ hy := h.mfderiv_height_ne_zero (Circle.ext hy)
  isOfType := (setOf_coe_eq_one σ).symm ▸ h.isOfType_height
  isTransverseCurve := isTransverseCurve_union
    (isTransverseCurve_range h.contMDiff_circle h.contMDiff_turn h.turn_circle h.contMDiff_height
      (b := -1) (n := 0) (fun _ => neg_one_ne_one_circle)
      fun ζ => by rw [h.height_circle, zpow_zero, mul_one])
    (isTransverseCurve_range (h.contMDiff_orbit y₀) h.contMDiff_height
      (fun ζ => by rw [h.height_act, h.height_point, mul_one]) h.contMDiff_height (b := 1) (n := 1)
      (fun h => absurd h one_ne_zero)
      fun ζ => by rw [h.height_act, h.height_point, mul_one, one_mul, zpow_one])
    (disjoint_range_iff.2 fun ζ b => (h.act_ne b ζ).symm)
  odd_ncard := by
    have h1 : (range c ∪ range fun b => act b y₀) ∩ {y | σ y = 1} = {y₀} := by
      refine Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨.inr ⟨1, h.one y₀ trivial⟩, h.height_point⟩)
      rintro _ ⟨⟨ζ, rfl⟩ | ⟨b, rfl⟩, hy⟩
      · exact absurd ((h.height_circle ζ).symm.trans hy) neg_one_ne_one_circle
      · obtain rfl : b = 1 := by simpa [h.height_act, h.height_point] using hy
        exact h.one y₀ trivial
    rw [setOf_coe_eq_one, h1, ncard_singleton]
    exact odd_one

/-- The circle crosses the torus once. -/
theorem ncard_circle_inter (h : IsTwistedRotation g σ τ act c y₀) :
    (range c ∩ {y | (τ y : ℂ) = 1}).ncard = 1 := by
  have h1 : range c ∩ {y | τ y = 1} = {c 1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, rfl⟩, h.turn_circle 1⟩)
    rintro _ ⟨⟨ζ, rfl⟩, hy⟩
    obtain rfl : ζ = 1 := (h.turn_circle ζ).symm.trans hy
    rfl
  rw [setOf_coe_eq_one, h1, ncard_singleton]

/-- The orbit does not cross the torus. -/
theorem ncard_union_inter (h : IsTwistedRotation g σ τ act c y₀) :
    ((range c ∪ range fun b => act b y₀) ∩ {y | (τ y : ℂ) = 1}).ncard = 1 := by
  have h1 : (range fun b => act b y₀) ∩ {y | (τ y : ℂ) = 1} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨b, rfl⟩, hy⟩
    exact h.turn_point ((h.turn_act b y₀).symm.trans (Circle.ext hy))
  rw [union_inter_distrib_right, h1, union_empty, h.ncard_circle_inter]

/-- The bundle dual to the circle is odd on the torus. -/
theorem isOddSurface_turn_circle (h : IsTwistedRotation g σ τ act c y₀) :
    IsOddSurface (range c) (fun y => (τ y : ℂ)) 1 where
  contMDiff := Manifold.contMDiff_circle_coe.comp h.contMDiff_turn
  norm_eq_one _ := Circle.norm_coe _
  mfderiv_ne_zero _ hy := h.mfderiv_ne_zero _ (Circle.ext hy)
  isOfType := (setOf_coe_eq_one τ).symm ▸ h.isOfType_turn
  isTransverseCurve := isTransverseCurve_range h.contMDiff_circle h.contMDiff_turn h.turn_circle
    h.contMDiff_turn (b := 1) (n := 1) (fun h => absurd h one_ne_zero)
      fun ζ => by rw [h.turn_circle, one_mul, zpow_one]
  odd_ncard := h.ncard_circle_inter ▸ odd_one

/-- The bundle dual to the circle and the orbit is odd on the torus. -/
theorem isOddSurface_turn (h : IsTwistedRotation g σ τ act c y₀) :
    IsOddSurface (range c ∪ range fun b => act b y₀) (fun y => (τ y : ℂ)) 1 where
  toIsCircleMap := h.isOddSurface_turn_circle.toIsCircleMap
  mfderiv_ne_zero := h.isOddSurface_turn_circle.mfderiv_ne_zero
  isOfType := h.isOddSurface_turn_circle.isOfType
  isTransverseCurve := isTransverseCurve_union h.isOddSurface_turn_circle.isTransverseCurve
    (isTransverseCurve_range (h.contMDiff_orbit y₀) h.contMDiff_height
      (fun ζ => by rw [h.height_act, h.height_point, mul_one]) h.contMDiff_turn (b := τ y₀) (n := 0)
      (fun _ => h.turn_point) fun ζ => by rw [h.turn_act, zpow_zero, mul_one])
    (disjoint_range_iff.2 fun ζ b => (h.act_ne b ζ).symm)
  odd_ncard := h.ncard_union_inter ▸ odd_one

/-- The bundle dual to the circle is odd on the surface where the height is the value of `τ`. -/
theorem isOddSurface_div (h : IsTwistedRotation g σ τ act c y₀) :
    IsOddSurface (range c) (fun y => ((σ y / τ y : Circle) : ℂ)) g := by
  have hd : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => σ y / τ y := h.contMDiff_height.div h.contMDiff_turn
  have hone (y) : act 1 y = y := h.one y trivial
  have hmul (b c y) : act (b * c) y = act b (act c y) := h.mul b c y trivial
  refine ⟨⟨Manifold.contMDiff_circle_coe.comp hd, fun _ => Circle.norm_coe _⟩, fun y hy => ?_, ?_,
    isTransverseCurve_range h.contMDiff_circle h.contMDiff_turn h.turn_circle hd (b := -1)
      (n := -1) (fun h => by norm_num at h) fun ζ => by
        rw [h.height_circle, h.turn_circle, zpow_neg_one, div_eq_mul_inv], ?_⟩
  · have h1 := mfderiv_ne_zero_of_circle (h.contMDiff_orbit y) hd (b := 1) one_ne_zero
      (fun ζ => by rw [h.height_act, h.turn_act, mul_div_assoc,
        show σ y / τ y = 1 from Circle.ext hy, mul_one, one_mul, zpow_one]) (ζ := 1)
      (by rw [hone]; exact Circle.ext hy)
    rwa [hone] at h1
  · rw [setOf_coe_eq_one]
    have ha {u : Y → Circle} (hu : Continuous u) : Continuous fun y => act (u y) y :=
      h.contMDiff_act.continuous.comp (hu.prodMk continuous_id)
    let Φ : Y ≃ₜ Y :=
      { toFun := fun y => act (τ y) y
        invFun := fun y => act (τ y)⁻¹ y
        left_inv := fun y => by simp only [h.turn_act, ← hmul, inv_mul_cancel, hone]
        right_inv := fun y => by simp only [h.turn_act, ← hmul, mul_inv_cancel, hone]
        continuous_toFun := ha h.contMDiff_turn.continuous
        continuous_invFun := ha h.contMDiff_turn.continuous.inv }
    exact Surface.IsOfType.of_homeomorph h.isOfType_height (Φ.subtype fun y => by
      change σ y = 1 ↔ σ (act (τ y) y) / τ (act (τ y) y) = 1
      rw [h.height_act, h.turn_act, mul_div_cancel_left])
  · have h1 : range c ∩ {y | σ y / τ y = 1} = {c (-1)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨-1, rfl⟩, ?_⟩)
      · rintro _ ⟨⟨ζ, rfl⟩, hy⟩
        rw [mem_ofPred_eq, h.height_circle, h.turn_circle, div_eq_one] at hy
        rw [← hy, mem_singleton_iff]
      · rw [mem_ofPred_eq, h.height_circle, h.turn_circle, div_self']
    rw [setOf_coe_eq_one, h1, ncard_singleton]
    exact odd_one

end IsTwistedRotation

end FurtherProofs.InstantonKnot
