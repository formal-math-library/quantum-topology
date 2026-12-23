/-
The fundamental group of the circle.
-/
import Canon.Lemmas.FundamentalGroup.Winding
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The fundamental group of the circle

The fundamental group of the circle is infinite cyclic, for both models of the circle in
Mathlib: the additive circle `AddCircle p = ℝ / ℤ p` (`p > 0`) and the unit circle `Circle` in
the complex plane.

Orientation convention: the isomorphisms send the class of a loop that runs once around the
circle in the positive (counterclockwise) direction, `t ↦ a + t * p` resp. `t ↦ exp (a + 2πt)`,
`t ∈ [0, 1]`, to `1` (written `Multiplicative.ofAdd 1`).

## Main definitions and results

* `AddCircle.fundamentalGroupEquiv`, `Circle.fundamentalGroupEquiv`: the isomorphisms with
  `Multiplicative ℤ`.
* `AddCircle.loop`, `Circle.loop`: the loop running `k` times around the circle, and
  `AddCircle.fundamentalGroupEquiv_loop`, `Circle.fundamentalGroupEquiv_loop`: its class is `k`.
* `Circle.fundamentalGroupEquiv_map_zpow`: the map `z ↦ z ^ n` acts as the `n`-th power.
* `AddCircle.fundamentalGroupEquiv_mulEquivOfPath`, `Circle.fundamentalGroupEquiv_mulEquivOfPath`:
  the isomorphisms do not depend on the base point.
* `Circle.not_simplyConnectedSpace`: the circle is not simply connected.
* `Circle.exists_lift_iff_forall_map_eq_one`: the lifting criterion, a map from a path connected
  and locally path connected space to the circle lifts through `Circle.exp` exactly when it is
  trivial on fundamental groups.
-/

open Topology unitInterval

namespace AddCircle

variable (p : ℝ) [hp : Fact (0 < p)]

/-- The fundamental group of the additive circle `ℝ / ℤ p` at any base point is infinite
cyclic.  The class of the loop `t ↦ a + t * p` corresponds to `1`. -/
noncomputable def fundamentalGroupEquiv (x : AddCircle p) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  (AddCircle.isAddQuotientCoveringMap_coe p).windingEquiv hp.out.ne' x

/-- The loop `t ↦ a + k * t * p`, `t ∈ [0, 1]`, in the additive circle: it runs `k` times around
the circle, starting at the class of `a`. -/
def loop (a : ℝ) (k : ℤ) : Path (a : AddCircle p) a where
  toFun t := ((a + k * t * p : ℝ) : AddCircle p)
  continuous_toFun := (AddCircle.continuous_mk' p).comp (by fun_prop)
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period]
    simp

/-- The class of the loop running `k` times around the additive circle is `k`. -/
theorem fundamentalGroupEquiv_loop (a : ℝ) (k : ℤ) :
    fundamentalGroupEquiv p (a : AddCircle p)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop p a k))) =
      Multiplicative.ofAdd k := by
  refine ((AddCircle.isAddQuotientCoveringMap_coe p).windingEquiv_apply_eq_iff hp.out.ne'
    (loop p a k) ⟨fun t => a + k * t * p, by fun_prop⟩ (fun t => rfl) k).2 ?_
  simp

/-- The value of the isomorphism on the class of a loop `γ` can be read off from any lift `Γ`
of `γ` to the real line: it is `k` exactly when `Γ 1 = Γ 0 + k * p`. -/
theorem fundamentalGroupEquiv_apply_eq_iff {x : AddCircle p} (γ : Path x x) (Γ : C(I, ℝ))
    (hΓ : ∀ t, (Γ t : AddCircle p) = γ t) (k : ℤ) :
    fundamentalGroupEquiv p x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Γ 1 = Γ 0 + k * p :=
  (AddCircle.isAddQuotientCoveringMap_coe p).windingEquiv_apply_eq_iff hp.out.ne' γ Γ hΓ k

/-- Independence of the base point: carrying a loop class along a path does not change its
image in `ℤ`. -/
theorem fundamentalGroupEquiv_mulEquivOfPath {x y : AddCircle p} (q : Path x y)
    (α : FundamentalGroup (AddCircle p) x) :
    fundamentalGroupEquiv p y (FundamentalGroup.fundamentalGroupMulEquivOfPath q α) =
      fundamentalGroupEquiv p x α :=
  (AddCircle.isAddQuotientCoveringMap_coe p).windingEquiv_mulEquivOfPath hp.out.ne' q α

/-- The additive circle is not simply connected. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace (AddCircle p) := by
  intro h
  have h1 := fundamentalGroupEquiv_loop p 0 1
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop p 0 1)) = 1 :=
    Subsingleton.elim _ _
  rw [h2, map_one] at h1
  have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h1
  exact absurd this (by decide)

end AddCircle

namespace Circle

/-- The fundamental group of the unit circle at any base point is infinite cyclic.  The class
of the counterclockwise loop `t ↦ exp (a + 2πt)` corresponds to `1`. -/
noncomputable def fundamentalGroupEquiv (z : Circle) :
    FundamentalGroup Circle z ≃* Multiplicative ℤ :=
  Circle.isAddQuotientCoveringMap_exp.windingEquiv (by positivity) z

/-- The loop `t ↦ exp (a + k * t * 2π)`, `t ∈ [0, 1]`, in the unit circle: it runs `k` times
counterclockwise around the circle, starting at `exp a`. -/
noncomputable def loop (a : ℝ) (k : ℤ) : Path (Circle.exp a) (Circle.exp a) where
  toFun t := Circle.exp (a + k * t * (2 * Real.pi))
  continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The class of the loop running `k` times counterclockwise around the unit circle is `k`. -/
theorem fundamentalGroupEquiv_loop (a : ℝ) (k : ℤ) :
    fundamentalGroupEquiv (Circle.exp a)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop a k))) =
      Multiplicative.ofAdd k := by
  refine (Circle.isAddQuotientCoveringMap_exp.windingEquiv_apply_eq_iff (by positivity)
    (loop a k) ⟨fun t => a + k * t * (2 * Real.pi), by fun_prop⟩ (fun t => rfl) k).2 ?_
  simp

/-- The value of the isomorphism on the class of a loop `γ` can be read off from any lift `Γ`
of `γ` through `Circle.exp`: it is `k` exactly when `Γ 1 = Γ 0 + k * 2π`. -/
theorem fundamentalGroupEquiv_apply_eq_iff {z : Circle} (γ : Path z z) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) (k : ℤ) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Γ 1 = Γ 0 + k * (2 * Real.pi) :=
  Circle.isAddQuotientCoveringMap_exp.windingEquiv_apply_eq_iff (by positivity) γ Γ hΓ k

/-- Independence of the base point: carrying a loop class along a path does not change its
image in `ℤ`. -/
theorem fundamentalGroupEquiv_mulEquivOfPath {z w : Circle} (q : Path z w)
    (α : FundamentalGroup Circle z) :
    fundamentalGroupEquiv w (FundamentalGroup.fundamentalGroupMulEquivOfPath q α) =
      fundamentalGroupEquiv z α :=
  Circle.isAddQuotientCoveringMap_exp.windingEquiv_mulEquivOfPath (by positivity) q α

/-- The unit circle is not simply connected. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace Circle := by
  intro h
  have h1 := fundamentalGroupEquiv_loop 0 1
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop 0 1)) = 1 :=
    Subsingleton.elim _ _
  rw [h2, map_one] at h1
  have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h1
  exact absurd this (by decide)

/-- The power map `z ↦ z ^ n` of the unit circle, as a continuous map. -/
noncomputable def zpowMap (n : ℤ) : C(Circle, Circle) := ⟨fun z => z ^ n, continuous_zpow n⟩

/-- The power map `z ↦ z ^ n` of the unit circle acts on the fundamental group as the `n`-th
power: it multiplies winding numbers by `n`. -/
theorem fundamentalGroupEquiv_map_zpow (n : ℤ) (z : Circle) (α : FundamentalGroup Circle z) :
    fundamentalGroupEquiv (z ^ n) (FundamentalGroup.map (zpowMap n) z α) =
      (fundamentalGroupEquiv z α) ^ n := by
  refine Circle.isAddQuotientCoveringMap_exp.windingEquiv_map (by positivity)
    Circle.isAddQuotientCoveringMap_exp (by positivity) (zpowMap n)
    ⟨fun t => n * t, by fun_prop⟩ (fun t => ?_) n (fun t => ?_) z α
  · show Circle.exp (n * t) = (Circle.exp t) ^ n
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  · show (n : ℝ) * (t + 2 * Real.pi) = n * t + n * (2 * Real.pi)
    ring

/-- The inversion `z ↦ z⁻¹` of the unit circle acts on the fundamental group as the inversion:
it reverses winding numbers. -/
theorem fundamentalGroupEquiv_map_inv (z : Circle) (α : FundamentalGroup Circle z) :
    fundamentalGroupEquiv (z ^ (-1 : ℤ)) (FundamentalGroup.map (zpowMap (-1)) z α) =
      (fundamentalGroupEquiv z α)⁻¹ := by
  rw [fundamentalGroupEquiv_map_zpow, zpow_neg_one]

/-- A map to the circle that lifts through `Circle.exp` is trivial on fundamental groups. -/
theorem map_eq_one_of_lift {A : Type*} [TopologicalSpace A] (f : C(A, Circle)) (F : C(A, ℝ))
    (hF : ∀ a, Circle.exp (F a) = f a) (a₀ : A) (α : FundamentalGroup A a₀) :
    FundamentalGroup.map f a₀ α = 1 := by
  have hf : f = (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp F := by
    ext a
    rw [← hF a]
    rfl
  subst hf
  induction α using Quotient.inductionOn with
  | _ l =>
    have h1 : FundamentalGroup.map F a₀ (Quotient.mk _ l) = 1 := Subsingleton.elim _ _
    exact congrArg (FundamentalGroup.map (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle))
      (F a₀)) h1 |>.trans (map_one _)

/-- The lifting criterion for the circle: a map from a path connected, locally path connected
space to the circle that is trivial on the fundamental group at one point lifts through
`Circle.exp`. -/
theorem exists_lift_of_forall_map_eq_one {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, Circle)) (a₀ : A)
    (h : ∀ α : FundamentalGroup A a₀, FundamentalGroup.map f a₀ α = 1) :
    ∃ F : C(A, ℝ), ∀ a, Circle.exp (F a) = f a := by
  obtain ⟨e₀, he⟩ := Circle.isAddQuotientCoveringMap_exp.surjective (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le (f := f) (a₀ := a₀)
      (e₀ := e₀) he (by
        rintro _ ⟨α, rfl⟩
        change FundamentalGroup.map f a₀ α ∈ _
        rw [h α]
        exact one_mem _)
  exact ⟨F, fun a => congrFun hF a⟩

/-- The lifting criterion for the circle: a map from a path connected, locally path connected
space to the circle lifts through `Circle.exp` if and only if it is trivial on the fundamental
group at one (equivalently, at every) point. -/
theorem exists_lift_iff_forall_map_eq_one {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, Circle)) (a₀ : A) :
    (∃ F : C(A, ℝ), ∀ a, Circle.exp (F a) = f a) ↔
      ∀ α : FundamentalGroup A a₀, FundamentalGroup.map f a₀ α = 1 :=
  ⟨fun ⟨F, hF⟩ α => map_eq_one_of_lift f F hF a₀ α, exists_lift_of_forall_map_eq_one f a₀⟩

end Circle
