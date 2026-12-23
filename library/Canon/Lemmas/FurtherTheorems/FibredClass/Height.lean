/-
Heights of a real class on a covering space.
-/
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.RealClass
import Canon.Topology.FibersOverCircle

/-!
# Heights of a real class

A class `v ∈ H¹(N; ℝ)` that vanishes on a covering `Y` of `N` is seen there as a function: it
changes along the lift of a loop by the value of `v` on the loop.

## Main definition

* `FurtherTheorems.FibredClass.IsHeight π v h`: the function `h` on the space `Y` over `N` is a height
  for the class `v`.

## Main results

* `FurtherTheorems.FibredClass.isHeight_of_exp_eq`: a real lift of a map to the circle is a height for
  the class of the map.
* `FurtherTheorems.FibredClass.IsHeight.exists_sub_eq`: two heights of one class differ by a function
  of the base.
-/

open Manifold3

namespace FurtherTheorems.FibredClass

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {x₀ : N} {π : C(Y, N)}
  {v w : RealFirstCohomology N x₀} {h k : Y → ℝ}

/-- The function `h` on the space `Y` over `N` is a **height** for the class `v`: it is continuous,
and along a path of `Y` over a loop of `N` it changes by the value of `v` on the loop, which is
carried to the base point by a path. -/
structure IsHeight (π : C(Y, N)) (v : RealFirstCohomology N x₀) (h : Y → ℝ) : Prop where
  continuous : Continuous h
  sub_eq : ∀ {x : N} (δ : Path x₀ x) (γ : Path x x) (c : C(unitInterval, Y)),
    (∀ t, π (c t) = γ t) → h (c 1) - h (c 0) =
      v (.ofMul (FundamentalGroup.fromPath (.mk ((δ.trans γ).trans δ.symm))))

/-- The sum of two heights is a height for the sum of the classes. -/
theorem IsHeight.add (hh : IsHeight π v h) (hk : IsHeight π w k) :
    IsHeight π (v + w) fun y => h y + k y :=
  ⟨hh.continuous.add hk.continuous, fun δ γ c hc => by
    rw [AddMonoidHom.add_apply, ← hh.sub_eq δ γ c hc, ← hk.sub_eq δ γ c hc]
    ring⟩

/-- A multiple of a height is a height for the multiple of the class. -/
theorem IsHeight.smul (hh : IsHeight π v h) (s : ℝ) : IsHeight π (s • v) fun y => s * h y :=
  ⟨continuous_const.mul hh.continuous, fun δ γ c hc => by
    rw [← mul_sub, hh.sub_eq δ γ c hc]
    rfl⟩

/-- A real lift of a map to the circle is a height for the class that the map induces. -/
theorem isHeight_of_exp_eq {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {g : C(N, Circle)}
    (hgφ : ∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) {θ : C(Y, ℝ)}
    (hθ : ∀ y, Circle.exp (2 * Real.pi * θ y) = g (π y)) : IsHeight π (realClass φ) θ := by
  refine ⟨θ.continuous, fun {x} δ γ c hc => ?_⟩
  have h1 : FundamentalGroup.map g x₀ (FundamentalGroup.fromPath (.mk ((δ.trans γ).trans δ.symm))) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (δ.symm.map g.continuous)
        (FundamentalGroup.fromPath (.mk (γ.map g.continuous))) := by
    refine Path.Homotopic.Quotient.eq.2 ?_
    show (((δ.trans γ).trans δ.symm).map g.continuous).Homotopic _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.symm_symm]
    exact ⟨Path.Homotopy.transAssoc _ _ _⟩
  have h2 : Circle.fundamentalGroupEquiv (g x) (FundamentalGroup.fromPath
      (.mk (γ.map g.continuous))) =
        φ (FundamentalGroup.fromPath (.mk ((δ.trans γ).trans δ.symm))) := by
    rw [← hgφ, h1, ← Circle.fundamentalGroupEquiv_mulEquivOfPath (δ.symm.map g.continuous)]
    exact (Circle.ofAdd_round_monodromy_exp _ _).symm
  have h3 := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map g.continuous)
    ⟨fun t => 2 * Real.pi * θ (c t), by fun_prop⟩ (fun t => (hθ _).trans (congrArg g (hc t))) _).1
    (h2.trans (ofAdd_toAdd _).symm)
  simp only [ContinuousMap.coe_mk] at h3
  refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
  rw [mul_sub, h3]
  ring_nf
  rfl

/-- Two heights of one class on a path connected covering differ by a continuous function of the
base. -/
theorem IsHeight.exists_sub_eq [PathConnectedSpace N] [PathConnectedSpace Y]
    (hπ : Topology.IsQuotientMap π) (hh : IsHeight π v h) (hk : IsHeight π v k) :
    ∃ u : C(N, ℝ), ∀ y, h y - k y = u (π y) := by
  let d : C(Y, ℝ) := ⟨fun y => h y - k y, hh.continuous.sub hk.continuous⟩
  have hd : ∀ y y', π y = π y' → d y = d y' := fun y y' hyy => by
    let c := PathConnectedSpace.somePath y y'
    let γ : Path (π y) (π y) := (c.map π.continuous).cast rfl hyy
    have h1 := hh.sub_eq (PathConnectedSpace.somePath x₀ (π y)) γ c fun t => rfl
    have h2 := hk.sub_eq (PathConnectedSpace.somePath x₀ (π y)) γ c fun t => rfl
    simp only [ContinuousMap.coe_coe, Path.source, Path.target] at h1 h2
    show h y - k y = h y' - k y'
    linarith
  exact ⟨hπ.lift d hd, fun y => (DFunLike.congr_fun (hπ.lift_comp d hd) y).symm⟩

end FurtherTheorems.FibredClass
