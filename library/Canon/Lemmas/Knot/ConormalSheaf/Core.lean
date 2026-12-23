/-
Lemmas only: the core of a tube of a knot is a circle.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Mathlib.RepresentationTheory.Rep.Res

/-!
# The core of a tube

The core of a tube of a knot is a circle. So its fundamental group is generated freely by the loop
that runs once around it, and representations of this group are representations of `ℤ`.

## Main definitions

* `Knot.IsTube.core`: the knot as a circle.
* `Knot.IsTube.coreLoop`: the loop that runs once around the knot.

## Main results

* `Knot.IsTube.bijective_zpowersHom_coreLoop`
* `Rep.isEquivalence_resFunctor`
-/

open Topology CategoryTheory

noncomputable section

/-- The restriction of representations along an isomorphism of groups is an equivalence. -/
theorem Rep.isEquivalence_resFunctor {k : Type*} [Semiring k] {G H : Type*} [Group G] [Group H]
    {f : H →* G} (hf : Function.Bijective f) : (Rep.resFunctor (k := k) f).IsEquivalence where
  full := Rep.full_res _ hf.2
  essSurj := ⟨fun M ↦ by
    let e := MulEquiv.ofBijective f hf
    exact ⟨Rep.of (M.ρ.comp e.symm.toMonoidHom), ⟨Rep.mkIso (.mk (.refl _ _) fun g ↦
      LinearMap.ext fun v ↦ congrArg (fun g ↦ M.ρ g v) (e.symm_apply_apply g))⟩⟩⟩

namespace Knot.IsTube

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M} (h : IsTube K ν)

include h in
private theorem isEmbedding_core :
    IsEmbedding fun z : Circle ↦ ν (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) :=
  h.1.comp (isEmbedding_prodMkLeft _)

include h in
private theorem range_core :
    Set.range (fun z : Circle ↦ ν (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = K := by
  rw [← h.2.1]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨z, w, hw⟩, rfl, rfl⟩
    exact ⟨z, rfl⟩

/-- The core of a tube, as a homeomorphism of the circle with the knot. -/
def core : Circle ≃ₜ K :=
  h.isEmbedding_core.toHomeomorph.trans (.setCongr h.range_core)

/-- The loop that runs once around the core of a tube. -/
def coreLoop (z : Circle) : Path (h.core z) (h.core z) where
  toFun t := h.core (z * Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The fundamental group of a knot is generated freely by the loop that runs once around it. -/
theorem bijective_zpowersHom_coreLoop (z : Circle) :
    Function.Bijective (zpowersHom _ (FundamentalGroup.fromPath (.mk (h.coreLoop z)))) := by
  let γ : Path z z :=
    { toFun t := z * Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hγ : Circle.fundamentalGroupEquiv z (FundamentalGroup.fromPath (.mk γ)) = .ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff γ ⟨fun t ↦ Complex.arg z + 2 * Real.pi * t,
      by fun_prop⟩ (fun t ↦ by simp [γ, Circle.exp_add]) 1).2 (by simp)
  let e : FundamentalGroup Circle z ≃* FundamentalGroup K (h.core z) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv h.core.toHomotopyEquiv z
  have h1 : FundamentalGroup.fromPath (.mk (h.coreLoop z)) =
      e ((Circle.fundamentalGroupEquiv z).symm (.ofAdd 1)) :=
    congrArg e ((Circle.fundamentalGroupEquiv z).eq_symm_apply.2 hγ)
  have h2 (n : Multiplicative ℤ) :
      zpowersHom _ (FundamentalGroup.fromPath (.mk (h.coreLoop z))) n =
        e ((Circle.fundamentalGroupEquiv z).symm n) := by
    rw [h1, zpowersHom_apply, ← map_zpow, ← map_zpow]
    congr 2
    exact Multiplicative.toAdd.injective (by simp)
  rw [funext h2]
  exact e.bijective.comp (MulEquiv.bijective _)

end Knot.IsTube
