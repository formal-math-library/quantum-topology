/-
The degree of a class of loops of the circle `ℝ/ℤ` and the maps `θ ↦ n θ` of the circle.
-/
import Canon.Lemmas.HQFT.Loop.StdParam
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The degree of loops of the circle and the maps `θ ↦ n θ`

The circle `ℝ/ℤ` is an Eilenberg–MacLane space of the integers: a class of loops at `0` is
determined by its degree, the end point of the lift of a loop to the line. The loop of the map
`θ ↦ n θ` of the circle has degree `n`.

## Main definitions

* `HQFT.Model.windDegree`: the degree of a class of loops of the circle `ℝ/ℤ` at `0`.
* `HQFT.Model.windCirc n`: the map `θ ↦ n θ` of the circle `ℝ/ℤ`.

## Main statements

* `HQFT.Model.windDegree_mk_of_lift`: the degree is the end point of a lift from `0`.
* `HQFT.Model.windDegree_stdLoop_windCirc`: the loop of `windCirc n` has degree `n`.
* `HQFT.Model.windDegree_inv`: the degree of the inverse class is the opposite degree.
* `HQFT.Model.windDegree_injective`: a class is determined by its degree.
-/

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus FundamentalGroup

/-- The point `0` of the line, over the point `0` of the circle `ℝ/ℤ`. -/
def zeroLift : ((↑) : ℝ → Circ) ⁻¹' {0} := ⟨0, by simp⟩

/-- The monodromy of the covering of the circle `ℝ/ℤ` by the line, at `0`, with values in the
group of deck translations. -/
def windDeckHom : FundamentalGroup Circ 0 →* (Multiplicative (AddSubgroup.zmultiples
    (1 : ℝ)))ᵐᵒᵖ :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite zeroLift

/-- The degree (winding number) of a class of loops of the circle `ℝ/ℤ` at `0`, as a real
number. -/
def windDegree (γ : Concat Circ 0) : ℝ :=
  ((Multiplicative.toAdd (α := AddSubgroup.zmultiples (1 : ℝ)) (windDeckHom γ.unop).unop : _) : ℝ)

/-- The degree is the end point of the lift of a loop of the class from `0`. -/
theorem windDegree_eq (γ : Concat Circ 0) :
    windDegree γ = ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap.monodromy
      γ.unop zeroLift : ℝ) := by
  have h := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).unop_fundamentalGroupToMulOpposite_smul
    (e := zeroLift) (γ := γ.unop)
  rw [← h, ← toAdd_vadd, AddSubgroup.vadd_def, vadd_eq_add]
  exact (add_zero _).symm

/-- The degree is additive. -/
theorem windDegree_mul (γ δ : Concat Circ 0) :
    windDegree (γ * δ) = windDegree γ + windDegree δ := by
  simp only [windDegree, MulOpposite.unop_mul, map_mul, toAdd_mul, AddSubgroup.coe_add]

/-- The degree of the class of a loop `L` at `0` is the end point `Γ 1` of a lift `Γ` of `L` to
the line with `Γ 0 = 0`. -/
theorem windDegree_mk_of_lift (L : Path (0 : Circ) 0) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ s, ((Γ s : ℝ) : Circ) = L s) (h0 : Γ 0 = 0) :
    windDegree (Concat.mk L) = Γ 1 := by
  rw [windDegree_eq]
  have hΓ' := ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap.eq_liftPath_iff'
    (γ := L.toContinuousMap) (e := (0 : ℝ)) (Γ := Γ) (by simp)).2 ⟨funext hΓ, h0⟩
  exact (congrArg (fun g : C(unitInterval, ℝ) => g 1) hΓ').symm

/-- The map `θ ↦ n θ` of the circle `ℝ/ℤ`. -/
def windCirc (n : ℤ) : C(Circ, Circ) := ⟨fun θ => n • θ, continuous_zsmul n⟩

theorem windCirc_apply (n : ℤ) (θ : Circ) : windCirc n θ = n • θ := rfl

theorem windCirc_zero (n : ℤ) : windCirc n 0 = 0 := smul_zero n

/-- The loop of the map `θ ↦ n θ` of the circle has degree `n`. -/
theorem windDegree_stdLoop_windCirc (n : ℤ) :
    windDegree (Concat.mk (stdLoop (windCirc n) (windCirc_zero n))) = n := by
  have h := windDegree_mk_of_lift (stdLoop (windCirc n) (windCirc_zero n))
    ⟨fun s => (n : ℝ) * (s : ℝ), by fun_prop⟩ (fun s => ?_) (by simp)
  · simpa using h
  · show (((n : ℝ) * (s : ℝ) : ℝ) : Circ) = n • (((s : ℝ) : ℝ) : Circ)
    rw [← zsmul_eq_mul]
    rfl

/-- The degree of the trivial class is zero. -/
theorem windDegree_one : windDegree (1 : Concat Circ 0) = 0 := by
  have h := windDegree_mul 1 1
  rw [mul_one] at h
  linarith

/-- The degree of the inverse class is the opposite degree. -/
theorem windDegree_inv (γ : Concat Circ 0) : windDegree γ⁻¹ = -windDegree γ := by
  have h := windDegree_mul γ γ⁻¹
  rw [mul_inv_cancel, windDegree_one] at h
  linarith

/-- A class of degree zero is trivial: its loop lifts to a loop of the line. -/
theorem eq_one_of_windDegree_eq_zero {γ : Concat Circ 0} (h : windDegree γ = 0) : γ = 1 := by
  obtain ⟨L, rfl⟩ : ∃ L : Path (0 : Circ) 0, Concat.mk L = γ := by
    obtain ⟨q, hq⟩ := MulOpposite.op_surjective γ
    obtain ⟨L, hL⟩ := Quotient.exists_rep (FundamentalGroup.toPath q)
    exact ⟨L, by rw [← hq]; exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath hL)⟩
  have cov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts L.toContinuousMap 0 (by simp)
  have hΓ' : ∀ s, ((Γ s : ℝ) : Circ) = L s := fun s => congrFun hΓ s
  have h1 : Γ 1 = 0 := by
    rw [← windDegree_mk_of_lift L Γ hΓ' hΓ0]
    exact h
  let P : Path (0 : ℝ) 0 := ⟨Γ, hΓ0, h1⟩
  have hP : P.Homotopic (Path.refl 0) := SimplyConnectedSpace.paths_homotopic P (Path.refl 0)
  have hL : L = P.map (AddCircle.continuous_mk' 1) := Path.ext (funext fun s => (hΓ' s).symm)
  rw [Concat.one_eq_mk_refl, mk_eq_mk_iff, hL]
  exact hP.map ⟨_, AddCircle.continuous_mk' 1⟩

/-- A class in the fundamental group of `ℝ/ℤ` is determined by its degree. -/
theorem windDegree_injective : Function.Injective windDegree := fun γ δ h => by
  have h0 : windDegree (γ * δ⁻¹) = 0 := by rw [windDegree_mul, windDegree_inv, h, add_neg_cancel]
  exact mul_inv_eq_one.1 (eq_one_of_windDegree_eq_zero h0)

end HQFT.Model

end
