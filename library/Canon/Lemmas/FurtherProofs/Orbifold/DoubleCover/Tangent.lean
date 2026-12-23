/-
Tangent vectors of the double cover of the 3-sphere.
-/
import Canon.Lemmas.Manifold.SubmersiveLevelSetTangent
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Basic

/-!
# Tangent vectors of branched double covers

A tangent vector of the double cover at the point `(x, w)` is given by its image on the 3-sphere,
with components `c` in the left-invariant frame, and by the derivative `z` of the root along it.
They are subject to `2 w z = dζ(c)`.

## Main definitions

* `FurtherProofs.Orbifold.DoubleCover.ambient`: tangent vectors as vectors of `ℍ × ℂ`.
* `FurtherProofs.Orbifold.DoubleCover.tangent`: the tangent vector with given components.

## Main result

* `FurtherProofs.Orbifold.DoubleCover.contMDiffAt_tangent`: smooth vector fields.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Module SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold.DoubleCover

variable {ζ : SimpleFunction} {y : DoubleCover ζ} {c : Fin 3 → ℝ} {z : ℂ}

/-- A tangent vector of the double cover as a vector of the ambient space. -/
def ambient (y : DoubleCover ζ) : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] × ℂ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) pair y

theorem injective_ambient (y : DoubleCover ζ) : Function.Injective (ambient y) :=
  ζ.isSubmersiveLevelSet.injective_mfderiv_val SimpleFunction.finrank_equation y

/-- The numbers `c` and `z` are the components of a tangent vector at `y`. -/
def IsTangent (y : DoubleCover ζ) (c : Fin 3 → ℝ) (z : ℂ) : Prop :=
  2 * y.root * z = ∑ a, c a • frameDeriv a ζ.toFun y.point

theorem exists_ambient_eq (h : IsTangent y c z) :
    ∃ X, ambient y X = (∑ a, c a • (y.point * imUnit a), z) := by
  refine ζ.isSubmersiveLevelSet.exists_mfderiv_val_eq SimpleFunction.finrank_equation y ?_
  have h1 : fderiv ℝ ζ.extension y.point (∑ a, c a • (y.point * imUnit a)) =
      ∑ a, c a • frameDeriv a ζ.toFun y.point := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, ζ.fderiv_extension y.norm_point]
  rw [(ζ.hasFDerivAt_equation _).fderiv]
  refine Prod.ext ?_ ?_
  · show 2 • ⟪y.point, ∑ a, c a • (y.point * imUnit a)⟫ = 0
    rw [inner_self_sum_smul_mul_imUnit, smul_zero]
  · show (2 * y.root) • z - fderiv ℝ ζ.extension y.point (∑ a, c a • (y.point * imUnit a)) = 0
    rw [h1, ← h, smul_eq_mul, sub_self]

open scoped Classical in
/-- The tangent vector with the components `c` in the left-invariant frame of the 3-sphere, along
which the root has the derivative `z`. -/
def tangent (y : DoubleCover ζ) (c : Fin 3 → ℝ) (z : ℂ) : TangentSpace (𝓡 3) y :=
  if h : IsTangent y c z then (exists_ambient_eq h).choose else 0

theorem ambient_tangent (h : IsTangent y c z) :
    ambient y (tangent y c z) = (∑ a, c a • (y.point * imUnit a), z) := by
  rw [tangent, dif_pos h]
  exact (exists_ambient_eq h).choose_spec

theorem exists_eq_tangent (X : TangentSpace (𝓡 3) y) :
    ∃ c z, IsTangent y c z ∧ X = tangent y c z := by
  have h1 := ζ.isSubmersiveLevelSet.fderiv_mfderiv_val SimpleFunction.finrank_equation y X
  rw [(ζ.hasFDerivAt_equation _).fderiv] at h1
  have h2 : 2 • ⟪y.point, (ambient y X).1⟫ = 0 := congrArg Prod.fst h1
  have h3 : (2 * y.root) • (ambient y X).2 - fderiv ℝ ζ.extension y.point (ambient y X).1 = 0 :=
    congrArg Prod.snd h1
  have h4 := sum_inner_smul_mul_imUnit y.norm_point ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have h5 : IsTangent y (fun a => ⟪(ambient y X).1, y.point * imUnit a⟫) (ambient y X).2 := by
    rw [IsTangent, ← smul_eq_mul, sub_eq_zero.1 h3]
    conv_lhs => rw [← h4, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, ζ.fderiv_extension y.norm_point]
  exact ⟨_, _, h5, injective_ambient y (by rw [ambient_tangent h5, h4])⟩

theorem tangent_eq_zero_iff (h : IsTangent y c z) : tangent y c z = 0 ↔ c = 0 ∧ z = 0 := by
  have h1 := ambient_tangent h
  refine ⟨fun h2 => ?_, fun ⟨h2, h3⟩ => injective_ambient y ?_⟩
  · rw [h2, map_zero, eq_comm, Prod.mk_eq_zero] at h1
    refine ⟨funext fun a => ?_, h1.2⟩
    rw [← inner_sum_smul_mul_imUnit y.norm_point c a, h1.1, inner_zero_left, Pi.zero_apply]
  · rw [h1, map_zero, h2, h3]
    simp

/-- Combinations of tangent vectors. -/
theorem IsTangent.sum {ι : Type*} [Fintype ι] (r : ι → ℝ) {c : ι → Fin 3 → ℝ} {z : ι → ℂ}
    (h : ∀ i, IsTangent y (c i) (z i)) : IsTangent y (∑ i, r i • c i) (∑ i, r i • z i) := by
  simp only [IsTangent, Finset.mul_sum, mul_smul_comm, Finset.sum_apply, Pi.smul_apply,
    Finset.sum_smul, smul_assoc] at h ⊢
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [h i, Finset.smul_sum]

theorem sum_smul_tangent {ι : Type*} [Fintype ι] (r : ι → ℝ) {c : ι → Fin 3 → ℝ} {z : ι → ℂ}
    (h : ∀ i, IsTangent y (c i) (z i)) :
    ∑ i, r i • tangent y (c i) (z i) = tangent y (∑ i, r i • c i) (∑ i, r i • z i) := by
  refine injective_ambient y ?_
  rw [ambient_tangent (.sum r h), map_sum]
  simp only [map_smul, ambient_tangent (h _)]
  refine Prod.ext ?_ (by simp [Prod.snd_sum])
  simp only [Prod.fst_sum, Prod.smul_fst, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply,
    Finset.sum_smul, smul_assoc]
  exact Finset.sum_comm

theorem contMDiffAt_components {c : DoubleCover ζ → Fin 3 → ℝ} {z : DoubleCover ζ → ℂ}
    (hc : ∀ a, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun u => c u a) y)
    (hz : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ z y) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞
      (fun u : DoubleCover ζ => (∑ a, c u a • (u.point * imUnit a), z u)) y :=
  (contMDiffAt_finsetSum fun a _ => (hc a).smul
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit a)).contMDiff.contMDiffAt.comp y
      contMDiff_point.contMDiffAt)).prodMk_space hz

/-- **Smooth vector fields** have smooth components. -/
theorem contMDiffAt_tangent {c : DoubleCover ζ → Fin 3 → ℝ} {z : DoubleCover ζ → ℂ}
    (hc : ∀ a, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun u => c u a) y)
    (hz : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ z y) (h : ∀ᶠ u in 𝓝 y, IsTangent u (c u) (z u)) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun u => (⟨u, tangent u (c u) (z u)⟩ : TangentBundle (𝓡 3) (DoubleCover ζ))) y :=
  ζ.isSubmersiveLevelSet.contMDiffAt_field SimpleFunction.finrank_equation
    (contMDiffAt_components hc hz) (h.mono fun _ hu => ambient_tangent hu)

end FurtherProofs.Orbifold.DoubleCover
