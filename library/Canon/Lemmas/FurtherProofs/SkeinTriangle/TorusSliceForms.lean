/-
The bundle of the slice as functions and one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSlice

/-!
# Functions and one-forms over the slice

## Main definition

* `FurtherProofs.SkeinTriangle.baseSign`: the sign at a point of the torus.

## Main results

* `FurtherProofs.SkeinTriangle.isSmoothAt_torusSlice`: smooth sections of the bundle.
* `FurtherProofs.SkeinTriangle.agreesAlong_torusSlice`: off one sphere the bundle is that of the
  functions and one-forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot Orbifold OrbifoldSpace

/-- A map is smooth if it is after smooth isometries. -/
private theorem contDiffAt_of_isometry {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : E → V ≃ₗᵢ[ℝ] V}
    {f : E → V} {x : E} (hP : ∀ v, ContDiffAt ℝ ∞ (fun y => P y v) x)
    (hf : ContDiffAt ℝ ∞ (fun y => P y (f y)) x) : ContDiffAt ℝ ∞ f x := by
  have h1 (y : E) : f y = ∑ i, inner ℝ (P y (stdOrthonormalBasis ℝ V i)) (P y (f y)) •
      stdOrthonormalBasis ℝ V i := by
    simp only [LinearIsometryEquiv.inner_map_map]
    exact ((stdOrthonormalBasis ℝ V).sum_repr' (f y)).symm
  rw [funext h1]
  exact ContDiffAt.sum fun i _ => ((hP _).inner ℝ hf).smul contDiffAt_const

/-- The sign at a point of the torus: it carries the chosen point of the orbit to this point. -/
def baseSign (x : FlatTorus 3) : ℤˣ :=
  letI := torusInvolution.mulAction
  isFiniteQuotient_torusFold.base x

/-- The half turn changes the sign at the points which it moves. -/
theorem baseSign_torusTurn {x : FlatTorus 3} (hx : torusTurn x ≠ x) :
    baseSign (torusTurn x) = -baseSign x := by
  let _ := torusInvolution.mulAction
  refine (Int.units_ne_iff_eq_neg).1 fun h => hx ?_
  have h1 := isFiniteQuotient_torusFold.base_smul_lift (torusTurn x)
  have h2 := isFiniteQuotient_torusFold.base_smul_lift x
  rw [torusFold_eq_iff.2 (.inr rfl)] at h1
  exact h1.symm.trans ((congrArg (fun g => isFiniteQuotient_torusFold.move g
    (isFiniteQuotient_torusFold.lift (torusFold x))) h).trans h2)

/-- Smooth sections of the bundle, in terms of the flat bundle of the torus. -/
theorem isSmoothAt_torusSlice {φ : FlatTorus 3 → ℍ[ℝ]} {x : FlatTorus 3} :
    torusSlice.bundle.cover.IsSmoothAt φ x ↔
      isHolonomy_torusHolonomy.bundle.IsSmoothAt (fun y => signTurn (baseSign y) 1 (φ y)) x :=
  letI := torusInvolution.mulAction
  IsFiniteQuotient.IsAction.isSmoothAt_coverBundle (hU := isAction_torusHolonomy)

private theorem turn_formAlgebra_torusSlice (k : (cubeTorus 3).Index) (y : FlatTorus 3) (p : ℍ[ℝ]) :
    torusSlice.frame.formAlgebra.cover.turn (k, (1 : ℤˣ)) y p = signTurn (baseSign y) 1 p := by
  let _ := torusInvolution.mulAction
  have h1 : torusSlice.frame.cover.turn (k, (1 : ℤˣ)) y =
      Matrix.diagonal ![1, ((baseSign y : ℤ) : ℝ), (baseSign y : ℤ)] := by
    show (1 : Matrix (Fin 3) (Fin 3) ℝ) * IsFiniteQuotient.spin isIsometry_torusTurn 1 y *
      (IsFiniteQuotient.spin isIsometry_torusTurn (baseSign y) y).transpose = _
    rw [IsFiniteQuotient.spin_one, spin_torusTurn, Matrix.diagonal_transpose, one_mul, one_mul]
  refine (torusSlice.frame.turn_formAlgebra _ y p).trans ?_
  rw [h1, signTurn_apply]
  ext <;> simp

private theorem isSmoothAt_formAlgebra {φ : FlatTorus 3 → ℍ[ℝ]} {x : FlatTorus 3} :
    torusSlice.frame.formAlgebra.cover.IsSmoothAt φ x ↔
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => signTurn (baseSign y) 1 (φ y)) x := by
  let _ := torusInvolution.mulAction
  have hk : x ∈ torusSlice.frame.cover.source ((cubeTorus 3).index x, (1 : ℤˣ)) :=
    (cubeTorus 3).mem_source_index x
  have h1 : torusSlice.frame.formAlgebra.cover.read ((cubeTorus 3).index x, (1 : ℤˣ)) φ =
      fun y => signTurn (baseSign y) 1 (φ y) :=
    funext fun y => turn_formAlgebra_torusSlice _ y (φ y)
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff (M := Cover (𝓡 3) torusSlice.Slice) hk).trans ?_
  rw [h1]
  rfl

/-- The jumps lie over one sphere. -/
private theorem ne_of_fst_ne {y : EuclideanSpace ℝ (Fin 3)}
    (hy : (torusFold (FlatTorus.proj y)).1 ≠ -1) (n : ℤ) : y 0 + 1 / 2 ≠ n := fun h => by
  have h1 : (torusFold (FlatTorus.proj y)).1 = Circle.exp (2 * Real.pi * y 0) :=
    congrFun (FlatTorus.toPiCircle_proj y) 0
  refine hy (h1.trans ?_)
  rw [eq_sub_of_add_eq h, show 2 * Real.pi * (n - 1 / 2) = n * (2 * Real.pi) - Real.pi by ring,
    Circle.exp_sub, Circle.exp_int_mul_two_pi]
  ext
  simp

/-- **Functions and one-forms.**  Off the sphere over `-1` the bundle has their smooth sections. -/
theorem agreesAlong_torusSlice {O : Set CircleSphere} (hO : IsOpen O) (h : ∀ y ∈ O, y.1 ≠ -1) :
    torusSlice.frame.formAlgebra.toMetricBundle.AgreesAlong torusSlice.bundle.toMetricBundle
      (.ofSet O hO) where
  isPositive := by
    let j : OpenPartialHomeomorph torusSlice.Slice torusSlice.Slice := .ofSet O hO
    exact ((Orbifold.MetricBundle.AgreesAlong.refl torusSlice.bundle.toMetricBundle).of_eqOn
      (j' := j) (subset_univ _) fun _ _ => rfl).isPositive
  isCovered x hx := by
    let e : OpenPartialHomeomorph (Cover (𝓡 3) torusSlice.Slice) (Cover (𝓡 3) torusSlice.Slice) :=
      .ofSet (torusFold ⁻¹' O) (hO.preimage contMDiff_torusFold.continuous)
    refine ⟨e, fun _ => .refl ℝ ℍ[ℝ],
      ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, ?_, rfl, id, fun _ => rfl,
        fun _ => Iff.rfl⟩, InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => ?_,
      fun _ _ => rfl⟩
    · show proj (lift x : Cover (𝓡 3) torusSlice.Slice) ∈ O
      rw [proj_lift]
      exact hx
    · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective y
      have h1 := isHolonomy_torusHolonomy.isSmoothAt_iff.1 (isSmoothAt_torusSlice.1 hφ)
      have h2 := contDiffAt_of_isometry (contDiffAt_torusHolonomy (ne_of_fst_ne (h _ hy))) h1
      exact isSmoothAt_formAlgebra.2
        ((FlatTorus.isLocalDiffeomorph_proj ∞ z).contMDiffAt_comp_iff.1 h2.contMDiffAt)

end FurtherProofs.SkeinTriangle
