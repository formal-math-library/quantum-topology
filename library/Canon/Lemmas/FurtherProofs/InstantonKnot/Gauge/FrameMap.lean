/-
The isomorphisms between the fibres which carry a frame to another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NearestTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Difference

/-!
# The maps between two frames

Frames of two bundles of quaternion algebras determine isomorphisms between the fibres.  They are a
section of the bundle of linear maps.  If the derivatives of the frames are bounded, so are those of
this section.

## Main definition

* `FurtherProofs.InstantonKnot.frameMap`: the isomorphisms, given by their values on a basis.

## Main results

* `FurtherProofs.InstantonKnot.norm_frameMap_sub_le`: frames which are near to each other.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothAt_frameMap`: smoothness and bounds.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} {Φ Φ' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M}

/-- The isomorphisms which carry the frame `Φ` to the frame `Φ'`, given by their values on the
basis. -/
def frameMap (Φ Φ' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : M) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => Φ' x ((Φ x).symm (quaternionBasis i))

/-- The isomorphisms as sums of linear maps of rank one. -/
private theorem sum_outer (L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (Φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    ∑ j, outer ℍ[ℝ] quaternionBasis (L (quaternionBasis j)) (Φ (quaternionBasis j)) =
      WithLp.toLp 2 fun i => L (Φ.symm (quaternionBasis i)) := by
  ext1 i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, outer_apply]
  conv_rhs => rw [← quaternionBasis.sum_repr' (Φ.symm (quaternionBasis i)), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← Φ.inner_map_map (quaternionBasis j), Φ.apply_symm_apply, real_inner_comm]

/-- **Frames which are near to each other** have maps near to the identity. -/
theorem norm_frameMap_sub_le {ε : ℝ}
    (h : ∀ i, ‖Φ' x (quaternionBasis i) - Φ x (quaternionBasis i)‖ ≤ ε) :
    ‖frameMap Φ Φ' x - WithLp.toLp 2 fun i => quaternionBasis i‖ ≤ 4 * ε := by
  have h1 := sum_outer ((Φ' x).toLinearEquiv.toLinearMap - (Φ x).toLinearEquiv.toLinearMap) (Φ x)
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply] at h1
  refine (congrArg norm h1.symm).trans_le
    ((norm_sum_le_of_le (n := fun _ => ε) _ fun i _ => ?_).trans_eq (by simp))
  rw [norm_outer, LinearIsometryEquiv.norm_map, quaternionBasis.norm_eq_one, mul_one]
  exact h i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n}

/-- **Frames with bounded derivatives** have maps with bounded derivatives. -/
theorem QuaternionBundle.isSmoothAt_frameMap {F F' : QuaternionBundle T}
    (h : ∀ q, F.IsSmoothAt (fun y => Φ y q) x ∧ ∀ i, ‖F.deriv i (fun y => Φ y q) x‖ ≤ 2 * ‖q‖)
    (h' : ∀ q, F'.IsSmoothAt (fun y => Φ' y q) x ∧
      ∀ i, ‖F'.deriv i (fun y => Φ' y q) x‖ ≤ 2 * ‖q‖) :
    (F'.tensor (F.matrices quaternionBasis)).IsSmoothAt (frameMap Φ Φ') x ∧
      ‖frameMap Φ Φ' x‖ ≤ 16 ∧
        ∀ i, ‖(F'.tensor (F.matrices quaternionBasis)).deriv i (frameMap Φ Φ') x‖ ≤ 16 := by
  have h1 : frameMap Φ Φ' = fun y => ∑ j, outer ℍ[ℝ] quaternionBasis (Φ' y (quaternionBasis j))
      (Φ y (quaternionBasis j)) :=
    funext fun y => (sum_outer (Φ' y).toLinearEquiv.toLinearMap (Φ y)).symm
  have hB := F'.isParallelPairing_outer F.toMetricBundle quaternionBasis
  have h2 (j : Fin 4) := (h' (quaternionBasis j)).1.isDiffAt
  have h3 (j : Fin 4) := (h (quaternionBasis j)).1.isDiffAt
  rw [h1]
  refine ⟨MetricBundle.isSmoothAt_sum _ fun j _ => hB.isSmoothAt (h' _).1 (h _).1, ?_, fun i => ?_⟩
  · refine (norm_sum_le_of_le _ fun j _ => (norm_outer _ _ _).le).trans ?_
    simp only [LinearIsometryEquiv.norm_map, quaternionBasis.norm_eq_one]
    norm_num
  · rw [(MetricBundle.deriv_finsetSum _ fun j _ => hB.isDiffAt (h2 j) (h3 j)).2 i]
    refine (norm_sum_le_of_le (n := fun _ => 4) _ fun j _ => ?_).trans (by norm_num)
    rw [hB.deriv (h2 j) (h3 j)]
    refine (norm_add_le_of_le (norm_outer _ _ _).le (norm_outer _ _ _).le).trans ?_
    have h4 := (h (quaternionBasis j)).2 i
    have h5 := (h' (quaternionBasis j)).2 i
    rw [quaternionBasis.norm_eq_one] at h4 h5
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, quaternionBasis.norm_eq_one]
    linarith

end FurtherProofs.InstantonKnot
