/-
Isomorphisms of bundles of quaternion algebras which are near to linear maps.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Matrices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotationPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame

/-!
# The nearest isomorphism

A linear map between the fibres of two bundles of quaternion algebras which is near to an
isomorphism of algebras has a nearest one: the rotation in the polar decomposition of its imaginary
part.  If the linear maps depend smoothly on the point, so do the isomorphisms.

## Main definitions

* `FurtherProofs.InstantonKnot.imMatrix`: the imaginary part of a linear map.
* `FurtherProofs.InstantonKnot.nearestTurn`: the nearest isomorphism.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_det_imMatrix_pos`: linear maps near isomorphisms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isCovered_nearestTurn`: **the isomorphism of the
  bundles**.
-/

open scoped Manifold ContDiff Quaternion Matrix RealInnerProductSpace Topology
open Set Manifold Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The basis of the quaternions. -/
def quaternionBasis : OrthonormalBasis (Fin 4) ℝ ℍ[ℝ] := .ofRepr Quaternion.linearIsometryEquivTuple

/-- The imaginary part of the linear map with the values `v` on the basis. -/
def imMatrix (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => ⟪quaternionBasis i.succ, v j.succ⟫

/-- The isomorphism which is nearest to the linear map with the values `v` on the basis. -/
def nearestTurn (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionRotation
    ⟨cylinderTurn (rotationPart (imMatrix v)), cylinderTurn_mem (rotationPart_mem _)⟩

theorem nearestTurn_mul (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (p q : ℍ[ℝ]) :
    nearestTurn v (p * q) = nearestTurn v p * nearestTurn v q := by
  simp only [nearestTurn, quaternionRotation_apply,
    PropertyP.quaternionTurn_mul (cylinderTurn_mem (rotationPart_mem _))]

/-- The rotation of the imaginary part by a matrix. -/
private def turnBy (R : Matrix (Fin 3) (Fin 3) ℝ) (p : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨p.re, R 0 0 * p.imI + R 0 1 * p.imJ + R 0 2 * p.imK,
    R 1 0 * p.imI + R 1 1 * p.imJ + R 1 2 * p.imK, R 2 0 * p.imI + R 2 1 * p.imJ + R 2 2 * p.imK⟩

private theorem nearestTurn_apply (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (p : ℍ[ℝ]) :
    nearestTurn v p = turnBy (rotationPart (imMatrix v)) p := by
  rw [nearestTurn, quaternionRotation_apply, quaternionTurn_cylinderTurn (rotationPart_mem _)]
  rfl

private theorem turnBy_mul (R S : Matrix (Fin 3) (Fin 3) ℝ) (p : ℍ[ℝ]) :
    turnBy (R * S) p = turnBy R (turnBy S p) := by
  refine Quaternion.ext _ _ rfl ?_ ?_ ?_ <;>
  · simp [turnBy, Matrix.mul_apply, Fin.sum_univ_three]
    ring

private theorem turnBy_one (p : ℍ[ℝ]) : turnBy 1 p = p := by
  refine Quaternion.ext _ _ rfl ?_ ?_ ?_ <;> simp [turnBy]

/-- Automorphisms of the quaternions are rotations. -/
private theorem exists_turnBy_eq {Φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hΦ : ∀ p q, Φ (p * q) = Φ p * Φ q) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ p, Φ p = turnBy R p := by
  obtain ⟨g, -, hg⟩ := exists_conj_of_map_mul (P := EuclideanSpace ℝ (Fin 0)) isOpen_univ
    convex_univ (τ := fun _ => Φ) (fun _ => hΦ) fun _ => contDiffOn_const
  obtain ⟨h1, h2⟩ := hg 0 trivial
  refine ⟨_, Gauge.rotationMatrix_mem_specialOrthogonalGroup h1, fun p => ?_⟩
  have h3 : Quaternion.normSq (g 0) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, h1, mul_one]
  have h4 : (g 0)⁻¹ = star (g 0) := inv_eq_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, h3, Quaternion.coe_one])
  rw [h2, h4]
  rw [Quaternion.normSq_def'] at h3
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · simp only [turnBy, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linear_combination p.re * h3
  all_goals
    simp [turnBy, Gauge.rotationMatrix]
    ring

private theorem inner_quaternionBasis (i : Fin 4) (p : ℍ[ℝ]) :
    ⟪quaternionBasis i, p⟫ = Quaternion.linearIsometryEquivTuple p i :=
  (quaternionBasis.repr_apply_apply p i).symm

private theorem inner_turnBy (R : Matrix (Fin 3) (Fin 3) ℝ) (p : ℍ[ℝ]) (i : Fin 3) :
    ⟪quaternionBasis i.succ, turnBy R p⟫ = ∑ j, R i j * ⟪quaternionBasis j.succ, p⟫ := by
  simp only [inner_quaternionBasis, Fin.sum_univ_three]
  fin_cases i <;> rfl

/-- The linear map with the values `v` on the basis, after changes of both fibres. -/
def changeValues (Φ Φ' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => ∑ j, ⟪quaternionBasis i, Φ (quaternionBasis j)⟫ • Φ' (v j)

variable {Φ Φ' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

private theorem imMatrix_changeValues {R R' : Matrix (Fin 3) (Fin 3) ℝ} (hR : ∀ p, Φ p = turnBy R p)
    (hR' : ∀ p, Φ' p = turnBy R' p) : imMatrix (changeValues Φ Φ' v) = R' * imMatrix v * Rᵀ := by
  ext i j
  have h1 (l : Fin 4) : ⟪quaternionBasis j.succ, Φ (quaternionBasis l)⟫ =
      ∑ m, R j m * if m.succ = l then 1 else 0 := by
    simp only [hR, inner_turnBy, quaternionBasis.inner_eq_ite]
  have h2 : ⟪quaternionBasis i.succ, changeValues Φ Φ' v j.succ⟫ =
      ∑ l, (∑ m, R j m * if m.succ = l then 1 else 0) * ⟪quaternionBasis i.succ, Φ' (v l)⟫ := by
    simp only [changeValues, inner_sum, real_inner_smul_right, h1]
  refine h2.trans ?_
  rw [Fin.sum_univ_succ]
  simp only [hR', inner_turnBy, Fin.succ_ne_zero, Fin.succ_inj, mul_ite, mul_one, mul_zero,
    if_false, Finset.sum_const_zero, zero_mul, zero_add, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  simp only [imMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **Automorphisms of both fibres** carry nearest isomorphisms to nearest ones. -/
theorem nearestTurn_changeValues (hΦ : ∀ p q, Φ (p * q) = Φ p * Φ q)
    (hΦ' : ∀ p q, Φ' (p * q) = Φ' p * Φ' q) (h0 : 0 < (imMatrix v).det) :
    0 < (imMatrix (changeValues Φ Φ' v)).det ∧
      ∀ p, nearestTurn (changeValues Φ Φ' v) (Φ p) = Φ' (nearestTurn v p) := by
  obtain ⟨R, hR, h1⟩ := exists_turnBy_eq hΦ
  obtain ⟨R', hR', h1'⟩ := exists_turnBy_eq hΦ'
  have h2 := imMatrix_changeValues (v := v) h1 h1'
  refine ⟨?_, fun p => ?_⟩
  · rw [h2, det_mul, det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.1 hR).2,
      (mem_specialOrthogonalGroup_iff.1 hR').2, one_mul, mul_one]
    exact h0
  · rw [nearestTurn_apply, h2, rotationPart_mul_mul h0 hR' (transpose_mem hR), h1, h1',
      nearestTurn_apply, ← turnBy_mul, ← turnBy_mul, mul_assoc, mul_assoc,
      (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1, mul_one]

private theorem imMatrix_quaternionBasis : imMatrix (WithLp.toLp 2 quaternionBasis) = 1 := by
  ext i j
  exact (quaternionBasis.inner_eq_ite _ _).trans (by simp [Matrix.one_apply])

/-- The identity is its own nearest isomorphism. -/
theorem nearestTurn_quaternionBasis :
    nearestTurn (WithLp.toLp 2 quaternionBasis) = .refl ℝ ℍ[ℝ] := by
  refine LinearIsometryEquiv.ext fun p => ?_
  rw [nearestTurn_apply, imMatrix_quaternionBasis, rotationPart_eq_one .one, turnBy_one]
  rfl

/-- Linear maps which are near to automorphisms have a nearest one. -/
theorem exists_forall_det_imMatrix_pos : ∃ ε > 0, ∀ (Φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]), (∀ p q, Φ (p * q) = Φ p * Φ q) →
      ‖v - WithLp.toLp 2 fun i => Φ (quaternionBasis i)‖ ≤ ε → 0 < (imMatrix v).det := by
  have h1 : Continuous fun v => (imMatrix v).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (innerSL ℝ (quaternionBasis i.succ)).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℍ[ℝ]) j.succ)
  obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_lt continuous_const
    h1).mem_nhds (show 0 < (imMatrix (WithLp.toLp 2 quaternionBasis)).det by
      simp [imMatrix_quaternionBasis]))
  have h4 (Ψ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
      changeValues (.refl ℝ ℍ[ℝ]) Ψ v = WithLp.toLp 2 fun i => Ψ (v i) := by
    simp [changeValues, quaternionBasis.inner_eq_ite]
  refine ⟨ε, hε, fun Φ v hΦ hv => ?_⟩
  have h5 := (nearestTurn_changeValues (Φ := .refl ℝ ℍ[ℝ])
    (v := WithLp.toLp 2 fun i => Φ.symm (v i)) (fun _ _ => rfl) hΦ (h3 ?_)).1
  · simpa only [h4, LinearIsometryEquiv.apply_symm_apply] using h5
  · rw [mem_closedBall_iff_norm]
    refine le_of_eq_of_le ?_ hv
    simp only [PiLp.norm_eq_of_L2, PiLp.sub_apply]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Φ.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The nearest isomorphisms depend smoothly on the linear maps. -/
theorem contMDiffAt_nearestTurn {v : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M}
    (hv : ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) ∞ v x) (h0 : 0 < (imMatrix (v x)).det)
    (p : ℍ[ℝ]) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => nearestTurn (v y) p) x := by
  have h1 (i j : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => imMatrix (v y) i j) x :=
    ((innerSL ℝ (quaternionBasis i.succ)) ∘L (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j.succ :
      _ →L[ℝ] ℍ[ℝ])).contMDiff.contMDiffAt.comp x hv
  have h2 (i : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => ∑ j, rotationPart (imMatrix (v y)) i j * ⟪quaternionBasis j.succ, p⟫) x :=
    contMDiffAt_finsetSum fun j _ => (contMDiffAt_rotationPart h1 h0 i j).mul contMDiffAt_const
  have h3 (y : M) : nearestTurn (v y) p = ⟪quaternionBasis 0, p⟫ • quaternionBasis 0 +
      ∑ i : Fin 3, (∑ j, rotationPart (imMatrix (v y)) i j * ⟪quaternionBasis j.succ, p⟫) •
        quaternionBasis i.succ := by
    conv_lhs => rw [nearestTurn_apply, ← quaternionBasis.sum_repr' (turnBy _ p), Fin.sum_univ_succ]
    simp only [inner_turnBy]
    rw [inner_quaternionBasis, inner_quaternionBasis]
    rfl
  simp only [h3]
  exact contMDiffAt_const.add (contMDiffAt_finsetSum fun i _ => (h2 i).smul contMDiffAt_const)

variable [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- **Linear maps which are near to isomorphisms** give an isomorphism of the bundles. -/
theorem QuaternionBundle.isCovered_nearestTurn {F F' : QuaternionBundle T}
    {s : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hs : ∀ x, (F'.toMetricBundle.tensor (F.matrices quaternionBasis)).IsSmoothAt s x)
    (h0 : ∀ x, 0 < (imMatrix (s x)).det) :
    F.IsCovered F'.toMetricBundle (.refl M) fun x => nearestTurn (s x) := by
  intro k l x _ hk hl
  have h1 (y : M) := nearestTurn_changeValues (F.turn_mul l y) (F'.turn_mul l y) (h0 y)
  refine contMDiffAt_clm_of_apply fun p => ?_
  have h2 := contMDiffAt_nearestTurn ((MetricBundle.isSmoothAt_iff hl).1 (hs x)) (h1 x).1 p
  refine ((F'.contMDiffAt_change hk hl).clm_apply h2).congr_of_eventuallyEq (.of_forall fun y => ?_)
  have h3 := (h1 y).2 ((F.turn l y).symm p)
  rw [LinearIsometryEquiv.apply_symm_apply] at h3
  refine (congrArg (F'.turn k y) ?_).trans (F'.change_apply k l y _).symm
  refine (F'.turn l y).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact h3.symm

end FurtherProofs.InstantonKnot
