import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClassSpace

/-!
# A conjugacy class of `SU(2)`

The unit quaternions carry the invariant inner product of `ℍ`, and the class of `i` with the
inclusion as moment map is a quasi-Hamiltonian space on which the group acts non-trivially.

## Main results

* `LieGroup.exists_orthogonalStructure_unitQuaternions`: the inner product.
* `LieGroup.exists_quasiHamiltonianSpace_unitQuaternions`: the class as a space.
-/

open Metric
open scoped Quaternion Manifold ContDiff RealInnerProductSpace

noncomputable section

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

namespace LieGroup

/-- **The inner product of `ℍ`** is a positive invariant form on the Lie algebra of the unit
quaternions. -/
theorem exists_orthogonalStructure_unitQuaternions :
    ∃ m : OrthogonalStructure (𝓡 3) (sphere (0 : ℍ[ℝ]) 1), ∀ X, X ≠ 0 → 0 < m.form X X := by
  let D : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) →ₗ[ℝ] ℍ[ℝ] :=
    (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1).toLinearMap
  have hD : Function.Injective D := injective_mvfderiv_subtypeVal_sphere (1 : sphere (0 : ℍ[ℝ]) 1)
  have hpos : ∀ X, X ≠ 0 → 0 < ⟪D X, D X⟫ := fun X hX =>
    real_inner_self_pos.2 fun h => hX (hD (h.trans (map_zero D).symm))
  refine ⟨{
    form := ((innerₗ ℍ[ℝ]).compl₁₂ D D)
    nondegenerate := ⟨fun X h => ?_, fun X h => ?_⟩
    isSymm := ⟨fun X Y => real_inner_comm (D Y) (D X)⟩
    adjoint_invariant := fun P X Y => ?_ }, hpos⟩
  · by_contra hX
    exact (hpos X hX).ne' (h X)
  · by_contra hX
    exact (hpos X hX).ne' (h X)
  · let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ] (P : ℍ[ℝ])).comp
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (↑(P⁻¹) : ℍ[ℝ]))
    have hn : ∀ x, ‖L x‖ = ‖x‖ := fun x => by
      show ‖(P : ℍ[ℝ]) * (x * (↑(P⁻¹) : ℍ[ℝ]))‖ = ‖x‖
      rw [norm_mul, norm_mul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul, mul_one]
    let L' : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] := ⟨L.toLinearMap, hn⟩
    have hconj : ∀ Z, D (adjointRep (𝓡 3) P Z) = L (D Z) := fun Z => by
      have h1 : MDifferentiableAt (𝓡 3) (𝓡 3)
          (fun x : sphere (0 : ℍ[ℝ]) 1 => P * x * P⁻¹) 1 :=
        ((contMDiff_mul_right (I := 𝓡 3) (n := ∞) (a := P⁻¹)).comp
          (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := P))).contMDiffAt.mdifferentiableAt
            (by simp)
      have h2 : ∀ x : sphere (0 : ℍ[ℝ]) 1,
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x := fun x =>
        ((contMDiff_coe_sphere (m := ∞)) x).mdifferentiableAt (by simp)
      have e := mfderiv_comp_apply (1 : sphere (0 : ℍ[ℝ]) 1) (h2 _) h1 Z
      rw [show ((↑) ∘ fun x : sphere (0 : ℍ[ℝ]) 1 => P * x * P⁻¹) = L ∘ ((↑) :
          sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) from funext fun x => by
        show ((P * x * P⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = (P : ℍ[ℝ]) * (x * (↑(P⁻¹) : ℍ[ℝ]))
        rw [unitSphere.coe_mul, unitSphere.coe_mul, mul_assoc],
        mfderiv_comp_apply (1 : sphere (0 : ℍ[ℝ]) 1) L.mdifferentiableAt (h2 _) Z,
        ContinuousLinearMap.mfderiv_eq, show P * 1 * P⁻¹ = 1 by simp] at e
      exact e.symm
    show ⟪D (adjointRep (𝓡 3) P X), D (adjointRep (𝓡 3) P Y)⟫ = ⟪D X, D Y⟫
    rw [hconj, hconj]
    exact L'.inner_map_map _ _

/-- **A conjugacy class as an object**: its moment map is injective, takes the value `c`,
and has all its values in the class of `c`. -/
theorem exists_quasiHamiltonianSpace_conjugacyClass {E G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [CompactSpace G] (m : OrthogonalStructure 𝓘(ℝ, E) G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d),
      Function.Injective M.momentMap ∧ (∃ p, M.momentMap p = c) ∧
        ∀ p, IsConj c (M.momentMap p) := by
  obtain ⟨n, hch, hman, -, -, σ, -, -, hσ⟩ := exists_isQuasiHamiltonian_conjugacyClass m hm c
  exact ⟨n, { carrier := MulAction.orbit (ConjAct G) c
              chartedSpace := hch
              isManifold := hman
              mulAction := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
              form := σ
              momentMap := Subtype.val
              isQuasiHamiltonian := hσ },
    Subtype.val_injective, ⟨⟨c, MulAction.mem_orbit_self c⟩, rfl⟩,
    fun q => (ConjAct.mem_orbit_conjAct.1 q.2).symm⟩

/-- **A quasi-Hamiltonian space of `SU(2)`**: the class of a non-central element, with the
inclusion as moment map.  The group moves its points, the moment map is injective and its values
do not commute with the whole group. -/
theorem exists_quasiHamiltonianSpace_unitQuaternions :
    ∃ (m : OrthogonalStructure (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) (d : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d), (∀ X, X ≠ 0 → 0 < m.form X X) ∧ 0 < d ∧
      Function.Injective M.momentMap ∧ ∃ (g : sphere (0 : ℍ[ℝ]) 1) (p : M.carrier),
        g • p ≠ p ∧ g * M.momentMap p ≠ M.momentMap p * g := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure_unitQuaternions
  have hunit : ∀ q : ℍ[ℝ], Quaternion.normSq q = 1 → q ∈ sphere (0 : ℍ[ℝ]) 1 := fun q h => by
    rw [mem_sphere_zero_iff_norm]
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg q]
  have hi : (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 :=
    hunit _ (by simp [Quaternion.normSq_def'])
  have hj : (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 :=
    hunit _ (by simp [Quaternion.normSq_def'])
  let i : sphere (0 : ℍ[ℝ]) 1 := ⟨_, hi⟩
  let j : sphere (0 : ℍ[ℝ]) 1 := ⟨_, hj⟩
  have hne : j * i ≠ i * j := fun h => by
    have h' := congrArg (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).imK) h
    norm_num [i, j] at h'
  obtain ⟨d, M, hinj, ⟨p, hp⟩, -⟩ := exists_quasiHamiltonianSpace_conjugacyClass m hm i
  have hjp : j • p ≠ p := fun h => hne ?_
  refine ⟨m, d, M, hm, Nat.pos_of_ne_zero fun hd => hjp ?_, hinj, j, p, hjp, by
    rw [hp]; exact hne⟩
  · subst hd
    have : DiscreteTopology M.carrier := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
    have : ContMDiffSMul (𝓡 3) (𝓡 0) ∞ (sphere (0 : ℍ[ℝ]) 1) M.carrier :=
      M.isQuasiHamiltonian.contMDiffSMul
    have hc : Continuous fun g : sphere (0 : ℍ[ℝ]) 1 => g • p :=
      (contMDiff_id.smul (I := 𝓡 3) (I' := 𝓡 0) (n := ∞) (contMDiff_const (c := p))).continuous
    have : ConnectedSpace (sphere (0 : ℍ[ℝ]) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)
    exact (PreconnectedSpace.constant inferInstance hc (x := j) (y := 1)).trans (one_smul _ p)
  have h' := M.isQuasiHamiltonian.momentMap_smul j p
  rw [h, hp] at h'
  exact mul_inv_eq_iff_eq_mul.1 h'.symm

end LieGroup
