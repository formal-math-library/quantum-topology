/-
The divergence of a framed four-manifold in the flat coordinates of a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndForm

/-!
# The divergence on torus ends

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.turnAt Φ y`: the turn of the frame at the point with the
  coordinates `y`.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.pd_comp_coord`: derivatives of functions.
* `FurtherProofs.PropertyP.TorusEnd.sum_pd_turnAt`: the divergences of the fields of the frame.
* `FurtherProofs.PropertyP.TorusEnd.sum_pd_field`: the divergence of a field.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  (Φ : TorusEnd e G) {y : Space 4} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The turn of the frame at the point with the coordinates `y`. -/
def turnAt (y : Space 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Φ.turn (torusCoord Φ.length y).2

/-- It is smooth. -/
theorem contDiff_turnAt (i j : Fin 4) : ContDiff ℝ ∞ fun y => Φ.turnAt y i j :=
  (Φ.contDiff_turn i j).comp (contDiff_snd.comp (torusCoord Φ.length).contDiff)

/-- It is differentiable. -/
theorem differentiable_turnAt (i j : Fin 4) : Differentiable ℝ fun y => Φ.turnAt y i j :=
  (Φ.contDiff_turnAt i j).differentiable (by simp)

/-- Its rows are orthonormal. -/
theorem sum_turnAt_mul_turnAt (y : Space 4) (i j : Fin 4) :
    ∑ n, Φ.turnAt y i n * Φ.turnAt y j n = if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem (torusCoord Φ.length y).2)).1) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- Its columns are orthonormal. -/
theorem sum_turnAt_mul_turnAt' (y : Space 4) (k l : Fin 4) :
    ∑ i, Φ.turnAt y i k * Φ.turnAt y i l = if k = l then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem (torusCoord Φ.length y).2)).1) k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- **Derivatives of functions** in the coordinates of the end. -/
theorem pd_comp_coord {g : M → W} (hg : MDifferentiableAt I 𝓘(ℝ, W) g (Φ.coord y)) (hy : 0 < y 0)
    (k : Fin 4) : pd k (fun z => g (Φ.coord z)) y =
      ∑ j, Φ.turnAt y k j • frameDeriv e j g (Φ.coord y) := by
  have h := mfderiv_comp y hg (Φ.mdifferentiableAt_coord hy)
  rw [mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h (basisVec k)).trans ?_
  refine (congrArg (mfderiv I 𝓘(ℝ, W) g (Φ.coord y)) (Φ.mfderiv_coord hy k)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The structure functions of the frame** in the coordinates of the end. -/
theorem pd_turnAt_sub (he : IsLocalFrameOn I E ∞ e univ) (hy : 0 < y 0) (i j n : Fin 4) :
    pd i (fun z => Φ.turnAt z j n) y - pd j (fun z => Φ.turnAt z i n) y =
      -∑ k, ∑ l, Φ.turnAt y i k * Φ.turnAt y j l * structureFunction he k l n (Φ.coord y) := by
  let A : Fin 4 → M → ℍ[ℝ] := fun k _ => if k = n then 1 else 0
  have hA (i : Fin 4) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) := contMDiff_const
  have h := Φ.curv_form (he := he) hA hy i j
  have h1 (i : Fin 4) : EqOn (Φ.form he A i) (fun z => Φ.turnAt z i n • (1 : ℍ[ℝ]))
      (slab (Ioi 0)) := fun z hz => by
    rw [Φ.form_apply hz]
    simp [A, turnAt]
  have h2 (k i : Fin 4) : pd k (Φ.form he A i) y =
      pd k (fun z => Φ.turnAt z i n) y • (1 : ℍ[ℝ]) := by
    rw [pd_congr (isOpen_slab isOpen_Ioi) (h1 i) hy, pd_smul (Φ.differentiable_turnAt i n y)
      (differentiableAt_const _), pd_const, smul_zero, add_zero]
  have h3 (k l : Fin 4) : curvature he A k l (Φ.coord y) =
      -structureFunction he k l n (Φ.coord y) • (1 : ℍ[ℝ]) := by
    have h4 (k l : Fin 4) : frameDeriv e k (A l) (Φ.coord y) = 0 :=
      frameDeriv_fun_const e k (if l = n then (1 : ℍ[ℝ]) else 0) _
    have h5 : ⁅A k (Φ.coord y), A l (Φ.coord y)⁆ = 0 := by
      simp only [A, Ring.lie_def]
      split_ifs <;> simp
    rw [curvature, extDeriv, h4, h4, h5]
    simp [A]
  rw [curv, h2, h2, h1 i hy, h1 j hy, quaternionBracket_apply] at h
  refine smul_left_injective ℝ (one_ne_zero (α := ℍ[ℝ])) ?_
  simp only [h3, rotated, smul_smul, ← Finset.sum_smul, smul_mul_smul_comm, mul_one,
    mul_comm (Φ.turnAt y j n), sub_self, add_zero, ← sub_smul, mul_neg, Finset.sum_neg_distrib] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The derivative of the relation between the rows of the turn. -/
theorem sum_pd_turnAt_mul (k i j : Fin 4) :
    ∑ n, (pd k (fun z => Φ.turnAt z i n) y * Φ.turnAt y j n +
      Φ.turnAt y i n * pd k (fun z => Φ.turnAt z j n) y) = 0 := by
  have h1 : pd k (fun z => ∑ n, Φ.turnAt z i n * Φ.turnAt z j n) y = 0 := by
    simp only [sum_turnAt_mul_turnAt, pd_const]
  rw [← h1, pd_sum (f := fun n z => Φ.turnAt z i n * Φ.turnAt z j n) Finset.univ fun n _ =>
    (Φ.differentiable_turnAt i n y).fun_mul (Φ.differentiable_turnAt j n y)]
  exact Finset.sum_congr rfl fun n _ => (pd_mul (Φ.differentiable_turnAt i n y)
    (Φ.differentiable_turnAt j n y) k).symm

/-- **The divergences of the fields of the frame** in the coordinates of the end. -/
theorem sum_pd_turnAt (he : IsLocalFrameOn I E ∞ e univ) (hy : 0 < y 0) (m : Fin 4) :
    ∑ i, pd i (fun z => Φ.turnAt z i m) y = frameDivergence he m (Φ.coord y) := by
  have h1 (j : Fin 4) : ∑ n, (∑ i, pd i (fun z => Φ.turnAt z i n) y) * Φ.turnAt y j n =
      ∑ n, frameDivergence he n (Φ.coord y) * Φ.turnAt y j n := by
    have h2 : ∑ i, ∑ n, Φ.turnAt y i n * (pd i (fun z => Φ.turnAt z j n) y -
        pd j (fun z => Φ.turnAt z i n) y) =
        -∑ n, (∑ i, pd i (fun z => Φ.turnAt z i n) y) * Φ.turnAt y j n := by
      have h4 (i : Fin 4) : ∑ n, Φ.turnAt y i n * pd j (fun z => Φ.turnAt z i n) y = 0 := by
        have h5 := Φ.sum_pd_turnAt_mul (y := y) j i i
        simp only [mul_comm (pd j _ y), ← two_mul, ← Finset.mul_sum] at h5
        exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
      have h5 (i : Fin 4) : ∑ n, Φ.turnAt y i n * pd i (fun z => Φ.turnAt z j n) y =
          -∑ n, pd i (fun z => Φ.turnAt z i n) y * Φ.turnAt y j n := by
        have h6 := Φ.sum_pd_turnAt_mul (y := y) i i j
        rw [Finset.sum_add_distrib, add_comm] at h6
        exact eq_neg_of_add_eq_zero_left h6
      simp only [mul_sub, Finset.sum_sub_distrib, h4, h5, sub_zero, Finset.sum_neg_distrib,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    have h3 : ∑ i, ∑ n, Φ.turnAt y i n * (pd i (fun z => Φ.turnAt z j n) y -
        pd j (fun z => Φ.turnAt z i n) y) =
        -∑ n, frameDivergence he n (Φ.coord y) * Φ.turnAt y j n := by
      simp only [Φ.pd_turnAt_sub he hy, mul_neg, Finset.sum_neg_distrib, neg_inj]
      have h4 : ∑ i, ∑ n, Φ.turnAt y i n * ∑ k, ∑ l, Φ.turnAt y i k * Φ.turnAt y j l *
          structureFunction he k l n (Φ.coord y) =
          ∑ n, ∑ k, (∑ i, Φ.turnAt y i n * Φ.turnAt y i k) *
            ∑ l, Φ.turnAt y j l * structureFunction he k l n (Φ.coord y) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h4]
      simp only [sum_turnAt_mul_turnAt', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, frameDivergence, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact neg_inj.1 (h2.symm.trans h3)
  have h4 (f : Fin 4 → ℝ) : ∑ j, (∑ n, f n * Φ.turnAt y j n) * Φ.turnAt y j m = f m := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, sum_turnAt_mul_turnAt']
  rw [← h4 fun n => ∑ i, pd i (fun z => Φ.turnAt z i n) y, ← h4 fun n => frameDivergence he n _]
  simp only [h1]

/-- **The divergence of a field** in the coordinates of the end. -/
theorem sum_pd_field (he : IsLocalFrameOn I E ∞ e univ) (hy : 0 < y 0) {X : Fin 4 → M → W}
    (hX : ∀ l, MDifferentiableAt I 𝓘(ℝ, W) (X l) (Φ.coord y)) :
    ∑ k, pd k (fun z => ∑ l, Φ.turnAt z k l • X l (Φ.coord z)) y =
      ∑ l, (frameDeriv e l (X l) (Φ.coord y) +
        frameDivergence he l (Φ.coord y) • X l (Φ.coord y)) := by
  have hXd (l : Fin 4) : DifferentiableAt ℝ (fun z => X l (Φ.coord z)) y :=
    mdifferentiableAt_iff_differentiableAt.1 ((hX l).comp y (Φ.mdifferentiableAt_coord hy))
  have h1 (k : Fin 4) : pd k (fun z => ∑ l, Φ.turnAt z k l • X l (Φ.coord z)) y =
      ∑ l, (pd k (fun z => Φ.turnAt z k l) y • X l (Φ.coord y) +
        ∑ j, (Φ.turnAt y k l * Φ.turnAt y k j) • frameDeriv e j (X l) (Φ.coord y)) := by
    refine (pd_sum (f := fun l z => Φ.turnAt z k l • X l (Φ.coord z)) Finset.univ (fun l _ =>
      (Φ.differentiable_turnAt k l y).fun_smul (hXd l)) k).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pd_smul (Φ.differentiable_turnAt k l y) (hXd l), Φ.pd_comp_coord (hX l) hy, Finset.smul_sum]
    simp only [smul_smul]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, Φ.sum_pd_turnAt he hy, Finset.sum_comm, add_comm]
  simp only [← Finset.sum_smul, sum_turnAt_mul_turnAt', ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

end FurtherProofs.PropertyP.TorusEnd
