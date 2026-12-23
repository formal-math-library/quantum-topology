import Canon.Lemmas.HigherFusion.Ribbon.Examples.PlanePaths
import Canon.Lemmas.HigherFusion.Ribbon.RowPairs
import Canon.Lemmas.Topology.PuncturedSpace
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Loops of frames of space

Every loop of matrices of positive determinant in space is homotopic, keeping the ends, to some
number of turns about the vertical axis.  Its last column is a loop of non-zero vectors, so it
contracts, and shears from each vector to a near one lift the contraction; then the last row is
cleared, and in the plane the anticonformal part shrinks and the logarithm of the conformal part
is straightened.

## Main definitions and results

* `HigherFusion.turn`: the rotations about the vertical axis.
* `HigherFusion.LoopLinked`: homotopy of loops of frames, in finitely many steps.
* `HigherFusion.exists_loopLinked_turn`: the theorem.
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

/-- The rotation about the vertical axis. -/
def turn (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  blockMatrix (complexMatrix (Complex.exp (θ * Complex.I))) 1

/-- The determinant of a turn is one. -/
theorem det_turn (θ : ℝ) : (turn θ).det = 1 := by
  rw [turn, det_blockMatrix, det_complexMatrix, mul_one, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Turns depend continuously on the angle. -/
@[fun_prop]
theorem continuous_turn {X : Type*} [TopologicalSpace X] {θ : X → ℝ} (h : Continuous θ) :
    Continuous fun x => turn (θ x) :=
  continuous_blockMatrix (continuous_complexMatrix (by fun_prop)) continuous_const

/-- Whole turns are the unit. -/
theorem turn_two_pi_mul_int (n : ℤ) : turn (2 * Real.pi * n) = 1 := by
  rw [turn, show (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, complexMatrix_one, blockMatrix_one]

/-- One step of a homotopy of loops of frames. -/
def LoopStep (γ γ' : unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ H : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ,
    Continuous (Function.uncurry H) ∧ H 0 = γ ∧ H 1 = γ' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, H t 0 = 1 ∧ H t 1 = 1 ∧ ∀ s, 0 < (H t s).det

/-- Homotopy of loops of frames, in finitely many steps. -/
def LoopLinked : (unitInterval → Matrix (Fin 3) (Fin 3) ℝ) →
    (unitInterval → Matrix (Fin 3) (Fin 3) ℝ) → Prop :=
  Relation.EqvGen LoopStep

/-- The shear that takes a vector to another. -/
def shear (v w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Matrix.vecMulVec (w - v) ((v ⬝ᵥ v)⁻¹ • v)

/-- The shear takes the first vector to the second. -/
theorem shear_mulVec {v : Fin 3 → ℝ} (w : Fin 3 → ℝ) (hv : v ≠ 0) : shear v w *ᵥ v = w := by
  rw [shear, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, smul_dotProduct,
    smul_eq_mul, inv_mul_cancel₀ (dotProduct_self_pos hv).ne', MulOpposite.op_one,
    one_smul, add_sub_cancel]

/-- The shear of a vector to itself is the unit. -/
theorem shear_self (v : Fin 3 → ℝ) : shear v v = 1 := by
  simp [shear]

/-- The determinant of a shear is the quotient of the scalar products. -/
theorem det_shear {v : Fin 3 → ℝ} (w : Fin 3 → ℝ) (hv : v ≠ 0) :
    (shear v w).det = (v ⬝ᵥ w) / (v ⬝ᵥ v) := by
  have h0 : v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos hv).ne'
  rw [shear, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    smul_dotProduct, dotProduct_sub, smul_eq_mul]
  field_simp
  ring

/-- The product of the shears along a sequence of families of vectors. -/
def shearChain {X : Type*} (v : ℕ → X → Fin 3 → ℝ) : ℕ → X → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => fun _ => 1
  | k + 1 => fun x => shear (v k x) (v (k + 1) x) * shearChain v k x

/-- The product of shears is continuous. -/
theorem continuous_shearChain {X : Type*} [TopologicalSpace X] {v : ℕ → X → Fin 3 → ℝ}
    (hv : ∀ k, Continuous (v k)) (h0 : ∀ k x, v k x ≠ 0) :
    ∀ k, Continuous (shearChain v k)
  | 0 => continuous_const
  | k + 1 => by
    have hd : Continuous fun x => (v k x ⬝ᵥ v k x)⁻¹ :=
      Continuous.inv₀ ((hv k).dotProduct (hv k)) fun x =>
        (dotProduct_self_pos (h0 k x)).ne'
    exact (continuous_const.add (Continuous.matrix_vecMulVec ((hv (k + 1)).sub (hv k))
      (hd.smul (hv k)))).mul (continuous_shearChain hv h0 k)

/-- When neighbours have positive scalar products the product takes the first vector to the last
through a matrix of positive determinant. -/
theorem shearChain_spec {X : Type*} {v : ℕ → X → Fin 3 → ℝ} (h0 : ∀ k x, v k x ≠ 0) (x : X)
    (hdot : ∀ k, 0 < v k x ⬝ᵥ v (k + 1) x) :
    ∀ k, 0 < (shearChain v k x).det ∧ shearChain v k x *ᵥ v 0 x = v k x
  | 0 => by simp [shearChain]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := shearChain_spec h0 x hdot k
    refine ⟨?_, ?_⟩
    · rw [shearChain, Matrix.det_mul, det_shear _ (h0 k x)]
      exact mul_pos (div_pos (hdot k) (dotProduct_self_pos (h0 k x))) h1
    · rw [shearChain, ← Matrix.mulVec_mulVec, h2, shear_mulVec _ (h0 k x)]

/-- When the vectors do not move the product is the unit. -/
theorem shearChain_eq_one {X : Type*} {v : ℕ → X → Fin 3 → ℝ} (x : X)
    (h : ∀ k, v (k + 1) x = v k x) : ∀ k, shearChain v k x = 1
  | 0 => rfl
  | k + 1 => by simp only [shearChain, h, shear_self, one_mul, shearChain_eq_one x h k]

/-- The clamped steps from zero to a time. -/
def timeStep (N k : ℕ) (t : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (min (max t 0) ((k : ℝ) / (N + 1)))

/-- The first step is zero. -/
theorem timeStep_zero (N : ℕ) (t : ℝ) : timeStep N 0 t = 0 := by
  simp only [timeStep, Nat.cast_zero, zero_div]
  exact projIcc_of_le_left _ (min_le_right _ _)

/-- The last step is the time. -/
theorem timeStep_last (N : ℕ) (t : ℝ) :
    timeStep N (N + 1) t = projIcc 0 1 zero_le_one t := by
  simp only [timeStep, Nat.cast_succ, div_self (show (N : ℝ) + 1 ≠ 0 by positivity)]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, min_eq_left zero_le_one, projIcc_of_le_left _ h,
      projIcc_of_le_left _ le_rfl]
  · rw [max_eq_left h]
    rcases le_total t 1 with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, projIcc_of_right_le _ h1, projIcc_of_right_le _ le_rfl]

/-- Neighbouring steps are close. -/
theorem dist_timeStep_le (N k : ℕ) (t : ℝ) :
    dist (timeStep N (k + 1) t) (timeStep N k t) ≤ 1 / ((N : ℝ) + 1) := by
  refine (abs_projIcc_sub_projIcc zero_le_one).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  push_cast
  rw [sub_self, abs_zero, ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
  exact max_le (by positivity) le_rfl

/-- A homotopy of non-zero vectors lifts to products of shears. -/
theorem exists_lift_homotopy (F : unitInterval × unitInterval → Fin 3 → ℝ) (hF : Continuous F)
    (h0 : ∀ p, F p ≠ 0) :
    ∃ P : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ, Continuous (Function.uncurry P) ∧
      P 0 = (fun _ => 1) ∧
      (∀ t s, 0 < (P t s).det ∧
        P t s *ᵥ F (0, s) = F (projIcc 0 1 zero_le_one t, s)) ∧
      ∀ s, (∀ u, F (u, s) = F (0, s)) → ∀ t, P t s = 1 := by
  let G : (unitInterval × unitInterval) × unitInterval → ℝ := fun p =>
    F p.1 ⬝ᵥ F (p.2, p.1.2)
  have hG : Continuous G := (hF.comp continuous_fst).dotProduct
    (hF.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  obtain ⟨m, hm, hmle⟩ := isCompact_univ.exists_forall_le'
    (f := fun p : unitInterval × unitInterval => G (p, p.1)) (a := 0)
    (hG.comp (continuous_id.prodMk continuous_fst)).continuousOn
    fun p _ => dotProduct_self_pos (h0 p)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hG) m hm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let v : ℕ → ℝ × unitInterval → Fin 3 → ℝ := fun k p => F (timeStep N k p.1, p.2)
  have hv : ∀ k, Continuous (v k) := fun k => hF.comp
    (((show Continuous (timeStep N k) from continuous_projIcc.comp
      ((continuous_id.max continuous_const).min continuous_const)).comp continuous_fst).prodMk
        continuous_snd)
  have hdot : ∀ (x : ℝ × unitInterval) k, 0 < v k x ⬝ᵥ v (k + 1) x := fun x k => by
    have h1 := hclose (a := ((timeStep N k x.1, x.2), timeStep N (k + 1) x.1))
      (b := ((timeStep N k x.1, x.2), timeStep N k x.1)) (by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ ((dist_timeStep_le N k x.1).trans_lt hN))
    have h2 := hmle (timeStep N k x.1, x.2) trivial
    rw [Real.dist_eq] at h1
    have h3 := (abs_lt.1 h1).1
    change 0 < G ((timeStep N k x.1, x.2), timeStep N (k + 1) x.1)
    linarith
  have hspec := fun x => shearChain_spec (v := v) (fun k y => h0 _) x (hdot x) (N + 1)
  refine ⟨fun t s => shearChain v (N + 1) (t, s), continuous_shearChain hv (fun k y => h0 _) _,
    funext fun s => shearChain_eq_one _ (fun k => ?_) _, fun t s => ⟨(hspec (t, s)).1, ?_⟩,
    fun s hs t => shearChain_eq_one _ (fun k => ?_) _⟩
  · have : ∀ j, timeStep N j 0 = 0 := fun j => projIcc_of_le_left _ (by simp)
    simp only [v, this]
  · have := (hspec (t, s)).2
    simp only [v, timeStep_zero, timeStep_last] at this
    exact this
  · exact (hs _).trans (hs _).symm

/-- A loop of frames is homotopic to one that fixes the vertical vector. -/
theorem exists_loopStep_fixed {γ : unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hc : Continuous γ)
    (h0 : γ 0 = 1) (h1 : γ 1 = 1) (hd : ∀ s, 0 < (γ s).det) :
    ∃ γ', LoopStep γ γ' ∧ Continuous γ' ∧ γ' 0 = 1 ∧ γ' 1 = 1 ∧ (∀ s, 0 < (γ' s).det) ∧
      ∀ s, γ' s *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
  have := simplyConnectedSpace_pi_ne_zero (n := 2) le_rfl
  let e : {v : Fin (2 + 1) → ℝ // v ≠ 0} := ⟨Pi.single 2 1, by simp [Pi.single_eq_zero_iff]⟩
  have hne : ∀ s, γ s *ᵥ Pi.single 2 1 ≠ 0 := fun s h =>
    (hd s).ne' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, e.2, h⟩)
  let col : Path e e :=
    { toFun := fun s => ⟨γ s *ᵥ Pi.single 2 1, hne s⟩
      continuous_toFun := (hc.matrix_mulVec continuous_const).subtype_mk _
      source' := Subtype.ext (by simp only [e, h0, Matrix.one_mulVec])
      target' := Subtype.ext (by simp only [e, h1, Matrix.one_mulVec]) }
  obtain ⟨Ψ⟩ := SimplyConnectedSpace.paths_homotopic col (Path.refl e)
  let F : unitInterval × unitInterval → Fin 3 → ℝ := fun p => (Ψ p).1
  have hF0 : ∀ s, F (0, s) = γ s *ᵥ Pi.single 2 1 := fun s =>
    congrArg Subtype.val (Ψ.apply_zero s)
  obtain ⟨P, hPc, hP0, hPv, hPfix⟩ :=
    exists_lift_homotopy F (continuous_subtype_val.comp Ψ.continuous) fun p => (Ψ p).2
  have hends : ∀ s, s = 0 ∨ s = 1 → ∀ u, F (u, s) = F (0, s) := by
    rintro s (rfl | rfl) u
    · exact (congrArg Subtype.val (Ψ.source u)).trans (congrArg Subtype.val (Ψ.source 0)).symm
    · exact (congrArg Subtype.val (Ψ.target u)).trans (congrArg Subtype.val (Ψ.target 0)).symm
  refine ⟨fun s => P 1 s * γ s, ⟨fun t s => P t s * γ s, hPc.mul (hc.comp continuous_snd),
    funext fun s => (congrArg (fun f => f s * γ s) hP0).trans (one_mul _), rfl, fun t _ =>
      ⟨?_, ?_, fun s => ?_⟩⟩, ?_, ?_, ?_,
    fun s => ?_, fun s => ?_⟩
  · dsimp only
    rw [hPfix 0 (hends 0 (Or.inl rfl)), h0, one_mul]
  · dsimp only
    rw [hPfix 1 (hends 1 (Or.inr rfl)), h1, one_mul]
  · rw [Matrix.det_mul]
    exact mul_pos (hPv t s).1 (hd s)
  · exact (hPc.comp (Continuous.prodMk_right 1)).mul hc
  · dsimp only
    rw [hPfix 0 (hends 0 (Or.inl rfl)), h0, one_mul]
  · dsimp only
    rw [hPfix 1 (hends 1 (Or.inr rfl)), h1, one_mul]
  · rw [Matrix.det_mul]
    exact mul_pos (hPv 1 s).1 (hd s)
  · rw [← Matrix.mulVec_mulVec, ← hF0, (hPv 1 s).2, projIcc_of_right_le _ le_rfl]
    exact congrArg Subtype.val (Ψ.apply_one s)

/-- A loop of frames that fixes the vertical vector is homotopic to a loop in the plane. -/
theorem exists_loopStep_planar {γ : unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hc : Continuous γ)
    (h0 : γ 0 = 1) (h1 : γ 1 = 1) (hd : ∀ s, 0 < (γ s).det)
    (he : ∀ s, γ s *ᵥ Pi.single 2 1 = Pi.single 2 1) :
    ∃ A : unitInterval → Matrix (Fin 2) (Fin 2) ℝ, LoopStep γ (fun s => blockMatrix (A s) 1) ∧
      Continuous A ∧ A 0 = 1 ∧ A 1 = 1 ∧ ∀ s, 0 < (A s).det := by
  let A : unitInterval → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    (γ s).submatrix Fin.castSucc Fin.castSucc
  have hA : Continuous A := hc.matrix_submatrix _ _
  have hcol : ∀ s i, γ s i 2 = (Pi.single 2 1 : Fin 3 → ℝ) i := fun s i => by
    rw [← congrFun (he s) i]
    simp
  have hdet : ∀ s, (A s).det = (γ s).det := fun s => by
    simp [A, Matrix.det_fin_two, Matrix.det_fin_three, hcol]
  let H : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun t s =>
    (1 - t) • γ s + t • blockMatrix (A s) 1
  have hHc : Continuous (Function.uncurry H) := by
    simp only [H]
    fun_prop
  refine ⟨A, ⟨H, hHc, ?_, ?_, fun t _ => ⟨?_, ?_, fun s => ?_⟩⟩, hA, ?_, ?_,
    fun s => (hd s).trans_eq (hdet s).symm⟩
  · funext s; simp [H]
  · funext s; simp [H]
  · simp [H, h0, A, Matrix.submatrix_one _ (Fin.castSucc_injective 2), blockMatrix_one, ← add_smul]
  · simp [H, h1, A, Matrix.submatrix_one _ (Fin.castSucc_injective 2), blockMatrix_one, ← add_smul]
  · have : (H t s).det = (γ s).det := by
      simp [H, A, blockMatrix, Matrix.det_fin_three, hcol]
      ring
    rw [this]
    exact hd s
  · simp [A, h0, Matrix.submatrix_one _ (Fin.castSucc_injective 2)]
  · simp [A, h1, Matrix.submatrix_one _ (Fin.castSucc_injective 2)]

/-- A loop in the plane is homotopic to turns. -/
theorem exists_loopLinked_of_planar {A : unitInterval → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Continuous A) (h0 : A 0 = 1) (h1 : A 1 = 1) (hd : ∀ s, 0 < (A s).det) :
    ∃ n : ℤ, LoopLinked (fun s => blockMatrix (A s) 1)
      fun s => turn (2 * Real.pi * n * s) := by
  let z : unitInterval → ℂ := fun s => conformalPart (A s)
  have hzc : Continuous z :=
    ((Complex.continuous_ofReal.comp (show Continuous fun s => (A s 0 0 + A s 1 1) / 2 by
      fun_prop)).add ((Complex.continuous_ofReal.comp (show Continuous fun s =>
        (A s 1 0 - A s 0 1) / 2 by fun_prop)).mul continuous_const)).congr fun s => by
          change (((A s 0 0 + A s 1 1) / 2 : ℝ) : ℂ) +
            (((A s 1 0 - A s 0 1) / 2 : ℝ) : ℂ) * Complex.I = _
          apply Complex.ext <;> simp [z, conformalPart]
  have hz1 : conformalPart 1 = 1 := by
    apply Complex.ext <;> simp [conformalPart]
  let zc : C(unitInterval, {w : ℂ // w ≠ 0}) :=
    ⟨fun s => ⟨z s, conformalPart_ne_zero (hd s)⟩, hzc.subtype_mk _⟩
  have hstart : zc 0 = (⟨_, (0 : ℂ).exp_ne_zero⟩ : {w : ℂ // w ≠ 0}) :=
    Subtype.ext (by simp [zc, z, h0, hz1])
  obtain ⟨Γ, hΓ, hΓ0⟩ := Complex.isCoveringMap_exp.exists_path_lifts zc 0 hstart
  have hexp : ∀ s, Complex.exp (Γ s) = z s := fun s => congrArg Subtype.val (congrFun hΓ s)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((hexp 1).trans (by simp [z, h1, hz1]))
  refine ⟨n, Relation.EqvGen.trans _ (fun s => blockMatrix (complexMatrix (z s)) 1) _
    (.rel _ _ ?_) (.rel _ _ ?_)⟩
  · refine ⟨fun t s => blockMatrix (complexMatrix (z s) +
      (1 - max 0 (min 1 t)) • anticonformalPart (A s)) 1, ?_, ?_, ?_,
      fun t ht => ⟨?_, ?_, fun s => ?_⟩⟩
    · refine continuous_blockMatrix (((continuous_complexMatrix hzc).comp continuous_snd).add
        (Continuous.smul (show Continuous fun p : ℝ × unitInterval => 1 - max 0 (min 1 p.1) by
          fun_prop) (Continuous.comp (g := fun s => anticonformalPart (A s)) ?_
            continuous_snd))) continuous_const
      exact hA.sub (continuous_complexMatrix hzc)
    · funext s; simp [anticonformalPart, z]
    · funext s; simp [anticonformalPart]
    · simp [z, h0, hz1, anticonformalPart, complexMatrix_one, blockMatrix_one]
    · simp [z, h1, hz1, anticonformalPart, complexMatrix_one, blockMatrix_one]
    · rw [det_blockMatrix, mul_one]
      exact (hd s).trans_le (det_le_det_conformal_add _
        ⟨sub_nonneg.2 (max_le zero_le_one (min_le_left _ _)),
          sub_le_self _ (le_max_left _ _)⟩)
  · refine ⟨fun t s => blockMatrix (complexMatrix (Complex.exp
      ((1 - t : ℂ) * Γ s + (t : ℂ) * ((s : ℝ) * (n * (2 * Real.pi * Complex.I)))))) 1,
      by fun_prop, ?_, ?_, fun t _ => ⟨?_, ?_, fun s => ?_⟩⟩
    · funext s; simp [hexp]
    · funext s
      simp only [turn]
      congr 3
      push_cast
      ring
    · simp [hΓ0, complexMatrix_one, blockMatrix_one]
    · dsimp only
      rw [hn, show ((1 - t : ℂ) * (n * (2 * Real.pi * Complex.I)) +
          (t : ℂ) * (((1 : unitInterval) : ℝ) * (n * (2 * Real.pi * Complex.I)))) =
        n * (2 * Real.pi * Complex.I) by simp; ring, Complex.exp_int_mul_two_pi_mul_I,
        complexMatrix_one, blockMatrix_one]
    · rw [det_blockMatrix, mul_one, det_complexMatrix]
      exact Complex.normSq_pos.2 (Complex.exp_ne_zero _)

/-- Every loop of frames is homotopic to turns about the vertical axis. -/
theorem exists_loopLinked_turn {γ : unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hc : Continuous γ)
    (h0 : γ 0 = 1) (h1 : γ 1 = 1) (hd : ∀ s, 0 < (γ s).det) :
    ∃ n : ℤ, LoopLinked γ fun s => turn (2 * Real.pi * n * s) := by
  obtain ⟨γ', hstep, hc', h0', h1', hd', he⟩ := exists_loopStep_fixed hc h0 h1 hd
  obtain ⟨A, hstep', hA, hA0, hA1, hAd⟩ := exists_loopStep_planar hc' h0' h1' hd' he
  obtain ⟨n, hn⟩ := exists_loopLinked_of_planar hA hA0 hA1 hAd
  exact ⟨n, .trans _ _ _ (.rel _ _ hstep) (.trans _ _ _ (.rel _ _ hstep') hn)⟩

end HigherFusion
