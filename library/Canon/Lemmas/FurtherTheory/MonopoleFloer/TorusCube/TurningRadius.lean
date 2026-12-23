/-
The equations of squares of edges and turns on which the radius becomes free.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningSquares

/-!
# Squares of edges and turns on which the radius is free

Where an edge leads from an unstable to a stable class its border has an equation for the radius.

## Main definitions

* `TorusCube.radiusPath`: the variations of the radius.
* `TorusCube.cornerEquations`: the equations of a turn and of such an edge.
* `TorusCube.freeEquations`: the equations of the common border if the radius is free.

## Main results

* `TorusCube.relSign_extra`: one unknown and one equation more than the common border.
* `TorusCube.isFraming_freeEquations`, `TorusCube.relSign_freeEquations`: the common border if the
  radius is free.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter Matrix
open SingularInstanton (Border relSign)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace FurtherTheory.TorusCube

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1) {m : Fin 3 → ℝ} (hm : ∀ j, m j ^ 2 = 1) (ν : Fin 3 → ℝ) (β : ℝ) (k : Fin 3)
  (a b : ℝ)

variable (x y) in
/-- The variation of the radius by `z` along the turning spinors. -/
def radiusPath (b : ℝ) (z : ℝ → ℝ) : ExtendedPath (FlatTorus 3) :=
  constantPath fun t => (0, 0, z t • turnSpinor x y (t + b))

include ex ey hx hy in
/-- Variations of the radius satisfy the normal equation. -/
theorem squareOperator_radiusPath {z g : ℝ → ℝ} (hz : IsSlow z)
    (h : ∀ t, HasDerivAt z (g t - (flowStable (t + b) ^ 2 - flowUnstable (t + b) ^ 2 +
      ν ⬝ᵥ Function.update m k (crossForm (t + a)) + β) * z t) t) :
    radiusPath x y b z ∈ slowPaths (FlatTorus 3) 0 ∧
      squareOperator ν β (fun _ => m) k (turnTime x y) a b (radiusPath x y b z) =
        radiusPath x y b g := by
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  have h1 : ContDiff ℝ ∞ fun t => ((0, 0, z t • turnSpinor x y (t + b)) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    contDiff_const.prodMk (contDiff_const.prodMk (hz.contDiff.smul F.contDiff.1))
  refine ⟨constantPath_mem (hz.of_le h1 1 fun t => ?_), ?_⟩
  · simp [Prod.norm_def, norm_smul, (F.norm_eq_one t).1]
  have h2 := cubeOperator_constantPath (ν := ν) (β := β)
    (m := fun t => Function.update m k (crossForm (t + a))) (fun t => (F.norm_eq_one t).1) h1
  have h3 (t : ℝ) := F.deriv_smul_add (ν := ν) (β := β)
    (m := fun t => Function.update m k (crossForm (t + a))) (h t)
  exact h2.trans (congrArg constantPath (funext h3))

variable (x y) in
/-- The equations of a turn and of an edge on which the radius is free. -/
def cornerEquations (q : ℍ[ℝ]) (u : ExtendedPath (FlatTorus 3)) : Fin 4 → ℝ :=
  ![⟪(x - y) * unitI, (u (-b)).2.2 0⟫, ⟪x - y, (u (-b)).2.2 0⟫, (u (-a)).2.1 0 k,
    -⟪q, (u (-a)).2.2 0⟫]

include ex ey hx hy in
/-- The determinant of these equations on the kernel and a variation of the radius. -/
theorem det_cornerEquations (v : Fin 3 → ExtendedPath (FlatTorus 3)) (z : ℝ → ℝ) (q : ℍ[ℝ]) :
    det (of fun i j => cornerEquations x y k a b q
      ((Fin.snoc v (radiusPath x y b z) : Fin 4 → ExtendedPath (FlatTorus 3)) j) i) =
    det (of fun i j => ![⟪(x - y) * unitI, (v j (-b)).2.2 0⟫, ⟪x - y, (v j (-b)).2.2 0⟫,
      (v j (-a)).2.1 0 k] i) * -(z (-a) * ⟪turnSpinor x y (-a + b), q⟫) := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := inner_products ex ey
  have e1 := (real_inner_comm x y).trans i1
  have e (t : ℝ) : (radiusPath x y b z t).2.2 0 = z t • turnSpinor x y (t + b) := rfl
  have e' (t : ℝ) : (radiusPath x y b z t).2.1 0 k = 0 := rfl
  have h0 : flowUnstable 0 = flowStable 0 := by simp [flowUnstable, flowStable]
  refine (det_eq_mul_of_last fun i => ?_).trans (congrArg₂ (· * ·) (congrArg det
    (Matrix.ext fun i j => ?_)) ?_)
  · rw [of_apply, Fin.snoc_last]
    fin_cases i
    · have j2 := (real_inner_comm x (x * unitI)).trans i2
      have j3 := (real_inner_comm x (y * unitI)).trans i3
      have j4 := (real_inner_comm y (x * unitI)).trans i4
      have j5 := (real_inner_comm y (y * unitI)).trans i5
      simp [cornerEquations, e, turnSpinor, inner_add_right, real_inner_smul_right, sub_mul,
        inner_sub_left, j2, j3, j4, j5]
    · simp [cornerEquations, e, turnSpinor, inner_add_right, real_inner_smul_right, inner_sub_left,
        i1, e1, hx, hy, h0]
    · exact e' (-a)
  · rw [submatrix_apply, of_apply, of_apply, Fin.snoc_castSucc]
    fin_cases i <;> rfl
  · rw [of_apply, Fin.snoc_last]
    show -⟪q, z (-a) • turnSpinor x y (-a + b)⟫ = _
    rw [real_inner_smul_right, real_inner_comm]

include ex ey hx hy hm in
/-- **One unknown and one equation more** than the common border: the sign is that of the radius at
the time of the edge. -/
theorem relSign_extra (hN : SquareNeeds ν m β k 0) {χ z : ℝ → ℝ} (hz : IsSlow z)
    (hz' : ∀ t, HasDerivAt z (χ t - (flowStable (t + b) ^ 2 - flowUnstable (t + b) ^ 2 +
      ν ⬝ᵥ Function.update m k (crossForm (t + a)) + β) * z t) t) {q : ℍ[ℝ]}
    (hq : ∀ t, 0 < ⟪turnSpinor x y t, q⟫) {ε : ℤ}
    (hε : z (-a) < 0 ∧ ε = 1 ∨ 0 < z (-a) ∧ ε = -1) {ψ : Fin 1 → ExtendedPath (FlatTorus 3)}
    (hψ : ψ 0 = -radiusPath x y b χ) {Q : ExtendedPath (FlatTorus 3) → Fin 4 → ℝ}
    (hQ : ∀ u, Q u = cornerEquations x y k a b q u) {M : Matrix (Fin 4) (Fin 1) ℝ}
    (hM : ∀ i, M i 0 = 0)
    (hB : Border.IsFraming ⟨1, 4, ψ, Q, M⟩ (squareOperator ν β (fun _ => m) k (turnTime x y) a b)
      (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    relSign (squareOperator ν β (fun _ => m) k (turnTime x y) a b) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) ⟨1, 4, ψ, Q, M⟩
        (squareBorder x y k ![]) = ε := by
  obtain rfl : M = 0 := Matrix.ext fun i j => by rw [Subsingleton.elim j 0, hM, Matrix.zero_apply]
  obtain rfl : Q = cornerEquations x y k a b q := funext hQ
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨_, hr⟩ := exists_hasRatesAt_square ν β k a b m
  obtain ⟨v, hv, -, hd, hd'⟩ := exists_kernel_square ex ey hx hy hm ν β k a b
    (hr.isSolved_unknowns hN (χ := ![]) fun j => j.elim0)
  obtain ⟨h1, h2⟩ := squareOperator_radiusPath ex ey hx hy ν β k a b hz hz'
  have h3 : 0 < (of fun i j => (squareBorder x y k ![]).Q (v j) i).det := hd
  have h := relSign_mul_sign_det_snoc (U0 := slowPaths (FlatTorus 3) 0)
    (T0 := slowPaths (FlatTorus 3) 0) (Q0 := evalForms (FlatTorus 3))
    (Q := cornerEquations x y k a b q) (Q' := (squareBorder x y k ![]).Q) (M' := 0) (ψ := ψ)
    (ψ' := (squareBorder x y k ![]).ψ)
    (isLinearMap_cubeOperator fun t => (F.norm_eq_one t).1) hv h1
    (h2.trans (by rw [hψ, neg_neg])) h3.ne' hB
    (isFraming_squareBorder ex ey hx hy hm ν β k a b hN (χ := ![]) fun j => j.elim0)
  have h4 := hd' (-b) (-a) (flowStable 0)⁻¹ (x - y) (inv_pos.2 (flowStable_pos 0)) (by
    rw [neg_add_cancel, show flowUnstable 0 = flowStable 0 by simp [flowUnstable, flowStable],
      ← smul_sub, inv_smul_smul₀ (flowStable_pos 0).ne'])
  have h5 := hq (-a + b)
  have h6 : ((SignType.sign (of fun i j => (squareBorder x y k ![]).Q (v j) i).det : SignType) :
      ℤ) = 1 := congrArg SignType.cast (sign_pos h3)
  rw [det_cornerEquations ex ey hx hy, sign_mul, sign_pos h4, one_mul] at h
  refine (mul_one _).symm.trans ((congrArg _ h6.symm).trans (h.trans ?_))
  rcases hε with ⟨h7, rfl⟩ | ⟨h7, rfl⟩
  · rw [sign_pos (neg_pos.2 (mul_neg_of_neg_of_pos h7 h5))]
    rfl
  · rw [sign_neg (neg_lt_zero.2 (mul_pos h7 h5))]
    rfl

variable (x y) in
/-- The equations of the common border where the radius is free. -/
def freeEquations (u : ExtendedPath (FlatTorus 3)) : Fin 4 → ℝ :=
  ![(u 0).1 0, -⟪y, (u 0).2.2 0⟫, (u 0).2.1 0 k, -⟪x, (u 0).2.2 0⟫]

include ex ey hx hy in
/-- The determinant of these equations on the kernel. -/
theorem det_freeEquations {v : Fin 3 → ExtendedPath (FlatTorus 3)}
    (hv : ∀ i, ⟪turnSpinor x y b, (v i 0).2.2 0⟫ = 0) (z : ℝ → ℝ) :
    det (of fun i j => freeEquations x y k
      ((Fin.snoc v (radiusPath x y b z) : Fin 4 → ExtendedPath (FlatTorus 3)) j) i) =
    det (of fun i j => ![(v j 0).1 0, -⟪y, (v j 0).2.2 0⟫, (v j 0).2.1 0 k] i) *
      -(z 0 / flowStable b) := by
  have hs := (flowStable_pos b).ne'
  set w := (Fin.snoc v (radiusPath x y b z) : Fin 4 → ExtendedPath (FlatTorus 3)) with hw
  set s := flowStable b
  set u := flowUnstable b
  let B : Matrix (Fin 4) (Fin 4) ℝ := of fun i j => ![(w j 0).1 0, -⟪y, (w j 0).2.2 0⟫,
    (w j 0).2.1 0 k, -(⟪turnSpinor x y b, (w j 0).2.2 0⟫ / s)] i
  have h1 : det (of fun i j => freeEquations x y k (w j) i) = det B := by
    refine det_eq_of_forall_row_eq_smul_add_const ![0, 0, 0, -(u / s)] 1 rfl fun i j => ?_
    fin_cases i
    · simp [freeEquations, B]
    · simp [freeEquations, B]
    · simp [freeEquations, B]
    · simp [freeEquations, B, turnSpinor, inner_add_left, real_inner_smul_left]
      field_simp
      ring
  rw [h1, ← det_transpose]
  refine (det_eq_mul_of_last fun i => ?_).trans (congrArg₂ (· * ·) ((det_transpose _).symm.trans
    (congrArg det (Matrix.ext fun i j => ?_))) ?_)
  · simp [B, hw, hv]
  · simp [B, hw]
    fin_cases i <;> rfl
  · show -(⟪turnSpinor x y b, (w (Fin.last 3) 0).2.2 0⟫ / s) = _
    rw [hw, Fin.snoc_last]
    show -(⟪turnSpinor x y b, z 0 • turnSpinor x y (0 + b)⟫ / s) = _
    rw [zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_turnSpinor ex ey hx hy, one_pow, mul_one]

include ex ey hx hy hm in
/-- **The border of the squares on which the radius becomes free.** -/
theorem isFraming_freeEquations (ha : 1 + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (hb : 0 < -1 + ν ⬝ᵥ Function.update m k 1 + β) :
    Border.IsFraming ⟨0, 4, ![], freeEquations x y k, 0⟩
      (squareOperator ν β (fun _ => m) k (turnTime x y) a b) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨h, hr⟩ := exists_hasRatesAt_square ν β k a b m
  have h3 := hr.isSolved_initial (E := True) ha hb trivial
  obtain ⟨_, hn⟩ := hasRatesAt_spinor b
  obtain ⟨v, hv, hp, hd, hd'⟩ := exists_kernel_square ex ey hx hy hm ν β k a b h3
  have h2 := hn.isSolved_initial (E := True) (by norm_num) (by norm_num) trivial
  obtain ⟨i1, i2⟩ := squareOperator_radiusPath (m := m) (g := 0) ex ey hx hy ν β k a b
    (hr.isSlow_self ha hb) fun t => (hr.hasDerivAt t).congr_deriv (by simp)
  set n := flowUnstable (0 + b) • x - flowStable (0 + b) • y with hn
  set w : Fin 4 → (Fin 3 → ℝ) × ℍ[ℝ] := ![(0, n * unitI), (0, n), (Pi.single k 1, 0),
    (0, turnSpinor x y (0 + b))] with hw
  have G := IsMovingFrame.isFraming (isConverging_add (isConverging_turnTime x y) b) F
    (isSolved_form hm k a) h2 h3 (fun j => j.elim0) (w := w) fun r => ?_
  · have h4 : 0 < (of fun i j => (fun (u : ExtendedPath (FlatTorus 3)) (i : Fin 4) =>
        (w i).1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2, (u 0).2.2 0⟫)
          ((Fin.snoc v (radiusPath x y b h) : Fin 4 → ExtendedPath (FlatTorus 3)) j) i).det := by
      refine (mul_pos (hd' 0 0 1 n one_pos (one_smul ℝ n).symm) (hr.pos 0)).trans_eq
        ((det_eq_mul_of_last fun i => ?_).trans (congrArg₂ (· * ·) (congrArg det
          (Matrix.ext fun i j => ?_)) ?_)).symm
      · rw [of_apply, Fin.snoc_last]
        obtain ⟨o1, o2⟩ := F.inner_eq_zero 0
        show (w i.castSucc).1 ⬝ᵥ 0 + ⟪(w i.castSucc).2, h 0 • turnSpinor x y (0 + b)⟫ = 0
        fin_cases i
        · show 0 ⬝ᵥ 0 + ⟪n * unitI, h 0 • turnSpinor x y (0 + b)⟫ = 0
          rw [real_inner_smul_right, real_inner_comm, inner_mul_unitI, o2]
          simp
        · show 0 ⬝ᵥ 0 + ⟪n, h 0 • turnSpinor x y (0 + b)⟫ = 0
          rw [real_inner_smul_right, real_inner_comm, o1]
          simp
        · simp [hw]
      · rw [submatrix_apply, of_apply, of_apply, Fin.snoc_castSucc]
        fin_cases i <;> simp [hw]
      · rw [of_apply, Fin.snoc_last]
        show 0 ⬝ᵥ 0 + ⟪turnSpinor x y (0 + b), h 0 • turnSpinor x y (0 + b)⟫ = h 0
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, (F.norm_eq_one 0).1]
        simp
    have h4' : 0 < (of fun i j => (cubeBorder ![] (fun t : ℝ => turnTime x y (t + b)) w).Q
        ((Fin.snoc v (radiusPath x y b h) : Fin 4 → ExtendedPath (FlatTorus 3)) j) i).det := h4
    have h5 : (of fun i j => freeEquations x y k
        ((Fin.snoc v (radiusPath x y b h) : Fin 4 → ExtendedPath (FlatTorus 3)) j) i).det < 0 := by
      rw [det_freeEquations ex ey hx hy k b (fun i => by simpa using hp i 0)]
      exact mul_neg_of_pos_of_neg hd (neg_lt_zero.2 (div_pos (hr.pos 0) (flowStable_pos b)))
    refine isFraming_of_values (isLinearMap_cubeOperator fun t => (F.norm_eq_one t).1)
      (v := (Fin.snoc v (radiusPath x y b h) : Fin 4 → ExtendedPath (FlatTorus 3))) (fun j => ?_)
      (u := ![]) (r := ![]) (fun j => j.elim0) (fun j => j.elim0)
      (w := ![(1, 0, 0), (0, 0, -y), (0, Pi.single k 1, 0), (0, 0, -x)]) (fun u i => ?_) h4'.ne'
      h5.ne G
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]
        exact ⟨i1, i2.trans (funext fun t => Prod.ext rfl (Prod.ext rfl
          (funext fun _ => zero_smul _ _)))⟩
      · rw [Fin.snoc_castSucc]
        exact hv j
    · fin_cases i <;> simp [freeEquations]
  · obtain ⟨o1, o2⟩ := F.inner_eq_zero 0
    have n1 : ⟪n, n⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (F.norm_eq_one 0).2, one_pow]
    have n2 := inner_self_mul_unitI n
    have n3 := (real_inner_comm n (n * unitI)).trans n2
    have n4 : ⟪n * unitI, n * unitI⟫ = 1 := by
      rw [inner_mul_unitI, mul_assoc, unitI_mul_unitI]
      simpa using n1
    have n5 : ⟪turnSpinor x y (0 + b), turnSpinor x y (0 + b)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (F.norm_eq_one 0).1, one_pow]
    have n9 : ⟪turnSpinor x y (0 + b), n⟫ = 0 := o1
    have n6 := (real_inner_comm (turnSpinor x y (0 + b)) n).trans n9
    have n7 : ⟪turnSpinor x y (0 + b), n * unitI⟫ = 0 := by rw [inner_mul_unitI, o2, neg_zero]
    have n8 := (real_inner_comm (turnSpinor x y (0 + b)) (n * unitI)).trans n7
    refine ⟨(fun _ => r 2, r 0 • (n * unitI) + r 1 • n + r 3 • turnSpinor x y (0 + b)), fun a => ?_⟩
    have h4 : (∀ i, (w i).1 ⬝ᵥ a.1 + ⟪(w i).2, a.2⟫ = r i) ↔
        ⟪n * unitI, a.2⟫ = r 0 ∧ ⟪n, a.2⟫ = r 1 ∧ a.1 k = r 2 ∧
          ⟪turnSpinor x y (0 + b), a.2⟫ = r 3 := by
      simp [hw, Fin.forall_fin_succ]
    have h5 : ⟪n, r 0 • (n * unitI) + r 1 • n + r 3 • turnSpinor x y (0 + b)⟫ = r 1 ∧
        ⟪n * unitI, r 0 • (n * unitI) + r 1 • n + r 3 • turnSpinor x y (0 + b)⟫ = r 0 ∧
        ⟪turnSpinor x y (0 + b), r 0 • (n * unitI) + r 1 • n + r 3 • turnSpinor x y (0 + b)⟫ =
          r 3 := by
      simp only [inner_add_right, real_inner_smul_right, n1, n2, n3, n4, n5, n6, n7, n8, n9]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [h4]
    exact ⟨fun h => ⟨(h.2.1 trivial).2.trans h5.2.1, (h.2.1 trivial).1.trans h5.1, h.1 k rfl,
      (h.2.2 trivial).trans h5.2.2⟩, fun h => ⟨fun j hj => hj ▸ h.2.2.1, fun _ =>
        ⟨h.2.1.trans h5.1.symm, h.1.trans h5.2.1.symm⟩, fun _ => h.2.2.2.trans h5.2.2.symm⟩⟩

include ex ey hx hy hm in
/-- Its orientation is that of the borders of a turn and an edge. -/
theorem relSign_freeEquations (ha : 1 + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (hb : 0 < -1 + ν ⬝ᵥ Function.update m k 1 + β) {q : ℍ[ℝ]} (hq : ∀ t, 0 < ⟪turnSpinor x y t, q⟫)
    {ψ : Fin 0 → ExtendedPath (FlatTorus 3)} {Q : ExtendedPath (FlatTorus 3) → Fin 4 → ℝ}
    (hQ : ∀ u, Q u = cornerEquations x y k a b q u) {M : Matrix (Fin 4) (Fin 0) ℝ}
    (hB : Border.IsFraming ⟨0, 4, ψ, Q, M⟩ (squareOperator ν β (fun _ => m) k (turnTime x y) a b)
      (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    relSign (squareOperator ν β (fun _ => m) k (turnTime x y) a b) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) ⟨0, 4, ψ, Q, M⟩
        ⟨0, 4, ![], freeEquations x y k, 0⟩ = 1 := by
  obtain rfl : Q = cornerEquations x y k a b q := funext hQ
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨h, hr⟩ := exists_hasRatesAt_square ν β k a b m
  obtain ⟨v, hv, hp, hd, hd'⟩ := exists_kernel_square ex ey hx hy hm ν β k a b
    (hr.isSolved_initial (E := True) ha hb trivial)
  obtain ⟨i1, i2⟩ := squareOperator_radiusPath (m := m) (g := 0) ex ey hx hy ν β k a b
    (hr.isSlow_self ha hb) fun t => (hr.hasDerivAt t).congr_deriv (by simp)
  have h5 : (of fun i j => freeEquations x y k
      ((Fin.snoc v (radiusPath x y b h) : Fin 4 → ExtendedPath (FlatTorus 3)) j) i).det < 0 := by
    rw [det_freeEquations ex ey hx hy k b (fun i => by simpa using hp i 0)]
    exact mul_neg_of_pos_of_neg hd (neg_lt_zero.2 (div_pos (hr.pos 0) (flowStable_pos b)))
  have h4 := hd' (-b) (-a) (flowStable 0)⁻¹ (x - y) (inv_pos.2 (flowStable_pos 0)) (by
    rw [neg_add_cancel, show flowUnstable 0 = flowStable 0 by simp [flowUnstable, flowStable],
      ← smul_sub, inv_smul_smul₀ (flowStable_pos 0).ne'])
  have h6 := relSign_mul_sign_det (U0 := slowPaths (FlatTorus 3) 0)
    (T0 := slowPaths (FlatTorus 3) 0) (Q0 := evalForms (FlatTorus 3))
    (isLinearMap_cubeOperator fun t => (F.norm_eq_one t).1)
    (v := (Fin.snoc v (radiusPath x y b h) : Fin 4 → ExtendedPath (FlatTorus 3))) (fun j => ?_)
    (u := ![]) (r := ![]) (fun j => j.elim0) h5.ne hB
    (isFraming_freeEquations ex ey hx hy hm ν β k a b ha hb)
  · rw [det_cornerEquations ex ey hx hy, sign_mul, sign_pos h4, one_mul, sign_neg h5,
      sign_neg (neg_lt_zero.2 (mul_pos (hr.pos _) (hq _)))] at h6
    exact neg_injective ((mul_neg_one _).symm.trans h6)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      exact ⟨i1, i2.trans (funext fun t => Prod.ext rfl (Prod.ext rfl
        (funext fun _ => zero_smul _ _)))⟩
    · rw [Fin.snoc_castSucc]
      exact hv j

end FurtherTheory.TorusCube
