/-
The spin connection is given by the classical local formula.
-/
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ConstantGauge

/-!
# The local formula of the spin connection

`Manifold.SpincStructureFour.DeterminantConnection.IsSpinConnectionAt` characterises the spin
connection of a connection `A` on the determinant line: it is unitary, it induces `A`, and
Clifford multiplication is parallel.  Classically it is given by a formula.  Over an orthonormal
frame `e` that is lifted to the spinors, so that Clifford multiplication `c(e k)` has constant
matrices, it is `d + ½ ∑_{k < l} w k l c(e k) c(e l) + ½ i θ`, with `w k l = g(∇ (e k), e l)` the
forms of the Levi-Civita connection and `i θ` that of `A`.  This file proves that the two agree.

## Main definitions

* `FurtherNotions.spinFormula`: the matrix on `S⁺ ⊕ S⁻` given by the formula.
* `FurtherNotions.AdaptedFrame S i x`: near `x`, an orthonormal frame and frames of `S⁺` and `S⁻`,
  given by their changes from the frame `i`, in which Clifford multiplication is constant.

## Main results

* `FurtherNotions.isSpinConnectionAt_iff_spinFormula`: if Clifford multiplication by an orthonormal
  frame is constant in the frame `i`, the spin connection in that frame is given by the formula.
* `FurtherNotions.AdaptedFrame.isSpinConnectionAt_iff`: in any frame `i`, matrices are the spin
  connection exactly when, read in an adapted frame, they are given by the formula.
* `FurtherNotions.exists_adaptedFrame`: there is an adapted frame near each point.
-/

open Bundle Matrix Module Set Filter Manifold Manifold.SpincStructureFour
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace FurtherNotions

/-! ### The formula -/

/-- The matrix `½ ∑_{k < l} w k l c(k) c(l) + ½ τ` on `S⁺ ⊕ S⁻`, where `c(k)` is the Clifford
multiplication with the matrix `P k` from `S⁺` to `S⁻`. -/
def spinFormula (w : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (1 / 2 : ℂ) • ∑ k, ∑ l ∈ Finset.Ioi k,
      (w k l : ℂ) • (cliffordBlock (P k) * cliffordBlock (P l)) +
    (1 / 2 * τ) • 1

/-- The half of the formula on `S⁺`. -/
def spinFormulaPlus (w : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 * τ) • 1 - (1 / 2 : ℂ) • ∑ k, ∑ l ∈ Finset.Ioi k, (w k l : ℂ) • ((P k)ᴴ * P l)

/-- The half of the formula on `S⁻`. -/
def spinFormulaMinus (w : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 * τ) • 1 - (1 / 2 : ℂ) • ∑ k, ∑ l ∈ Finset.Ioi k, (w k l : ℂ) • (P k * (P l)ᴴ)

/-- The formula preserves the two kinds of spinors. -/
theorem spinFormula_eq (w : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ) :
    spinFormula w P τ = fromBlocks (spinFormulaPlus w P τ) 0 0 (spinFormulaMinus w P τ) := by
  simp only [spinFormula, spinFormulaPlus, spinFormulaMinus, cliffordBlock, fromBlocks_multiply]
  ext (a | a) (b | b) <;>
    simp [Matrix.sum_apply, fromBlocks, Matrix.one_apply, Finset.sum_neg_distrib] <;> ring

section Algebra

variable {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsUnitaryClifford P)
  {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k l, w k l = -w l k) (τ : ℂ)
include hP

/-- On `S⁺` the formula has trace `τ`. -/
theorem trace_spinFormulaPlus (w : Fin 4 → Fin 4 → ℝ) : (spinFormulaPlus w P τ).trace = τ := by
  have h : ∀ k, ∀ l ∈ Finset.Ioi k, ((w k l : ℂ) • ((P k)ᴴ * P l)).trace = 0 := fun k l hl => by
    rw [trace_smul, hP.trace_eq_zero (Finset.mem_Ioi.1 hl).ne, smul_zero]
  rw [spinFormulaPlus, trace_sub, trace_smul, trace_smul, trace_sum,
    Finset.sum_eq_zero fun k _ => by rw [trace_sum, Finset.sum_eq_zero (h k)], trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_zero, sub_zero]
  ring

include hw in
/-- The commutator of the formula with Clifford multiplication by the `m`-th vector is Clifford
multiplication by `∑ l, w m l e l`. -/
theorem spinFormula_commutator (m : Fin 4) :
    spinFormulaMinus w P τ * P m - P m * spinFormulaPlus w P τ = ∑ l, (w m l : ℂ) • P l := by
  have h1 : ∀ k l, P k * (P l)ᴴ * P m - P m * ((P k)ᴴ * P l) =
      (if l = m then 2 else 0 : ℂ) • P k - (if m = k then 2 else 0 : ℂ) • P l := fun k l => by
    have e1 : (P l)ᴴ * P m = (if l = m then 2 else 0 : ℂ) • 1 - (P m)ᴴ * P l := by
      rw [eq_sub_iff_add_eq, hP l m]; split_ifs <;> simp [two_smul, one_add_one_eq_two]
    have e2 : P m * (P k)ᴴ = (if m = k then 2 else 0 : ℂ) • 1 - P k * (P m)ᴴ := by
      rw [eq_sub_iff_add_eq, hP.mul_conjTranspose_add m k]
      split_ifs <;> simp [two_smul, one_add_one_eq_two]
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc (P m), e2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
    abel
  have h0 : ∀ k, (w k k : ℂ) = 0 := fun k => by
    have := hw k k
    exact_mod_cast (by linarith : w k k = 0)
  have h2 : ∀ k l, (w k l : ℂ) = -(w l k : ℂ) := fun k l => by exact_mod_cast hw k l
  have h3 : spinFormulaMinus w P τ * P m - P m * spinFormulaPlus w P τ =
      -((1 / 2 : ℂ) • ∑ k, ∑ l ∈ Finset.Ioi k, (w k l : ℂ) •
        (P k * (P l)ᴴ * P m - P m * ((P k)ᴴ * P l))) := by
    simp only [spinFormulaMinus, spinFormulaPlus, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have hI : ∀ f : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ, ∑ k, ∑ l ∈ Finset.Ioi k, f k l =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := fun f => by
    rw [Fin.sum_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.Ioi (1 : Fin 4) = {2, 3} by decide, show Finset.Ioi (2 : Fin 4) = {3} by decide,
      show Finset.Ioi (3 : Fin 4) = ∅ by decide]
    simp [add_assoc]
  rw [h3]
  simp only [h1, hI, Fin.sum_univ_four]
  fin_cases m <;> simp [h0, h2 1 0, h2 2 0, h2 3 0, h2 2 1, h2 3 1, h2 3 2] <;> module

include hw in
/-- The formula is the only pair of matrices with its trace on `S⁺` and its commutators with
Clifford multiplication. -/
theorem eq_spinFormula {X Y : Matrix (Fin 2) (Fin 2) ℂ} (htr : X.trace = τ)
    (h : ∀ m, Y * P m - P m * X = ∑ l, (w m l : ℂ) • P l) :
    fromBlocks X 0 0 Y = spinFormula w P τ := by
  obtain ⟨h1, h2⟩ := hP.eq_zero_of_intertwine (T := X - spinFormulaPlus w P τ)
    (T' := Y - spinFormulaMinus w P τ) (fun m => by
      have e := (h m).trans (spinFormula_commutator hP hw τ m).symm
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_eq_sub_iff_add_eq_add]
      rw [sub_eq_sub_iff_add_eq_add] at e
      rw [e, add_comm])
    (by rw [trace_sub, htr, trace_spinFormulaPlus hP, sub_self])
  rw [spinFormula_eq, sub_eq_zero.1 h1, sub_eq_zero.1 h2]

end Algebra

/-! ### Adapted frames -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- The **connection forms** `w k l (v) = g(∇_v (e k), e l)` of the Levi-Civita connection in the
frame `e`. -/
def connectionForm (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)) (e : Fin 4 → (y : M) → TangentSpace (𝓡 4) y) (x : M)
    (v : TangentSpace (𝓡 4) x) (k l : Fin 4) : ℝ :=
  g.inner x (leviCivita g (e k) x v) (e l x)

/-- The connection forms of an orthonormal frame are skew. -/
theorem connectionForm_swap {e : Fin 4 → (y : M) → TangentSpace (𝓡 4) y} {x : M}
    (he : ∀ k, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, e k y⟩ : TangentBundle (𝓡 4) M)) x)
    (hon : ∀ᶠ y in 𝓝 x, ∀ k l, g.inner y (e k y) (e l y) = if k = l then 1 else 0)
    (v : TangentSpace (𝓡 4) x) (k l : Fin 4) :
    connectionForm g e x v k l = -connectionForm g e x v l k := by
  have hc : (fun y => g.inner y (e k y) (e l y)) =ᶠ[𝓝 x] fun _ => if k = l then (1 : ℝ) else 0 :=
    hon.mono fun y hy => hy k l
  have h := mfderiv_inner_eq_leviCivita g ((he k).mdifferentiableAt (by simp))
    ((he l).mdifferentiableAt (by simp)) (mdifferentiableAt_const.congr_of_eventuallyEq hc) v
  rw [hc.mfderiv_eq, mfderiv_const] at h
  have h0 : (0 : ℝ) = connectionForm g e x v k l + connectionForm g e x v l k := by
    refine h.trans (congrArg _ ?_)
    exact g.symm _ _ _
  linarith

/-- An **adapted frame** near `x` over the spinor frame `i`: smooth orthonormal fields `field k`,
and smooth unitary changes `plus` and `minus` of the frames of `S⁺` and `S⁻`, such that Clifford
multiplication by `field k` has the constant matrix `cliff k` in the new frames. -/
structure AdaptedFrame (S : SpincStructureFour g o) (i : S.Index) (x : M) where
  /-- The tangent vectors. -/
  field : Fin 4 → (y : M) → TangentSpace (𝓡 4) y
  /-- The change of frame on `S⁺`: coordinates in the new frame times it are those in `i`. -/
  plus : M → Matrix (Fin 2) (Fin 2) ℂ
  /-- The change of frame on `S⁻`. -/
  minus : M → Matrix (Fin 2) (Fin 2) ℂ
  /-- The matrices of Clifford multiplication in the new frames. -/
  cliff : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  /-- The tangent vectors depend smoothly on the point. -/
  contMDiffAt_field : ∀ k, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
    (fun y => (⟨y, field k y⟩ : TangentBundle (𝓡 4) M)) x
  /-- The change of frame on `S⁺` is smooth. -/
  contMDiffAt_plus : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => plus y a b) x
  /-- The change of frame on `S⁻` is smooth. -/
  contMDiffAt_minus : ∀ a b, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => minus y a b) x
  /-- The tangent vectors are orthonormal. -/
  orthonormal : ∀ᶠ y in 𝓝 x, ∀ k l, g.inner y (field k y) (field l y) = if k = l then 1 else 0
  /-- The change of frame on `S⁺` is unitary. -/
  plus_mem : ∀ᶠ y in 𝓝 x, plus y ∈ unitaryGroup (Fin 2) ℂ
  /-- The change of frame on `S⁻` is unitary. -/
  minus_mem : ∀ᶠ y in 𝓝 x, minus y ∈ unitaryGroup (Fin 2) ℂ
  /-- Clifford multiplication is constant. -/
  clifford_eq : ∀ᶠ y in 𝓝 x, ∀ k, S.clifford i y (field k y) * plus y = minus y * cliff k

namespace AdaptedFrame

variable {S : SpincStructureFour g o} {i : S.Index} {x : M} (F : AdaptedFrame S i x)

/-- The matrix in the adapted frame of the connection on `S⁺ ⊕ S⁻` whose matrices in the frame `i`
are `X` on `S⁺` and `Y` on `S⁻`, in the direction `v`: with `U` the change of frame it is
`U⁻¹ X U + U⁻¹ dU(v)` on `S⁺`, and likewise on `S⁻`. -/
def connection (v : TangentSpace (𝓡 4) x) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks ((F.plus x)ᴴ * X * F.plus x + (F.plus x)ᴴ * matrixDeriv (𝓡 4) F.plus x v) 0 0
    ((F.minus x)ᴴ * Y * F.minus x + (F.minus x)ᴴ * matrixDeriv (𝓡 4) F.minus x v)

/-- The form in the adapted frame of the connection `A` on `det S⁺`: with `u` the determinant of the
change of frame it is `i θ + u⁻¹ du`. -/
def lineForm (A : DeterminantConnection S) (v : TangentSpace (𝓡 4) x) : ℂ :=
  Complex.I * (A.form i x ![v] : ℂ) +
    (F.plus x).det⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (F.plus y).det) x v)

/-- The matrices of Clifford multiplication in an adapted frame satisfy the Clifford relations. -/
theorem isUnitaryClifford (hx : x ∈ S.baseSet i) : IsUnitaryClifford F.cliff := fun k l => by
  have hU : (F.plus x)ᴴ * F.plus x = 1 := (mem_unitaryGroup_iff'.1 F.plus_mem.self_of_nhds)
  have hV : (F.minus x)ᴴ * F.minus x = 1 := (mem_unitaryGroup_iff'.1 F.minus_mem.self_of_nhds)
  have e : ∀ a b, (F.cliff a)ᴴ * F.cliff b = (F.plus x)ᴴ *
      ((S.clifford i x (F.field a x))ᴴ * S.clifford i x (F.field b x)) * F.plus x := fun a b => by
    calc (F.cliff a)ᴴ * F.cliff b
        = (F.minus x * F.cliff a)ᴴ * (F.minus x * F.cliff b) := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.minus x)ᴴ, hV,
            Matrix.one_mul]
      _ = _ := by
          rw [← F.clifford_eq.self_of_nhds, ← F.clifford_eq.self_of_nhds, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  rw [e, e, ← Matrix.add_mul, ← Matrix.mul_add, S.conjTranspose_clifford_mul_add hx,
    F.orthonormal.self_of_nhds, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  split_ifs <;> simp [two_smul, one_add_one_eq_two]

/-- The trace on `S⁺` of a connection matrix in the adapted frame. -/
theorem trace_connection (v : TangentSpace (𝓡 4) x) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((F.plus x)ᴴ * X * F.plus x + (F.plus x)ᴴ * matrixDeriv (𝓡 4) F.plus x v).trace =
      X.trace + (F.plus x).det⁻¹ *
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (F.plus y).det) x v) := by
  have hU : F.plus x * (F.plus x)ᴴ = 1 := (mem_unitaryGroup_iff.1 F.plus_mem.self_of_nhds)
  have hU' : (F.plus x)ᴴ * F.plus x = 1 := (mem_unitaryGroup_iff'.1 F.plus_mem.self_of_nhds)
  have hd : (F.plus x).det ≠ 0 := fun h => by
    have := congrArg Matrix.det hU
    simp [h] at this
  have hadj : (F.plus x).adjugate = (F.plus x).det • (F.plus x)ᴴ := by
    calc (F.plus x).adjugate = (F.plus x)ᴴ * (F.plus x * (F.plus x).adjugate) := by
          rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [mfderiv_det_fin_two fun a b => (F.contMDiffAt_plus a b).mdifferentiableAt (by simp), hadj,
    trace_add, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, inv_mul_cancel_left₀ hd]

/-- **The spin connection is the classical one**: matrices are the values of the spin connection
of `A` exactly when, read in an adapted frame, they are
`½ ∑_{k < l} w k l (v) c(e k) c(e l) + ½ i θ(v)`. -/
theorem isSpinConnectionAt_iff (hx : x ∈ S.baseSet i) (A : DeterminantConnection S)
    (ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    A.IsSpinConnectionAt i x ωp ωm ↔ ∀ v, F.connection v (ωp v) (ωm v) =
      spinFormula (connectionForm g F.field x v) F.cliff (F.lineForm A v) := by
  have hU : (F.plus x)ᴴ * F.plus x = 1 := (mem_unitaryGroup_iff'.1 F.plus_mem.self_of_nhds)
  have hU' : F.plus x * (F.plus x)ᴴ = 1 := (mem_unitaryGroup_iff.1 F.plus_mem.self_of_nhds)
  have hV : (F.minus x)ᴴ * F.minus x = 1 := (mem_unitaryGroup_iff'.1 F.minus_mem.self_of_nhds)
  have hV' : F.minus x * (F.minus x)ᴴ = 1 := (mem_unitaryGroup_iff.1 F.minus_mem.self_of_nhds)
  have hc := F.clifford_eq.self_of_nhds
  have key : ∀ p q : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      A.IsSpinConnectionAt i x p q → ∀ v, F.connection v (p v) (q v) =
        spinFormula (connectionForm g F.field x v) F.cliff (F.lineForm A v) := fun p q h v => by
    refine eq_spinFormula (F.isUnitaryClifford hx)
      (connectionForm_swap F.contMDiffAt_field F.orthonormal v) _ ?_ fun m => ?_
    · rw [F.trace_connection, (h.1 v).2.2, lineForm]
    · set G := S.clifford i x (F.field m x)
      set D := matrixDeriv (𝓡 4) (fun y => S.clifford i y (F.field m y)) x v
      have hpar : D + (q v * G - G * p v) = S.clifford i x (leviCivita g (F.field m) x v) := by
        ext a b
        exact h.2 _ (F.contMDiffAt_field m) v a b
      have hD : D * F.plus x + G * matrixDeriv (𝓡 4) F.plus x v =
          matrixDeriv (𝓡 4) F.minus x v * F.cliff m := by
        rw [← matrixDeriv_mul (fun a b => (S.contMDiffAt_clifford_apply hx (F.contMDiffAt_field m) a
            b).mdifferentiableAt (by simp))
            (fun a b => (F.contMDiffAt_plus a b).mdifferentiableAt (by simp)),
          matrixDeriv_congr (F.clifford_eq.mono fun y hy => hy m),
          matrixDeriv_mul (Q := fun _ => F.cliff m)
            (fun a b => (F.contMDiffAt_minus a b).mdifferentiableAt (by simp))
            (fun a b => mdifferentiableAt_const), matrixDeriv_const, Matrix.mul_zero, add_zero]
      have hsum : (F.minus x)ᴴ * S.clifford i x (leviCivita g (F.field m) x v) * F.plus x =
          ∑ l, (connectionForm g F.field x v m l : ℂ) • F.cliff l := by
        have hl : ∀ l, (F.minus x)ᴴ * S.clifford i x (F.field l x) * F.plus x = F.cliff l :=
          fun l => by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
        conv_lhs => rw [← Riemannian.sum_smul_eq_self_of_orthonormal F.orthonormal.self_of_nhds
          (leviCivita g (F.field m) x v)]
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hl, connectionForm, g.symm]
        rfl
      have hG : (F.minus x)ᴴ * G = F.cliff m * (F.plus x)ᴴ := by
        calc (F.minus x)ᴴ * G = (F.minus x)ᴴ * (G * F.plus x) * (F.plus x)ᴴ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
          _ = _ := by rw [hc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      calc _ = (F.minus x)ᴴ * (q v * (F.minus x * F.cliff m)) +
              (F.minus x)ᴴ * (matrixDeriv (𝓡 4) F.minus x v * F.cliff m) -
              F.cliff m * (F.plus x)ᴴ * (p v * F.plus x + matrixDeriv (𝓡 4) F.plus x v) := by
            noncomm_ring
        _ = (F.minus x)ᴴ * (D + (q v * G - G * p v)) * F.plus x := by
            rw [← hc, ← hD, ← hG]
            noncomm_ring
        _ = _ := by rw [hpar, hsum]
  refine ⟨key ωp ωm, fun h => ?_⟩
  obtain ⟨⟨p, q⟩, hp, -⟩ := A.existsUnique_isSpinConnectionAt hx
  have e : ∀ v, ωp v = p v ∧ ωm v = q v := fun v => by
    have h1 := (h v).trans (key p q hp v).symm
    obtain ⟨h2, -, -, h3⟩ := fromBlocks_inj.1 h1
    have h4 := congrArg (fun Z => F.plus x * Z * (F.plus x)ᴴ) (add_right_cancel h2)
    have h5 := congrArg (fun Z => F.minus x * Z * (F.minus x)ᴴ) (add_right_cancel h3)
    simp only [Matrix.mul_assoc, hU', hV', Matrix.mul_one] at h4 h5
    simp only [← Matrix.mul_assoc, hU', hV', Matrix.one_mul] at h4 h5
    exact ⟨h4, h5⟩
  rwa [show ωp = p from LinearMap.ext fun v => (e v).1,
    show ωm = q from LinearMap.ext fun v => (e v).2]

end AdaptedFrame

variable {S : SpincStructureFour g o} {i : S.Index} {x : M}

/-- **The spin connection in a frame with constant Clifford multiplication**: if Clifford
multiplication by the orthonormal fields `e k` has constant matrices in the frame `i`, then
matrices are the values of the spin connection of `A` in that frame exactly when they are
`½ ∑_{k < l} w k l (v) c(e k) c(e l) + ½ i θ(v)`. -/
theorem isSpinConnectionAt_iff_spinFormula (hx : x ∈ S.baseSet i)
    {e : Fin 4 → (y : M) → TangentSpace (𝓡 4) y}
    (he : ∀ k, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, e k y⟩ : TangentBundle (𝓡 4) M)) x)
    (hon : ∀ᶠ y in 𝓝 x, ∀ k l, g.inner y (e k y) (e l y) = if k = l then 1 else 0)
    {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ∀ᶠ y in 𝓝 x, ∀ k, S.clifford i y (e k y) = P k) (A : DeterminantConnection S)
    (ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    A.IsSpinConnectionAt i x ωp ωm ↔ ∀ v, fromBlocks (ωp v) 0 0 (ωm v) =
      spinFormula (connectionForm g e x v) P (Complex.I * (A.form i x ![v] : ℂ)) := by
  let F : AdaptedFrame S i x :=
    { field := e
      plus := fun _ => 1
      minus := fun _ => 1
      cliff := P
      contMDiffAt_field := he
      contMDiffAt_plus := fun _ _ => contMDiffAt_const
      contMDiffAt_minus := fun _ _ => contMDiffAt_const
      orthonormal := hon
      plus_mem := Eventually.of_forall fun _ => one_mem _
      minus_mem := Eventually.of_forall fun _ => one_mem _
      clifford_eq := hP.mono fun y hy k => by rw [hy, Matrix.mul_one, Matrix.one_mul] }
  rw [F.isSpinConnectionAt_iff hx]
  refine forall_congr' fun v => ?_
  have h1 : F.connection v (ωp v) (ωm v) = fromBlocks (ωp v) 0 0 (ωm v) := by
    simp [AdaptedFrame.connection, F, matrixDeriv_const]
  have h2 : F.lineForm A v = Complex.I * (A.form i x ![v] : ℂ) := by
    simp only [AdaptedFrame.lineForm, F, det_one, mfderiv_const]
    exact (congrArg _ (mul_zero _)).trans (add_zero _)
  rw [h1, h2]

/-- **Adapted frames exist** near every point of a spinor frame, and their matrices of Clifford
multiplication can be those of any positive orthonormal frame. -/
theorem exists_adaptedFrame (hx : x ∈ S.baseSet i) {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsCliffordFrameFour P) : ∃ F : AdaptedFrame S i x, F.cliff = P := by
  obtain ⟨C, U, V, rfl, rfl, hz, hU, hV, hUV⟩ :=
    OrthonormalChart.exists_constantGauge S hx (mem_chart_source _ x) hP
  set φ := chartAt (EuclideanSpace ℝ (Fin 4)) C.center
  have hφ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ C.center :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center)
      (mem_chart_source _ _)
  have hpt : ∀ y ∈ φ.source, C.point (φ y) = y := fun y hy => φ.left_inv hy
  have hev : ∀ᶠ y in 𝓝 C.center, φ y ∈ C.domain ∧ C.point (φ y) = y := by
    filter_upwards [hφ.continuousAt.eventually (C.isOpen.mem_nhds hz),
      φ.open_source.mem_nhds (mem_chart_source _ _)] with y h1 h2 using ⟨h1, hpt y h2⟩
  have hW : ∀ W : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiffOn ℝ ∞ (fun z r q => W z r q) C.domain → ∀ a b,
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => W (φ y) a b) C.center := fun W hW a b =>
    ((contDiffOn_pi.1 (contDiffOn_pi.1 hW a) b).contDiffAt
      (C.isOpen.mem_nhds hz)).contMDiffAt.comp C.center hφ
  exact ⟨{
    field := C.field
    plus := fun y => U (φ y)
    minus := fun y => V (φ y)
    cliff := P
    contMDiffAt_field := fun k => by
      have h := OrthonormalChart.contMDiffAt_field hz k
      rwa [hpt _ (mem_chart_source _ _)] at h
    contMDiffAt_plus := hW U hU
    contMDiffAt_minus := hW V hV
    orthonormal := hev.mono fun y hy k l => by
      have h := OrthonormalChart.inner_tangent hy.1 k l
      rw [← OrthonormalChart.field_point hy.1, ← OrthonormalChart.field_point hy.1] at h
      rwa [hy.2] at h
    plus_mem := hev.mono fun y hy => mem_unitaryGroup_iff'.2 (hUV _ hy.1).1
    minus_mem := hev.mono fun y hy => mem_unitaryGroup_iff'.2 (hUV _ hy.1).2.1
    clifford_eq := hev.mono fun y hy k => by
      have h := (hUV _ hy.1).2.2 k
      have h2 : V (φ y) * (V (φ y))ᴴ = 1 := mul_eq_one_comm.1 (hUV _ hy.1).2.1
      have h3 : C.cliffMatrix k (φ y) = S.clifford C.index y (C.field k y) := by
        have h4 : ∀ q, q = y → S.clifford C.index q (C.field k q) =
            S.clifford C.index y (C.field k y) := fun q hq => by rw [hq]
        rw [← h4 _ hy.2, OrthonormalChart.field_point hy.1]
        rfl
      rw [← h, ← h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul] }, rfl⟩

end FurtherNotions
