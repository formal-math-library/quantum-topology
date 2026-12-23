/-
The principal embedding is unique up to conjugation.
-/
import Canon.Lemmas.FurtherTheory.PrincipalEmbedding
import Canon.Lemmas.FockGoncharov.RegularUnipotent
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The choice of the principal embedding

A homomorphism `ι` from `PGL₂(ℝ)` to `PGL_m(ℝ)` is conjugate to the principal embedding if and only
if it takes a unipotent matrix `≠ 1` to a unipotent matrix with one Jordan block.  No continuity is
asked for.

The image of `diag(2, 1)` conjugates the image of the unipotent matrix to its square, so the two are
as for the principal embedding, up to conjugation.  Then the images of the matrices `diag(a, 1)` are
diagonal, and the quotients of neighbouring entries are ring homomorphisms `ℝ → ℝ` in `a`, so they
are `a`.  The image of the swap of the coordinates follows from its relation with the unipotent
matrix.

## Main statements

* `FockGoncharov.exists_conj_principalPGL_iff`: the principal embedding is unique up to conjugation.
* `FockGoncharov.exists_conj_fuchsianLift_iff`: the same for the principal images of homomorphisms.
-/

open scoped MatrixGroups Polynomial
open Matrix FockGoncharov

noncomputable section

universe u

namespace FockGoncharov.PrincipalChoice

variable {n : ℕ}

/-- The principal image of a unipotent matrix: binomial coefficients. -/
theorem principalHom_unipotent (i j : Fin (n + 1)) :
    (principalHom (n + 1) (GeneralLinearGroup.upperRightHom (1 : ℝ))).val i j =
      (j : ℕ).choose i := by
  have h0 : FurtherTheory.columnForm (GeneralLinearGroup.upperRightHom (1 : ℝ)).val 0 = 1 := by
    simp [FurtherTheory.columnForm]
  have h1 : FurtherTheory.columnForm (GeneralLinearGroup.upperRightHom (1 : ℝ)).val 1 =
      1 + Polynomial.X := by
    simp [FurtherTheory.columnForm]
  rw [FurtherTheory.principalHom_entry, h0, h1, one_pow, one_mul, add_comm,
    Polynomial.coeff_X_add_one_pow]

/-- The principal image of a diagonal matrix. -/
theorem principalHom_of_diagonal {g : GL (Fin 2) ℝ} {a : ℝ} (hg : g.val = diagonal ![a, 1]) :
    (principalHom (n + 1) g).val = diagonal fun i : Fin (n + 1) => a ^ (n - i : ℕ) := by
  have h0 : FurtherTheory.columnForm g.val 0 = Polynomial.C a := by
    simp [FurtherTheory.columnForm, hg]
  have h1 : FurtherTheory.columnForm g.val 1 = Polynomial.X := by
    simp [FurtherTheory.columnForm, hg]
  ext i j
  rw [FurtherTheory.principalHom_entry, h0, h1, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, diagonal_apply, Nat.add_sub_cancel]
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h, Fin.val_ne_of_ne h]

section Projective

open ProjGenLinGroup GeneralLinearGroup

/-- Matrices with the same class are proportional. -/
theorem exists_smul_of_mk_eq {m : ℕ} {A B : GL (Fin m) ℝ} (h : mk A = mk B) :
    ∃ s : ℝ, s ≠ 0 ∧ A.val = s • B.val := by
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 h.symm
  refine ⟨u, u.ne_zero, ?_⟩
  rw [← hu]
  ext i j
  simp [mul_comm]

/-- Proportional matrices have the same class. -/
theorem mk_eq_of_smul {m : ℕ} {A B : GL (Fin m) ℝ} {s : ℝ} (hs : s ≠ 0) (h : A.val = s • B.val) :
    mk A = mk B := by
  refine (mk_eq_mk_iff.2 ⟨Units.mk0 s hs, Units.ext ?_⟩).symm
  rw [h]
  ext i j
  simp [mul_comm]

/-- The matrix `diag(a, 1)`. -/
def torus (a : ℝˣ) : GL (Fin 2) ℝ where
  val := !![(a : ℝ), 0; 0, 1]
  inv := !![((a⁻¹ : ℝˣ) : ℝ), 0; 0, 1]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

/-- The swap of the two coordinates. -/
def flip : GL (Fin 2) ℝ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

theorem torus_mul_upperRightHom (a : ℝˣ) (b : ℝ) :
    torus a * upperRightHom b = upperRightHom (a * b) * torus a :=
  Units.ext (by simp [torus])

theorem mk_flip_mul_torus (a : ℝˣ) : mk (flip * torus a) = mk (torus a⁻¹ * flip) :=
  mk_eq_of_smul a.ne_zero (by simp [torus, flip])

theorem flip_mul_upperRightHom_mul_flip :
    flip * upperRightHom 1 * flip = upperRightHom 1 * torus (-1) * flip * upperRightHom 1 :=
  Units.ext (by simp [torus, flip])

/-- Two homomorphisms from `PGL₂(ℝ)` are equal when they agree on the classes of the matrices
`diag(a, 1)`, of one unipotent matrix and of the swap of the coordinates. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : PGL(2, ℝ) →* G}
    (hd : ∀ a, φ (mk (torus a)) = ψ (mk (torus a)))
    (hu : φ (mk (upperRightHom 1)) = ψ (mk (upperRightHom 1)))
    (hs : φ (mk flip) = ψ (mk flip)) : φ = ψ := by
  have hu' (c : ℝ) : φ (mk (upperRightHom c)) = ψ (mk (upperRightHom c)) := by
    obtain rfl | hc := eq_or_ne c 0
    · simp
    · have h := torus_mul_upperRightHom (Units.mk0 c hc) 1
      rw [Units.val_mk0, mul_one, ← mul_inv_eq_iff_eq_mul] at h
      simp only [← h, map_mul, map_inv, hd, hu]
  refine MonoidHom.ext fun y => ?_
  obtain ⟨g, rfl⟩ := mk_surjective y
  suffices h : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 → ∀ g : GL (Fin 2) ℝ, g.val = M →
      φ (mk g) = ψ (mk g) from h g.val g.det.ne_zero g rfl
  intro M hM
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ g : GL (Fin 2) ℝ, g.val = M →
      φ (mk g) = ψ (mk g)) M hM (fun D hD g hg => ?_) (fun t g hg => ?_)
    fun A B hA hB hA' hB' g hg => ?_
  · have h : g.val = !![D 0, 0; 0, D 1] := by
      rw [hg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [det_diagonal, Fin.prod_univ_two] at hD
    obtain ⟨h0, h1⟩ := mul_ne_zero_iff.1 hD
    rw [mk_eq_of_smul (B := torus (Units.mk0 (D 0 / D 1) (div_ne_zero h0 h1))) h1, hd]
    rw [h]
    simp [torus, mul_div_cancel₀ _ h1]
  · obtain ⟨i, j, hij, c⟩ := t
    rw [TransvectionStruct.toMatrix_mk, transvection] at hg
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · have h : g = upperRightHom c := Units.ext (by
        rw [hg]
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      rw [h, hu']
    · have h : g = flip * upperRightHom c * flip := Units.ext (by
        rw [hg]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [flip])
      simp only [h, map_mul, hu', hs]
  · obtain ⟨A, rfl⟩ := (isUnit_iff_isUnit_det A).2 hA.isUnit
    obtain ⟨B, rfl⟩ := (isUnit_iff_isUnit_det B).2 hB.isUnit
    rw [show g = A * B from Units.ext hg, map_mul, map_mul, map_mul, hA' A rfl, hB' B rfl]

end Projective

section Projective

open ProjGenLinGroup GeneralLinearGroup

variable {ψ : PGL(2, ℝ) →* PGL(n + 1, ℝ)}

/-- A homomorphism that agrees with the principal embedding on `diag(2, 1)` takes diagonal matrices
to diagonal ones. -/
theorem exists_diagonal (hd : ψ (mk (torus (Units.mk0 2 two_ne_zero))) =
      mk (principalHom (n + 1) (torus (Units.mk0 2 two_ne_zero)))) (a : ℝˣ) :
    ∃ (X : GL (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ), ψ (mk (torus a)) = mk X ∧
      X.val = diagonal x ∧ ∀ i, x i ≠ 0 := by
  obtain ⟨X, hX⟩ := mk_surjective (ψ (mk (torus a)))
  set D := principalHom (n + 1) (torus (Units.mk0 2 two_ne_zero)) with hD
  have hD' : D.val = diagonal fun i : Fin (n + 1) => (2 : ℝ) ^ (n - i : ℕ) :=
    principalHom_of_diagonal (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [torus])
  have e : mk (X * D * X⁻¹) = mk D := by
    have h : torus a * torus (Units.mk0 2 two_ne_zero) * (torus a)⁻¹ =
        torus (Units.mk0 2 two_ne_zero) := by
      rw [mul_inv_eq_iff_eq_mul]
      exact Units.ext (by simp [torus, mul_comm])
    rw [map_mul, map_mul, map_inv, hX, ← hd, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, h]
  obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq e
  have ht : 0 < D.val.trace := by
    rw [hD', trace_diagonal]
    positivity
  have h1 := congrArg Matrix.trace hs
  rw [Units.val_mul, Units.val_mul, trace_mul_cycle, Units.inv_mul, one_mul, trace_smul,
    smul_eq_mul, eq_comm, mul_left_eq_self₀, or_iff_left ht.ne'] at h1
  rw [h1, one_smul, ← Units.ext_iff, mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul,
    Units.val_mul, hD'] at hs
  have hoff (i j : Fin (n + 1)) (h : i ≠ j) : X.val i j = 0 := by
    have h2 := congrFun₂ hs i j
    rw [mul_diagonal, diagonal_mul, mul_comm, mul_eq_mul_right_iff] at h2
    refine h2.resolve_left fun h2 => h (Fin.ext ?_)
    have h3 : n - (j : ℕ) = n - i :=
      pow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num) h2
    omega
  have hx : X.val = diagonal fun i => X.val i i := by
    ext i j
    obtain rfl | h := eq_or_ne i j
    · rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ h, hoff i j h]
  refine ⟨X, _, hX.symm, hx, fun i hi => X.det.ne_zero ?_⟩
  rw [GeneralLinearGroup.val_det_apply, hx, det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- A homomorphism that agrees with the principal embedding on one unipotent matrix and on
`diag(2, 1)` agrees with it on all matrices `diag(a, 1)`. -/
theorem torus_eq (hu : ψ (mk (upperRightHom 1)) = mk (principalHom (n + 1) (upperRightHom 1)))
    (hd : ψ (mk (torus (Units.mk0 2 two_ne_zero))) =
      mk (principalHom (n + 1) (torus (Units.mk0 2 two_ne_zero)))) (a : ℝˣ) :
    ψ (mk (torus a)) = mk (principalHom (n + 1) (torus a)) := by
  set P := principalHom (n + 1) (upperRightHom (1 : ℝ)) with hP
  choose X x hX hXx hx0 using exists_diagonal hd
  -- the images of the unipotent matrices
  have hV (b : ℝ) : ∃ V : GL (Fin (n + 1)) ℝ, ψ (mk (upperRightHom b)) = mk V ∧
      ∀ i j, j ≤ i → V.val i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by
    obtain rfl | hb := eq_or_ne b 0
    · exact ⟨1, by simp, fun i j _ => rfl⟩
    · have h := torus_mul_upperRightHom (Units.mk0 b hb) 1
      rw [Units.val_mk0, mul_one, ← mul_inv_eq_iff_eq_mul] at h
      refine ⟨X (Units.mk0 b hb) * P * (X (Units.mk0 b hb))⁻¹, ?_, fun i j hij => ?_⟩
      · simp only [← h, map_mul, map_inv, hX, hu]
      · have e : (X (Units.mk0 b hb) * P * (X (Units.mk0 b hb))⁻¹).val * (X (Units.mk0 b hb)).val =
            (X (Units.mk0 b hb)).val * P.val := by
          rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
        replace e := congrFun₂ e i j
        rw [hXx, mul_diagonal, diagonal_mul, hP, principalHom_unipotent] at e
        obtain rfl | h := eq_or_ne i j
        · rw [one_apply_eq]
          rw [Nat.choose_self, Nat.cast_one, mul_comm] at e
          exact mul_left_cancel₀ (hx0 _ i) e
        · rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne hij (Fin.val_ne_of_ne h.symm)),
            Nat.cast_zero, mul_zero] at e
          rw [one_apply_ne h]
          exact (mul_eq_zero.1 e).resolve_right (hx0 _ j)
  choose V hVψ hV1 using hV
  have hone (i : Fin n) : V 1 i.castSucc i.succ = i + 1 := by
    obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq ((hVψ 1).symm.trans hu)
    have h0 := congrFun₂ hs 0 0
    rw [hV1 1 0 0 le_rfl, one_apply_eq, Matrix.smul_apply, hP, principalHom_unipotent, smul_eq_mul,
      Nat.choose_self, Nat.cast_one, mul_one] at h0
    rw [hs, ← h0, one_smul, principalHom_unipotent, Fin.val_succ, Fin.val_castSucc,
      Nat.choose_succ_self_right, Nat.cast_succ]
  have hadd (b c : ℝ) (i : Fin n) : V (b + c) i.castSucc i.succ =
      V b i.castSucc i.succ + V c i.castSucc i.succ := by
    have e : mk (V (b + c)) = mk (V b * V c) := by
      rw [map_mul, ← hVψ, ← hVψ, ← hVψ, AddChar.map_add_eq_mul, map_mul, map_mul]
    obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq e
    obtain ⟨h1, h2⟩ := mul_apply_of_unipotent (hV1 b) (hV1 c)
    have h0 := congrFun₂ hs 0 0
    rw [hV1 _ 0 0 le_rfl, one_apply_eq, Matrix.smul_apply, Units.val_mul, h1, smul_eq_mul,
      mul_one] at h0
    rw [hs, ← h0, one_smul, Units.val_mul, h2]
  have hmul (b : ℝˣ) (c : ℝ) (i : Fin n) : V (b * c) i.castSucc i.succ * x b i.succ =
      x b i.castSucc * V c i.castSucc i.succ := by
    have e : mk (X b * V c) = mk (V (b * c) * X b) := by
      rw [map_mul, map_mul, ← hVψ, ← hVψ, ← hX, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        torus_mul_upperRightHom]
    obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq e
    have h (i j : Fin (n + 1)) := congrFun₂ hs i j
    simp only [Units.val_mul, hXx, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul] at h
    have h0 := h 0 0
    rw [hV1 _ 0 0 le_rfl, hV1 _ 0 0 le_rfl, one_apply_eq, mul_one, one_mul, eq_comm,
      mul_left_eq_self₀, or_iff_left (hx0 b 0)] at h0
    rw [h, h0, one_mul]
  have hid (b : ℝ) (i : Fin n) : V b i.castSucc i.succ = (i + 1) * b := by
    have hi : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    have h0 : V 0 i.castSucc i.succ = 0 := by simpa using hadd 0 0 i
    let f : ℝ →+* ℝ :=
      { toFun b := V b i.castSucc i.succ / (i + 1)
        map_one' := by rw [hone, div_self hi]
        map_mul' b c := by
          obtain rfl | hb := eq_or_ne b 0
          · rw [zero_mul, h0, zero_div, zero_mul]
          · have h1 := hmul (Units.mk0 b hb) 1 i
            have h2 := hmul (Units.mk0 b hb) c i
            rw [Units.val_mk0, mul_one, hone] at h1
            rw [Units.val_mk0] at h2
            have h3 := hx0 (Units.mk0 b hb) i.succ
            field_simp
            refine mul_right_cancel₀ h3 ?_
            linear_combination (i + 1 : ℝ) * h2 - V c i.castSucc i.succ * h1
        map_zero' := by rw [h0, zero_div]
        map_add' b c := by rw [hadd, add_div] }
    have h := DFunLike.congr_fun (Subsingleton.elim f (RingHom.id ℝ)) b
    exact (div_eq_iff hi).1 h |>.trans (mul_comm _ _)
  have hstep (i : Fin n) : x a i.castSucc = a * x a i.succ := by
    have h1 := hmul a 1 i
    rw [hid, hid] at h1
    have hi : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    refine mul_right_cancel₀ hi ?_
    linear_combination -h1
  have hpow (i : Fin (n + 1)) : x a i = x a (Fin.last n) * a ^ (n - i : ℕ) := by
    induction i using Fin.reverseInduction with
    | last => simp
    | cast i ih =>
      rw [hstep, ih, Fin.val_succ, Fin.val_castSucc, show n - (i : ℕ) = n - (i + 1) + 1 by omega,
        pow_succ]
      ring
  rw [hX]
  refine mk_eq_of_smul (hx0 a (Fin.last n)) ?_
  rw [hXx, principalHom_of_diagonal (a := a) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torus]), ← diagonal_smul]
  exact congrArg diagonal (funext hpow)

end Projective

section Projective

open ProjGenLinGroup GeneralLinearGroup

variable {ψ : PGL(2, ℝ) →* PGL(n + 1, ℝ)}

/-- A homomorphism that agrees with the principal embedding on upper triangular matrices takes the
swap of the coordinates to the reversal of the coordinates. -/
theorem exists_flip_eq (hu : ψ (mk (upperRightHom 1)) = mk (principalHom (n + 1) (upperRightHom 1)))
    (hd : ∀ a, ψ (mk (torus a)) = mk (principalHom (n + 1) (torus a))) {W : GL (Fin (n + 1)) ℝ}
    (hW : ψ (mk flip) = mk W) : ∃ s : ℝ, ∀ i j, W.val i j = if j = i.rev then s else 0 := by
  have hD (a : ℝˣ) : (principalHom (n + 1) (torus a)).val =
      diagonal fun i : Fin (n + 1) => (a : ℝ) ^ (n - i : ℕ) :=
    principalHom_of_diagonal (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [torus])
  have hoff (i j : Fin (n + 1)) (h : W.val i j ≠ 0) : j = i.rev := by
    have e := congrArg ψ (mk_flip_mul_torus (Units.mk0 2 two_ne_zero))
    rw [map_mul, map_mul, map_mul, map_mul, hW, hd, hd, ← map_mul, ← map_mul] at e
    obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq e
    rw [Units.val_mul, Units.val_mul, hD, hD] at hs
    have key (i j : Fin (n + 1)) (h : W.val i j ≠ 0) : (2 : ℝ) ^ ((n - i) + (n - j) : ℕ) = s := by
      have h1 := congrFun₂ hs i j
      rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, inv_pow] at h1
      rw [pow_add]
      field_simp at h1 ⊢
      linear_combination h1
    have row (i : Fin (n + 1)) : ∃ j, W.val i j ≠ 0 := by
      by_contra! h
      exact W.det.ne_zero (det_eq_zero_of_row_eq_zero i h)
    obtain ⟨j₀, h₀⟩ := row 0
    obtain ⟨j₁, h₁⟩ := row (Fin.last n)
    have inj := pow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num)
    have e₀ := inj ((key _ _ h₀).trans (key _ _ h₁).symm)
    have e₁ := inj ((key _ _ h).trans (key _ _ h₁).symm)
    rw [Fin.ext_iff, Fin.val_rev]
    simp only [Fin.val_zero, Fin.val_last] at e₀ e₁
    omega
  have hWv (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : (W.val *ᵥ v) i = W.val i i.rev * v i.rev := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
    rw [not_ne_iff.1 (mt (hoff i j) hj), zero_mul]
  -- the first column of the relation between the swap and the unipotent matrix
  have e := congrArg (fun g => ψ (mk g)) flip_mul_upperRightHom_mul_flip
  simp only [map_mul, hW, hu, hd] at e
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
  obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq e
  set P := principalHom (n + 1) (upperRightHom (1 : ℝ)) with hP
  have hW0 : W.val *ᵥ Pi.single 0 1 = W.val (Fin.last n) 0 • Pi.single (Fin.last n) 1 := by
    funext i
    rw [hWv, Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
    obtain rfl | h := eq_or_ne i (Fin.last n)
    · simp
    · have h' : i.rev ≠ 0 := fun h' => h (by rw [← i.rev_rev, h', Fin.rev_zero])
      rw [if_neg h, if_neg h', mul_zero, mul_zero]
  have hP0 : P.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    funext i
    rw [mulVec_single_one, col_apply, hP, principalHom_unipotent, Pi.single_apply]
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp
    · simp
  have hD0 : (principalHom (n + 1) (torus (-1))).val *ᵥ Pi.single (Fin.last n) 1 =
      Pi.single (Fin.last n) 1 := by
    rw [hD, diagonal_mulVec_single, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
  have hw : W.val (Fin.last n) 0 ≠ 0 := fun hw => W.det.ne_zero
    (det_eq_zero_of_column_eq_zero 0 fun i => by
      rw [← col_apply W.val 0 i, ← mulVec_single_one, hW0, hw, zero_smul, Pi.zero_apply])
  have h := congrArg (· *ᵥ Pi.single 0 1) hs
  simp only [Units.val_mul, ← mulVec_mulVec, smul_mulVec, hW0, hP0, mulVec_smul, hD0] at h
  rw [smul_comm s] at h
  have h := smul_right_injective _ hw h
  refine ⟨s, fun i j => ?_⟩
  split_ifs with hij
  · subst hij
    have hi := congrFun h i
    rw [hWv, mulVec_single_one, col_apply, Pi.smul_apply, col_apply, hP, principalHom_unipotent,
      principalHom_unipotent, Fin.val_last, Fin.val_rev, Nat.add_sub_add_right,
      Nat.choose_symm (Nat.lt_succ_iff.1 i.2), smul_eq_mul] at hi
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 i.2)).ne') hi
  · exact not_ne_iff.1 (mt (hoff i j) hij)

/-- A homomorphism that agrees with the principal embedding on one unipotent matrix and on
`diag(2, 1)` is the principal embedding. -/
theorem eq_principalPGL
    (hu : ψ (mk (upperRightHom 1)) = mk (principalHom (n + 1) (upperRightHom 1)))
    (hd : ψ (mk (torus (Units.mk0 2 two_ne_zero))) =
      mk (principalHom (n + 1) (torus (Units.mk0 2 two_ne_zero)))) : ψ = principalPGL (n + 1) := by
  refine hom_ext (torus_eq hu hd) hu ?_
  obtain ⟨W, hW⟩ := mk_surjective (ψ (mk flip))
  obtain ⟨s, hs⟩ := exists_flip_eq hu (torus_eq hu hd) hW.symm
  obtain ⟨s', hs'⟩ := exists_flip_eq (ψ := principalPGL (n + 1)) rfl (fun _ => rfl)
    (W := principalHom (n + 1) flip) rfl
  rw [← hW]
  have h0 : s ≠ 0 := fun h => W.det.ne_zero (det_eq_zero_of_row_eq_zero 0 fun j => by
    rw [hs, h, ite_self])
  have h0' : s' ≠ 0 := fun h => (principalHom (n + 1) flip).det.ne_zero
    (det_eq_zero_of_row_eq_zero 0 fun j => by rw [hs', h, ite_self])
  refine mk_eq_of_smul (div_ne_zero h0 h0') (Matrix.ext fun i j => ?_)
  rw [hs, Matrix.smul_apply, hs', smul_eq_mul]
  split_ifs
  · exact (div_mul_cancel₀ s h0').symm
  · rw [mul_zero]

end Projective

/-- The principal image of a unipotent matrix is unipotent with one Jordan block. -/
theorem principalHom_upperRightHom_one (n : ℕ) :
    ((principalHom (n + 1) (GeneralLinearGroup.upperRightHom (1 : ℝ))).val - 1) ^ (n + 1) = 0 ∧
      ((principalHom (n + 1) (GeneralLinearGroup.upperRightHom (1 : ℝ))).val - 1) ^ n ≠ 0 := by
  have key := pow_apply_of_strict
    (A := (principalHom (n + 1) (GeneralLinearGroup.upperRightHom (1 : ℝ))).val - 1)
    (fun i j h => by
    rw [Matrix.sub_apply, principalHom_unipotent, sub_eq_zero]
    obtain rfl | h' := eq_or_ne i j
    · simp
    · rw [one_apply_ne h', Nat.choose_eq_zero_of_lt (lt_of_le_of_ne h (Fin.val_ne_of_ne h'.symm)),
        Nat.cast_zero]) (fun i => by
    rw [Matrix.sub_apply, principalHom_unipotent, one_apply_ne (Fin.castSucc_lt_succ).ne, sub_zero,
      Fin.val_succ, Fin.val_castSucc, Nat.choose_succ_self_right, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero i)
  refine ⟨Matrix.ext fun i j => ((key (n + 1) i j).1 (by omega)), fun h => ?_⟩
  exact (key n 0 (Fin.last n)).2 (by simp) (by rw [h, Matrix.zero_apply])

/-- A matrix that conjugates, up to a scalar, a unipotent matrix to its square does so without the
scalar. -/
theorem semiconjBy_of_unipotent {U H : GL (Fin (n + 1)) ℝ} (hU : (U.val - 1) ^ (n + 1) = 0)
    (h : ProjGenLinGroup.mk (H * U) = ProjGenLinGroup.mk (U ^ 2 * H)) :
    SemiconjBy H.val U.val (U.val ^ 2) := by
  obtain ⟨s, -, hs⟩ := exists_smul_of_mk_eq h
  have ht {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : IsNilpotent (A - 1)) :
      A.trace = n + 1 := by
    have := (isNilpotent_trace_of_isNilpotent hA).eq_zero
    rw [trace_sub, trace_one, sub_eq_zero] at this
    simpa using this
  have hN : IsNilpotent (U.val - 1) := ⟨_, hU⟩
  have hN2 : IsNilpotent (U.val ^ 2 - 1) := by
    rw [show U.val ^ 2 - 1 = (U.val - 1) * (U.val + 1) by noncomm_ring]
    exact (show Commute (U.val - 1) (U.val + 1) by
      rw [commute_iff_eq]
      noncomm_ring).isNilpotent_mul_right hN
  have e := congrArg (fun A => (A * H⁻¹.val).trace) hs
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, smul_mul_assoc, mul_assoc, Units.mul_inv,
    mul_one, trace_smul] at e
  rw [← mul_assoc, trace_mul_cycle, Units.inv_mul, one_mul, ht hN, ht hN2, smul_eq_mul, eq_comm,
    mul_left_eq_self₀, or_iff_left (by positivity)] at e
  rw [e, one_smul] at hs
  exact hs

end FockGoncharov.PrincipalChoice

open FockGoncharov.PrincipalChoice Matrix.ProjGenLinGroup in
/-- **The principal embedding is unique up to conjugation.**  A homomorphism `PGL₂(ℝ) → PGL_m(ℝ)`
takes the class of a unipotent matrix `≠ 1` to that of a unipotent matrix with one Jordan block if
and only if it is conjugate to the principal embedding. -/
theorem FockGoncharov.exists_conj_principalPGL_iff {m : ℕ} {ι : PGL(2, ℝ) →* PGL(m, ℝ)} :
    (∃ u : GL (Fin m) ℝ, ι (mk (GeneralLinearGroup.upperRightHom 1)) = mk u ∧
      minpoly ℝ u.val = (Polynomial.X - 1) ^ m) ↔
      ∃ x, ∀ y, ι y = x * principalPGL m y * x⁻¹ := by
  obtain _ | n := m
  · have h : Subsingleton PGL(0, ℝ) := ⟨fun x y => by
      obtain ⟨X, rfl⟩ := mk_surjective x
      obtain ⟨Y, rfl⟩ := mk_surjective y
      rw [Subsingleton.elim X Y]⟩
    exact iff_of_true ⟨1, Subsingleton.elim _ _, minpoly.subsingleton ℝ _⟩
      ⟨1, fun _ => Subsingleton.elim _ _⟩
  have h2 (y : ℝˣ) (hy : (y : ℝ) = 2) : torus y * GeneralLinearGroup.upperRightHom 1 =
      GeneralLinearGroup.upperRightHom 1 ^ 2 * torus y := by
    rw [torus_mul_upperRightHom, hy, mul_one, ← AddChar.map_nsmul_eq_pow, nsmul_one, Nat.cast_ofNat]
  simp only [minpoly_eq_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨H, hH⟩ := mk_surjective (ι (mk (torus (Units.mk0 2 two_ne_zero))))
    have e1 : SemiconjBy H.val u.val (u.val ^ 2) := semiconjBy_of_unipotent h.1 (by
      rw [map_mul, map_mul, map_pow, hH, ← hu, ← map_mul, ← map_mul, h2 _ rfl, map_mul, map_mul,
        map_pow, map_pow])
    set D := principalHom (n + 1) (torus (Units.mk0 2 two_ne_zero)) with hD
    set P := principalHom (n + 1) (GeneralLinearGroup.upperRightHom (1 : ℝ)) with hP
    have e2 : SemiconjBy D.val P.val (P.val ^ 2) := by
      have e := congrArg (fun g => (principalHom (n + 1) g).val) (h2 (Units.mk0 2 two_ne_zero) rfl)
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] at e
      exact e
    have hP1 := principalHom_upperRightHom_one n
    obtain ⟨B, c, hB, hBH⟩ := exists_conj_pair h.1 h.2 hP1.1 hP1.2 H.isUnit D.isUnit e1 e2
    have hc : c ≠ 0 := by
      rintro rfl
      have := (B * H).ne_zero
      rw [Units.val_mul, hBH.eq, zero_smul, zero_mul] at this
      exact this rfl
    have key := eq_principalPGL (ψ := (MulAut.conj (mk B)).toMonoidHom.comp ι) (by
      show mk B * ι _ * (mk B)⁻¹ = mk P
      rw [hu, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
      exact congrArg mk (Units.ext hB)) (by
      show mk B * ι _ * (mk B)⁻¹ = mk D
      rw [← hH, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
      exact mk_eq_of_smul hc (hBH.eq.trans (smul_mul_assoc _ _ _)))
    refine ⟨(mk B)⁻¹, fun y => ?_⟩
    rw [← key]
    show ι y = (mk B)⁻¹ * (mk B * ι y * (mk B)⁻¹) * (mk B)⁻¹⁻¹
    group
  · rintro ⟨x, hx⟩
    obtain ⟨X, rfl⟩ := mk_surjective x
    refine ⟨X * principalHom (n + 1) (GeneralLinearGroup.upperRightHom 1) * X⁻¹, ?_,
      unipotent_of_conj X ?_ (principalHom_upperRightHom_one n)⟩
    · rw [hx, map_mul, map_mul, map_inv]
      rfl
    · simp [SemiconjBy, mul_assoc]

/-- **The principal image of a homomorphism does not depend on the choice of the principal
embedding.**  For a homomorphism `ι` from `PGL₂(ℝ)` to `PGL_m(ℝ)` the composites of all
homomorphisms `ρ₀` with `ι` are, up to one conjugation, their principal images if and only if `ι`
takes the class of a unipotent matrix `≠ 1` to that of a unipotent matrix with one Jordan block. -/
theorem FockGoncharov.exists_conj_fuchsianLift_iff {m : ℕ} {ι : RealPGL 2 →* RealPGL m} :
    (∃ x, ∀ (Γ : Type u) [Group Γ] (ρ₀ : Γ →* RealPGL 2) (γ : Γ),
      ι (ρ₀ γ) = x * fuchsianLift m ρ₀ γ * x⁻¹) ↔
      ∃ u : GL (Fin m) ℝ, ι (GeneralLinearGroup.upperRightHom (1 : ℝ) : GL (Fin 2) ℝ) = u ∧
        minpoly ℝ u.val = (Polynomial.X - 1) ^ m := by
  refine Iff.trans ?_ (exists_conj_principalPGL_iff (ι := ι)).symm
  refine exists_congr fun x => ⟨fun h y => ?_, fun h Γ _ ρ₀ γ => h (ρ₀ γ)⟩
  exact h (ULift (RealPGL 2)) MulEquiv.ulift.toMonoidHom ⟨y⟩
