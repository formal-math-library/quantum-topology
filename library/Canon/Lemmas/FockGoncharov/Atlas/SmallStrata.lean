/-
Charts for the glued configurations in which two flags of a triangle are not opposite.
-/
import Canon.Lemmas.FockGoncharov.Atlas.GluingEquations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The small strata of the gluing equations

Two invertible frames lie in the position of a permutation `s` when their quotient lies in its
Bruhat cell.  The glued configurations of given positions are parametrised by the flags at the
corners, built in each triangle along two of its sides, and by triangular matrices on the edges.
The dimension of this parameter space is too small unless all positions are general.

## Main definitions and statements

* `FockGoncharov.IsInPosition`: the relative position of two frames.
* `FockGoncharov.exists_small_charts`: countably many small charts cover the glued configurations
  in which some side has flags that are not opposite.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {m : ℕ}

/-- An invertible upper triangular matrix. -/
def IsBorelMatrix (U : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  U.IsUpperTriangular ∧ U.det ≠ 0

theorem IsBorelMatrix.one : IsBorelMatrix (1 : Matrix (Fin m) (Fin m) ℂ) :=
  ⟨blockTriangular_one, by simp⟩

theorem IsBorelMatrix.mul {U V : Matrix (Fin m) (Fin m) ℂ} (hU : IsBorelMatrix U)
    (hV : IsBorelMatrix V) : IsBorelMatrix (U * V) :=
  ⟨hU.1.mul hV.1, by rw [det_mul]; exact mul_ne_zero hU.2 hV.2⟩

theorem IsBorelMatrix.inv {U : Matrix (Fin m) (Fin m) ℂ} (hU : IsBorelMatrix U) :
    IsBorelMatrix U⁻¹ := by
  let := invertibleOfIsUnitDet U (isUnit_iff_ne_zero.2 hU.2)
  refine ⟨blockTriangular_inv_of_blockTriangular hU.1, ?_⟩
  rw [det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hU.2

theorem IsBorelMatrix.smul {U : Matrix (Fin m) (Fin m) ℂ} (hU : IsBorelMatrix U) {c : ℂ}
    (hc : c ≠ 0) : IsBorelMatrix (c • U) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · simp [hU.1 hij]
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hU.2

/-- The permutation matrix of `s`, with ones at the places `(s j, j)`. -/
noncomputable def posMatrix (s : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
  Equiv.Perm.permMatrix ℂ s.symm

theorem posMatrix_symm (s : Equiv.Perm (Fin m)) :
    posMatrix s.symm = Equiv.Perm.permMatrix ℂ s := by
  rw [posMatrix, Equiv.symm_symm]

theorem posMatrix_mul_posMatrix_symm (s : Equiv.Perm (Fin m)) :
    posMatrix s * posMatrix s.symm = 1 := by
  have h := permMatrix_mul (R := ℂ) s (s⁻¹ : Equiv.Perm (Fin m))
  rw [mul_inv_cancel, Matrix.permMatrix_one] at h
  rw [posMatrix_symm]
  exact h.symm

theorem posMatrix_symm_mul_posMatrix (s : Equiv.Perm (Fin m)) :
    posMatrix s.symm * posMatrix s = 1 := by
  simpa using posMatrix_mul_posMatrix_symm s.symm

theorem posMatrix_det_ne_zero (s : Equiv.Perm (Fin m)) : (posMatrix s).det ≠ 0 :=
  fun h => zero_ne_one (α := ℂ) (by
    rw [← det_one (n := Fin m) (R := ℂ), ← posMatrix_mul_posMatrix_symm s, det_mul, h, zero_mul])

theorem posMatrix_symm_mul_mul (s : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) ℂ) :
    posMatrix s.symm * A * posMatrix s = A.submatrix s s := by
  rw [posMatrix_symm, posMatrix]
  exact permMatrix_mul_mul_symm_permMatrix s A

theorem posMatrix_mul_mul_symm (s : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) ℂ) :
    posMatrix s * A * posMatrix s.symm = A.submatrix s.symm s.symm := by
  simpa using posMatrix_symm_mul_mul s.symm A

/-- A point of the cell of `s` conjugates to an upper triangular matrix. -/
theorem isBorelMatrix_conj_cellMatrix (s : Equiv.Perm (Fin m)) (x : inversionSet s → ℂ) :
    IsBorelMatrix (posMatrix s * cellMatrix s x * posMatrix s.symm) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · have hij' : j < i := hij
    rw [posMatrix_mul_mul_symm, submatrix_apply, cellMatrix_apply, dif_neg, if_neg]
    · exact fun e => hij'.ne' (s.symm.injective e)
    · rw [mem_inversionSet]
      rintro ⟨-, h⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h.not_gt hij'
  · rw [det_mul, det_mul, det_cellMatrix, mul_one, ← det_mul, posMatrix_mul_posMatrix_symm,
      det_one]
    exact one_ne_zero

/-- The frames `X`, `Y` are in the position of `s`: their quotient lies in its double coset. -/
def IsInPosition (s : Equiv.Perm (Fin m)) (X Y : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ M U, IsBorelMatrix M ∧ IsBorelMatrix U ∧ Y = X * (M * posMatrix s * U)

theorem exists_isInPosition {X Y : Matrix (Fin m) (Fin m) ℂ} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    ∃ s, IsInPosition s X Y := by
  have hd : (X⁻¹ * Y).det ≠ 0 := by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hX) hY
  obtain ⟨s, x, U, hU, hU', h⟩ := exists_bruhat hd
  refine ⟨s, _, U, isBorelMatrix_conj_cellMatrix s x, ⟨hU, hU'⟩, ?_⟩
  rw [Matrix.mul_assoc (posMatrix s * cellMatrix s x) (posMatrix s.symm),
    posMatrix_symm_mul_posMatrix, Matrix.mul_one]
  rw [posMatrix, ← h, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hX)]

theorem IsInPosition.mul_right {s : Equiv.Perm (Fin m)} {X Y V W : Matrix (Fin m) (Fin m) ℂ}
    (h : IsInPosition s X Y) (hV : IsBorelMatrix V) (hW : IsBorelMatrix W) :
    IsInPosition s (X * V) (Y * W) := by
  obtain ⟨M, U, hM, hU, rfl⟩ := h
  refine ⟨V⁻¹ * M, U * W, hV.inv.mul hM, hU.mul hW, ?_⟩
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hV.2)]

theorem IsInPosition.mul_left {s : Equiv.Perm (Fin m)} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (h : IsInPosition s X Y) (A : Matrix (Fin m) (Fin m) ℂ) :
    IsInPosition s (A * X) (A * Y) := by
  obtain ⟨M, U, hM, hU, rfl⟩ := h
  exact ⟨M, U, hM, hU, (Matrix.mul_assoc _ _ _).symm⟩

theorem IsInPosition.symm {s : Equiv.Perm (Fin m)} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (h : IsInPosition s X Y) : IsInPosition s.symm Y X := by
  obtain ⟨M, U, hM, hU, rfl⟩ := h
  refine ⟨U⁻¹, M⁻¹, hU.inv, hM.inv, ?_⟩
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hU.2),
    ← Matrix.mul_assoc (posMatrix s), posMatrix_mul_posMatrix_symm, Matrix.one_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.2), Matrix.mul_one]

/-- Double cosets of different permutations are different. -/
theorem perm_eq_of_mul_posMatrix {s t : Equiv.Perm (Fin m)} {M N : Matrix (Fin m) (Fin m) ℂ}
    (hM : IsBorelMatrix M) (hN : N.IsUpperTriangular)
    (h : posMatrix t.symm * M * posMatrix s = N) : t = s := by
  have hMd : ∀ i, M i i ≠ 0 := fun i => by
    have := hM.2
    rw [det_of_isUpperTriangular hM.1, Finset.prod_ne_zero_iff] at this
    exact this i (Finset.mem_univ i)
  have hentry : ∀ a b, N a b = M (t a) (s b) := fun a b => by
    rw [← h, posMatrix_symm, posMatrix]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm, submatrix_apply, id]
  have hle : ∀ i, ((t.symm i : Fin m) : ℕ) ≤ (s.symm i : Fin m) := fun i => by
    by_contra hlt
    refine hMd i ?_
    have hlt' : s.symm i < t.symm i := Fin.lt_def.2 (by omega)
    have := hentry (t.symm i) (s.symm i)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    rw [← this]
    exact hN hlt'
  have hsum : ∑ i, ((t.symm i : Fin m) : ℕ) = ∑ i, ((s.symm i : Fin m) : ℕ) := by
    rw [Equiv.sum_comp t.symm fun i : Fin m => (i : ℕ),
      Equiv.sum_comp s.symm fun i : Fin m => (i : ℕ)]
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum
  have : t.symm = s.symm := Equiv.ext fun i => Fin.ext (heq i (Finset.mem_univ i))
  simpa using congrArg Equiv.symm this

/-- Frames in the position of `s` differ by a point of its cell and an upper triangular matrix. -/
theorem IsInPosition.exists_cell {s : Equiv.Perm (Fin m)} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (h : IsInPosition s X Y) :
    ∃ x U, IsBorelMatrix U ∧ Y = X * (posMatrix s * cellMatrix s x * U) := by
  obtain ⟨M, U, hM, hU, rfl⟩ := h
  have hd : (M * posMatrix s * U).det ≠ 0 := by
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero hM.2 (posMatrix_det_ne_zero s)) hU.2
  obtain ⟨t, x, U', hU₁, hU₂, h'⟩ := exists_bruhat hd
  let M' := posMatrix t * cellMatrix t x * posMatrix t.symm
  have hM' : IsBorelMatrix M' := isBorelMatrix_conj_cellMatrix t x
  have hM't : M' * posMatrix t = posMatrix t * cellMatrix t x := by
    simp only [M', Matrix.mul_assoc, posMatrix_symm_mul_posMatrix, Matrix.mul_one]
  have ht : t = s := by
    refine perm_eq_of_mul_posMatrix (hM'.inv.mul hM)
      (IsBorelMatrix.mul ⟨hU₁, hU₂⟩ hU.inv).1 ?_
    calc posMatrix t.symm * (M'⁻¹ * M) * posMatrix s
        = posMatrix t.symm * (M'⁻¹ * ((M * posMatrix s * U) * U⁻¹)) := by
          rw [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hU.2)]
          simp only [Matrix.mul_assoc]
      _ = posMatrix t.symm * (M'⁻¹ * ((M' * posMatrix t * U') * U⁻¹)) := by
          rw [hM't, h']; rfl
      _ = U' * U⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hM'.2), ← Matrix.mul_assoc,
            posMatrix_symm_mul_posMatrix, Matrix.one_mul]
  subst ht
  exact ⟨x, U', ⟨hU₁, hU₂⟩, by rw [h', posMatrix]⟩

theorem adjugate_mul_mul_self (X A : Matrix (Fin m) (Fin m) ℂ) :
    X.adjugate * (X * A) = X.det • A := by
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Frames in general position give opposite flags. -/
theorem IsInPosition.isOppositePair {X Y : Matrix (Fin m) (Fin m) ℂ} (hX : X.det ≠ 0)
    (h : IsInPosition Fin.revPerm X Y) : IsOppositePair X Y := by
  obtain ⟨x, U, hU, rfl⟩ := h.exists_cell
  intro n hn
  have e : Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) *
      (X.adjugate * (X * (posMatrix Fin.revPerm * cellMatrix Fin.revPerm x * U))) =
      cellMatrix Fin.revPerm x * (X.det • U) := by
    rw [adjugate_mul_mul_self, Matrix.mul_smul, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc]
    rw [← posMatrix_symm, posMatrix_symm_mul_posMatrix, Matrix.one_mul]
  rw [e]
  exact leadingMinor_mul_upper_ne_zero (fun i j hij => cellMatrix_of_lt _ _ hij)
    (cellMatrix_self _ _) (hU.smul hX).1 (hU.smul hX).2 hn

/-- The quotient of two frames in the coordinates of a position. -/
noncomputable def pairQuotient (s : Equiv.Perm (Fin m)) (X Y : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  posMatrix s.symm * (X.adjugate * Y)

/-- A frame of the first flag of a pair in the position of `s` which renamed by `s` is also a
frame of the second. -/
noncomputable def adaptedFrame (s : Equiv.Perm (Fin m)) (X Y : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  X * (posMatrix s * lowerFactor (pairQuotient s X Y) * posMatrix s.symm)

theorem IsInPosition.adaptedFrame_spec {s : Equiv.Perm (Fin m)}
    {X Y : Matrix (Fin m) (Fin m) ℂ} (h : IsInPosition s X Y) (hX : X.det ≠ 0) :
    (∀ (n : ℕ) (hn : n ≤ m), leadingMinor (pairQuotient s X Y) n hn ≠ 0) ∧
      ∃ M U, IsBorelMatrix M ∧ IsBorelMatrix U ∧ adaptedFrame s X Y = X * M ∧
        Y = adaptedFrame s X Y * posMatrix s * U := by
  obtain ⟨x, U, hU, rfl⟩ := h.exists_cell
  have hQ : pairQuotient s X (X * (posMatrix s * cellMatrix s x * U)) =
      cellMatrix s x * (X.det • U) := by
    rw [pairQuotient, adjugate_mul_mul_self, Matrix.mul_smul, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc]
    rw [posMatrix_symm_mul_posMatrix, Matrix.one_mul]
  have hlow : (cellMatrix s x).IsLowerTriangular := fun i j hij => cellMatrix_of_lt _ _ hij
  refine ⟨fun n hn => ?_, posMatrix s * cellMatrix s x * posMatrix s.symm, U,
    isBorelMatrix_conj_cellMatrix s x, hU, ?_, ?_⟩
  · rw [hQ]
    exact leadingMinor_mul_upper_ne_zero hlow (cellMatrix_self _ _) (hU.smul hX).1
      (hU.smul hX).2 hn
  all_goals
    rw [adaptedFrame, hQ, lowerFactor_mul_upper hlow (cellMatrix_self _ _) (hU.smul hX).1
      (hU.smul hX).2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (posMatrix s.symm), posMatrix_symm_mul_posMatrix, Matrix.one_mul]

/-- A zero of the equations of a side carries flags to flags. -/
theorem exists_carries {X X' B : Matrix (Fin m) (Fin m) ℂ} (hX : X.det ≠ 0) (hX' : X'.det ≠ 0)
    (hB : B.det ≠ 0) (h : ∀ i j : Fin m, j < i → (X'.adjugate * B * X) i j = 0) :
    ∃ V, IsBorelMatrix V ∧ B * X = X' * V := by
  refine ⟨X'.det⁻¹ • (X'.adjugate * B * X), IsBorelMatrix.smul ⟨fun i j hij => h i j hij, ?_⟩
    (inv_ne_zero hX'), ?_⟩
  · rw [det_mul, det_mul, det_adjugate]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hX') hB) hX
  · simp only [Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [mul_adjugate, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hX', one_smul,
      Matrix.one_mul]

/-- The entries of a family of matrices are smooth. -/
def HasSmoothEntries {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (A : P → Matrix (Fin m) (Fin m) ℂ) (D : Set P) : Prop :=
  ∀ i j, ContDiffOn ℂ 1 (fun p => A p i j) D

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {D : Set P}
  {A B : P → Matrix (Fin m) (Fin m) ℂ}

theorem hasSmoothEntries_const (C : Matrix (Fin m) (Fin m) ℂ) :
    HasSmoothEntries (fun _ : P => C) D :=
  fun _ _ => contDiffOn_const

theorem HasSmoothEntries.mul (hA : HasSmoothEntries A D) (hB : HasSmoothEntries B D) :
    HasSmoothEntries (fun p => A p * B p) D := fun i j => by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

theorem contDiffOn_det {n : ℕ} {C : P → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i j, ContDiffOn ℂ 1 (fun p => C p i j) D) :
    ContDiffOn ℂ 1 (fun p => (C p).det) D := by
  simp only [Matrix.det_apply]
  exact ContDiffOn.sum fun s _ =>
    ContDiffOn.const_smul _ (contDiffOn_prod fun k _ => hC _ _)

theorem HasSmoothEntries.adjugate (hA : HasSmoothEntries A D) :
    HasSmoothEntries (fun p => (A p).adjugate) D := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine contDiffOn_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hA a b

theorem HasSmoothEntries.leadingMinor (hA : HasSmoothEntries A D) {n : ℕ} (hn : n ≤ m) :
    ContDiffOn ℂ 1 (fun p => (A p).leadingMinor n hn) D :=
  contDiffOn_det fun _ _ => hA _ _

theorem HasSmoothEntries.lowerFactor (hA : HasSmoothEntries A D)
    (h : ∀ p ∈ D, ∀ (n : ℕ) (hn : n ≤ m), (A p).leadingMinor n hn ≠ 0) :
    HasSmoothEntries (fun p => (A p).lowerFactor) D := fun i j => by
  simp only [lowerFactor_apply]
  exact (contDiffOn_det fun _ _ => hA _ _).div (hA.leadingMinor _) fun p hp => h p hp _ _

end Smooth

/-- A position for each edge and a side for each triangle. -/
abbrev StratumLabel (F E : Type*) (m : ℕ) : Type _ :=
  (E → Equiv.Perm (Fin m)) × (F → Fin 3)

variable {F E : Type*} (g₀ : F × Fin 3 → GL (Fin m) ℂ) {σ τ : E → F × Fin 3}
  (hbij : Function.Bijective (Sum.elim σ τ))

/-- The positions along the sides given by those of the edges. -/
noncomputable def sidePosition (s : E → Equiv.Perm (Fin m)) (q : F × Fin 3) :
    Equiv.Perm (Fin m) :=
  Sum.elim s (fun e => (s e).symm) ((Equiv.ofBijective _ hbij).symm q)

theorem sidePosition_σ (s : E → Equiv.Perm (Fin m)) (e : E) :
    sidePosition hbij s (σ e) = s e := by
  rw [sidePosition, show σ e = Equiv.ofBijective _ hbij (Sum.inl e) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem sidePosition_τ (s : E → Equiv.Perm (Fin m)) (e : E) :
    sidePosition hbij s (τ e) = (s e).symm := by
  rw [sidePosition, show τ e = Equiv.ofBijective _ hbij (Sum.inr e) from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- The first side along which the flags of a triangle are built. -/
def firstSide (L : StratumLabel F E m) (f : F) : F × Fin 3 :=
  (f, L.2 f + 1)

/-- The second side along which the flags of a triangle are built. -/
def secondSide (L : StratumLabel F E m) (f : F) : F × Fin 3 :=
  (f, L.2 f + 2)

/-- The parameters of a stratum. -/
abbrev StratumPlace (L : StratumLabel F E m) : Type _ :=
  (F × LowerPlace m) ⊕ (Σ f, ↥(inversionSet (sidePosition hbij L.1 (firstSide L f)))) ⊕
    (Σ f, ↥(inversionSet (sidePosition hbij L.1 (secondSide L f)))) ⊕
      Σ e, ↥(stabilizerSet (L.1 e))

variable {hbij} {L : StratumLabel F E m}

/-- The frame at the corner from which a triangle is built. -/
noncomputable def baseFrame (x : StratumPlace hbij L → ℂ) (f : F) :
    Matrix (Fin m) (Fin m) ℂ :=
  (g₀ (firstSide L f) : Matrix (Fin m) (Fin m) ℂ) *
    cellMatrix Fin.revPerm fun r => x (.inl (f, r))

/-- The frame at the next corner of a triangle. -/
noncomputable def middleFrame (x : StratumPlace hbij L → ℂ) (f : F) :
    Matrix (Fin m) (Fin m) ℂ :=
  baseFrame g₀ x f * (posMatrix (sidePosition hbij L.1 (firstSide L f)) *
    cellMatrix _ fun r => x (.inr (.inl ⟨f, r⟩)))

/-- The frame at the last corner of a triangle. -/
noncomputable def lastFrame (x : StratumPlace hbij L → ℂ) (f : F) :
    Matrix (Fin m) (Fin m) ℂ :=
  middleFrame g₀ x f * (posMatrix (sidePosition hbij L.1 (secondSide L f)) *
    cellMatrix _ fun r => x (.inr (.inr (.inl ⟨f, r⟩))))

/-- The frames at all corners. -/
noncomputable def strataFrame (x : StratumPlace hbij L → ℂ) (q : F × Fin 3) :
    Matrix (Fin m) (Fin m) ℂ :=
  if q.2 = L.2 q.1 + 1 then baseFrame g₀ x q.1
  else if q.2 = L.2 q.1 + 2 then middleFrame g₀ x q.1 else lastFrame g₀ x q.1

/-- The frame adapted to the first side of an edge. -/
noncomputable def sourceFrame (x : StratumPlace hbij L → ℂ) (e : E) :
    Matrix (Fin m) (Fin m) ℂ :=
  adaptedFrame (L.1 e) (strataFrame g₀ x (σ e)) (strataFrame g₀ x (nextCorner (σ e)))

/-- The frame adapted to the second side of an edge. -/
noncomputable def targetFrame (x : StratumPlace hbij L → ℂ) (e : E) :
    Matrix (Fin m) (Fin m) ℂ :=
  adaptedFrame (L.1 e) (strataFrame g₀ x (nextCorner (τ e))) (strataFrame g₀ x (τ e))

/-- The triangular matrix on an edge. -/
noncomputable def stratumEdge (x : StratumPlace hbij L → ℂ) (e : E) :
    Matrix (Fin m) (Fin m) ℂ :=
  .of fun i j => if h : (i, j) ∈ stabilizerSet (L.1 e) then
    x (.inr (.inr (.inr ⟨e, ⟨(i, j), h⟩⟩))) else 0

/-- The frames at the corners in the coordinates of the given flags. -/
noncomputable def cornerQuotient (x : StratumPlace hbij L → ℂ) (q : F × Fin 3) :
    Matrix (Fin m) (Fin m) ℂ :=
  (g₀ q : Matrix (Fin m) (Fin m) ℂ).adjugate * strataFrame g₀ x q

/-- The chart of a stratum. -/
noncomputable def stratumChart (x : StratumPlace hbij L → ℂ) : GluingData F E m :=
  (fun q r => (cornerQuotient g₀ x q).lowerFactor r.1.1 r.1.2,
    fun e i j => (targetFrame g₀ x e * stratumEdge x e * (sourceFrame g₀ x e).adjugate) i j)

variable (hbij L) in
/-- The domain of the chart of a stratum. -/
def stratumDomain : Set (StratumPlace hbij L → ℂ) :=
  {x | (∀ (q : F × Fin 3) (n : Fin (m + 1)),
      (cornerQuotient g₀ x q).leadingMinor n (Nat.lt_succ_iff.1 n.isLt) ≠ 0) ∧
    ∀ (e : E) (n : Fin (m + 1)),
      (pairQuotient (L.1 e) (strataFrame g₀ x (σ e))
          (strataFrame g₀ x (nextCorner (σ e)))).leadingMinor n (Nat.lt_succ_iff.1 n.isLt) ≠ 0 ∧
        (pairQuotient (L.1 e) (strataFrame g₀ x (nextCorner (τ e)))
          (strataFrame g₀ x (τ e))).leadingMinor n (Nat.lt_succ_iff.1 n.isLt) ≠ 0}

section Chart

variable [Fintype F] [Fintype E]

theorem hasSmoothEntries_strataFrame (q : F × Fin 3)
    (D : Set (StratumPlace hbij L → ℂ)) :
    HasSmoothEntries (fun x => strataFrame g₀ x q) D := by
  have hcell : ∀ (s : Equiv.Perm (Fin m)) (c : inversionSet s → StratumPlace hbij L),
      HasSmoothEntries (fun x : StratumPlace hbij L → ℂ => cellMatrix s fun r => x (c r)) D :=
    fun s c i j => by
      simp only [cellMatrix_apply]
      split_ifs <;> fun_prop
  have hbase : HasSmoothEntries (fun x => baseFrame g₀ x q.1) D :=
    (hasSmoothEntries_const _).mul (hcell _ fun r => .inl (q.1, r))
  have hmid : HasSmoothEntries (fun x => middleFrame g₀ x q.1) D :=
    hbase.mul ((hasSmoothEntries_const _).mul (hcell _ fun r => .inr (.inl ⟨q.1, r⟩)))
  have hlast : HasSmoothEntries (fun x => lastFrame g₀ x q.1) D :=
    hmid.mul ((hasSmoothEntries_const _).mul (hcell _ fun r => .inr (.inr (.inl ⟨q.1, r⟩))))
  intro i j
  simp only [strataFrame]
  split_ifs
  · exact hbase i j
  · exact hmid i j
  · exact hlast i j

theorem hasSmoothEntries_pairQuotient (s : Equiv.Perm (Fin m)) (q q' : F × Fin 3)
    (D : Set (StratumPlace hbij L → ℂ)) :
    HasSmoothEntries (fun x => pairQuotient s (strataFrame g₀ x q) (strataFrame g₀ x q')) D :=
  (hasSmoothEntries_const _).mul
    ((hasSmoothEntries_strataFrame g₀ q D).adjugate.mul (hasSmoothEntries_strataFrame g₀ q' D))

theorem hasSmoothEntries_cornerQuotient (q : F × Fin 3) (D : Set (StratumPlace hbij L → ℂ)) :
    HasSmoothEntries (fun x => cornerQuotient g₀ x q) D :=
  (hasSmoothEntries_const _).mul (hasSmoothEntries_strataFrame g₀ q D)

theorem isOpen_stratumDomain : IsOpen (stratumDomain g₀ hbij L) := by
  have hopen : ∀ {A : (StratumPlace hbij L → ℂ) → Matrix (Fin m) (Fin m) ℂ},
      HasSmoothEntries A Set.univ → ∀ {n : ℕ} (hn : n ≤ m),
        IsOpen {x | (A x).leadingMinor n hn ≠ 0} := fun hA _ hn =>
    isOpen_ne.preimage (continuousOn_univ.1 (hA.leadingMinor hn).continuousOn)
  simp only [stratumDomain, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun n =>
      hopen (hasSmoothEntries_cornerQuotient g₀ q _) _).inter
    (isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun n =>
      (hopen (hasSmoothEntries_pairQuotient g₀ _ _ _ _) _).inter
        (hopen (hasSmoothEntries_pairQuotient g₀ _ _ _ _) _))

theorem contDiffOn_stratumChart :
    ContDiffOn ℂ 1 (stratumChart g₀ : (StratumPlace hbij L → ℂ) → GluingData F E m)
      (stratumDomain g₀ hbij L) := by
  refine (contDiffOn_pi.2 fun q => contDiffOn_pi.2 fun r => ?_).prodMk
    (contDiffOn_pi.2 fun e => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_)
  · exact (hasSmoothEntries_cornerQuotient g₀ q _).lowerFactor
      (fun x hx n hn => hx.1 q ⟨n, Nat.lt_succ_of_le hn⟩) _ _
  · have hsource : HasSmoothEntries (fun x => sourceFrame g₀ x e)
        (stratumDomain g₀ hbij L) :=
      (hasSmoothEntries_strataFrame g₀ _ _).mul (((hasSmoothEntries_const _).mul
        ((hasSmoothEntries_pairQuotient g₀ _ _ _ _).lowerFactor
          fun x hx n hn => (hx.2 e ⟨n, Nat.lt_succ_of_le hn⟩).1)).mul (hasSmoothEntries_const _))
    have htarget : HasSmoothEntries (fun x => targetFrame g₀ x e)
        (stratumDomain g₀ hbij L) :=
      (hasSmoothEntries_strataFrame g₀ _ _).mul (((hasSmoothEntries_const _).mul
        ((hasSmoothEntries_pairQuotient g₀ _ _ _ _).lowerFactor
          fun x hx n hn => (hx.2 e ⟨n, Nat.lt_succ_of_le hn⟩).2)).mul (hasSmoothEntries_const _))
    have hedge : HasSmoothEntries (fun x : StratumPlace hbij L → ℂ => stratumEdge x e)
        (stratumDomain g₀ hbij L) := fun a b => by
      simp only [stratumEdge, Matrix.of_apply]
      split_ifs <;> fun_prop
    exact (htarget.mul hedge).mul hsource.adjugate i j

end Chart

section Cover

variable {z : GluingData F E m}

/-- At a zero of the equations the matrix of an edge carries the flags of its first side to those
of the second, in the opposite order. -/
theorem exists_carries_edge (hz : z ∈ edgeDomain F E m) (h0 : gluingMap g₀ σ τ z = 0) (e : E) :
    (∃ V, IsBorelMatrix V ∧ edgeValue z e * cornerFrame g₀ z (σ e) =
        cornerFrame g₀ z (nextCorner (τ e)) * V) ∧
      ∃ W, IsBorelMatrix W ∧ edgeValue z e * cornerFrame g₀ z (nextCorner (σ e)) =
        cornerFrame g₀ z (τ e) * W := by
  have hd := det_cornerFrame_ne_zero g₀ z
  refine ⟨exists_carries (hd _) (hd _) (hz e) fun i j hij => ?_,
    exists_carries (hd _) (hd _) (hz e) fun i j hij => ?_⟩
  · simpa [gluingMap] using congrFun (congrFun h0 (e, 0))
      ⟨(i, j), mem_inversionSet.2 ⟨hij, by simpa using hij⟩⟩
  · simpa [gluingMap] using congrFun (congrFun h0 (e, 1))
      ⟨(i, j), mem_inversionSet.2 ⟨hij, by simpa using hij⟩⟩

/-- At a zero of the equations the two sides of an edge are in inverse positions. -/
theorem isInPosition_sidePosition (hz : z ∈ edgeDomain F E m) (h0 : gluingMap g₀ σ τ z = 0)
    {s : E → Equiv.Perm (Fin m)}
    (hs : ∀ e, IsInPosition (s e) (cornerFrame g₀ z (σ e))
      (cornerFrame g₀ z (nextCorner (σ e)))) (q : F × Fin 3) :
    IsInPosition (sidePosition hbij s q) (cornerFrame g₀ z q)
      (cornerFrame g₀ z (nextCorner q)) := by
  obtain ⟨e | e, rfl⟩ := hbij.surjective q
  · rw [Sum.elim_inl, sidePosition_σ]
    exact hs e
  · rw [Sum.elim_inr, sidePosition_τ]
    have hd := det_cornerFrame_ne_zero g₀ z
    obtain ⟨⟨V, hV, hV'⟩, W, hW, hW'⟩ := exists_carries_edge g₀ hz h0 e
    have h := (((hs e).mul_left (edgeValue z e)).mul_right hV.inv hW.inv).symm
    rwa [hV', hW', mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hV.2),
      mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hW.2)] at h

/-- Every zero of the equations lies in the chart of its positions. -/
theorem mem_image_stratumChart (hz : z ∈ edgeDomain F E m) (h0 : gluingMap g₀ σ τ z = 0)
    (hs : ∀ e, IsInPosition (L.1 e) (cornerFrame g₀ z (σ e))
      (cornerFrame g₀ z (nextCorner (σ e)))) :
    z ∈ (stratumChart g₀ : (StratumPlace hbij L → ℂ) → GluingData F E m) ''
      stratumDomain g₀ hbij L := by
  classical
  have hd := det_cornerFrame_ne_zero g₀ z
  have hside := isInPosition_sidePosition (hbij := hbij) g₀ hz h0 hs
  have hnext₁ : ∀ f, nextCorner (firstSide L f) = secondSide L f := fun f => by
    simp [nextCorner, firstSide, secondSide, add_assoc]
  have hnext₂ : ∀ f, nextCorner (secondSide L f) = (f, L.2 f) := fun f => by
    simp [nextCorner, secondSide, add_assoc]
  choose c₁ U₁ hU₁ hc₁ using fun f => (hnext₁ f ▸ hside (firstSide L f)).exists_cell
  have hmid : ∀ f, IsInPosition (sidePosition hbij L.1 (secondSide L f))
      (cornerFrame g₀ z (secondSide L f) * (U₁ f)⁻¹) (cornerFrame g₀ z (f, L.2 f)) := fun f => by
    simpa [hnext₂] using (hside (secondSide L f)).mul_right (hU₁ f).inv IsBorelMatrix.one
  choose c₂ U₂ hU₂ hc₂ using fun f => (hmid f).exists_cell
  -- the frames built by the parameters
  let frames : (StratumPlace hbij L → ℂ) → Prop := fun x =>
    ∀ q, ∃ U, IsBorelMatrix U ∧ strataFrame g₀ x q = cornerFrame g₀ z q * U
  have hframes : ∀ b : (Σ e, ↥(stabilizerSet (L.1 e))) → ℂ,
      frames (Sum.elim (fun p => z.1 (firstSide L p.1) p.2) (Sum.elim (fun p => c₁ p.1 p.2)
        (Sum.elim (fun p => c₂ p.1 p.2) b))) := by
    intro b q
    obtain ⟨f, j⟩ := q
    have hM : middleFrame g₀ (hbij := hbij) (L := L)
        (Sum.elim (fun p => z.1 (firstSide L p.1) p.2) (Sum.elim (fun p => c₁ p.1 p.2)
          (Sum.elim (fun p => c₂ p.1 p.2) b))) f =
        cornerFrame g₀ z (secondSide L f) * (U₁ f)⁻¹ := by
      have h := hc₁ f
      rw [← Matrix.mul_assoc] at h
      rw [h, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (hU₁ f).2)]
      rfl
    simp only [strataFrame]
    split_ifs with hj₁ hj₂
    · exact ⟨1, IsBorelMatrix.one, by subst hj₁; rw [Matrix.mul_one]; rfl⟩
    · exact ⟨(U₁ f)⁻¹, (hU₁ f).inv, by subst hj₂; exact hM⟩
    · refine ⟨(U₂ f)⁻¹, (hU₂ f).inv, ?_⟩
      obtain rfl : j = L.2 f := by
        revert hj₁ hj₂
        generalize L.2 f = k
        revert j k
        decide
      have h := hc₂ f
      rw [← hM, ← Matrix.mul_assoc] at h
      rw [h, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (hU₂ f).2)]
      rfl
  -- the adapted frames and the matrices between them do not depend on the last parameters
  let x₀ : StratumPlace hbij L → ℂ :=
    Sum.elim (fun p => z.1 (firstSide L p.1) p.2) (Sum.elim (fun p => c₁ p.1 p.2)
      (Sum.elim (fun p => c₂ p.1 p.2) 0))
  have hx₀ : frames x₀ := hframes 0
  have hedge : ∀ e, (∀ (n : ℕ) (hn : n ≤ m),
      (pairQuotient (L.1 e) (strataFrame g₀ x₀ (σ e))
          (strataFrame g₀ x₀ (nextCorner (σ e)))).leadingMinor n hn ≠ 0 ∧
        (pairQuotient (L.1 e) (strataFrame g₀ x₀ (nextCorner (τ e)))
          (strataFrame g₀ x₀ (τ e))).leadingMinor n hn ≠ 0) ∧
      ∃ b : Matrix (Fin m) (Fin m) ℂ, (∀ i j, (i, j) ∉ stabilizerSet (L.1 e) → b i j = 0) ∧
        edgeValue z e = targetFrame g₀ x₀ e * b * (sourceFrame g₀ x₀ e).adjugate := by
    intro e
    choose U hU hU' using hx₀
    have hdet : ∀ q, (strataFrame g₀ x₀ q).det ≠ 0 := fun q => by
      rw [hU', det_mul]
      exact mul_ne_zero (hd q) (hU q).2
    have hsrc : IsInPosition (L.1 e) (strataFrame g₀ x₀ (σ e))
        (strataFrame g₀ x₀ (nextCorner (σ e))) := by
      rw [hU', hU']
      exact (hs e).mul_right (hU _) (hU _)
    have htgt : IsInPosition (L.1 e) (strataFrame g₀ x₀ (nextCorner (τ e)))
        (strataFrame g₀ x₀ (τ e)) := by
      rw [hU', hU']
      have h := (hside (τ e)).symm
      rw [sidePosition_τ, Equiv.symm_symm] at h
      exact h.mul_right (hU _) (hU _)
    obtain ⟨hn₁, M₁, W₁, hM₁, hW₁, ha₁, hb₁⟩ := hsrc.adaptedFrame_spec (hdet _)
    obtain ⟨hn₂, M₂, W₂, hM₂, hW₂, ha₂, hb₂⟩ := htgt.adaptedFrame_spec (hdet _)
    refine ⟨fun n hn => ⟨hn₁ n hn, hn₂ n hn⟩, ?_⟩
    obtain ⟨⟨V, hV, hV'⟩, W, hW, hW'⟩ := exists_carries_edge g₀ hz h0 e
    set a := sourceFrame g₀ x₀ e with ha
    set a' := targetFrame g₀ x₀ e with ha'
    change a = _ at ha₁
    change a' = _ at ha₂
    change _ = a * _ * _ at hb₁
    change _ = a' * _ * _ at hb₂
    rw [hU', Matrix.mul_assoc] at ha₁ ha₂
    rw [hU'] at hb₁ hb₂
    let N₁ := U (σ e) * M₁
    let N₂ := U (nextCorner (τ e)) * M₂
    have hN₁ : IsBorelMatrix N₁ := (hU _).mul hM₁
    have hN₂ : IsBorelMatrix N₂ := (hU _).mul hM₂
    have hb : edgeValue z e * a = a' * (N₂⁻¹ * V * N₁) := by
      rw [ha₁, ← Matrix.mul_assoc, hV', ha₂]
      simp only [Matrix.mul_assoc, N₁, N₂]
      rw [← Matrix.mul_assoc (U (nextCorner (τ e))) M₂,
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hN₂.2)]
    have ha'det : IsUnit a'.det := isUnit_iff_ne_zero.2 (by
      rw [ha₂, det_mul]
      exact mul_ne_zero (hd _) hN₂.2)
    -- both products below are the image of the second flag
    have hkey : N₂⁻¹ * V * N₁ * posMatrix (L.1 e) * (W₁ * (U (nextCorner (σ e)))⁻¹) =
        posMatrix (L.1 e) * (W₂ * (U (τ e))⁻¹ * W) := by
      have hY : a * posMatrix (L.1 e) * (W₁ * (U (nextCorner (σ e)))⁻¹) =
          cornerFrame g₀ z (nextCorner (σ e)) := by
        rw [← Matrix.mul_assoc, ← hb₁,
          mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (hU _).2)]
      have hY' : a' * posMatrix (L.1 e) * (W₂ * (U (τ e))⁻¹) =
          cornerFrame g₀ z (τ e) := by
        rw [← Matrix.mul_assoc, ← hb₂,
          mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (hU _).2)]
      refine ((isUnit_iff_isUnit_det a').2 ha'det).mul_left_cancel ?_
      rw [← hY, ← hY'] at hW'
      simp only [← Matrix.mul_assoc] at hW' hb ⊢
      rw [← hb, hW']
    have hupper : (Equiv.Perm.permMatrix ℂ (L.1 e) * (N₂⁻¹ * V * N₁) *
        Equiv.Perm.permMatrix ℂ (L.1 e).symm).IsUpperTriangular := by
      rw [← posMatrix_symm]
      change (posMatrix (L.1 e).symm * (N₂⁻¹ * V * N₁) * posMatrix (L.1 e)).IsUpperTriangular
      have hR := hW₁.mul (hU (nextCorner (σ e))).inv
      have h := congrArg (fun A => posMatrix (L.1 e).symm * A *
        (W₁ * (U (nextCorner (σ e)))⁻¹)⁻¹) hkey
      rw [← Matrix.mul_assoc (posMatrix (L.1 e).symm) (posMatrix (L.1 e)),
        posMatrix_symm_mul_posMatrix, Matrix.one_mul, ← Matrix.mul_assoc,
        mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hR.2), ← Matrix.mul_assoc] at h
      rw [h]
      exact (((hW₂.mul (hU _).inv).mul hW).mul hR.inv).1
    refine ⟨a.det⁻¹ • (N₂⁻¹ * V * N₁), fun i j hij => ?_, ?_⟩
    · rw [Matrix.smul_apply, apply_eq_zero_of_isUpperTriangular_conj
        ((hN₂.inv.mul hV).mul hN₁).1 hupper hij, smul_zero]
    · have hadet : a.det ≠ 0 := by
        rw [ha₁, det_mul]
        exact mul_ne_zero (hd _) hN₁.2
      rw [Matrix.mul_smul, Matrix.smul_mul, ← hb, Matrix.mul_assoc, mul_adjugate,
        Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hadet, one_smul, Matrix.mul_one]
  choose hminor b hb₀ hb using hedge
  let x : StratumPlace hbij L → ℂ :=
    Sum.elim (fun p => z.1 (firstSide L p.1) p.2) (Sum.elim (fun p => c₁ p.1 p.2)
      (Sum.elim (fun p => c₂ p.1 p.2) fun p => b p.1 p.2.1.1 p.2.1.2))
  have hsame : ∀ q, strataFrame g₀ x q = strataFrame g₀ x₀ q := fun q => rfl
  have hcorner : ∀ q, (∀ (n : ℕ) (hn : n ≤ m),
      (cornerQuotient g₀ x q).leadingMinor n hn ≠ 0) ∧
      (cornerQuotient g₀ x q).lowerFactor = cellMatrix Fin.revPerm (z.1 q) := fun q => by
    obtain ⟨U, hU, hU'⟩ := hframes (fun p => b p.1 p.2.1.1 p.2.1.2) q
    have hg : (g₀ q : Matrix (Fin m) (Fin m) ℂ).det ≠ 0 :=
      ((isUnit_iff_isUnit_det _).1 (g₀ q).isUnit).ne_zero
    have e : cornerQuotient g₀ x q = cellMatrix Fin.revPerm (z.1 q) *
        ((g₀ q : Matrix (Fin m) (Fin m) ℂ).det • U) := by
      rw [cornerQuotient, hU', cornerFrame, Matrix.mul_assoc, adjugate_mul_mul_self,
        Matrix.mul_smul]
    have hlow : (cellMatrix Fin.revPerm (z.1 q)).IsLowerTriangular :=
      fun i j hij => cellMatrix_of_lt _ _ hij
    rw [e]
    exact ⟨fun n hn => leadingMinor_mul_upper_ne_zero hlow (cellMatrix_self _ _) (hU.smul hg).1
        (hU.smul hg).2 hn,
      lowerFactor_mul_upper hlow (cellMatrix_self _ _) (hU.smul hg).1 (hU.smul hg).2⟩
  refine ⟨x, ⟨fun q n => (hcorner q).1 _ _, fun e n => ?_⟩, Prod.ext ?_ ?_⟩
  · simp only [hsame]
    exact hminor e _ _
  · funext q r
    show (cornerQuotient g₀ x q).lowerFactor r.1.1 r.1.2 = _
    rw [(hcorner q).2, cellMatrix_apply, dif_pos r.2]
  · funext e i j
    have hb' : stratumEdge x e = b e := by
      ext i j
      simp only [stratumEdge, Matrix.of_apply]
      split_ifs with h
      · rfl
      · exact (hb₀ e i j h).symm
    show (targetFrame g₀ x e * stratumEdge x e * (sourceFrame g₀ x e).adjugate) i j = _
    have hsrc : sourceFrame g₀ x e = sourceFrame g₀ x₀ e := rfl
    have htgt : targetFrame g₀ x e = targetFrame g₀ x₀ e := rfl
    rw [hsrc, htgt, hb', ← hb e]
    rfl

end Cover

theorem card_stratumPlace [Fintype F] [Fintype E] :
    Fintype.card (StratumPlace hbij L) = Fintype.card F * (m * (m - 1) / 2) +
      (∑ f, (inversionSet (sidePosition hbij L.1 (firstSide L f))).card +
        (∑ f, (inversionSet (sidePosition hbij L.1 (secondSide L f))).card +
          ∑ e, (stabilizerSet (L.1 e)).card)) := by
  simp [(card_inversionSet_eq_iff (Fin.revPerm : Equiv.Perm (Fin m))).2 rfl]

/-- **The small strata.**  The glued configurations with invertible matrices on the edges in which
the flags of some side are not opposite are covered by countably many charts, each of a dimension
less than that of the configurations minus the number of equations. -/
theorem exists_small_charts [Fintype F] [Fintype E] (σ τ : E → F × Fin 3)
    (hbij : Function.Bijective (Sum.elim σ τ)) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (s : ∀ i, Set (Fin (d i) → ℂ))
      (φ : ∀ i, (Fin (d i) → ℂ) → GluingData F E m),
      (∀ i, IsOpen (s i)) ∧ (∀ i, ContDiffOn ℂ 1 (φ i) (s i)) ∧
      (∀ i, d i + Module.finrank ℂ (E × Fin 2 → LowerPlace m → ℂ) <
        Module.finrank ℂ (GluingData F E m)) ∧
      {z | z ∈ edgeDomain F E m ∧ gluingMap g₀ σ τ z = 0 ∧
        ∃ q, ¬IsOppositePair (cornerFrame g₀ z q) (cornerFrame g₀ z (nextCorner q))} ⊆
        ⋃ i, φ i '' s i := by
  classical
  let J := {L : StratumLabel F E m // Fintype.card (StratumPlace hbij L) +
    Module.finrank ℂ (E × Fin 2 → LowerPlace m → ℂ) < Module.finrank ℂ (GluingData F E m)}
  let j : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let ψ : ∀ i, StratumPlace hbij (j i).1 ≃ Fin (Fintype.card (StratumPlace hbij (j i).1)) :=
    fun i => Fintype.equivFin _
  refine ⟨Fin (Fintype.card J), inferInstance,
    fun i => Fintype.card (StratumPlace hbij (j i).1),
    fun i => (fun u => u ∘ ψ i) ⁻¹' stratumDomain g₀ hbij (j i).1,
    fun i u => stratumChart g₀ (hbij := hbij) (u ∘ ψ i),
    fun i => (isOpen_stratumDomain g₀).preimage
      (continuous_pi fun p => continuous_apply (ψ i p)),
    fun i => (contDiffOn_stratumChart g₀).comp
      (contDiff_pi.2 fun p => contDiff_apply ℂ ℂ (ψ i p)).contDiffOn fun u hu => hu,
    fun i => (j i).2, ?_⟩
  rintro z ⟨hz, h0, q₀, hq₀⟩
  have hd := det_cornerFrame_ne_zero g₀ z
  choose s hs using fun e : E => exists_isInPosition (hd (σ e)) (hd (nextCorner (σ e)))
  choose k hk using fun f : F =>
    Finite.exists_max fun i : Fin 3 => (inversionSet (sidePosition hbij s (f, i))).card
  let L : StratumLabel F E m := (s, k)
  have hsmall : Fintype.card (StratumPlace hbij L) +
      Module.finrank ℂ (E × Fin 2 → LowerPlace m → ℂ) <
        Module.finrank ℂ (GluingData F E m) := by
    let N := m * (m - 1) / 2
    let l : F × Fin 3 → ℕ := fun q => (inversionSet (sidePosition hbij s q)).card
    have hl : ∀ q, l q ≤ N := fun q => card_inversionSet_le _
    have hq : l q₀ < N := (hl q₀).lt_of_ne fun e => hq₀ <| by
      have h := isInPosition_sidePosition (hbij := hbij) g₀ hz h0 hs q₀
      rw [(card_inversionSet_eq_iff _).1 e] at h
      exact h.isOppositePair (hd q₀)
    have hfaces : ∑ f, (l (f, k f + 1) + l (f, k f + 2)) < ∑ f, (N + l (f, k f)) := by
      refine Finset.sum_lt_sum (fun f _ => ?_) ⟨q₀.1, Finset.mem_univ _, ?_⟩
      · have := hl (f, k f + 1)
        have := hk f (k f + 2)
        dsimp only [l] at *
        omega
      · obtain ⟨f, c⟩ := q₀
        have h₁ := hk f (k f + 1)
        have h₂ := hk f (k f + 2)
        have h₃ := hl (f, k f)
        have h₄ := hl (f, k f + 1)
        have h₅ := hl (f, k f + 2)
        have hc : c = k f ∨ c = k f + 1 ∨ c = k f + 2 := by
          have : ∀ a c : Fin 3, c = a ∨ c = a + 1 ∨ c = a + 2 := by decide
          exact this _ _
        dsimp only [l] at *
        rcases hc with rfl | rfl | rfl <;> omega
    have hsides : ∑ f, (l (f, k f) + (l (f, k f + 1) + l (f, k f + 2))) =
        2 * ∑ e, (inversionSet (s e)).card := by
      calc ∑ f, (l (f, k f) + (l (f, k f + 1) + l (f, k f + 2)))
          = ∑ f, ∑ i : Fin 3, l (f, i) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← Equiv.sum_comp (Equiv.addLeft (k f)) fun i => l (f, i), Fin.sum_univ_three]
            simp [add_assoc]
        _ = ∑ q : E ⊕ E, l (Equiv.ofBijective _ hbij q) := by
            rw [Equiv.sum_comp (Equiv.ofBijective _ hbij) l, Fintype.sum_prod_type]
        _ = 2 * ∑ e, (inversionSet (s e)).card := by
            rw [Fintype.sum_sum_type, two_mul]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_)
              (Finset.sum_congr rfl fun e _ => ?_)
            · simp [l, sidePosition_σ]
            · simp [l, sidePosition_τ, card_inversionSet_symm]
    have hedges : ∑ e, (stabilizerSet (s e)).card + ∑ e, (inversionSet (s e)).card =
        Fintype.card E * (m + N) := by
      rw [← Finset.sum_add_distrib]
      simp [card_stabilizerSet_add, N]
    have hcount : Fintype.card (F × Fin 3) = Fintype.card (E ⊕ E) :=
      (Fintype.card_congr (Equiv.ofBijective _ hbij)).symm
    have hm : m * m = 2 * N + m := by
      have h₂ : m * (m - 1) / 2 * 2 = m * (m - 1) := by
        rw [← Finset.sum_range_id, Finset.sum_range_id_mul_two]
      rcases m.eq_zero_or_pos with rfl | hpos
      · rfl
      · have h₃ : m * (m - 1) + m = m * m := by
          conv_lhs => rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        dsimp only [N]
        omega
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hcount
    rw [card_stratumPlace]
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Module.finrank_prod,
      Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, (card_inversionSet_eq_iff (Fin.revPerm : Equiv.Perm (Fin m))).2 rfl,
      hm]
    change Fintype.card F * N + (∑ f, l (f, k f + 1) + (∑ f, l (f, k f + 2) +
        ∑ e, (stabilizerSet (s e)).card)) + Fintype.card E * 2 * N <
      Fintype.card F * 3 * N + Fintype.card E * (2 * N + m)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      at hfaces hsides
    have := congrArg (· * N) hcount
    simp only [add_mul, mul_add] at this hedges ⊢
    nlinarith
  obtain ⟨x, hx, rfl⟩ := mem_image_stratumChart (L := L) (hbij := hbij) g₀ hz h0 hs
  refine Set.mem_iUnion.2 ⟨j.symm ⟨L, hsmall⟩, ?_⟩
  have key : ∀ (L' : StratumLabel F E m) (y : StratumPlace hbij L' → ℂ),
      y ∈ stratumDomain g₀ hbij L' → ∀ i, (j i).1 = L' → stratumChart g₀ y ∈
        (fun u => stratumChart g₀ (hbij := hbij) (u ∘ ψ i)) ''
          ((fun u => u ∘ ψ i) ⁻¹' stratumDomain g₀ hbij (j i).1) := by
    intro L' y hy i hi
    subst hi
    exact ⟨y ∘ (ψ i).symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩
  exact key L x hx _ (by rw [Equiv.apply_symm_apply])

end FockGoncharov
