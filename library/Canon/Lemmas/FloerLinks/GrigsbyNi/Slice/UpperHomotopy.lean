/-
A null homotopy of the slope of a block above all states of the earlier blocks.
-/
import Canon.Lemmas.Dowlin.Family.EdgeHomotopy

/-!
# The slope of a block is null-homotopic above all states of the earlier blocks

In the resolution of a family at all blocks take the slots whose bits at the blocks after `j` are
those of the crossings, with any bits at `j` and before.  The derivative in the variable of `j`
gives on them a null homotopy of the slope of `j` that lowers no bit other than that of `j`.  So
the edges at `j` and the edges at earlier blocks are related beyond the anticommutation of the
squares: this relation survives when the composite of a square is zero.

## Main results

* `Dowlin.Family.OnUpper`: the slots above.
* `Dowlin.Family.exists_nullHomotopy_upper`: the null homotopy.
-/

open MvPolynomial Function Matrix

namespace Dowlin.Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (κ : R) (crossing : Fin m → Bool) (j : Fin m)

/-- The slots of the first blocks whose bits after the block `j` are those of the crossings. -/
abbrev OnUpper {k : ℕ} (h : k ≤ m) (x : (Fin k → Fin 3) × ι) : Prop :=
  ∀ i : Fin k, j < Fin.castLE h i → cubeVertex crossing k h x i = crossing (Fin.castLE h i)

/-- A matrix on these slots lowers no bit but that of the block `j`. -/
def KeepsOthers {k : ℕ} (h : k ≤ m)
    (H : Matrix {x : (Fin k → Fin 3) × ι // OnUpper crossing j h x}
      {x : (Fin k → Fin 3) × ι // OnUpper crossing j h x} R) : Prop :=
  ∀ x y i, Fin.castLE h i ≠ j → cubeVertex crossing k h x.1 i = true →
    cubeVertex crossing k h y.1 i = false → H x y = 0

/-- The value of the resolution of the first blocks on these slots. -/
noncomputable def upperPiece (c : Fin m → Bool) (k : ℕ) (h : k ≤ m) :
    Matrix {x : (Fin k → Fin 3) × ι // OnUpper crossing j h x}
      {x : (Fin k → Fin 3) × ι // OnUpper crossing j h x} R :=
  ((F.resUpTo κ crossing k h).value κ c).submatrix Subtype.val Subtype.val

omit [Fintype ι] [DecidableEq ι] in
/-- These slots at one more block. -/
theorem onUpper_slotsEquiv {k : ℕ} (h : k < m) (a : Fin 3) (x : (Fin k → Fin 3) × ι) :
    OnUpper crossing j h (slotsEquiv k ι (a, x)) ↔ OnUpper crossing j h.le x ∧
      (j < (⟨k, h⟩ : Fin m) → slotBit (crossing ⟨k, h⟩) a = crossing ⟨k, h⟩) := by
  show (∀ i, _ → slotBit _ ((Fin.snoc x.1 a : Fin (k + 1) → Fin 3) i) = _) ↔ _
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The bits at one more block. -/
theorem cubeVertex_slotsEquiv {k : ℕ} (h : k < m) (a : Fin 3) (x : (Fin k → Fin 3) × ι)
    (i : Fin k) :
    cubeVertex crossing (k + 1) h (slotsEquiv k ι (a, x)) i.castSucc =
      cubeVertex crossing k h.le x i := by
  show slotBit _ ((Fin.snoc x.1 a : Fin (k + 1) → Fin 3) i.castSucc) = _
  rw [Fin.snoc_castSucc]
  rfl

/-- Before the block `j` is resolved the derivative in its variable is the null homotopy. -/
theorem exists_nullHomotopy_upperPiece_self (c : Fin m → Bool) (hc : c j = crossing j) :
    ∃ H : Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) R,
      (F.resUpTo κ crossing j j.2.le).value κ c * H + H * (F.resUpTo κ crossing j j.2.le).value κ c =
          F.slope j (crossing j) • 1 ∧
        ∀ x y, ¬cubeVertex crossing j j.2.le x ≤ cubeVertex crossing j j.2.le y → H x y = 0 := by
  set Φ := F.resUpTo κ crossing j j.2.le with hΦ
  have hslope : Φ.slope j (c j) = F.slope j (crossing j) := by
    show (F.resUpTo κ crossing j _).slope j _ = _
    rw [slope_resUpTo, if_neg (lt_irrefl _), hc]
  have hD : Φ.mat c * (Φ.mat c).map (pderiv j) + (Φ.mat c).map (pderiv j) * Φ.mat c =
      (C (F.slope j (crossing j)) : MvPolynomial (Fin m) R) • 1 := by
    refine Matrix.ext fun x y => ?_
    have h := congrArg (pderiv j) (congrFun (congrFun (Φ.sq c) x) y)
    rw [Matrix.mul_apply, map_sum] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun z _ => show Φ.mat c x z * pderiv j (Φ.mat c z y) +
      pderiv j (Φ.mat c x z) * Φ.mat c z y = pderiv j (Φ.mat c x z * Φ.mat c z y) by
        rw [pderiv_mul]; ring, h, ← hslope]
    simp [Matrix.one_apply, apply_ite (pderiv j), pderiv_X, Pi.single_apply]
  refine ⟨((Φ.mat c).map (pderiv j)).map (MvPolynomial.eval (Φ.valuePoint κ c)), ?_,
    fun x y hxy => ?_⟩
  · have h := congrArg (fun A : Matrix _ _ (MvPolynomial (Fin m) R) =>
      A.map (MvPolynomial.eval (Φ.valuePoint κ c))) hD
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul] at h
    refine h.trans (Matrix.ext fun x y => ?_)
    by_cases hxy : x = y <;> simp [hxy]
  · rw [Matrix.map_apply, Matrix.map_apply,
      F.isTriangular_cubeVertex κ crossing j j.2.le c x y hxy, map_zero, map_zero]

/-- A null homotopy of a central element on one of two elements intertwined by `F` gives one on
the three slots of a resolution, with entries among `r`, `h` and their products with `F`. -/
theorem exists_slotHomotopy_mem {A : Type*} [Ring A] (T : Subring A) {f t E h r : A}
    (hr : ∀ a, a * r = r * a) (hE : f * E = E * t) (s : Bool)
    (hh : if s then t * h + h * t = r else f * h + h * f = r) (hET : E ∈ T) (hhT : h ∈ T)
    (hrT : r ∈ T) :
    ∃ H : Matrix (Fin 3) (Fin 3) A,
      (if s then !![-f, E, 1; 0, t, 0; 0, 0, f] else !![t, 1, 0; 0, -t, 0; 0, E, f]) * H +
          H * (if s then !![-f, E, 1; 0, t, 0; 0, 0, f] else !![t, 1, 0; 0, -t, 0; 0, E, f]) =
        Matrix.diagonal (fun _ => r) ∧ ∀ a b, H a b ∈ T := by
  cases s
  · simp only [Bool.false_eq_true, if_false] at hh ⊢
    refine ⟨!![0, 0, 0; r, 0, 0; -(h * E), 0, h], Matrix.ext fun a b => ?_, fun a b => ?_⟩
    · have hfE : f * (h * E) + h * (E * t) = E * r := by
        rw [← hE, ← mul_assoc, ← mul_assoc h, ← add_mul, hh, hr]
      fin_cases a <;> fin_cases b <;> simp [hh, ← hfE, hr t, mul_assoc]
    · fin_cases a <;> fin_cases b <;>
        simp [T.zero_mem, hrT, hhT, mul_mem hhT hET]
  · simp only [if_true] at hh ⊢
    refine ⟨!![0, 0, 0; 0, h, 0; r, -(E * h), 0], Matrix.ext fun a b => ?_, fun a b => ?_⟩
    · have hfE : f * (E * h) + E * (h * t) = r * E := by
        rw [← mul_assoc, hE, mul_assoc, ← mul_add, hh, hr]
      fin_cases a <;> fin_cases b <;> simp [hh, ← hfE, hr f, mul_assoc]
    · fin_cases a <;> fin_cases b <;>
        simp [T.zero_mem, hrT, hhT, mul_mem hET hhT]

/-- The matrices that never lower a height form a subring. -/
def triangularSubring {σ S V : Type*} [Fintype σ] [DecidableEq σ] [CommRing S] [Preorder V]
    (h : σ → V) : Subring (Matrix σ σ S) where
  carrier := {A | ∀ x y, ¬h x ≤ h y → A x y = 0}
  mul_mem' hA hB := mul_eq_zero_of_not_le hA hB
  one_mem' _ _ hxy := Matrix.one_apply_ne fun e => hxy (e ▸ le_rfl)
  add_mem' hA hB x y hxy := by rw [Matrix.add_apply, hA x y hxy, hB x y hxy, add_zero]
  zero_mem' _ _ _ := rfl
  neg_mem' hA x y hxy := by rw [Matrix.neg_apply, hA x y hxy, neg_zero]

/-- The contraction carries the null homotopy through the resolution at `j`. -/
theorem exists_nullHomotopy_upperPiece_succ (c : Fin m → Bool) :
    ∃ H, F.upperPiece κ crossing j c (j + 1) j.2 * H + H * F.upperPiece κ crossing j c (j + 1) j.2 =
        F.slope j (crossing j) • (1 : Matrix _ _ R) ∧ KeepsOthers crossing j j.2 H := by
  set Φ := F.resUpTo κ crossing j j.2.le
  obtain ⟨h₀, hh₀, hT₀⟩ := F.exists_nullHomotopy_upperPiece_self κ crossing j
    (update c j (crossing j)) (update_self ..)
  set ε := (Φ.res κ j (crossing j)).valuePoint κ c with hε
  let ev : Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) (MvPolynomial (Fin m) R) →+*
      Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) R :=
    (MvPolynomial.eval ε).mapMatrix
  have hcr : ev (Φ.evalMat κ j c (crossing j)) = Φ.value κ (update c j (crossing j)) := by
    show (Φ.evalMat κ j c (crossing j)).map _ = _
    rw [hε, map_eval_evalMat]
  have hF : ev (Φ.evalMat κ j c false) * ev (Φ.edgeMap κ j c) =
      ev (Φ.edgeMap κ j c) * ev (Φ.evalMat κ j c true) := by
    rw [← map_mul, ← map_mul, Φ.evalMat_mul_edgeMap κ j c]
  have hh : if crossing j then
      ev (Φ.evalMat κ j c true) * h₀ + h₀ * ev (Φ.evalMat κ j c true) =
        F.slope j (crossing j) • (1 : Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) R)
      else ev (Φ.evalMat κ j c false) * h₀ + h₀ * ev (Φ.evalMat κ j c false) =
        F.slope j (crossing j) • (1 : Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) R) := by
    rw [← hcr] at hh₀
    cases hj : crossing j <;> rw [hj] at hh₀ <;> exact hh₀
  have hTj := F.isTriangular_cubeVertex κ crossing j j.2.le
  let T := triangularSubring (S := R) (cubeVertex (ι := ι) crossing j j.2.le)
  have hET : ev (Φ.edgeMap κ j c) ∈ T := fun x y hxy => by
    show MvPolynomial.eval ε (Φ.edgeMap κ j c x y) = 0
    rw [hTj.edgeMap κ j c x y hxy, map_zero]
  have hrT : F.slope j (crossing j) • (1 : Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) R) ∈
      T := fun x y hxy => by
    rw [Matrix.smul_apply, Matrix.one_apply_ne fun e => hxy (le_of_eq (congrArg _ e)), smul_zero]
  obtain ⟨H, hH, hHT⟩ := exists_slotHomotopy_mem T
    (fun a => by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]) hF (crossing j) hh hET hT₀ hrT
  let e : Fin 3 × (Fin j → Fin 3) × ι ≃ {x // OnUpper (ι := ι) crossing j j.2 x} :=
    (slotsEquiv j ι).trans (Equiv.subtypeUnivEquiv fun x i hi => absurd hi (by
      simp only [Fin.lt_def, Fin.val_castLE]
      omega)).symm
  refine ⟨(compRingEquiv (Fin 3) ((Fin j → Fin 3) × ι) R H).submatrix e.symm e.symm, ?_, ?_⟩
  · have hpiece : (F.upperPiece κ crossing j c (j + 1) j.2).submatrix e e =
        compRingEquiv (Fin 3) ((Fin j → Fin 3) × ι) R (if crossing j then
          !![-ev (Φ.evalMat κ j c false), ev (Φ.edgeMap κ j c), 1;
            0, ev (Φ.evalMat κ j c true), 0; 0, 0, ev (Φ.evalMat κ j c false)]
          else !![ev (Φ.evalMat κ j c true), 1, 0; 0, -ev (Φ.evalMat κ j c true), 0;
            0, ev (Φ.edgeMap κ j c), ev (Φ.evalMat κ j c false)]) := by
      refine Matrix.ext fun x y => ?_
      obtain ⟨a, x⟩ := x
      obtain ⟨a', y⟩ := y
      show MvPolynomial.eval ε ((Φ.res κ j (crossing j)).mat c
        ((slotsEquiv j ι).symm (slotsEquiv j ι (a, x)))
        ((slotsEquiv j ι).symm (slotsEquiv j ι (a', y)))) = _
      simp only [Equiv.symm_apply_apply]
      show ev (Φ.slotMatrix κ j c (crossing j) a a') x y = _
      refine congrFun (congrFun ?_ x) y
      rw [slotMatrix]
      cases crossing j <;> fin_cases a <;> fin_cases a' <;>
        first | rfl | exact map_zero ev | exact map_one ev | exact map_neg ev _
    have h := congrArg (compRingEquiv (Fin 3) ((Fin j → Fin 3) × ι) R) hH
    rw [map_add, map_mul, map_mul, ← hpiece] at h
    have h' := congrArg (fun A : Matrix _ _ R => A.submatrix e.symm e.symm) h
    simp only [submatrix_add, Pi.add_apply, submatrix_mul _ _ _ e.symm _ e.symm.bijective,
      submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
    refine h'.trans (Matrix.ext fun x y => ?_)
    obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨a', y⟩, rfl⟩ := e.surjective y
    rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    by_cases ha : a = a'
    · subst ha; simp [Matrix.one_apply]
    · simp [ha]
  · intro x y i hi hx hy
    obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨a', y⟩, rfl⟩ := e.surjective y
    rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    refine hHT a a' x y fun hle => ?_
    induction i using Fin.lastCases with
    | last => exact hi (Fin.ext rfl)
    | cast i =>
      rw [show (e (a, x)).1 = slotsEquiv j ι (a, x) from rfl, cubeVertex_slotsEquiv] at hx
      rw [show (e (a', y)).1 = slotsEquiv j ι (a', y) from rfl, cubeVertex_slotsEquiv] at hy
      have := hle i
      rw [hx, hy] at this
      exact absurd this (by simp)

/-- At a later block only the slot over the bit of the crossing stays. -/
theorem exists_nullHomotopy_upperPiece :
    ∀ (k : ℕ) (h : k ≤ m), (j : ℕ) < k → ∀ c : Fin m → Bool,
      ∃ H, F.upperPiece κ crossing j c k h * H + H * F.upperPiece κ crossing j c k h =
          F.slope j (crossing j) • (1 : Matrix _ _ R) ∧ KeepsOthers crossing j h H
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, h, hk, c => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hjk
    · exact F.exists_nullHomotopy_upperPiece_succ κ crossing j c
    set i : Fin m := ⟨k, h⟩
    obtain ⟨H, hH, hHk⟩ := exists_nullHomotopy_upperPiece k (Nat.le_of_succ_le h) hjk
      (update c i (!crossing i))
    have hji : j < i := hjk
    set a₀ : Fin 3 := if crossing i then 2 else 0
    have ha₀ : ∀ a, slotBit (crossing i) a = crossing i ↔ a = a₀ := by
      intro a
      simp only [a₀]
      cases crossing i <;> fin_cases a <;> simp [slotBit]
    let e : {x // OnUpper (ι := ι) crossing j (Nat.le_of_succ_le h) x} ≃
        {x // OnUpper (ι := ι) crossing j h x} :=
      { toFun := fun z => ⟨slotsEquiv k ι (a₀, z.1), (onUpper_slotsEquiv crossing j h a₀ z.1).2
          ⟨z.2, fun _ => (ha₀ a₀).2 rfl⟩⟩
        invFun := fun w => ⟨((slotsEquiv k ι).symm w.1).2,
          ((onUpper_slotsEquiv crossing j h _ _).1
            (((slotsEquiv k ι).apply_symm_apply w.1).symm ▸ w.2)).1⟩
        left_inv := fun z => by simp
        right_inv := fun w => by
          obtain ⟨w, hw⟩ := w
          obtain ⟨⟨a, x⟩, rfl⟩ := (slotsEquiv k ι).surjective w
          have ha : a = a₀ := (ha₀ a).1 (((onUpper_slotsEquiv crossing j h a x).1 hw).2 hji)
          simp [ha] }
    have hp : (F.upperPiece κ crossing j c (k + 1) h).submatrix e e =
        F.upperPiece κ crossing j (update c i (!crossing i)) k (Nat.le_of_succ_le h) := by
      refine Matrix.ext fun x y => ?_
      set Φ := F.resUpTo κ crossing k (Nat.le_of_succ_le h)
      show MvPolynomial.eval ((Φ.res κ i (crossing i)).valuePoint κ c)
        ((Φ.res κ i (crossing i)).mat c
        ((slotsEquiv k ι).symm (slotsEquiv k ι (a₀, x.1)))
        ((slotsEquiv k ι).symm (slotsEquiv k ι (a₀, y.1)))) = _
      simp only [Equiv.symm_apply_apply]
      have hentry : Φ.slotMatrix κ i c (crossing i) a₀ a₀ = Φ.evalMat κ i c (!crossing i) := by
        simp only [a₀]
        cases crossing i <;> rfl
      show MvPolynomial.eval _ (Φ.slotMatrix κ i c (crossing i) a₀ a₀ x.1 y.1) = _
      rw [hentry]
      exact congrFun (congrFun (Φ.map_eval_evalMat κ c i (crossing i) (!crossing i)) x.1) y.1
    refine ⟨H.submatrix e.symm e.symm, ?_, ?_⟩
    · rw [← hp] at hH
      have h' := congrArg (fun A : Matrix _ _ R => A.submatrix e.symm e.symm) hH
      simp only [submatrix_add, Pi.add_apply, submatrix_mul _ _ _ e.symm _ e.symm.bijective,
        submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, submatrix_smul, Pi.smul_apply,
        submatrix_one_equiv] at h'
      exact h'
    · intro x y l hl hx hy
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      induction l using Fin.lastCases with
      | last =>
        rw [show cubeVertex crossing (k + 1) h (e x).1 (Fin.last k) = crossing i from
          (e x).2 (Fin.last k) hji] at hx
        rw [show cubeVertex crossing (k + 1) h (e y).1 (Fin.last k) = crossing i from
          (e y).2 (Fin.last k) hji, hx] at hy
        exact absurd hy (by decide)
      | cast l =>
        rw [show (e x).1 = slotsEquiv k ι (a₀, x.1) from rfl, cubeVertex_slotsEquiv] at hx
        rw [show (e y).1 = slotsEquiv k ι (a₀, y.1) from rfl, cubeVertex_slotsEquiv] at hy
        exact hHk x y l hl hx hy

/-- **The slope of a block is null-homotopic above all states of the earlier blocks**, by a null
homotopy that lowers no other bit. -/
theorem exists_nullHomotopy_upper :
    ∃ H, (F.total κ crossing).submatrix
          (Subtype.val : {x // OnUpper crossing j le_rfl x} → _) Subtype.val * H +
        H * (F.total κ crossing).submatrix
          (Subtype.val : {x // OnUpper crossing j le_rfl x} → _) Subtype.val =
      F.slope j (crossing j) • (1 : Matrix _ _ R) ∧ KeepsOthers crossing j le_rfl H := by
  rw [← F.value_resUpTo_eq_total κ crossing]
  exact F.exists_nullHomotopy_upperPiece κ crossing j m le_rfl j.2 crossing

end Dowlin.Family
