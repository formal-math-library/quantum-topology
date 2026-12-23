import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CoordinateExtension
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FibreCorner

/-!
# Contractions from the Knörrer reduction

The potential of `𝒳_2` is the sum of the products of the entries of `Ad_{g₁}⁻¹ X` and those of
`Y₁ - Ad_{g₁⁻¹ g₂} Y₂`.  Where the first vanish below the diagonal and the second above it, a
contraction of the Knörrer reduction gives one of the differential of the factorization.  This one
extends to `𝒳_2`, one entry at a time.

## Main definitions

* `FurtherNotions.OblomkovRozansky.clearedPoint`: the point where all these entries are put to zero.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_contraction_of_knorrerReduction`: the contraction on `𝒳_2`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-! ### The entries of `Y₁` -/

/-- The entry of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` at a position above the diagonal. -/
def dualEntry (a : Root n 1) (z : ConfigPoint n 2) : ℂ :=
  dualMatrix z a.row a.col

/-- The point with `t` added to the entry of `Y₁` at `a`. -/
def moveDual (a : Root n 1) (z : ConfigPoint n 2) (t : ℂ) : ConfigPoint n 2 :=
  { z with
    Y := ![z.Y 0 + Matrix.single a.row a.col t, z.Y 1]
    Y_strict := fun k i j h => by
      fin_cases k
      · show (z.Y 0 + Matrix.single a.row a.col t) i j = 0
        rw [Matrix.add_apply, z.Y_strict 0 i j h, zero_add, Matrix.single_apply_of_ne]
        rintro ⟨rfl, rfl⟩
        exact absurd a.row_lt_col (not_lt.2 h)
      · exact z.Y_strict 1 i j h }

/-- If `t` is added to the entry of `Y₁` at `a`, then it is added to the same entry of
`Y₁ - Ad_{g₁⁻¹ g₂} Y₂`. -/
theorem dualMatrix_moveDual (a : Root n 1) (z : ConfigPoint n 2) (t : ℂ) :
    dualMatrix (moveDual a z t) = dualMatrix z + Matrix.single a.row a.col t :=
  add_sub_right_comm _ _ _

/-- A change of one entry of `Y₁` leaves the entries of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` at other positions
above the diagonal alone. -/
theorem dualEntry_moveDual_of_ne {a b : Root n 1} (h : a ≠ b) (z : ConfigPoint n 2) (t : ℂ) :
    dualEntry b (moveDual a z t) = dualEntry b z := by
  rw [dualEntry, dualMatrix_moveDual, Matrix.add_apply, Matrix.single_apply_of_ne, add_zero]
  · rfl
  · exact fun e => h (Root.ext' (Subsingleton.elim _ _) e.1 e.2)

/-- An entry of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above the diagonal is a coordinate, along which only `Y₁`
moves. -/
theorem isTranslation_dualEntry (a : Root n 1) :
    IsTranslation (configRing n 2) (dualEntry a) (moveDual a) where
  mem := dualMatrix_mem a.row a.col
  zero z := by
    refine ConfigPoint.ext rfl rfl (funext fun k => ?_)
    fin_cases k
    · exact (congrArg (z.Y 0 + ·) (Matrix.single_zero _ _)).trans (add_zero _)
    · rfl
  add z t := by
    rw [dualEntry, dualMatrix_moveDual, Matrix.add_apply, Matrix.single_apply_same]
    rfl
  affine := by
    refine Algebra.adjoin_le ?_
    rintro _ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩)
    · exact Algebra.subset_adjoin ⟨X_mem_configRing p.1 p.2, 0, fun z t => by simp [moveDual]⟩
    · exact Algebra.subset_adjoin ⟨g_mem_configRing p.1 p.2.1 p.2.2, 0, fun z t => by
        simp [moveDual]⟩
    · exact Algebra.subset_adjoin ⟨detInv_mem_configRing k, 0, fun z t => by simp [moveDual]⟩
    · refine Algebra.subset_adjoin ⟨Y_mem_configRing k i j, ?_⟩
      fin_cases k
      · refine ⟨Matrix.single a.row a.col 1 i j, fun z t => ?_⟩
        show (z.Y 0 + Matrix.single a.row a.col t) i j = z.Y 0 i j + t * _
        rw [Matrix.add_apply]
        by_cases h : a.row = i ∧ a.col = j
        · obtain ⟨rfl, rfl⟩ := h
          simp
        · simp [h]
      · exact ⟨0, fun z t => by simp [moveDual]⟩

/-! ### Weights -/

/-- The weight of an entry of `Ad_{g₁}⁻¹ X` below the diagonal. -/
def entryWeight (a : Root n 1) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹ * s.2.2.1⁻¹ ^ 2

/-- The translations of an entry of `Ad_{g₁}⁻¹ X` commute with the torus, which multiplies their
parameter by the weight of the entry. -/
theorem moveEntry_smul (a : Root n 1) (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2)
    (t : ℂ) : moveEntry a (strongIncl _ n 2 s • z) (entryWeight a s * t) =
      strongIncl _ n 2 s • moveEntry a z t := by
  refine eq_of_slicedMatrix (Matrix.ext fun i j => ?_) rfl rfl
  rw [slicedMatrix_moveEntry, slicedMatrix_strongIncl_smul, slicedMatrix_moveEntry,
    Matrix.add_apply, Matrix.add_apply, slicedMatrix_strongIncl_smul]
  by_cases h : a.col = i ∧ a.row = j
  · obtain ⟨rfl, rfl⟩ := h
    simp only [entryWeight, Matrix.single_apply_same, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    ring
  · simp [h]

/-- An entry of `Ad_{g₁}⁻¹ X` below the diagonal is a coordinate with its translations, which the
torus multiplies by the weight of the entry. -/
theorem isWeightedTranslation_slicedEntry (a : Root n 1) :
    IsWeightedTranslation (configurationSpace n 2) (slicedEntry a) (moveEntry a)
      (entryWeight a) where
  isTranslation := ⟨slicedMatrix_mem _ _, moveEntry_zero a, slicedEntry_moveEntry_self a,
    configRing_le_affine a⟩
  coordinate_smul s z := (slicedMatrix_strongIncl_smul s z a.col a.row).trans (by
    simp only [entryWeight, slicedEntry, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    ring)
  translate_smul := moveEntry_smul a

/-- The torus multiplies an entry of `Y₁` or `Y₂` by the squares of its two scaling parameters and
by the quotient of two diagonal entries of the same copy. -/
theorem strongIncl_smul_Y (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) (k : Fin 2)
    (i j : Fin n) : (strongIncl _ n 2 s • z).Y k i j = (s.2.2.1 : ℂ) ^ 2 * (s.2.2.2 : ℂ) ^ 2 *
      (s.2.1 k i * z.Y k i j * (s.2.1 k j : ℂ)⁻¹) := by
  rw [smul_Y]
  simp [strongIncl, borelDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The torus multiplies an entry of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` by the squares of its two scaling
parameters and by the quotient of two diagonal entries of the first copy. -/
theorem dualMatrix_strongIncl_smul (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2)
    (i j : Fin n) : dualMatrix (strongIncl _ n 2 s • z) i j = (s.2.2.1 : ℂ) ^ 2 *
      (s.2.2.2 : ℂ) ^ 2 * (s.2.1 0 i * dualMatrix z i j * (s.2.1 0 j : ℂ)⁻¹) := by
  let h := strongIncl (GL (Fin n) ℂ) n 2 s
  have e : dualMatrix (h • z) = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 0 : GL (Fin n) ℂ).val * dualMatrix z * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) := by
    rw [dualMatrix, inv_g_mul_g_smul, smul_Y, smul_Y]
    simp only [dualMatrix, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left, Matrix.mul_sub, Matrix.sub_mul,
      smul_sub]
  rw [e]
  simp [h, strongIncl, borelDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- The translations of an entry of `Y₁` commute with the torus, which multiplies their parameter by
the square of its last scaling parameter over the weight of the opposite entry of `Ad_{g₁}⁻¹ X`. -/
theorem moveDual_smul (a : Root n 1) (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2)
    (t : ℂ) : moveDual a (strongIncl _ n 2 s • z)
      ((s.2.2.2 ^ 2 * (entryWeight a s)⁻¹ : ℂˣ) * t) = strongIncl _ n 2 s • moveDual a z t := by
  refine ConfigPoint.ext rfl rfl (funext fun k => Matrix.ext fun i j => ?_)
  rw [strongIncl_smul_Y]
  fin_cases k
  · show ((strongIncl _ n 2 s • z).Y 0 + Matrix.single a.row a.col
        ((s.2.2.2 ^ 2 * (entryWeight a s)⁻¹ : ℂˣ) * t)) i j = (s.2.2.1 : ℂ) ^ 2 * s.2.2.2 ^ 2 *
      (s.2.1 0 i * (z.Y 0 + Matrix.single a.row a.col t) i j * (s.2.1 0 j : ℂ)⁻¹)
    rw [Matrix.add_apply, strongIncl_smul_Y, Matrix.add_apply]
    by_cases h : a.row = i ∧ a.col = j
    · obtain ⟨rfl, rfl⟩ := h
      simp only [entryWeight, Matrix.single_apply_same, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, _root_.mul_inv_rev, inv_inv, inv_pow]
      ring
    · simp [h]
  · exact strongIncl_smul_Y s z 1 i j

/-- An entry of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above the diagonal is a coordinate with its translations, and
its weight times that of the opposite entry of `Ad_{g₁}⁻¹ X` is the square of the last scaling
parameter. -/
theorem isWeightedTranslation_dualEntry (a : Root n 1) :
    IsWeightedTranslation (configurationSpace n 2) (dualEntry a) (moveDual a)
      fun s => s.2.2.2 ^ 2 * (entryWeight a s)⁻¹ where
  isTranslation := isTranslation_dualEntry a
  coordinate_smul s z := (dualMatrix_strongIncl_smul s z a.row a.col).trans (by
    simp only [entryWeight, dualEntry, _root_.mul_inv_rev, inv_inv, inv_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    ring)
  translate_smul := moveDual_smul a

/-! ### Both columns -/

/-- The entries of `Ad_{g₁}⁻¹ X` below the diagonal and those of `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above it. -/
abbrev columnEntry : Root n 1 ⊕ Root n 1 → ConfigPoint n 2 → ℂ :=
  Sum.elim slicedEntry dualEntry

/-- The points with `t` added to such an entry. -/
abbrev moveColumn : Root n 1 ⊕ Root n 1 → ConfigPoint n 2 → ℂ → ConfigPoint n 2 :=
  Sum.elim moveEntry moveDual

/-- The entries of both columns are coordinates with their translations, which the torus multiplies
by weights. -/
theorem isWeightedTranslation_columnEntry (i : Root n 1 ⊕ Root n 1) :
    IsWeightedTranslation (configurationSpace n 2) (columnEntry i) (moveColumn i)
      (Sum.elim entryWeight (fun a s => s.2.2.2 ^ 2 * (entryWeight a s)⁻¹) i) := by
  cases i with
  | inl a => exact isWeightedTranslation_slicedEntry a
  | inr a => exact isWeightedTranslation_dualEntry a

/-- The translations of one of these entries leave the others alone. -/
theorem columnEntry_moveColumn_of_ne {i j : Root n 1 ⊕ Root n 1} (h : i ≠ j) (z : ConfigPoint n 2)
    (t : ℂ) : columnEntry i (moveColumn j z t) = columnEntry i z := by
  rcases i with a | a <;> rcases j with b | b
  · exact slicedEntry_moveEntry_of_ne (fun e => h (congrArg _ e.symm)) z t
  · rfl
  · rfl
  · exact dualEntry_moveDual_of_ne (fun e => h (congrArg _ e.symm)) z t

/-- Along the translations of an entry the potential grows by multiples of the dual entry. -/
theorem potential_moveColumn (i : Root n 1 ⊕ Root n 1) (z : ConfigPoint n 2) (t : ℂ) :
    potential n (moveColumn i.swap z t) = potential n z + t * columnEntry i z := by
  have h : ∀ (i j : Fin n) (A B : Matrix (Fin n) (Fin n) ℂ),
      (A * (B + Matrix.single i j t)).trace = (A * B).trace + t * A j i := fun i j A B => by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm A (Matrix.single i j t)]
    simp [Matrix.trace_single_mul]
  rw [FurtherTheory.potential_eq_trace, FurtherTheory.potential_eq_trace]
  rcases i with a | a
  · refine (congrArg (fun A => (slicedMatrix z * A).trace) (dualMatrix_moveDual a z t)).trans ?_
    exact h _ _ _ _
  · refine (congrArg (fun A => (A * dualMatrix z).trace) (slicedMatrix_moveEntry a z t)).trans ?_
    rw [Matrix.trace_mul_comm, h, Matrix.trace_mul_comm]
    rfl

/-- The point where all these entries are put to zero. -/
def clearedPoint (z : ConfigPoint n 2) : ConfigPoint n 2 :=
  dropPoint (S := configurationSpace n 2) columnEntry moveColumn Finset.univ.toList z

/-- All these entries vanish at the cleared point. -/
theorem columnEntry_clearedPoint (i : Root n 1 ⊕ Root n 1) (z : ConfigPoint n 2) :
    columnEntry i (clearedPoint z) = 0 :=
  coordinate_dropPoint isWeightedTranslation_columnEntry
    (fun _ _ => columnEntry_moveColumn_of_ne) (Finset.mem_toList.2 (Finset.mem_univ i)) z

/-- The cleared point has the same group elements `g₁` and `g₂`. -/
theorem g_clearedPoint (z : ConfigPoint n 2) : (clearedPoint z).g = z.g :=
  apply_dropPoint (S := configurationSpace n 2) (φ := ConfigPoint.g)
    (fun i _ _ => by cases i <;> rfl) z

/-- The map `π̄` has the same value at a point and at its cleared point. -/
theorem reducedPart_clearedPoint (z : ConfigPoint n 2) :
    reducedPart (clearedPoint z) = reducedPart z :=
  apply_dropPoint (S := configurationSpace n 2) (φ := reducedPart) (fun i _ z => by
    cases i with
    | inl a => exact reducedPart_dropEntry a z
    | inr a => rfl) z

/-- At the cleared point the matrix `Ad_{g₁}⁻¹ X` is upper triangular. -/
theorem clearedPoint_mem (z : ConfigPoint n 2) : clearedPoint z ∈ upperLocus n := fun i j h =>
  columnEntry_clearedPoint (Sum.inl ⟨0, j, i, h⟩) z

/-- The translate by `g₁` of a point of the slice. -/
theorem exists_slicePoint (z : ConfigPoint n 2) : ∃ A : strictUpper n,
    (∀ a, fibreGap a (reducedPart z) A = 0) ∧
      (groupIncl (z.g 0) : EquivGroup (GL (Fin n) ℂ) n 2) • slicePoint (reducedPart z) A =
        clearedPoint z := by
  let w : (upperSpace n).Point := ⟨clearedPoint z, clearedPoint_mem z⟩
  have e : reducedPart z = (upperProjection n).toFun w :=
    (reducedPart_clearedPoint z).symm.trans (reducedPart_eq_reducedPoint w)
  have h := groupIncl_smul_slicePoint w
  rw [← e] at h
  refine ⟨⟨(clearedPoint z).Y 0, (clearedPoint z).Y_strict 0⟩, fun a => ?_,
    Eq.trans (congrArg (fun g => (groupIncl (g 0) : EquivGroup (GL (Fin n) ℂ) n 2) • _)
      (g_clearedPoint z).symm) h⟩
  rw [← reducedPart_clearedPoint z]
  exact columnEntry_clearedPoint (Sum.inr a) z

/-- The map `π̄` pulls regular functions back to regular functions. -/
theorem comp_reducedPart_mem {a : ReducedPoint n → ℂ} (ha : a ∈ reducedRing n) :
    (fun z => a (reducedPart z)) ∈ configRing n 2 := by
  obtain ⟨b, hb, e⟩ := (upperProjection n).regular a ha
  have h : (fun z => a (reducedPart z)) = fun z => b (clearedPoint z) := funext fun z => by
    have h := congrFun e ⟨clearedPoint z, clearedPoint_mem z⟩
    rw [← reducedPart_clearedPoint z]
    exact (congrArg a (reducedPart_eq_reducedPoint ⟨clearedPoint z, clearedPoint_mem z⟩)).trans
      h.symm
  rw [h]
  exact comp_dropPoint_mem isWeightedTranslation_columnEntry _ hb

/-- The map `π̄` commutes with the torus and is invariant under `GL_n`. -/
theorem reducedPart_strongIncl_smul (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    reducedPart (strongIncl _ n 2 s • z) = strongIncl Unit n 2 ((), s.2) • reducedPart z := by
  let w : (upperSpace n).Point := ⟨clearedPoint z, clearedPoint_mem z⟩
  have e : clearedPoint (strongIncl _ n 2 s • z) = strongIncl _ n 2 s • clearedPoint z :=
    dropPoint_smul isWeightedTranslation_columnEntry _ s z
  rw [← reducedPart_clearedPoint, e, ← reducedPart_clearedPoint z]
  refine (reducedPart_eq_reducedPoint (strongIncl _ n 2 s • w)).trans
    (((upperProjection n).map_smul _ w).trans ?_)
  exact congrArg (fun r : ReducedPoint n => strongIncl Unit n 2 ((), s.2) • r)
    (reducedPart_eq_reducedPoint w).symm

/-! ### Contractions -/

section Contraction

variable {P : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The differential of a factorization, without corrections, commutes with `GL_n`. -/
theorem diff_groupIncl_smul (g : GL (Fin n) ℂ) (z : (configurationSpace n 2).Point)
    (v : P.carrier) :
    P.diff ∅ ((groupIncl g : EquivGroup (GL (Fin n) ℂ) n 2) • z) (P.rep (groupIncl g) v) =
      P.rep (groupIncl g) (P.diff ∅ z v) := by
  have h := P.homogeneous.equivariant (g, 1) ∅ z v
  rw [show strongIncl (GL (Fin n) ℂ) n 2 (g, 1) = groupIncl g from
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)] at h
  simpa using h

/-- A contraction of the Knörrer reduction gives one of the factorization, without corrections. -/
theorem exists_contraction_of_knorrerReduction
    {h : (reducedSpace n).Point → Module.End ℂ (fibreMaps n P.carrier)}
    (hh : IsPointwise (knorrerReductionObj P) (-1) h)
    (h0 : ∀ r, contracted (knorrerReductionObj P) h r = 0) :
    ∃ K, IsPointwise P (-1) K ∧ ∀ z, contracted P K z = 0 := by
  obtain ⟨k, hk, hσ, hs, hc⟩ := exists_contraction_slicePoint hh h0
  let i : ConfigPoint n 2 → EquivGroup (GL (Fin n) ℂ) n 2 := fun z => groupIncl (z.g 0)
  let K : ConfigPoint n 2 → Module.End ℂ P.carrier := fun z =>
    P.rep (i z) * k (reducedPart z) * P.rep (i z)⁻¹
  have hK : IsPointwise P (-1) K := by
    refine ⟨fun v => ?_, fun z v => ?_, fun s z v => ?_⟩
    · refine apply_mem_regularMaps (S := configurationSpace n 2) (L := fun z => P.rep (i z))
        (fun w => comp_mem_regularMaps i (fun _ => comp_groupIncl_mem) (P.rational w))
        (apply_mem_regularMaps (S := configurationSpace n 2) (L := fun z => k (reducedPart z))
          (fun w => comp_mem_regularMaps reducedPart (fun _ => comp_reducedPart_mem) (hk w))
          (comp_mem_regularMaps (fun z => (i z)⁻¹) (fun a ha => ?_) (P.rational v)))
      exact comp_groupIncl_mem (inv_mem_equivGroupRing (configurationSpace n 2).regular_inv ha)
    · rw [zpow_neg_one, inv_neg_one, neg_one_smul]
      simp only [K, Module.End.mul_apply, P.sign_rep, hσ, map_neg]
    · let x := strongIncl (GL (Fin n) ℂ) n 2 s
      let y := strongIncl Unit n 2 ((), s.2)
      have hi : i (x • z) * sliceHom n y = x * i z :=
        Prod.ext (inv_mul_cancel_right _ _) ((one_mul x.2).trans (mul_one x.2).symm)
      have hi' : (i (x • z))⁻¹ * x = sliceHom n y * (i z)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hi, mul_inv_cancel_right]
      have e : k (reducedPart (x • z)) (P.rep (sliceHom n y) (P.rep (i z)⁻¹ v)) =
          (s.2.2.2 : ℂ)⁻¹ • P.rep (sliceHom n y) (k (reducedPart z) (P.rep (i z)⁻¹ v)) :=
        (congrArg (fun r => k r (P.rep (sliceHom n y) (P.rep (i z)⁻¹ v)))
          (reducedPart_strongIncl_smul s z)).trans (hs ((), s.2) (reducedPart z) _)
      show P.rep (i (x • z)) (k (reducedPart (x • z)) (P.rep (i (x • z))⁻¹ (P.rep x v))) =
        (s.2.2.2 : ℂ) ^ (-1 : ℤ) • P.rep x (P.rep (i z) (k (reducedPart z) (P.rep (i z)⁻¹ v)))
      rw [← Module.End.mul_apply (P.rep (i (x • z))⁻¹), ← map_mul, hi', map_mul,
        Module.End.mul_apply, e, map_smul, zpow_neg_one, ← Module.End.mul_apply, ← map_mul, hi,
        map_mul, Module.End.mul_apply]
  refine exists_contraction_of_dropPoint (c := columnEntry) (k := moveColumn)
    isWeightedTranslation_columnEntry (conj := Sum.swap) potential_moveColumn (fun j s => ?_)
    (fun _ _ => columnEntry_moveColumn_of_ne) (Finset.nodup_toList Finset.univ) hK fun z => ?_
  · rcases j with a | a <;> simp
  · obtain ⟨A, hA, e⟩ := exists_slicePoint z
    have hv : ∀ v, P.rep (i z) (P.rep (i z)⁻¹ v) = v := P.rep.self_inv_apply (i z)
    have hv' : ∀ v, P.rep (i z)⁻¹ (P.rep (i z) v) = v := P.rep.inv_self_apply (i z)
    have hd : ∀ v, P.diff ∅ (clearedPoint z) v =
        P.rep (i z) (P.diff ∅ (slicePoint (reducedPart z) A) (P.rep (i z)⁻¹ v)) := fun v => by
      rw [← e, ← diff_groupIncl_smul, hv]
    refine LinearMap.ext fun v => ?_
    show P.diff ∅ (clearedPoint z) (P.rep (i z) (k (reducedPart z) (P.rep (i z)⁻¹ v))) +
      P.rep (i z) (k (reducedPart z) (P.rep (i z)⁻¹ (P.diff ∅ (clearedPoint z) v))) = v
    rw [hd, hd, hv', hv', ← map_add, hc _ _ hA, hv]

end Contraction

end FurtherNotions.OblomkovRozansky

end
