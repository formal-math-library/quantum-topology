import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Chain

/-!
# The diagonal entries, one at a time

The points of `𝒳_2` where `Ad_{g₁}⁻¹ X` is strictly upper triangular are reached from those where it
is upper triangular by putting the diagonal entries to zero one at a time.  So the restriction of
factorizations from `𝒳_2` to them has a right adjoint.

## Main results

* `FurtherTheory.isLeftAdjoint_zeroDiagonalLocus`: the right adjoint exists.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ}

/-- The group multiplies the diagonal entries of an upper triangular matrix `Ad_{g₁}⁻¹ X` by
`λ⁻²`. -/
theorem slicedMatrix_self_smul (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (upperSpace n).Point)
    (i : Fin n) :
    slicedMatrix (h • z).1 i i = ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * slicedMatrix z.1 i i := by
  refine (congrFun (congrFun (slicedMatrix_smul h z.1) i) i).trans ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (conj_apply_self (h.2.1 0).2 (fun _ : Unit => z.2) () i)

/-- The points where the diagonal entries of `Ad_{g₁}⁻¹ X` at the positions in `A` vanish, among
those where this matrix is upper triangular. -/
def zeroDiagonalLocus (A : Finset (Fin n)) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (upperSpace n).Point where
  carrier := {z | ∀ i ∈ A, slicedMatrix z.1 i i = 0}
  smul_mem' h z hz i hi := (slicedMatrix_self_smul h z i).trans (by rw [hz i hi, mul_zero])

instance (A : Finset (Fin n)) : Fact ((upperSpace n).IsClosedLocus (zeroDiagonalLocus A)) :=
  ⟨fun _ h i hi => h _ ⟨_, slicedMatrix_mem i i, rfl⟩ fun _ hy => hy i hi⟩

/-- The space of these points. -/
abbrev zeroDiagonalSpace (A : Finset (Fin n)) :
    BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2 :=
  (upperSpace n).restrictSpace (zeroDiagonalLocus A)

/-- The point with `t` added to a diagonal entry of `Ad_{g₁}⁻¹ X`. -/
def moveDiagonal (i : Fin n) (z : ConfigPoint n 2) (t : ℂ) : ConfigPoint n 2 :=
  { z with X := z.X + (z.g 0).val * Matrix.single i i t * ((z.g 0)⁻¹).val }

theorem slicedMatrix_moveDiagonal (i : Fin n) (z : ConfigPoint n 2) (t : ℂ) :
    slicedMatrix (moveDiagonal i z t) = slicedMatrix z + Matrix.single i i t := by
  show ((z.g 0)⁻¹).val * (z.X + (z.g 0).val * Matrix.single i i t * ((z.g 0)⁻¹).val) *
    (z.g 0).val = ((z.g 0)⁻¹).val * z.X * (z.g 0).val + _
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one]

theorem slicedMatrix_moveDiagonal_self (i : Fin n) (z : ConfigPoint n 2) (t : ℂ) :
    slicedMatrix (moveDiagonal i z t) i i = slicedMatrix z i i + t := by
  rw [slicedMatrix_moveDiagonal, Matrix.add_apply, Matrix.single_apply_same]

theorem moveDiagonal_zero (i : Fin n) (z : ConfigPoint n 2) : moveDiagonal i z 0 = z :=
  eq_of_slicedMatrix (by simp [slicedMatrix_moveDiagonal]) rfl rfl

theorem moveDiagonal_mem_upperLocus (i : Fin n) {z : ConfigPoint n 2} (hz : z ∈ upperLocus n)
    (t : ℂ) : moveDiagonal i z t ∈ upperLocus n := fun p q (hpq : q < p) => by
  rw [slicedMatrix_moveDiagonal, Matrix.add_apply, hz hpq, Matrix.single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  exact hpq.false

theorem comp_moveDiagonal_mem {i : Fin n} {x : ConfigPoint n 2 → ℂ} (hx : x ∈ configRing n 2)
    {b : ConfigPoint n 2 → ℂ} (hb : b ∈ configRing n 2) :
    (fun z => b (moveDiagonal i z (x z))) ∈ configRing n 2 := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · refine add_mem (X_mem_configRing p.1 p.2) (matrixMul_mem (matrixMul_mem (g_mem_configRing 0)
        fun j k => ?_) (g_inv_mem_configRing 0) p.1 p.2)
      by_cases h : i = j ∧ i = k
      · obtain ⟨rfl, rfl⟩ := h
        simpa using hx
      · convert (configRing n 2).zero_mem using 1
        exact funext fun z => Matrix.single_apply_of_ne _ _ _ _ _ h
    · exact g_mem_configRing p.1 p.2.1 p.2.2
    · exact detInv_mem_configRing k
    · exact Y_mem_configRing p.1 p.2.1 p.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The entries of `Ad_{g₁}⁻¹ X` and the other coordinates generate the regular functions, and all
of them are affine along the translations. -/
theorem configRing_le_affine_diagonal (i : Fin n) :
    configRing n 2 ≤ Algebra.adjoin ℂ {g | g ∈ configRing n 2 ∧
      ∃ c : ℂ, ∀ z t, g (moveDiagonal i z t) = g z + t * c} := by
  set R := Algebra.adjoin ℂ {g | g ∈ configRing n 2 ∧
    ∃ c : ℂ, ∀ z t, g (moveDiagonal i z t) = g z + t * c}
  have hfix : ∀ {g : ConfigPoint n 2 → ℂ}, g ∈ configRing n 2 →
      (∀ z t, g (moveDiagonal i z t) = g z) → g ∈ R := fun hg h =>
    Algebra.subset_adjoin ⟨hg, 0, fun z t => by rw [h, mul_zero, add_zero]⟩
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩)
  · have e : (fun z : ConfigPoint n 2 => z.X p.1 p.2) = fun z =>
        ((z.g 0).val * slicedMatrix z * ((z.g 0)⁻¹).val) p.1 p.2 := by
      funext z
      simp [slicedMatrix, Matrix.mul_assoc]
    show (fun z : ConfigPoint n 2 => z.X p.1 p.2) ∈ R
    rw [e]
    refine matrixMul_mem (matrixMul_mem (fun j k => hfix (g_mem_configRing 0 j k) fun _ _ => rfl)
      fun j k => Algebra.subset_adjoin ⟨slicedMatrix_mem j k, Matrix.single i i 1 j k,
        fun z t => ?_⟩) (fun j k => hfix (g_inv_mem_configRing 0 j k) fun _ _ => rfl) p.1 p.2
    show slicedMatrix (moveDiagonal i z t) j k = slicedMatrix z j k + t * _
    rw [slicedMatrix_moveDiagonal, Matrix.add_apply]
    by_cases h : i = j ∧ i = k
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  · exact hfix (g_mem_configRing p.1 p.2.1 p.2.2) fun _ _ => rfl
  · exact hfix (detInv_mem_configRing k) fun _ _ => rfl
  · exact hfix (Y_mem_configRing p.1 p.2.1 p.2.2) fun _ _ => rfl

section Step

variable {A B : Finset (Fin n)} {i : Fin n}

theorem moveDiagonal_mem (hi : i ∉ B) {z : ConfigPoint n 2} (hz : ∀ j ∈ B, slicedMatrix z j j = 0)
    (t : ℂ) : ∀ j ∈ B, slicedMatrix (moveDiagonal i z t) j j = 0 := fun j hj => by
  rw [slicedMatrix_moveDiagonal, Matrix.add_apply, hz j hj, Matrix.single_apply_of_ne, add_zero]
  rintro ⟨rfl, -⟩
  exact hi hj

/-- The point of the space with `t` added to the diagonal entry at `i`. -/
def diagonalShift (hi : i ∉ B) (z : (zeroDiagonalSpace B).Point) (t : ℂ) :
    (zeroDiagonalSpace B).Point :=
  ⟨⟨moveDiagonal i z.1.1 t, moveDiagonal_mem_upperLocus i z.1.2 t⟩, moveDiagonal_mem hi z.2 t⟩

theorem isTranslation_slicedMatrix_self (hi : i ∉ B) :
    IsTranslation (zeroDiagonalSpace B).ring (fun z => slicedMatrix z.1.1 i i)
      (diagonalShift hi) where
  mem := ⟨_, ⟨fun z => slicedMatrix z i i, slicedMatrix_mem _ _, rfl⟩, rfl⟩
  zero z := Subtype.ext (Subtype.ext (moveDiagonal_zero i z.1.1))
  add z t := slicedMatrix_moveDiagonal_self i z.1.1 t
  affine := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hb' := configRing_le_affine_diagonal i hb
    clear hb
    induction hb' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨hx, c, hc⟩ := hx
      exact Algebra.subset_adjoin ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, c, fun z t => hc z.1.1 t⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The point with the diagonal entry at `i` put to zero. -/
def dropDiagonal (i : Fin n) (z : ConfigPoint n 2) : ConfigPoint n 2 :=
  moveDiagonal i z (-slicedMatrix z i i)

theorem dropDiagonal_of_eq_zero {z : ConfigPoint n 2} (h : slicedMatrix z i i = 0) :
    dropDiagonal i z = z := by
  rw [dropDiagonal, h, neg_zero, moveDiagonal_zero]

theorem dropDiagonal_smul (i : Fin n) (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    dropDiagonal i (strongIncl _ n 2 s • z) = strongIncl _ n 2 s • dropDiagonal i z := by
  refine eq_of_slicedMatrix (Matrix.ext fun j k => ?_) rfl rfl
  rw [dropDiagonal, slicedMatrix_moveDiagonal, Matrix.add_apply, slicedMatrix_strongIncl_smul,
    slicedMatrix_strongIncl_smul, slicedMatrix_strongIncl_smul, dropDiagonal,
    slicedMatrix_moveDiagonal, Matrix.add_apply]
  by_cases h : i = j ∧ i = k
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- The character `λ⁻²` by which the group multiplies the diagonal entries. -/
def diagonalScaling (n : ℕ) : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  ((MonoidHom.fst ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹ ^ 2

theorem diagonalScaling_mem :
    (fun h => (diagonalScaling n h : ℂ)) ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2 := by
  have h : (fun h : EquivGroup (GL (Fin n) ℂ) n 2 => (h.2.2.1 : ℂ)⁻¹) ∈
      equivGroupRing (regularFunctions (Fin n) ℂ) n 2 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  convert pow_mem h 2 using 1
  exact funext fun h => by simp [diagonalScaling]

/-- The projection of the points where one diagonal entry less vanishes. -/
def dropDiagonalStep (z : (zeroDiagonalSpace (A.erase i)).Point) : (zeroDiagonalSpace A).Point :=
  ⟨⟨dropDiagonal i z.1.1, moveDiagonal_mem_upperLocus i z.1.2 _⟩, fun j hj => by
    by_cases h : j = i
    · rw [h]
      exact (slicedMatrix_moveDiagonal_self i z.1.1 _).trans (add_neg_cancel _)
    · exact moveDiagonal_mem (Finset.notMem_erase i A) z.2 _ j (Finset.mem_erase.2 ⟨h, hj⟩)⟩

/-- One more diagonal entry vanishes. -/
def diagonalStep (hi : i ∈ A) :
    SplitEquation (zeroDiagonalSpace A) (zeroDiagonalSpace (A.erase i)) where
  toFun z := ⟨z.1, fun j hj => z.2 j (Finset.mem_of_mem_erase hj)⟩
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  map_smul _ _ := rfl
  eqn z := slicedMatrix z.1.1 i i
  eqn_mem := (isTranslation_slicedMatrix_self (Finset.notMem_erase i A)).mem
  character := diagonalScaling n
  character_mem := diagonalScaling_mem
  eqn_smul h z := slicedMatrix_self_smul h z.1 i
  eqn_toFun z := z.2 i hi
  retract := dropDiagonalStep
  lift := liftAlong dropDiagonalStep <| by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, comp_moveDiagonal_mem (Subalgebra.neg_mem _ (slicedMatrix_mem i i)) hb, rfl⟩, rfl⟩
  lift_smul s b c h z :=
    (h _).trans (congrArg b.1 (Subtype.ext (Subtype.ext (dropDiagonal_smul i s z.1.1))).symm)
  lift_toFun b z :=
    congrArg b.1 (Subtype.ext (Subtype.ext (dropDiagonal_of_eq_zero (z.2 i hi))))
  lift_eq _ _ := rfl
  exists_eq_mul b hb h := by
    obtain ⟨g, hg, e⟩ := (isTranslation_slicedMatrix_self
      (Finset.notMem_erase i A)).exists_eq_smul (regularMaps_complex.2 hb) fun z hz =>
        h ⟨z.1, fun j hj => by
          by_cases hji : j = i
          · exact hji ▸ hz
          · exact z.2 j (Finset.mem_erase.2 ⟨hji, hj⟩)⟩
    exact ⟨g, regularMaps_complex.1 hg, e⟩
  eq_zero b hb := (isTranslation_slicedMatrix_self
    (Finset.notMem_erase i A)).eq_zero_of_smul_eq_zero (regularMaps_complex.2 hb)

theorem exists_hasTwistedAdjoints_zeroDiagonalLocus (A : Finset (Fin n)) :
    ∃ χ p, HasTwistedAdjoints ((upperSpace n).inclusion (zeroDiagonalLocus A)) χ p := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨1, 0, hasTwistedAdjoints_inclusion _ fun z j hj => absurd hj (Finset.notMem_empty j)⟩
    · obtain ⟨χ, p, h⟩ := ih _ (Finset.erase_ssubset hi)
      exact ⟨_, _, (diagonalStep hi).hasTwistedAdjoints.comp h⟩

end Step

variable (n) in
/-- The restriction of factorizations from `𝒳_2` to the points where `Ad_{g₁}⁻¹ X` is strictly upper
triangular has a right adjoint. -/
theorem isLeftAdjoint_zeroDiagonalLocus :
    (((upperSpace n).inclusion (zeroDiagonalLocus Finset.univ)).comp
      (upperInclusion n)).pullbackHomotopy (F := potential n) |>.IsLeftAdjoint := by
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_upperExtension n
  obtain ⟨χ, p, _, h⟩ := exists_hasTwistedAdjoints_zeroDiagonalLocus (Finset.univ : Finset (Fin n))
  obtain ⟨R', ⟨adj'⟩, -⟩ := h (fun z => potential n ((upperInclusion n).toFun z))
    ((upperInclusion n).regular _ (potential_mem n)) fun h z => potential_smul h z.1
  exact ((adj.comp adj').ofNatIsoLeft (pullbackHomotopyComp _ _)).isLeftAdjoint

end FurtherTheory
