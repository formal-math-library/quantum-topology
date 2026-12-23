import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.Basis
import Canon.Lemmas.LinkPoly.MortonCromwell.Gauge
import Canon.Lemmas.LinkPoly.MortonCromwell.Tower

/-!
# The open closure of a cabled word in the basis of colours

Closing the last three of four cables leaves an operator on three strands that is the action of an
element of the Hecke algebra on three strands.  On the two copies of the hook it is therefore a
matrix of size two, the same for every vector of the colour; in particular the diagonal entries of
the open closure of colours are constant on each copy.
-/

namespace LinkPoly.MortonCromwell

open HeckeAlgebraB HeckeAlgebraB.TensorRep YangBaxter Sparse Kronecker

attribute [local instance] prime_oneHundredOne

/-- The number `2` is not zero modulo `101`. -/
theorem two_ne_zero_mod : (2 : ZMod 101) ≠ 0 := by decide

/-- The action of an element of the Hecke algebra on three strands, as a matrix on numbers. -/
noncomputable def actMatrix (v : HeckeAlgebraB (ZMod 101) (2 - 2⁻¹) 1 3) :
    Matrix (Fin 64) (Fin 64) (ZMod 101) :=
  codeMatrix 4 3 (Matrix.of fun f g : Fin 3 → Fin 4 =>
    scaledRep 4 2 two_ne_zero_mod 3 v (bas g) f)

/-- The entries of the action. -/
theorem actMatrix_apply (v : HeckeAlgebraB (ZMod 101) (2 - 2⁻¹) 1 3) (x y : Fin 64) :
    actMatrix v x y = scaledRep 4 2 two_ne_zero_mod 3 v
      (bas ((finFunctionFinEquiv (m := 4) (n := 3)).symm y))
      ((finFunctionFinEquiv (m := 4) (n := 3)).symm x) := rfl

/-- The unit acts by the identity. -/
theorem actMatrix_one : actMatrix 1 = 1 := by
  ext x y
  rw [actMatrix_apply, map_one, Module.End.one_apply, bas, Finsupp.single_apply, Matrix.one_apply]
  exact if_congr ((Equiv.apply_eq_iff_eq _).trans eq_comm) rfl rfl

/-- A sum acts by the sum. -/
theorem actMatrix_add (u v : HeckeAlgebraB (ZMod 101) (2 - 2⁻¹) 1 3) :
    actMatrix (u + v) = actMatrix u + actMatrix v := by
  ext x y
  simp [actMatrix_apply]

/-- A multiple acts by the multiple. -/
theorem actMatrix_smul (r : ZMod 101) (v : HeckeAlgebraB (ZMod 101) (2 - 2⁻¹) 1 3) :
    actMatrix (r • v) = r • actMatrix v := by
  ext x y
  simp [actMatrix_apply]

/-- A product acts by the product. -/
theorem actMatrix_mul (u v : HeckeAlgebraB (ZMod 101) (2 - 2⁻¹) 1 3) :
    actMatrix (u * v) = actMatrix u * actMatrix v := by
  ext x y
  simp only [Matrix.mul_apply, actMatrix_apply]
  rw [map_mul, Module.End.mul_apply, apply_eq_sum, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine (Fintype.sum_equiv (finFunctionFinEquiv (m := 4) (n := 3)).symm _ _ fun z => ?_).symm
  exact mul_comm _ _

/-- A generator acts by its matrix. -/
theorem actMatrix_T (j : Fin (3 - 1)) :
    actMatrix (T (2 - 2⁻¹) 1 j) = threeMatrix [(j, true)] := by
  ext x y
  rw [actMatrix_apply, scaledRep_T_apply, threeMatrix, codeMatrix_apply, wordMatrix_cons,
    wordMatrix_nil, Matrix.mul_one]
  rfl

/-- The `l`-th copy of the hook. -/
def hookEmb (l : Fin 2) (a : Fin 20) : Fin 64 := colourEmb (20 * l.val) 20 (by omega) a

/-- A checked equation of columns of a word inside a group on a copy of the hook. -/
theorem threeMatrix_mul_hook {l : Fin 2} {v : List (Fin (3 - 1) × Bool)}
    {f g : ℕ → List (ℕ × ℕ)} (h : checkCols 101 6 f g 0 20 = true)
    (hf : ∀ a : Fin 20, f a = wordCol 4 6 crossCol crossInvCol v (basisCol (hookEmb l a))) (i : Fin 64)
    (a : Fin 20) : (threeMatrix v * basisMatrix) i (hookEmb l a) = vec 101 (g a) i := by
  refine (col_threeMatrix_mul_basis v i (hookEmb l a)).trans ?_
  show vec 101 (wordCol 4 6 crossCol crossInvCol v (basisCol (hookEmb l a).val)) i.val = _
  rw [← hf a]
  exact of_checkCols h a.val (Nat.zero_le _) (by simp) i.val

/-- The coefficients of the two generators on the two copies of the hook. -/
def hookCoeff : Fin (3 - 1) → Fin 2 → Fin 2 → ZMod 101 :=
  fun j => if j.val = 0 then ![![0, 1], ![1, 52]] else ![![50, 0], ![97, 2]]

/-- The generators act on the two copies of the hook by `hookCoeff`. -/
theorem actMatrix_T_mul_basis (j : Fin (3 - 1)) (k : Fin 2) (i : Fin 64) (a : Fin 20) :
    (actMatrix (T (2 - 2⁻¹) 1 j) * basisMatrix) i (hookEmb k a) =
      ∑ l, hookCoeff j k l * basisMatrix i (hookEmb l a) := by
  have hb : ∀ l : Fin 2, basisMatrix i (hookEmb l a) =
      vec 101 (basisCol (20 * l.val + a.val)) i := fun _ => rfl
  rw [actMatrix_T, Fin.sum_univ_two, hb, hb]
  fin_cases j <;> fin_cases k
  · rw [threeMatrix_mul_hook gen_zero_checked (fun a => by simp [hookEmb, colourEmb])]
    simp [hookCoeff]
  · rw [threeMatrix_mul_hook gen_zero_snd_checked (fun a => by simp [hookEmb, colourEmb]),
      vec_append, vec_weighted (fun _ => 52)]
    simp [hookCoeff]
  · rw [threeMatrix_mul_hook gen_one_checked (fun a => by simp [hookEmb, colourEmb]),
      vec_weighted (fun _ => 50)]
    simp [hookCoeff]
  · rw [threeMatrix_mul_hook gen_one_snd_checked (fun a => by simp [hookEmb, colourEmb]),
      vec_append, vec_weighted (fun _ => 97), vec_weighted (fun _ => 2)]
    simp [hookCoeff]

/-- **An element of the Hecke algebra acts on the two copies of the hook by one matrix of size
two.** -/
theorem exists_hookCoeff (v : HeckeAlgebraB (ZMod 101) (2 - 2⁻¹) 1 3) :
    ∃ c : Fin 2 → Fin 2 → ZMod 101, ∀ (k : Fin 2) (i : Fin 64) (a : Fin 20),
      (actMatrix v * basisMatrix) i (hookEmb k a) = ∑ l, c k l * basisMatrix i (hookEmb l a) := by
  induction v using Induced.induction_left with
  | h1 =>
    refine ⟨fun k l => if k = l then 1 else 0, fun k i a => ?_⟩
    simp [actMatrix_one]
  | hadd u v hu hv =>
    obtain ⟨c, hc⟩ := hu
    obtain ⟨c', hc'⟩ := hv
    refine ⟨c + c', fun k i a => ?_⟩
    simp [actMatrix_add, add_mul, hc, hc', Finset.sum_add_distrib]
  | hsmul r v hv =>
    obtain ⟨c, hc⟩ := hv
    refine ⟨fun k l => r * c k l, fun k i a => ?_⟩
    simp [actMatrix_smul, hc, mul_assoc]
    ring
  | hmul j v hv =>
    obtain ⟨c, hc⟩ := hv
    refine ⟨fun k m => ∑ l, c k l * hookCoeff j l m, fun k i a => ?_⟩
    rw [actMatrix_mul, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm _ (c k _)]
    simp only [← Finset.mul_sum, ← Matrix.mul_apply, actMatrix_T_mul_basis]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- The closed weights of a letter have the Markov property. -/
theorem letterWeightMod_markov (a : Fin 4) :
    ∑ i, letterWeightMod i * alpha ((2 : ZMod 101) * 2) (fun _ => 2 * 2) a i = 2 * 16 := by
  revert a
  decide +kernel

/-- The open closure of the cables of a word on four strands. -/
noncomputable def cableOpen (w : List (Fin (4 - 1) × Bool)) :
    Matrix (Fin 64) (Fin 64) (ZMod 101) :=
  oneTangle cableMatrix cableMatrixInv (Matrix.diagonal (groupWeight letterWeightMod)) 4 w

/-- The open closure in the basis of colours. -/
noncomputable def colourOpen (w : List (Fin (4 - 1) × Bool)) :
    Matrix (Fin 64) (Fin 64) (ZMod 101) :=
  oneTangle colourCrossing colourCrossingInv
    (Matrix.diagonal fun j : Fin 64 => (colourWeight j.val : ZMod 101)) 4 w

/-- The open closure is the action of an element of the Hecke algebra on three strands. -/
theorem exists_actMatrix_eq_cableOpen (w : List (Fin (4 - 1) × Bool)) :
    ∃ v, cableOpen w = actMatrix v := by
  let _ : Invertible (1 : ZMod 101) := invertibleOne
  obtain ⟨v, hv⟩ := exists_close (2 : ZMod 101) two_ne_zero_mod letterWeightMod 16
    letterWeightMod_markov 2 9 (braidHom (2 - 2⁻¹) 1 12 (Braid.BraidGroup.mk 12
      (FreeGroup.mk (cableTwelve cableLetters cableLettersInv w))))
  refine ⟨v, ?_⟩
  ext x y
  rw [actMatrix_apply, cableOpen, cableMatrix, cableMatrixInv, oneTangle_groupR]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hv _ _)
  rw [crossing, crossingInv]
  exact congrArg _ (scaledRep_braid_apply 2 two_ne_zero_mod _ _ _).symm

/-- The change of basis carries the open closure to the open closure of colours. -/
theorem cableOpen_mul_basis (w : List (Fin (4 - 1) × Bool)) :
    cableOpen w * basisMatrix = basisMatrix * colourOpen w := by
  have hW := wordMatrix_mul_siteTensor cableMatrix cableMatrixInv colourCrossing colourCrossingInv
    (fun _ : Fin 4 => basisMatrix) (fun _ _ => cableMatrix_mul_basis_sq)
    (fun _ _ => cableMatrixInv_mul_basis_sq) w
  unfold cableOpen colourOpen
  exact oneTangle_mul_gauge (m := 4) (by omega) cableMatrix cableMatrixInv colourCrossing
    colourCrossingInv (Matrix.diagonal (groupWeight letterWeightMod))
    (Matrix.diagonal fun j : Fin 64 => (colourWeight j.val : ZMod 101))
    (fun _ => basisMatrix) (fun _ => dualMatrix) (fun _ => basis_mul_dual)
    (fun _ => weight_mul_basis) w hW

/-- **The diagonal of the open closure of colours is constant on each copy of the hook.** -/
theorem colourOpen_hook_apply (w : List (Fin (4 - 1) × Bool)) (k : Fin 2) (a b : Fin 20) :
    colourOpen w (hookEmb k a) (hookEmb k a) = colourOpen w (hookEmb k b) (hookEmb k b) := by
  obtain ⟨v, hv⟩ := exists_actMatrix_eq_cableOpen w
  obtain ⟨c, hc⟩ := exists_hookCoeff v
  suffices h : ∀ a : Fin 20, colourOpen w (hookEmb k a) (hookEmb k a) = c k k by rw [h a, h b]
  intro a
  have he : colourOpen w = dualMatrix * (cableOpen w * basisMatrix) := by
    rw [cableOpen_mul_basis, ← Matrix.mul_assoc, dual_mul_basis, Matrix.one_mul]
  rw [he, hv, Matrix.mul_apply]
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (c k _), ← Finset.mul_sum, ← Matrix.mul_apply, dual_mul_basis,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine (Finset.sum_eq_single k (fun l _ hl => if_neg fun e => hl ?_) (by simp)).trans (if_pos rfl)
  fin_cases k <;> fin_cases l <;> simp_all [hookEmb, colourEmb, Fin.ext_iff]

end LinkPoly.MortonCromwell
