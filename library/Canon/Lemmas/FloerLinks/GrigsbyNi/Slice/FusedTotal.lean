/-
The resolution of the fused grid at all blocks retracts onto the gathered marks.
-/
import Canon.Lemmas.Dowlin.Family.EdgeHomotopy
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusBridge
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The resolution at all blocks and the value at the crossings

Without gradings: if the resolution of a family at all blocks squares to zero, two slots at each
block form a contractible subquotient, so the matrix of the value at the choice of the crossings
is a retract of the resolution by chain maps (`Dowlin.Family.exists_retraction_total`), and its
homology is a quotient of that of the resolution (`Dowlin.finrank_homology_le_of_retraction`).
For the fused grid with the choices of the crossings the value is the matrix of the gathered
marks of the designed grid (`Grid.BraidGrid.value_fusedGrid_crossings`).

## Main results

* `Dowlin.Family.exists_retraction_total`, `Dowlin.finrank_homology_le_of_retraction`.
* `Grid.BraidGrid.value_fusedGrid_crossings`, `Grid.BraidGrid.totalOmega_fusedGrid`.
-/

open MvPolynomial Function Matrix Dowlin

namespace Dowlin

section Retraction

variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- A contractible second block of an upper triangular square zero matrix splits off. -/
theorem exists_retraction_fst {A : Matrix α α R} {C h : Matrix β β R} {E : Matrix α β R}
    (hsq : fromBlocks A E 0 C * fromBlocks A E 0 C = 0) (hc : C * h + h * C = 1) :
    ∃ (P : Matrix (α ⊕ β) α R) (Q : Matrix α (α ⊕ β) R),
      fromBlocks A E 0 C * P = P * A ∧ A * Q = Q * fromBlocks A E 0 C ∧ Q * P = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hsq
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hsq
  obtain ⟨-, hAE, -, hCC⟩ := hsq
  refine ⟨fromRows 1 0, fromCols 1 (-(E * h)), ?_, ?_, ?_⟩
  · rw [fromBlocks_mul_fromRows, fromRows_mul]
    simp
  · rw [fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    refine (fromCols_ext_iff _ _ _ _).2 ⟨by simp, ?_⟩
    have h1 : E = E * C * h + E * h * C := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hc, Matrix.mul_one]
    rw [Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc A,
      eq_neg_of_add_eq_zero_left hAE, Matrix.neg_mul, neg_neg, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h1.symm
  · rw [fromCols_mul_fromRows]
    simp

/-- A contractible first block of an upper triangular square zero matrix splits off. -/
theorem exists_retraction_snd {A : Matrix α α R} {C h : Matrix β β R} {E : Matrix β α R}
    (hsq : fromBlocks C E 0 A * fromBlocks C E 0 A = 0) (hc : C * h + h * C = 1) :
    ∃ (P : Matrix (β ⊕ α) α R) (Q : Matrix α (β ⊕ α) R),
      fromBlocks C E 0 A * P = P * A ∧ A * Q = Q * fromBlocks C E 0 A ∧ Q * P = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hsq
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hsq
  obtain ⟨-, hCE, -, -⟩ := hsq
  refine ⟨fromRows (-(h * E)) 1, fromCols 0 1, ?_, ?_, ?_⟩
  · rw [fromBlocks_mul_fromRows, fromRows_mul]
    refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, by simp⟩
    have h1 : E = C * h * E + h * C * E := by
      rw [← Matrix.add_mul, hc, Matrix.one_mul]
    rw [Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc h E A,
      eq_neg_of_add_eq_zero_right hCE, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, neg_add_eq_sub]
    exact sub_eq_iff_eq_add'.2 h1
  · rw [fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp
  · rw [fromCols_mul_fromRows]
    simp

omit [DecidableEq β] in
/-- Renaming the indices keeps a retraction. -/
theorem exists_retraction_reindex {γ : Type*} [Fintype γ] [DecidableEq γ] (e : γ ≃ β)
    {M : Matrix γ γ R} {A : Matrix α α R}
    (h : ∃ (P : Matrix β α R) (Q : Matrix α β R),
      reindex e e M * P = P * A ∧ A * Q = Q * reindex e e M ∧ Q * P = 1) :
    ∃ (P : Matrix γ α R) (Q : Matrix α γ R), M * P = P * A ∧ A * Q = Q * M ∧ Q * P = 1 := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  have hM : M = (reindex e e M).submatrix e e := Matrix.ext fun x y => by simp
  refine ⟨P.submatrix e id, Q.submatrix id e, ?_, ?_, ?_⟩
  · conv_lhs => rw [hM]
    rw [submatrix_mul_equiv, h1, submatrix_mul _ _ _ id _ bijective_id, submatrix_id_id]
  · conv_rhs => rw [hM]
    rw [submatrix_mul_equiv, ← h2, submatrix_mul _ _ _ id _ bijective_id, submatrix_id_id]
  · rw [submatrix_mul_equiv, h3, submatrix_id_id]

omit [DecidableEq β] in
/-- **The homology of a retract** by chain maps is a quotient of the homology. -/
theorem finrank_homology_le_of_retraction (K : Type*) [Field K] [Algebra K R] {M : Matrix β β R}
    {A : Matrix α α R}
    (h : ∃ (P : Matrix β α R) (Q : Matrix α β R), M * P = P * A ∧ A * Q = Q * M ∧ Q * P = 1)
    [FiniteDimensional K (↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
      (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
        (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype)] :
    FiniteDimensional K (↥(LinearMap.ker (A.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (A.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (A.vecMulLinear.restrictScalars K)).subtype) ∧
      Module.finrank K (↥(LinearMap.ker (A.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (A.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (A.vecMulLinear.restrictScalars K)).subtype) ≤
      Module.finrank K (↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype) := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  let f : ↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) →ₗ[K]
      ↥(LinearMap.ker (A.vecMulLinear.restrictScalars K)) :=
    (P.vecMulLinear.restrictScalars K).restrict fun v hv => by
      simp only [LinearMap.mem_ker, LinearMap.restrictScalars_apply, vecMulLinear_apply] at hv ⊢
      rw [vecMul_vecMul, ← h1, ← vecMul_vecMul, hv, zero_vecMul]
  have hmap : (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
      (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype ≤
      ((LinearMap.range (A.vecMulLinear.restrictScalars K)).comap
        (LinearMap.ker (A.vecMulLinear.restrictScalars K)).subtype).comap f := by
    rintro ⟨v, hv⟩ ⟨b, hb⟩
    refine ⟨b ᵥ* P, ?_⟩
    show (b ᵥ* P) ᵥ* A = v ᵥ* P
    rw [vecMul_vecMul, ← h1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* P) hb
  have hsurj : Surjective (Submodule.mapQ _ _ f hmap) := fun c => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.mkQ_surjective _ c
    simp only [LinearMap.mem_ker, LinearMap.restrictScalars_apply, vecMulLinear_apply] at hu
    refine ⟨Submodule.mkQ _ ⟨u ᵥ* Q, ?_⟩, ?_⟩
    · show (u ᵥ* Q) ᵥ* M = 0
      rw [vecMul_vecMul, ← h2, ← vecMul_vecMul, hu, zero_vecMul]
    · rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]
      refine congrArg _ (Subtype.ext ?_)
      show (u ᵥ* Q) ᵥ* P = u
      rw [vecMul_vecMul, h3, vecMul_one]
  exact ⟨Module.Finite.of_surjective _ hsurj,
    LinearMap.finrank_le_finrank_of_surjective hsurj⟩

end Retraction

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : Family R m ι} {κ : R}

/-- **One resolution step retracts onto the crossing choice.** -/
theorem exists_retraction_res (hω : F.totalOmega κ = 0) (j : Fin m) (c : Fin m → Bool) :
    ∃ (P : Matrix (Fin 3 × ι) ι R) (Q : Matrix ι (Fin 3 × ι) R),
      (F.res κ j (c j)).value κ c * P = P * F.value κ c ∧
        F.value κ c * Q = Q * (F.res κ j (c j)).value κ c ∧ Q * P = 1 := by
  have hsq : (F.res κ j (c j)).value κ c * (F.res κ j (c j)).value κ c = 0 := by
    rw [value_mul_self, totalOmega_res, hω, zero_smul]
  have he := F.map_eval_evalMat κ c j (c j)
  obtain ⟨W, hW⟩ : ∃ W, W = (F.res κ j (c j)).value κ c := ⟨_, rfl⟩
  have hblocks : ∀ (p q : Fin 3 × ι), W p q = ((F.slotMatrix κ j c (c j) p.1 q.1).map
      (eval ((F.res κ j (c j)).valuePoint κ c))) p.2 q.2 := fun p q => by
    rw [hW]; rfl
  rw [← hW] at hsq ⊢
  set E := (F.edgeMap κ j c).map (eval ((F.res κ j (c j)).valuePoint κ c))
  cases hs : c j
  · rw [hs] at hblocks he
    have hcf : update c j false = c := update_eq_iff.2 ⟨hs.symm, fun _ _ => rfl⟩
    have hev : (F.evalMat κ j c false).map (eval ((F.res κ j false).valuePoint κ c)) =
        F.value κ c := by rw [he false, hcf]
    have hM : Matrix.reindex (slotSplitFalse ι) (slotSplitFalse ι) W =
        fromBlocks (F.value κ c) (fromCols 0 E) 0
          (fromBlocks (F.value κ (update c j true)) 1 0 (-F.value κ (update c j true))) := by
      refine Matrix.ext fun x y => ?_
      rcases x with x | x | x <;> rcases y with y | y | y <;>
        simp [slotSplitFalse, hblocks, slotMatrix, E, hs, ← he true, ← hev, Matrix.one_apply,
          apply_ite (MvPolynomial.eval ((F.res κ j false).valuePoint κ c))]
    refine exists_retraction_reindex (slotSplitFalse ι) ?_
    rw [hM]
    refine exists_retraction_fst (h := fromBlocks 0 0 1 0) ?_
      (by simp [fromBlocks_multiply, fromBlocks_add])
    rw [← hM, reindex_apply, submatrix_mul_equiv, hsq]
    rfl
  · rw [hs] at hblocks he
    have hct : update c j true = c := update_eq_iff.2 ⟨hs.symm, fun _ _ => rfl⟩
    have hev : (F.evalMat κ j c true).map (eval ((F.res κ j true).valuePoint κ c)) =
        F.value κ c := by rw [he true, hct]
    have hM : Matrix.reindex (slotSplitTrue ι) (slotSplitTrue ι) W =
        fromBlocks (fromBlocks (-F.value κ (update c j false)) 1 0 (F.value κ (update c j false)))
          (fromRows E 0) 0 (F.value κ c) := by
      refine Matrix.ext fun x y => ?_
      rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
        simp [slotSplitTrue, hblocks, slotMatrix, E, hs, ← he false, ← hev, Matrix.one_apply,
          apply_ite (MvPolynomial.eval ((F.res κ j true).valuePoint κ c))]
    refine exists_retraction_reindex (slotSplitTrue ι) ?_
    rw [hM]
    refine exists_retraction_snd (h := fromBlocks 0 0 1 0) ?_
      (by simp [fromBlocks_multiply, fromBlocks_add])
    rw [← hM, reindex_apply, submatrix_mul_equiv, hsq]
    rfl

/-- The resolution of the first blocks retracts onto the crossing choice. -/
theorem exists_retraction_resUpTo (hω : F.totalOmega κ = 0) (crossing : Fin m → Bool) :
    ∀ k (h : k ≤ m), (F.resUpTo κ crossing k h).totalOmega κ = 0 ∧
      ∃ (P : Matrix ((Fin k → Fin 3) × ι) ι R) (Q : Matrix ι ((Fin k → Fin 3) × ι) R),
        (F.resUpTo κ crossing k h).value κ crossing * P = P * F.value κ crossing ∧
          F.value κ crossing * Q = Q * (F.resUpTo κ crossing k h).value κ crossing ∧ Q * P = 1
  | 0, h => by
    refine ⟨hω, exists_retraction_reindex (Equiv.uniqueProd ι (Fin 0 → Fin 3)) ?_⟩
    have he : Matrix.reindex (Equiv.uniqueProd ι (Fin 0 → Fin 3)) (Equiv.uniqueProd ι (Fin 0 → Fin 3))
        ((F.resUpTo κ crossing 0 h).value κ crossing) = F.value κ crossing :=
      Matrix.ext fun x y => by simp [resUpTo, value, Matrix.reindex_apply, Family.reindex]; rfl
    rw [he]
    exact ⟨1, 1, by simp, by simp, by simp⟩
  | k + 1, h => by
    obtain ⟨hωk, P, Q, h1, h2, h3⟩ :=
      exists_retraction_resUpTo hω crossing k (Nat.le_of_succ_le h)
    obtain ⟨P', Q', g1, g2, g3⟩ := exists_retraction_res hωk ⟨k, h⟩ crossing
    refine ⟨((F.resUpTo κ crossing k _).totalOmega_res κ ⟨k, h⟩ (crossing ⟨k, h⟩)).trans hωk,
      exists_retraction_reindex (slotsEquiv k ι).symm ?_⟩
    have he : Matrix.reindex (slotsEquiv k ι).symm (slotsEquiv k ι).symm
        ((F.resUpTo κ crossing (k + 1) h).value κ crossing) =
        ((F.resUpTo κ crossing k (Nat.le_of_succ_le h)).res κ ⟨k, h⟩
          (crossing ⟨k, h⟩)).value κ crossing :=
      Matrix.ext fun x y => by simp [resUpTo, value, Family.reindex]; rfl
    rw [he]
    refine ⟨P' * P, Q * Q', ?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, g1, Matrix.mul_assoc, h1, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, g2, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', g3, Matrix.one_mul, h3]

/-- **The resolution at all blocks retracts onto the crossing choice.** -/
theorem exists_retraction_total (hω : F.totalOmega κ = 0) (crossing : Fin m → Bool) :
    ∃ (P : Matrix ((Fin m → Fin 3) × ι) ι R) (Q : Matrix ι ((Fin m → Fin 3) × ι) R),
      F.total κ crossing * P = P * F.value κ crossing ∧
        F.value κ crossing * Q = Q * F.total κ crossing ∧ Q * P = 1 := by
  rw [← F.value_resUpTo_eq_total κ crossing]
  exact (exists_retraction_resUpTo hω crossing m le_rfl).2

end Family

end Dowlin

namespace Grid.BraidGrid

attribute [local instance] MvPolynomial.invertibleTwo

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
  (o : Equiv.Perm (Fin w.length)) (S : SignAssignment (size w - n + 1))

/-- The choice of the crossings is that of the flags `crossings`. -/
theorem sgn_comp_eq_crossings :
    sgn w ∘ o = (fun t => sgn w t ^^ crossings w t) ∘ o :=
  funext fun i => (Bool.xor_false (sgn w (o i))).symm

include hn hnm

/-- **At the crossings the value of the fused family is the matrix of the gathered marks.** -/
theorem value_fusedGrid_crossings :
    ((fusedGrid w hn hnm o).family S).value ⅟2 (sgn w ∘ o) =
      weightedMatrix S (foldWeight (fusedCol w (n := n)) (fusedRow w)
        (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ)) := by
  rw [← halfWeight_fusedGrid_flags w hn hnm o (crossings w), ← sgn_comp_eq_crossings,
    Family.value, BlockGrid.map_family_mat]
  congr 2
  · exact RingHom.ext fun a => MvPolynomial.eval_C a
  · funext i
    exact MvPolynomial.eval_X _

/-- **The resolution of the fused grid at all blocks has square zero.** -/
theorem totalOmega_fusedGrid : ((fusedGrid w hn hnm o).family S).totalOmega ⅟2 = 0 := by
  rw [BlockGrid.totalOmega_family _ S (sgn w ∘ o)]
  show potential ((fusedGrid w hn hnm o).halfWeight (sgn w ∘ o)) = 0
  rw [sgn_comp_eq_crossings, halfWeight_fusedGrid_flags,
    potential_foldWeight_markWeight w (crossings w) hn hnm]

end Grid.BraidGrid
