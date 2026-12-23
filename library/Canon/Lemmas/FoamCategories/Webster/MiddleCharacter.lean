import Canon.KLR.CupCap
import Canon.Lemmas.GradedModule.SimpleQuotient
import Canon.Lemmas.KLR.CupCapExamples

/-!
# The character of the middle position

With one black strand and two red ones, the first of weight `1` and the second not `0`, the block
has a one-dimensional module that is the middle idempotent's simple quotient. This file reads it
as a character of the block, which is `1` on the middle idempotent and `0` on every other
generating diagram, and on the degrees other than `0`.

## Main definitions

* `FoamCat.Webster.middleCharacter`: the character.
-/

universe u v

open CategoryTheory

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open StendhalTriple (onePos)
open TensorProductAlgebra (idem)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {lam : Fin 2 → I → ℕ} {i : I}

variable (C Q D lam i) in
/-- What is killed in the simple module of the middle position. -/
abbrev middleKilled : Set (GradedModuleCatB.regular
    (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I))) :=
  {(1 - idem Q lam (onePos lam i 1) : TensorProductAlgebra Q lam ({i} : Multiset I))} ∪
    {z | ∃ n, ∃ y ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
        ({i} : Multiset I) n,
      z = (idem Q lam (onePos lam i 2) * y * idem Q lam (onePos lam i 1) :
        TensorProductAlgebra Q lam ({i} : Multiset I))}

variable (C Q D lam i) in
/-- The left ideal that it spans. -/
abbrev middleIdeal : Submodule (TensorProductAlgebra Q lam ({i} : Multiset I))
    (TensorProductAlgebra Q lam ({i} : Multiset I)) :=
  Submodule.span _ (middleKilled C Q D lam i :
    Set (TensorProductAlgebra Q lam ({i} : Multiset I)))

variable (h0 : lam 0 i = 1) (h1 : 1 ≤ lam 1 i)

include h0 h1 in
/-- A scalar in the ideal is zero. -/
theorem eq_zero_of_smul_one_mem {r : k}
    (h : r • (1 : TensorProductAlgebra Q lam ({i} : Multiset I)) ∈ middleIdeal C Q D lam i) :
    r = 0 := by
  by_contra hr
  refine TensorProductAlgebra.one_notMem_span Q lam i h0 h1 (Submodule.span_mono ?_
    ((inv_smul_smul₀ hr (1 : TensorProductAlgebra Q lam ({i} : Multiset I))) ▸
      Submodule.smul_of_tower_mem _ r⁻¹ h))
  rintro z (rfl | ⟨n, y, -, rfl⟩)
  exacts [Or.inl rfl, Or.inr ⟨y, rfl⟩]

include h0 h1 in
/-- Every element is a scalar modulo the ideal, and only one. -/
theorem existsUnique_sub_smul_one_mem (x : TensorProductAlgebra Q lam ({i} : Multiset I)) :
    ∃! r : k, x - r • 1 ∈ middleIdeal C Q D lam i := by
  obtain ⟨r, hr⟩ := TensorProductAlgebra.exists_sub_smul_one_mem_span Q lam i h0 (form C D)
    (symmetrizer C D) x
  refine ⟨r, hr, fun s hs =>
    sub_eq_zero.1 (eq_zero_of_smul_one_mem (C := C) (Q := Q) (D := D) h0 h1 ?_)⟩
  have h := (middleIdeal C Q D lam i).sub_mem hr hs
  simp only [Algebra.smul_def, map_sub, mul_one, sub_sub_sub_cancel_left] at h ⊢
  exact h

variable (C Q D) in
/-- The scalar of an element modulo the ideal. -/
noncomputable def middleValue (x : TensorProductAlgebra Q lam ({i} : Multiset I)) : k :=
  (existsUnique_sub_smul_one_mem (C := C) (D := D) h0 h1 x).choose

/-- It is that scalar. -/
theorem middleValue_eq_iff {x : TensorProductAlgebra Q lam ({i} : Multiset I)} {r : k} :
    middleValue C Q D h0 h1 x = r ↔ x - r • 1 ∈ middleIdeal C Q D lam i := by
  have h := (existsUnique_sub_smul_one_mem (C := C) (D := D) h0 h1 x).choose_spec
  exact ⟨fun e => e ▸ h.1, fun hr => (h.2 r hr).symm⟩

variable (C Q D) in
/-- The character of the middle position. -/
noncomputable def middleCharacter : TensorProductAlgebra Q lam ({i} : Multiset I) →ₐ[k] k where
  toFun := middleValue C Q D h0 h1
  map_one' := (middleValue_eq_iff h0 h1).2 (by simp)
  map_zero' := (middleValue_eq_iff h0 h1).2 (by simp)
  map_add' x y := (middleValue_eq_iff h0 h1).2 (by
    rw [add_smul, add_sub_add_comm]
    exact add_mem ((middleValue_eq_iff h0 h1).1 rfl) ((middleValue_eq_iff h0 h1).1 rfl))
  map_mul' x y := (middleValue_eq_iff h0 h1).2 (by
    have h := (middleIdeal C Q D lam i).add_mem
      ((middleIdeal C Q D lam i).smul_mem x ((middleValue_eq_iff h0 h1).1
        (rfl : middleValue C Q D h0 h1 y = _)))
      (Submodule.smul_of_tower_mem _ (middleValue C Q D h0 h1 y)
        ((middleValue_eq_iff h0 h1).1 (rfl : middleValue C Q D h0 h1 x = _)))
    rw [smul_eq_mul, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, sub_add_sub_cancel,
      mul_comm] at h
    exact h)
  commutes' r := (middleValue_eq_iff h0 h1).2 (by
    rw [Algebra.algebraMap_eq_smul_one (A := k), Algebra.algebraMap_eq_smul_one, smul_eq_mul,
      mul_one, sub_self]
    exact zero_mem _)

/-- It kills the ideal. -/
theorem middleCharacter_eq_zero {x : TensorProductAlgebra Q lam ({i} : Multiset I)}
    (hx : x ∈ middleIdeal C Q D lam i) : middleCharacter C Q D h0 h1 x = 0 :=
  (middleValue_eq_iff h0 h1).2 (by rwa [zero_smul, sub_zero])

/-- The middle idempotent goes to `1`. -/
theorem middleCharacter_idem_one :
    middleCharacter C Q D h0 h1 (idem Q lam (onePos lam i 1)) = 1 := by
  have h := middleCharacter_eq_zero h0 h1 (Submodule.subset_span (Or.inl rfl) :
    1 - idem Q lam (onePos lam i 1) ∈ middleIdeal C Q D lam i)
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

/-- The other idempotents go to `0`. -/
theorem middleCharacter_idem {s : StendhalTriple lam ({i} : Multiset I)}
    (hs : s ≠ onePos lam i 1) : middleCharacter C Q D h0 h1 (idem Q lam s) = 0 := by
  have h := congrArg (middleCharacter C Q D h0 h1)
    (TensorProductAlgebra.idem_mul_idem_of_ne Q lam hs)
  rwa [map_mul, map_zero, middleCharacter_idem_one, mul_one] at h

/-- The crossings of the black strand with a red one go to `0`. -/
theorem middleCharacter_upAt (p : ℕ) :
    middleCharacter C Q D h0 h1
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.upAt Q lam i p)) = 0 ∧
      middleCharacter C Q D h0 h1
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.downAt Q lam i p)) = 0 := by
  by_cases hp : p < 2
  · obtain ⟨q, hq, hne⟩ : ∃ q, (q = p ∨ q = p + 1) ∧ onePos lam i q ≠ onePos lam i 1 := by
      by_cases h : p = 1
      · exact ⟨2, Or.inr (by omega), fun e => absurd
          (StendhalTriple.onePos_injective le_rfl (by omega) e) (by omega)⟩
      · exact ⟨p, Or.inl rfl, fun e => h (StendhalTriple.onePos_injective (by omega) (by omega) e)⟩
    have h := middleCharacter_idem (C := C) (Q := Q) (D := D) h0 h1 hne
    constructor
    · rcases hq with rfl | rfl
      · rw [← StendhalAlgebra.idemAt_mul_upAt, map_mul, map_mul]
        exact mul_eq_zero_of_left h _
      · rw [← StendhalAlgebra.upAt_mul_idemAt, map_mul, map_mul]
        exact mul_eq_zero_of_right _ h
    · rcases hq with rfl | rfl
      · rw [← StendhalAlgebra.downAt_mul_idemAt, map_mul, map_mul]
        exact mul_eq_zero_of_right _ h
      · rw [← StendhalAlgebra.idemAt_mul_downAt, map_mul, map_mul]
        exact mul_eq_zero_of_left h _
  · simp [StendhalAlgebra.upAt, StendhalAlgebra.downAt, hp]

/-- The generating diagrams other than idempotents go to `0`. -/
theorem middleCharacter_gen (h2 : lam 1 i = 1) :
    (∀ (b : Fin (Multiset.card ({i} : Multiset I))) (s : StendhalTriple lam ({i} : Multiset I)),
      middleCharacter C Q D h0 h1
        (TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam b s)) = 0) ∧
    ∀ {m : Fin 2} {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step m t),
      middleCharacter C Q D h0 h1
          (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h)) = 0 ∧
        middleCharacter C Q D h0 h1
          (TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)) = 0 := by
  refine ⟨fun b s => ?_, fun {m s t} h => ?_⟩
  · rw [StendhalAlgebra.dot_eq_dotAt]
    by_cases hs : s.pos = 1
    · rw [hs]
      have h := StendhalAlgebra.upAt_mul_downAt Q lam i (p := 1) Nat.one_lt_two
      rw [show lam ⟨1, Nat.one_lt_two⟩ i = 1 from h2, pow_one,
        StendhalAlgebra.dotAt_mul_idemAt] at h
      rw [← h, map_mul, map_mul, (middleCharacter_upAt h0 h1 1).1, zero_mul]
    · rw [← StendhalAlgebra.idemAt_mul_dotAt, map_mul, map_mul]
      refine mul_eq_zero_of_left (middleCharacter_idem h0 h1 fun e => hs ?_) _
      exact StendhalTriple.onePos_injective s.pos_le (by omega) e
  · rw [StendhalAlgebra.up_eq_upAt, StendhalAlgebra.down_eq_downAt]
    exact middleCharacter_upAt h0 h1 m

include h0 h1 in
/-- It is zero in the degrees other than `0`. -/
theorem middleCharacter_of_mem_grading {n : ℤ} (hn : n ≠ 0)
    {x : TensorProductAlgebra Q lam ({i} : Multiset I)}
    (hx : x ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I)
      n) :
    middleCharacter C Q D h0 h1 x = 0 := by
  let M := GradedModuleCatB.regular
    (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ({i} : Multiset I))
  have hid : ∀ s, idem Q lam s ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
      ({i} : Multiset I) 0 := fun s =>
    Submodule.mem_map_of_mem (StendhalAlgebra.idem_mem_grading Q lam _ _ s)
  have hK : M.IsHomogeneous (middleIdeal C Q D lam i) := GradedModuleCatB.isHomogeneous_span (by
    rintro z (rfl | ⟨m, y, hy, rfl⟩)
    · exact ⟨0, Submodule.sub_mem _ (TensorProductAlgebra.one_mem_grading Q _ _ _) (hid _)⟩
    · exact ⟨0 + m + 0, TensorProductAlgebra.mul_mem_grading Q _ _ _
        (TensorProductAlgebra.mul_mem_grading Q _ _ _ (hid _) hy) (hid _)⟩)
  let r := middleValue C Q D h0 h1 x
  let x' : M.carrier := x
  let z : M.carrier := (x - r • 1 : TensorProductAlgebra Q lam ({i} : Multiset I))
  let u : M.carrier := (r • 1 : TensorProductAlgebra Q lam ({i} : Multiset I))
  have h : GradedModule.component M.isInternal 0 z ∈
      (middleIdeal C Q D lam i : Set (TensorProductAlgebra Q lam ({i} : Multiset I))) :=
    (GradedModuleCatB.isHomogeneous_iff_component_mem (M := M) _).1 hK 0 z
      ((middleValue_eq_iff (C := C) (D := D) h0 h1).1 rfl)
  have e : GradedModule.component M.isInternal 0 z = -u := by
    show GradedModule.component M.isInternal 0 (x' - u) = -u
    rw [map_sub, GradedModule.component_of_mem_ne M.isInternal hx hn,
      GradedModule.component_of_mem M.isInternal (x := u) (Submodule.smul_mem _ _
        (TensorProductAlgebra.one_mem_grading Q _ _ _)), zero_sub]
  rw [e] at h
  exact eq_zero_of_smul_one_mem h0 h1 (neg_mem_iff.1 h)

end FoamCat.Webster
