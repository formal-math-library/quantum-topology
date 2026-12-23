import Canon.Algebra.Module.GradedModule.GradedCommutative
import Canon.Lemmas.FoundationalLemmas.Hochschild.BaseChange
import Canon.Lemmas.GradedModule.Concentrated
import Canon.RingTheory.Hochschild.Homology
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Scalars without signs

Over `ℤ` there are no scalar relations.  Over a commutative ring, flatness by equations is
flatness, and the sign rule for the scalars is graded commutativity.  Without gradings the
Hochschild homology in degree one is that of the standard complex of the algebra.
-/

universe u v

open Algebra Algebra.GradedHochschildHomology GradedModule

noncomputable section

namespace FoundationalLemmas.HochschildBaseChange

section Int

variable {A M : Type v} [Ring A] [AddCommGroup M]

/-- Over `ℤ` the canonical map is the identity. -/
theorem toBase_int (p : ℕ) (x : chains ℤ A M p) : toBase ℤ p x = x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    induction x using chains_induction with
    | zero => simp
    | tmul x a => rw [toBase_tmul, ih]
    | add z w hz hw => rw [map_add, hz, hw]

variable [Module Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR ℤ] [AddSubgroupClass σR ℤ]
  [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [DirectSum.Decomposition 𝓡] (𝒜 : ℤ → σA) [DirectSum.Decomposition 𝒜]
  (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]

/-- Over `ℤ` there are no scalar relations. -/
theorem scalarRelations_int (p : ℕ) : scalarRelations 𝒜 ℳ 𝓡 p = ⊥ := by
  rw [scalarRelations_eq_ker 𝓡 𝒜 ℳ p]
  exact (AddMonoidHom.ker_eq_bot_iff _).2 fun x y h => by rwa [toBase_int, toBase_int] at h

variable [Module A M]

/-- Over `ℤ`, with nothing of odd degree in the algebra, the boundary with the Koszul sign is the
boundary without signs. -/
theorem koszulBoundary_int (hev : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0) (p : ℕ)
    (y : chains ℤ A M (p + 1)) : koszulBoundary 𝒜 ℳ p y = boundary ℤ A M p y := by
  have h := toBase_koszulBoundary (R := ℤ) (ℳ := ℳ) hev p y
  rwa [toBase_int, toBase_int] at h

/-- Over `ℤ`, with nothing of odd degree in the algebra, the cycles are those of the complex
without signs. -/
theorem koszulCycles_int (hev : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0) (p : ℕ) (q : ℤ) :
    koszulCycles 𝒜 ℳ 𝓡 p q = cycles ℤ 𝒜 ℳ p q := by
  rw [← map_koszulCycles (R := ℤ) (𝓡 := 𝓡) hev p q]
  ext y
  exact ⟨fun h => ⟨y, h, toBase_int p y⟩, fun ⟨z, hz, h⟩ => by rwa [← h, toBase_int]⟩

end Int

/-- Over a commutative ring, flatness by equations is flatness. -/
theorem isFlatByEquations_iff_flat (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] : IsFlatByEquations R A ↔ Module.Flat R A :=
  Module.Flat.iff_forall_isTrivialRelation.symm

/-- The sign rule for the scalars is graded commutativity of the graded ring. -/
theorem negOnePow_commute_iff_isGradedCommutative {R σR : Type*} [Ring R] [SetLike σR R]
    [AddSubgroupClass σR R] (𝓡 : ℤ → σR) [SetLike.GradedMul 𝓡] :
    (∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r)) ↔
      letI := SetLike.gnonUnitalRing 𝓡
      DirectSum.IsGradedCommutative (fun i => 𝓡 i) :=
  (DirectSum.isGradedCommutative_iff_internal 𝓡).symm

section Ungraded

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M]

/-- Without gradings every chain has internal degree zero. -/
theorem degree_trivialGrading_zero (p : ℕ) :
    degree R (trivialGrading A) (concentratedAt M (0 : ℤ)) p 0 = ⊤ := by
  induction p with
  | zero => exact eq_top_iff.2 fun m _ => mem_concentratedAt_self 0 (show M from m)
  | succ p ih =>
    refine eq_top_iff.2 fun z hz => ?_
    clear hz
    induction z using chains_induction with
    | zero => exact zero_mem _
    | tmul x a =>
      exact tmul_mem_degree_of_eq (add_zero 0) (ih.ge (AddSubgroup.mem_top x))
        (mem_trivialGrading_zero a)
    | add z w hz hw => exact add_mem hz hw

omit [Algebra R A] in
/-- With trivial gradings only zero has odd degree. -/
theorem fact_odd_trivialGrading :
    Fact (∀ i : ℤ, Odd i →
      (∀ r ∈ trivialGrading R i, r = 0) ∧ ∀ a ∈ trivialGrading A i, a = 0) :=
  ⟨fun i hi =>
    have h0 : i ≠ 0 := by rintro rfl; simp at hi
    ⟨fun _ hr => (mem_trivialGrading_of_ne h0).1 hr,
      fun _ ha => (mem_trivialGrading_of_ne h0).1 ha⟩⟩

end Ungraded

section StandardH1

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- The boundary of degree one of the standard complex of an algebra. -/
theorem hochschildBoundaryOne_eq : Algebra.hochschildBoundaryOne R A = boundary R A A 0 := by
  refine _root_.TensorProduct.ext' fun m a => ?_
  refine Eq.trans ?_ (boundary_zero_tmul (R := R) (M := A) m a).symm
  simp [Algebra.hochschildBoundaryOne]

/-- The boundary of degree two of the standard complex of an algebra. -/
theorem hochschildBoundaryTwo_eq : Algebra.hochschildBoundaryTwo R A = boundary R A A 1 := by
  refine _root_.TensorProduct.ext_threefold fun m a b => ?_
  refine Eq.trans ?_ (boundary_one_tmul (R := R) (M := A) m a b).symm
  simp [Algebra.hochschildBoundaryTwo]
  rfl

/-- The cycles of degree one without gradings are the standard cycles. -/
theorem mem_cycles_trivialGrading_iff (z : chains R A A 1) :
    z ∈ cycles R (trivialGrading A) (trivialGrading A) 1 0 ↔ boundary R A A 0 z = 0 :=
  ⟨fun h => h.2, fun h => ⟨(degree_trivialGrading_zero (R := R) (A := A) (M := A) 1).ge
    (AddSubgroup.mem_top z), h⟩⟩

/-- The boundaries of degree one without gradings are the standard boundaries. -/
theorem mem_boundaries_trivialGrading_iff (z : chains R A A 1) :
    z ∈ boundaries R (trivialGrading A) (trivialGrading A) 1 0 ↔
      ∃ w, boundary R A A 1 w = z :=
  ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ =>
    ⟨w, (degree_trivialGrading_zero (R := R) (A := A) (M := A) 2).ge (AddSubgroup.mem_top w), h⟩⟩

/-- The ungraded cycles of degree one are the standard ones. -/
def cyclesOneEquiv : cycles R (trivialGrading A) (trivialGrading A) 1 0 ≃+
    LinearMap.ker (Algebra.hochschildBoundaryOne R A) where
  toFun z := ⟨z.1, LinearMap.mem_ker.2
    ((LinearMap.congr_fun (hochschildBoundaryOne_eq R A) z.1).trans
      ((mem_cycles_trivialGrading_iff R A z.1).1 z.2))⟩
  invFun z := ⟨z.1, (mem_cycles_trivialGrading_iff R A z.1).2
    ((LinearMap.congr_fun (hochschildBoundaryOne_eq R A) z.1).symm.trans (LinearMap.mem_ker.1 z.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable [Module.Flat R A] [SetLike.GradedSMul (trivialGrading R) (trivialGrading A)]
  [SetLike.GradedSMul (opGrading (trivialGrading A)) (trivialGrading A)]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ trivialGrading R i → s ∈ trivialGrading R j →
    r * s = Int.negOnePow (i * j) • (s * r))
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ trivialGrading R i → a ∈ trivialGrading A j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : A⦄, r ∈ trivialGrading R i → m ∈ trivialGrading A j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
  (hflat : IsFlatByEquations R A)

/-- Without gradings `HH_{1,0}(A)` is the first homology of the standard complex of `A`. -/
def standardHochschildH1Equiv :
    GradedHochschildHomology (trivialGrading R) (trivialGrading A) (trivialGrading A)
      hR hA hM hflat 1 0 ≃+ Algebra.standardHochschildH1 R A :=
  haveI := fact_odd_trivialGrading (R := R) (A := A)
  (evenEquiv (trivialGrading R) (trivialGrading A) (trivialGrading A) hR hA hM hflat 1 0).trans
    (QuotientAddGroup.congr _
      ((LinearMap.range (Algebra.hochschildBoundaryTwo R A)).comap
        (LinearMap.ker (Algebra.hochschildBoundaryOne R A)).subtype).toAddSubgroup
      (cyclesOneEquiv R A) (by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨v, hv⟩ := (mem_boundaries_trivialGrading_iff R A w.1).1 hw
          exact ⟨v, (LinearMap.congr_fun (hochschildBoundaryTwo_eq R A) v).trans hv⟩
        · rintro ⟨v, hv⟩
          refine ⟨(cyclesOneEquiv R A).symm z, (mem_boundaries_trivialGrading_iff R A z.1).2
            ⟨v, (LinearMap.congr_fun (hochschildBoundaryTwo_eq R A) v).symm.trans hv⟩, rfl⟩))

end StandardH1

end FoundationalLemmas.HochschildBaseChange
