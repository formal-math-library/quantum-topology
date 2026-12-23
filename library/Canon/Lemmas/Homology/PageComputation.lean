import Canon.Homology.SpectralSequence
import Canon.Lemmas.Algebra.DirectSumSingle
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Computing terms of the spectral sequence of a filtered complex

Criteria that identify a term `E_r^p`, a limit term or a subquotient of a module with zero or
with the ground field: a term vanishes where the filtration does not jump, and a subquotient
whose cycles lie on a line is zero or one-dimensional. They are used to compute small examples
by hand.
-/

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A quotient `Z / (B ∩ Z)` is trivial when every element of `Z` lies in `B`. -/
theorem subsingleton_quotient_submoduleOf {Z B : Submodule K V} (h : ∀ y ∈ Z, y ∈ B) :
    Subsingleton (↥Z ⧸ B.submoduleOf Z) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h y y.2)

/-- If a quotient `Z / (B ∩ Z)` is trivial, every element of `Z` lies in `B`. -/
theorem mem_of_subsingleton_quotient_submoduleOf {Z B : Submodule K V}
    (h : Subsingleton (↥Z ⧸ B.submoduleOf Z)) {y : V} (hy : y ∈ Z) : y ∈ B := by
  have h0 : (Submodule.Quotient.mk (⟨y, hy⟩ : ↥Z) : ↥Z ⧸ B.submoduleOf Z) = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (B.submoduleOf Z)).mp h0

/-- A quotient `Z / (B ∩ Z)` is one-dimensional when `Z` consists of the multiples of a nonzero
vector `v` of `Z` and `B` meets `Z` only in zero. -/
theorem nonempty_quotient_submoduleOf_equiv_of_line {Z B : Submodule K V} (v : V) (hv : v ∈ Z)
    (hv0 : v ≠ 0) (hZ : ∀ y ∈ Z, ∃ c : K, y = c • v) (hB : ∀ y ∈ B, y ∈ Z → y = 0) :
    Nonempty ((↥Z ⧸ B.submoduleOf Z) ≃ₗ[K] K) := by
  let f : K →ₗ[K] (↥Z ⧸ B.submoduleOf Z) :=
    (Submodule.mkQ _).comp (LinearMap.toSpanSingleton K ↥Z ⟨v, hv⟩)
  have hf : ∀ c : K, f c = Submodule.Quotient.mk (c • (⟨v, hv⟩ : ↥Z)) := fun c => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [hf, Submodule.Quotient.mk_eq_zero] at hc
    have h0 : c • v = 0 := hB _ hc (Z.smul_mem c hv)
    rcases smul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hv0
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, hc⟩ := hZ y y.2
    refine ⟨c, ?_⟩
    rw [hf]
    congr 1
    exact Subtype.ext hc.symm
  exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end Submodule

namespace FilteredComplex

variable {R : Type*} [Ring R]
variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- Membership in `Z_r^p`. -/
theorem mem_cycles {d : B →ₗ[R] C} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C} {r p : ℤ}
    {z : B} : z ∈ cycles d FB FC r p ↔ z ∈ FB p ∧ d z ∈ FC (p + r) :=
  Iff.rfl

/-- Membership in the submodule by which `Z_r^p` is divided: a sum of an element of filtration
degree `p + 1` whose image has filtration degree `p + r`, and of the image of an element of
filtration degree `p - r + 1` whose image has filtration degree `p`. -/
theorem mem_boundaries {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {FA : ℤ → Submodule R A}
    {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C} {r p : ℤ} {y : B} :
    y ∈ boundaries dIn dOut FA FB FC r p ↔
      ∃ a b, a ∈ FB (p + 1) ∧ dOut a ∈ FC (p + r) ∧ b ∈ FA (p - r + 1) ∧ dIn b ∈ FB p ∧
        y = a + dIn b := by
  have e1 : p + 1 + (r - 1) = p + r := by ring
  have e2 : p - r + 1 + (r - 1) = p := eq_sub_iff_add_eq.1 (sub_add _ _ _)
  constructor
  · intro h
    obtain ⟨a, ha, c, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    have ha' := mem_cycles.mp ha
    have hb' := mem_cycles.mp hb
    rw [e1] at ha'
    rw [e2] at hb'
    exact ⟨a, b, ha'.1, ha'.2, hb'.1, hb'.2, rfl⟩
  · rintro ⟨a, b, h1, h2, h3, h4, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left (mem_cycles.mpr ⟨h1, ?_⟩))
      (Submodule.mem_sup_right ⟨b, mem_cycles.mpr ⟨h3, ?_⟩, rfl⟩)
    · rw [e1]
      exact h2
    · rw [e2]
      exact h4

/-- The term `E_r^p` vanishes when the filtration of the middle module does not jump at `p`. -/
theorem subsingleton_page_of_eq_succ (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ)
    (h : FB p = FB (p + 1)) : Subsingleton (page dIn dOut FA FB FC r p) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  change (y : B) ∈ boundaries dIn dOut FA FB FC r p
  refine Submodule.mem_sup_left ?_
  have hy := y.2
  change (y : B) ∈ FB p ⊓ (FC (p + r)).comap dOut at hy
  change (y : B) ∈ FB (p + 1) ⊓ (FC (p + 1 + (r - 1))).comap dOut
  rw [show p + 1 + (r - 1) = p + r by ring, ← h]
  exact hy

/-- The term `E_r^p` vanishes when the filtration of the middle module is zero at `p`. -/
theorem subsingleton_page_of_eq_bot (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ)
    (h : FB p = ⊥) : Subsingleton (page dIn dOut FA FB FC r p) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hy : (y : B) ∈ FB p := y.2.1
  rw [h, Submodule.mem_bot] at hy
  have : y = 0 := Subtype.ext hy
  rw [this, Submodule.Quotient.mk_zero]

/-- The limit term `E_∞^p` vanishes when the step `p` of the filtration of the middle module is
contained in the next one. -/
theorem subsingleton_pageInfty_of_le_succ (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ)
    (h : FB p ≤ FB (p + 1)) : Subsingleton (pageInfty dIn dOut FA FB FC p) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right
    (sup_le (inf_le_left.trans h) le_rfl ((Submodule.mem_iInf _).mp y.2 0)))

/-- The limit term `E_∞^p` vanishes when the filtration of the middle module does not jump
at `p`. -/
theorem subsingleton_pageInfty_of_eq_succ (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ)
    (h : FB p = FB (p + 1)) : Subsingleton (pageInfty dIn dOut FA FB FC p) :=
  subsingleton_pageInfty_of_le_succ dIn dOut FA FB FC p h.le

/-- The limit term `E_∞^p` vanishes when the filtration of the middle module is zero at `p`. -/
theorem subsingleton_pageInfty_of_eq_bot (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ)
    (h : FB p = ⊥) : Subsingleton (pageInfty dIn dOut FA FB FC p) :=
  subsingleton_pageInfty_of_le_succ dIn dOut FA FB FC p (h.le.trans bot_le)

end FilteredComplex

namespace DirectSum

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

omit [DecidableEq ι] in
/-- A direct sum of trivial modules is trivial. -/
theorem subsingleton_of_forall (h : ∀ i, Subsingleton (M i)) : Subsingleton (DirectSum ι M) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  refine DFinsupp.ext fun i => ?_
  have := h i
  exact Subsingleton.elim _ _

/-- The summands of a trivial direct sum are trivial. -/
theorem subsingleton_of_subsingleton_directSum (h : Subsingleton (DirectSum ι M)) (i : ι) :
    Subsingleton (M i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h0 : DirectSum.of M i x = 0 := Subsingleton.elim _ _
  have h1 := congrArg (fun f : DirectSum ι M => f i) h0
  simpa using h1

end DirectSum
