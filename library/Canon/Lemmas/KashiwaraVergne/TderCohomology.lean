import Canon.Lemmas.KashiwaraVergne.CocycleWords
import Canon.Lemmas.KashiwaraVergne.LowDegree
import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Lemmas.KashiwaraVergne.TupleDegree

/-!
# Cocycles of tangential derivations in three variables are coboundaries

The second half of the theorem of Alekseev and Torossian on the cohomology of the tangential
derivations (Theorem 3.1 of their paper): a tuple `φ` in `KV.tder K 3` that is homogeneous of
degree `m ≥ 2` and has `d φ = 0` is `d v` for a tuple `v` in `KV.tder K 2` that is homogeneous
of degree `m`, provided that `π φ = 0` when `m = 2` (`KV.exists_dTwo_eq`). On the way:
`KV.dThree_dTwo` (the differentials compose to zero) and `KV.piTwo_dTwo` (the functional `π`
vanishes on the coboundaries of tuples of Lie series).

Write `φ = (a, b, c)`, three Lie series in `x`, `y`, `z`. The four members of `d φ = 0` are
identities between series in four variables, and any four series without constant term may be
substituted for these (`KV.dThree_apply_zero` to `KV.dThree_apply_three`, and the four private
lemmas `cocycle_zero` to `cocycle_three`).

* Put `v = (a(x, -x, x + y), -c(x + y, -y, y))`. The first identity at `(x, -x, x + y, z)`
  shows that the member `0` of `φ - d v` is `k(x + y, z)` with
  `k = a(0, x, y) + a(x, -x, x + y)`; the first identity for the cocycle `φ - d v` at
  `(x, 0, 0, y)` then reads `k(x, y) = k(x, 0)`, and a Lie series of degree at least two in one
  variable vanishes, so `k = 0`. In the same way the member `2` of `φ - d v` vanishes.
* Let `ψ = (0, b, 0)` be a cocycle and `h = b(x, 0, y)`. The second identity at `(x, 0, y, z)`
  reads `b = h(x, y + z) - h(x, y)` and the third one at `(x, y, 0, z)` reads
  `b = h(x + y, z) - h(y, z)`, so `h(y, z) - h(x + y, z) + h(x, y + z) - h(x, y) = 0`. In
  degree `m ≥ 3` this gives `h = 0` (`KV.eq_zero_of_delta_eq_zero`). In degree two, `π ψ` is the
  coefficient of the word `z x` in `b`, which is the coefficient of `y x` in `h`, and a Lie
  series of degree two in two variables is a multiple of the commutator. So `h = 0` and `b = 0`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X Y Z : Type*}

/-! ### Substitution of linear forms -/

variable (K X) in
/-- The Lie series that are homogeneous of degree one: among them the variables, their sums and
their opposites. These are the series substituted for the variables in this file. -/
noncomputable def Ass.linForms : Submodule K (Ass K X) :=
  (lie K X).toSubmodule ⊓ homPart K X 1

/-- The variables are linear forms. -/
theorem Ass.gen_mem_linForms (x : X) : (gen x : Ass K X) ∈ linForms K X :=
  ⟨gen_mem_lie x, gen_mem_homPart x⟩

/-- A linear form has no constant term. -/
theorem Ass.coeff_nil_of_mem_linForms {t : Ass K X} (ht : t ∈ linForms K X) : coeff [] t = 0 :=
  coeff_nil_of_mem_lie ht.1

/-- A variable has no constant term. -/
private theorem Ass.coeff_nil_gen (x : X) : coeff [] (gen x : Ass K X) = 0 :=
  coeff_nil_of_mem_lie (gen_mem_lie x)

/-- The composite of two substitutions, the inner one by linear forms, is the substitution of
the images of these linear forms. -/
theorem Ass.subst_subst_of_mem_linForms {b : X → Ass K Y} (hb : ∀ x, b x ∈ linForms K Y)
    (c : Y → Ass K Z) {d : X → Ass K Z} (hd : ∀ x, subst c (b x) = d x) (f : Ass K X) :
    subst c (subst b f) = subst d f := by
  rw [subst_subst b c fun x => coeff_nil_of_mem_linForms (hb x)]
  exact congrArg (fun e => subst e f) (funext hd)

/-- Substituting linear forms in a Lie series gives a Lie series. -/
theorem Ass.subst_mem_lie_of_mem_linForms {b : X → Ass K Y} (hb : ∀ x, b x ∈ linForms K Y)
    {f : Ass K X} (hf : f ∈ lie K X) : subst b f ∈ lie K Y :=
  subst_mem_lie (fun x => (hb x).1) hf

/-- Substituting linear forms in a homogeneous series gives a homogeneous series of the same
degree. -/
theorem Ass.subst_mem_homPart_of_mem_linForms {b : X → Ass K Y}
    (hb : ∀ x, b x ∈ linForms K Y) {d : ℕ} {f : Ass K X} (hf : f ∈ homPart K X d) :
    subst b f ∈ homPart K Y d :=
  subst_mem_homPart (fun x => (hb x).2) hf

/-- Substituting the three variables for themselves changes nothing. -/
private theorem Ass.subst_vec_gen_three (f : Ass K (Fin 3)) :
    subst ![gen 0, gen 1, gen 2] f = f := by
  have h : (![gen 0, gen 1, gen 2] : Fin 3 → Ass K (Fin 3)) = gen := by
    funext i
    fin_cases i <;> rfl
  rw [h, subst_gen_self]

/-- Substituting the two variables for themselves changes nothing. -/
private theorem Ass.subst_vec_gen_two (f : Ass K (Fin 2)) : subst ![gen 0, gen 1] f = f := by
  have h : (![gen 0, gen 1] : Fin 2 → Ass K (Fin 2)) = gen := by
    funext i
    fin_cases i <;> rfl
  rw [h, subst_gen_self]

section
variable {s₀ s₁ s₂ s₃ : Ass K Y} (h₀ : coeff [] s₀ = 0) (h₁ : coeff [] s₁ = 0)
  (h₂ : coeff [] s₂ = 0) (h₃ : coeff [] s₃ = 0) (f : Ass K (Fin 3))
include h₀ h₁ h₂ h₃

/-- Four series substituted in `f(x₁, x₂, x₃)`. -/
private theorem Ass.subst_coface_one :
    subst ![s₀, s₁, s₂, s₃] (subst ![gen 1, gen 2, gen 3] f) = subst ![s₁, s₂, s₃] f := by
  have hs : ∀ i, coeff [] (![s₀, s₁, s₂, s₃] i) = 0 := by
    simp [Fin.forall_fin_succ, h₀, h₁, h₂, h₃]
  refine subst_subst_of_mem_linForms (by simp [Fin.forall_fin_succ, gen_mem_linForms]) _
    (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Four series substituted in `f(x₀ + x₁, x₂, x₃)`. -/
private theorem Ass.subst_coface_two :
    subst ![s₀, s₁, s₂, s₃] (subst ![gen 0 + gen 1, gen 2, gen 3] f) =
      subst ![s₀ + s₁, s₂, s₃] f := by
  have hs : ∀ i, coeff [] (![s₀, s₁, s₂, s₃] i) = 0 := by
    simp [Fin.forall_fin_succ, h₀, h₁, h₂, h₃]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Four series substituted in `f(x₀, x₁ + x₂, x₃)`. -/
private theorem Ass.subst_coface_three :
    subst ![s₀, s₁, s₂, s₃] (subst ![gen 0, gen 1 + gen 2, gen 3] f) =
      subst ![s₀, s₁ + s₂, s₃] f := by
  have hs : ∀ i, coeff [] (![s₀, s₁, s₂, s₃] i) = 0 := by
    simp [Fin.forall_fin_succ, h₀, h₁, h₂, h₃]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Four series substituted in `f(x₀, x₁, x₂ + x₃)`. -/
private theorem Ass.subst_coface_four :
    subst ![s₀, s₁, s₂, s₃] (subst ![gen 0, gen 1, gen 2 + gen 3] f) =
      subst ![s₀, s₁, s₂ + s₃] f := by
  have hs : ∀ i, coeff [] (![s₀, s₁, s₂, s₃] i) = 0 := by
    simp [Fin.forall_fin_succ, h₀, h₁, h₂, h₃]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Four series substituted in `f(x₀, x₁, x₂)`. -/
private theorem Ass.subst_coface_five :
    subst ![s₀, s₁, s₂, s₃] (subst ![gen 0, gen 1, gen 2] f) = subst ![s₀, s₁, s₂] f := by
  have hs : ∀ i, coeff [] (![s₀, s₁, s₂, s₃] i) = 0 := by
    simp [Fin.forall_fin_succ, h₀, h₁, h₂, h₃]
  refine subst_subst_of_mem_linForms (by simp [Fin.forall_fin_succ, gen_mem_linForms]) _
    (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

end

section
variable {t₀ t₁ t₂ : Ass K Y} (h₀ : coeff [] t₀ = 0) (h₁ : coeff [] t₁ = 0)
  (h₂ : coeff [] t₂ = 0) (f : Ass K (Fin 2))
include h₀ h₁ h₂

/-- Three series substituted in `f(x + y, z)`. -/
private theorem Ass.subst_add_left :
    subst ![t₀, t₁, t₂] (subst ![gen 0 + gen 1, gen 2] f) = subst ![t₀ + t₁, t₂] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁, t₂] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁, h₂]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Three series substituted in `f(x, y + z)`. -/
private theorem Ass.subst_add_right :
    subst ![t₀, t₁, t₂] (subst ![gen 0, gen 1 + gen 2] f) = subst ![t₀, t₁ + t₂] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁, t₂] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁, h₂]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

end

section
variable {t₀ t₁ : Ass K Y} (h₀ : coeff [] t₀ = 0) (h₁ : coeff [] t₁ = 0) (f : Ass K (Fin 3))
include h₀ h₁

/-- Two series substituted in `f(x, -x, x + y)`. -/
private theorem Ass.subst_pair_one :
    subst ![t₀, t₁] (subst ![gen 0, -gen 0, gen 0 + gen 1] f) = subst ![t₀, -t₀, t₀ + t₁] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Two series substituted in `f(x + y, -y, y)`. -/
private theorem Ass.subst_pair_two :
    subst ![t₀, t₁] (subst ![gen 0 + gen 1, -gen 1, gen 1] f) = subst ![t₀ + t₁, -t₁, t₁] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁]
  refine subst_subst_of_mem_linForms
    (by simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]) _ (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Two series substituted in `f(0, x, y)`. -/
private theorem Ass.subst_pair_three :
    subst ![t₀, t₁] (subst ![0, gen 0, gen 1] f) = subst ![0, t₀, t₁] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁]
  refine subst_subst_of_mem_linForms (by simp [Fin.forall_fin_succ, gen_mem_linForms]) _
    (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Two series substituted in `f(x, y, 0)`. -/
private theorem Ass.subst_pair_four :
    subst ![t₀, t₁] (subst ![gen 0, gen 1, 0] f) = subst ![t₀, t₁, 0] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁]
  refine subst_subst_of_mem_linForms (by simp [Fin.forall_fin_succ, gen_mem_linForms]) _
    (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

/-- Two series substituted in `f(x, 0, y)`. -/
private theorem Ass.subst_pair_five :
    subst ![t₀, t₁] (subst ![gen 0, 0, gen 1] f) = subst ![t₀, 0, t₁] f := by
  have hs : ∀ i, coeff [] (![t₀, t₁] i) = 0 := by simp [Fin.forall_fin_succ, h₀, h₁]
  refine subst_subst_of_mem_linForms (by simp [Fin.forall_fin_succ, gen_mem_linForms]) _
    (fun i => ?_) f
  fin_cases i <;> simp [subst_gen_of_coeff_nil (hs _)]

end

/-! ### The differential from three to four strands, member by member -/

/-- The substitution `(x₀, x₁, x₂) ↦ (x₁, x₂, x₃)`. -/
private theorem strandSum_dThree_one :
    strandSum K (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) =
      ![gen 1, gen 2, gen 3] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]

/-- The substitution `(x₀, x₁, x₂) ↦ (x₀ + x₁, x₂, x₃)`. -/
private theorem strandSum_dThree_two :
    strandSum K (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) =
      ![gen 0 + gen 1, gen 2, gen 3] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]

/-- The substitution `(x₀, x₁, x₂) ↦ (x₀, x₁ + x₂, x₃)`. -/
private theorem strandSum_dThree_three :
    strandSum K (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) =
      ![gen 0, gen 1 + gen 2, gen 3] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]

/-- The substitution `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂ + x₃)`. -/
private theorem strandSum_dThree_four :
    strandSum K (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) =
      ![gen 0, gen 1, gen 2 + gen 3] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]

/-- The substitution `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂)` into four variables. -/
private theorem strandSum_dThree_five :
    strandSum K (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) =
      ![gen 0, gen 1, gen 2] := by
  funext l
  fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]

/-- The member `0` of `d φ` for a tuple `φ = (a, b, c)` in three variables:
`-a(x₀ + x₁, x₂, x₃) + a(x₀, x₁ + x₂, x₃) - a(x₀, x₁, x₂ + x₃) + a(x₀, x₁, x₂)`. -/
theorem dThree_apply_zero (φ : Fin 3 → Ass K (Fin 3)) :
    dThree φ 0 = -subst ![gen 0 + gen 1, gen 2, gen 3] (φ 0) +
      subst ![gen 0, gen 1 + gen 2, gen 3] (φ 0) - subst ![gen 0, gen 1, gen 2 + gen 3] (φ 0) +
      subst ![gen 0, gen 1, gen 2] (φ 0) := by
  rw [dThree_apply]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [ins_apply_of_eq_none (s := ![none, some 0, some 1, some 2]) φ (i := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 0, some 1, some 2]) φ (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 1, some 2]) φ (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, some 2]) φ (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, none]) φ (i := 0) (l := 0) rfl,
    strandSum_dThree_two, strandSum_dThree_three, strandSum_dThree_four, strandSum_dThree_five,
    zero_sub]

/-- The member `1` of `d φ` for a tuple `φ = (a, b, c)` in three variables:
`a(x₁, x₂, x₃) - a(x₀ + x₁, x₂, x₃) + b(x₀, x₁ + x₂, x₃) - b(x₀, x₁, x₂ + x₃) +
b(x₀, x₁, x₂)`. -/
theorem dThree_apply_one (φ : Fin 3 → Ass K (Fin 3)) :
    dThree φ 1 = subst ![gen 1, gen 2, gen 3] (φ 0) - subst ![gen 0 + gen 1, gen 2, gen 3] (φ 0) +
      subst ![gen 0, gen 1 + gen 2, gen 3] (φ 1) - subst ![gen 0, gen 1, gen 2 + gen 3] (φ 1) +
      subst ![gen 0, gen 1, gen 2] (φ 1) := by
  rw [dThree_apply]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [ins_apply_of_eq_some (s := ![none, some 0, some 1, some 2]) φ (i := 1) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 0, some 1, some 2]) φ (i := 1) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 1, some 2]) φ (i := 1) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, some 2]) φ (i := 1) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, none]) φ (i := 1) (l := 1) rfl,
    strandSum_dThree_one, strandSum_dThree_two, strandSum_dThree_three, strandSum_dThree_four,
    strandSum_dThree_five]

/-- The member `2` of `d φ` for a tuple `φ = (a, b, c)` in three variables:
`b(x₁, x₂, x₃) - b(x₀ + x₁, x₂, x₃) + b(x₀, x₁ + x₂, x₃) - c(x₀, x₁, x₂ + x₃) +
c(x₀, x₁, x₂)`. -/
theorem dThree_apply_two (φ : Fin 3 → Ass K (Fin 3)) :
    dThree φ 2 = subst ![gen 1, gen 2, gen 3] (φ 1) - subst ![gen 0 + gen 1, gen 2, gen 3] (φ 1) +
      subst ![gen 0, gen 1 + gen 2, gen 3] (φ 1) - subst ![gen 0, gen 1, gen 2 + gen 3] (φ 2) +
      subst ![gen 0, gen 1, gen 2] (φ 2) := by
  rw [dThree_apply]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [ins_apply_of_eq_some (s := ![none, some 0, some 1, some 2]) φ (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 0, some 1, some 2]) φ (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 1, some 2]) φ (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, some 2]) φ (i := 2) (l := 2) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, none]) φ (i := 2) (l := 2) rfl,
    strandSum_dThree_one, strandSum_dThree_two, strandSum_dThree_three, strandSum_dThree_four,
    strandSum_dThree_five]

/-- The member `3` of `d φ` for a tuple `φ = (a, b, c)` in three variables:
`c(x₁, x₂, x₃) - c(x₀ + x₁, x₂, x₃) + c(x₀, x₁ + x₂, x₃) - c(x₀, x₁, x₂ + x₃)`. -/
theorem dThree_apply_three (φ : Fin 3 → Ass K (Fin 3)) :
    dThree φ 3 = subst ![gen 1, gen 2, gen 3] (φ 2) - subst ![gen 0 + gen 1, gen 2, gen 3] (φ 2) +
      subst ![gen 0, gen 1 + gen 2, gen 3] (φ 2) - subst ![gen 0, gen 1, gen 2 + gen 3] (φ 2) := by
  rw [dThree_apply]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [ins_apply_of_eq_some (s := ![none, some 0, some 1, some 2]) φ (i := 3) (l := 2) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 0, some 1, some 2]) φ (i := 3) (l := 2) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 1, some 2]) φ (i := 3) (l := 2) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 2, some 2]) φ (i := 3) (l := 2) rfl,
    ins_apply_of_eq_none (s := ![some 0, some 1, some 2, none]) φ (i := 3) rfl,
    strandSum_dThree_one, strandSum_dThree_two, strandSum_dThree_three, strandSum_dThree_four,
    add_zero]

/-! ### The cocycle equations, with series substituted for the four variables -/

section
variable {φ : Fin 3 → Ass K (Fin 3)} (hd : dThree φ = 0) {s₀ s₁ s₂ s₃ : Ass K Y}
  (h₀ : coeff [] s₀ = 0) (h₁ : coeff [] s₁ = 0) (h₂ : coeff [] s₂ = 0) (h₃ : coeff [] s₃ = 0)
include hd h₀ h₁ h₂ h₃

/-- The member `0` of the equation `d φ = 0`, at four series without constant term. -/
private theorem cocycle_zero :
    -subst ![s₀ + s₁, s₂, s₃] (φ 0) + subst ![s₀, s₁ + s₂, s₃] (φ 0) -
      subst ![s₀, s₁, s₂ + s₃] (φ 0) + subst ![s₀, s₁, s₂] (φ 0) = 0 := by
  have h := congrArg (subst ![s₀, s₁, s₂, s₃]) (congrFun hd 0)
  rw [dThree_apply_zero] at h
  simpa only [map_add, map_sub, map_neg, map_zero, Pi.zero_apply, subst_coface_two h₀ h₁ h₂ h₃,
    subst_coface_three h₀ h₁ h₂ h₃, subst_coface_four h₀ h₁ h₂ h₃,
    subst_coface_five h₀ h₁ h₂ h₃] using h

/-- The member `1` of the equation `d φ = 0`, at four series without constant term. -/
private theorem cocycle_one :
    subst ![s₁, s₂, s₃] (φ 0) - subst ![s₀ + s₁, s₂, s₃] (φ 0) +
      subst ![s₀, s₁ + s₂, s₃] (φ 1) - subst ![s₀, s₁, s₂ + s₃] (φ 1) +
      subst ![s₀, s₁, s₂] (φ 1) = 0 := by
  have h := congrArg (subst ![s₀, s₁, s₂, s₃]) (congrFun hd 1)
  rw [dThree_apply_one] at h
  simpa only [map_add, map_sub, map_neg, map_zero, Pi.zero_apply, subst_coface_one h₀ h₁ h₂ h₃,
    subst_coface_two h₀ h₁ h₂ h₃, subst_coface_three h₀ h₁ h₂ h₃,
    subst_coface_four h₀ h₁ h₂ h₃, subst_coface_five h₀ h₁ h₂ h₃] using h

/-- The member `2` of the equation `d φ = 0`, at four series without constant term. -/
private theorem cocycle_two :
    subst ![s₁, s₂, s₃] (φ 1) - subst ![s₀ + s₁, s₂, s₃] (φ 1) +
      subst ![s₀, s₁ + s₂, s₃] (φ 1) - subst ![s₀, s₁, s₂ + s₃] (φ 2) +
      subst ![s₀, s₁, s₂] (φ 2) = 0 := by
  have h := congrArg (subst ![s₀, s₁, s₂, s₃]) (congrFun hd 2)
  rw [dThree_apply_two] at h
  simpa only [map_add, map_sub, map_neg, map_zero, Pi.zero_apply, subst_coface_one h₀ h₁ h₂ h₃,
    subst_coface_two h₀ h₁ h₂ h₃, subst_coface_three h₀ h₁ h₂ h₃,
    subst_coface_four h₀ h₁ h₂ h₃, subst_coface_five h₀ h₁ h₂ h₃] using h

/-- The member `3` of the equation `d φ = 0`, at four series without constant term. -/
private theorem cocycle_three :
    subst ![s₁, s₂, s₃] (φ 2) - subst ![s₀ + s₁, s₂, s₃] (φ 2) +
      subst ![s₀, s₁ + s₂, s₃] (φ 2) - subst ![s₀, s₁, s₂ + s₃] (φ 2) = 0 := by
  have h := congrArg (subst ![s₀, s₁, s₂, s₃]) (congrFun hd 3)
  rw [dThree_apply_three] at h
  simpa only [map_add, map_sub, map_neg, map_zero, Pi.zero_apply, subst_coface_one h₀ h₁ h₂ h₃,
    subst_coface_two h₀ h₁ h₂ h₃, subst_coface_three h₀ h₁ h₂ h₃,
    subst_coface_four h₀ h₁ h₂ h₃] using h

end

/-! ### The differential from two to three strands, member by member -/

/-- The member `0` of `d v` for a tuple `v = (a, b)` in two variables:
`-a(x + y, z) + a(x, y + z) - a(x, y)`. -/
theorem dTwo_apply_zero (v : Fin 2 → Ass K (Fin 2)) :
    dTwo v 0 = -subst ![gen 0 + gen 1, gen 2] (v 0) + subst ![gen 0, gen 1 + gen 2] (v 0) -
      subst ![gen 0, gen 1] (v 0) := by
  rw [dTwo_apply]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [ins_apply_of_eq_none (s := ![none, some 0, some 1]) v (i := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 0, some 1]) v (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 1]) v (i := 0) (l := 0) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, none]) v (i := 0) (l := 0) rfl,
    strandSum_zero_zero_one, strandSum_zero_one_one, strandSum_zero_one_none, zero_sub]

/-- The member `2` of `d v` for a tuple `v = (a, b)` in two variables:
`b(y, z) - b(x + y, z) + b(x, y + z)`. -/
theorem dTwo_apply_two (v : Fin 2 → Ass K (Fin 2)) :
    dTwo v 2 = subst ![gen 1, gen 2] (v 1) - subst ![gen 0 + gen 1, gen 2] (v 1) +
      subst ![gen 0, gen 1 + gen 2] (v 1) := by
  rw [dTwo_apply]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [ins_apply_of_eq_some (s := ![none, some 0, some 1]) v (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 0, some 1]) v (i := 2) (l := 1) rfl,
    ins_apply_of_eq_some (s := ![some 0, some 1, some 1]) v (i := 2) (l := 1) rfl,
    ins_apply_of_eq_none (s := ![some 0, some 1, none]) v (i := 2) rfl,
    strandSum_none_zero_one, strandSum_zero_zero_one, strandSum_zero_one_one, sub_zero]

/-! ### Coboundaries are cocycles, and `π` vanishes on them -/

/-- The differentials compose to zero: `d (d v) = 0` for every tuple `v` in two variables. -/
theorem dThree_dTwo (v : Fin 2 → Ass K (Fin 2)) : dThree (dTwo v) = 0 := by
  have key : ∀ (t t' : Fin 4 → Option (Fin 3)) (s s' : Fin 3 → Option (Fin 2)),
      (∀ i, (t i).bind s = (t' i).bind s') → ins t (ins s v) = ins t' (ins s' v) := by
    intro t t' s s' h
    rw [ins_ins, ins_ins]
    exact congrArg (fun e => ins e v) (funext h)
  rw [dThree_apply, dTwo_apply]
  simp only [ins_add, ins_sub]
  rw [key ![some 0, some 0, some 1, some 2] ![none, some 0, some 1, some 2]
      ![none, some 0, some 1] ![none, some 0, some 1] (by decide),
    key ![some 0, some 1, some 1, some 2] ![none, some 0, some 1, some 2]
      ![none, some 0, some 1] ![some 0, some 0, some 1] (by decide),
    key ![some 0, some 1, some 2, some 2] ![none, some 0, some 1, some 2]
      ![none, some 0, some 1] ![some 0, some 1, some 1] (by decide),
    key ![some 0, some 1, some 2, none] ![none, some 0, some 1, some 2]
      ![none, some 0, some 1] ![some 0, some 1, none] (by decide),
    key ![some 0, some 1, some 1, some 2] ![some 0, some 0, some 1, some 2]
      ![some 0, some 0, some 1] ![some 0, some 0, some 1] (by decide),
    key ![some 0, some 1, some 2, some 2] ![some 0, some 0, some 1, some 2]
      ![some 0, some 0, some 1] ![some 0, some 1, some 1] (by decide),
    key ![some 0, some 1, some 2, none] ![some 0, some 0, some 1, some 2]
      ![some 0, some 0, some 1] ![some 0, some 1, none] (by decide),
    key ![some 0, some 1, some 2, some 2] ![some 0, some 1, some 1, some 2]
      ![some 0, some 1, some 1] ![some 0, some 1, some 1] (by decide),
    key ![some 0, some 1, some 2, none] ![some 0, some 1, some 1, some 2]
      ![some 0, some 1, some 1] ![some 0, some 1, none] (by decide),
    key ![some 0, some 1, some 2, none] ![some 0, some 1, some 2, some 2]
      ![some 0, some 1, none] ![some 0, some 1, none] (by decide)]
  abel

/-- The coefficients of the member of `ins s u` at a strand where `s` is defined. -/
theorem coeff_ins_of_eq_some {m n : ℕ} {s : Fin n → Option (Fin m)} (u : Fin m → Ass K (Fin m))
    {i : Fin n} {l : Fin m} (h : s i = some l) (w : List (Fin n)) :
    coeff w (ins s u i) = if ∀ j ∈ w, (s j).isSome then coeff (w.filterMap s) (u l) else 0 := by
  rw [ins_apply_of_eq_some u h, coeff_subst_strandSum]

/-- The functional `π` vanishes on the coboundaries of the tuples of Lie series in two
variables. -/
theorem piTwo_dTwo {v : Fin 2 → Ass K (Fin 2)} (hv : ∀ k, v k ∈ lie K (Fin 2)) :
    piTwo (dTwo v) = 0 := by
  have h0 := coeff_pair_add_coeff_swap_of_mem_lie (hv 0) 0 1
  have h1 := coeff_pair_add_coeff_swap_of_mem_lie (hv 1) 0 1
  have h2 : coeff [1, 1] (v 0) = 0 := coeff_replicate_of_mem_lie (hv 0) 1 (k := 2) (by norm_num)
  have h3 : coeff [0, 0] (v 1) = 0 := coeff_replicate_of_mem_lie (hv 1) 0 (k := 2) (by norm_num)
  rw [piTwo_apply, dTwo_apply]
  simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]
  rw [ins_apply_of_eq_none (s := ![none, some 0, some 1]) v (i := 0) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 0, some 1]) v (i := 0) (l := 0) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 1, some 1]) v (i := 0) (l := 0) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 1, none]) v (i := 0) (l := 0) rfl,
    coeff_ins_of_eq_some (s := ![none, some 0, some 1]) v (i := 1) (l := 0) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 0, some 1]) v (i := 1) (l := 0) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 1, some 1]) v (i := 1) (l := 1) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 1, none]) v (i := 1) (l := 1) rfl,
    coeff_ins_of_eq_some (s := ![none, some 0, some 1]) v (i := 2) (l := 1) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 0, some 1]) v (i := 2) (l := 1) rfl,
    coeff_ins_of_eq_some (s := ![some 0, some 1, some 1]) v (i := 2) (l := 1) rfl,
    ins_apply_of_eq_none (s := ![some 0, some 1, none]) v (i := 2) rfl]
  simp only [Fin.isValue, map_zero, Nat.succ_eq_add_one, Nat.reduceAdd, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, Matrix.cons_val_one, Matrix.cons_val_zero,
    Option.isSome_some, forall_eq, Matrix.cons_val, and_self, ↓reduceIte, Option.some.injEq,
    List.filterMap_cons_some, List.filterMap_nil, zero_sub, Option.isSome_none,
    Bool.false_eq_true, and_false, sub_zero, and_true]
  linear_combination -h0 + h1 + h2 - h3

/-! ### Lie series in one variable, and Lie series of degree two -/

/-- A homogeneous Lie series of degree at least two has coefficient zero on the words in one
letter. -/
theorem coeff_eq_zero_of_forall_eq {m : ℕ} (hm : 2 ≤ m) {f : Ass K X} (hf : f ∈ lie K X)
    (hh : f ∈ homPart K X m) (x : X) {u : List X} (hu : ∀ b ∈ u, b = x) : coeff u f = 0 := by
  rw [List.eq_replicate_of_mem hu]
  by_cases h : u.length = 1
  · exact mem_homPart_iff_coeff.mp hh _ (by rw [List.length_replicate]; omega)
  · exact coeff_replicate_of_mem_lie hf x h

/-- A homogeneous Lie series of degree at least two in two variables that does not change when
the second variable is put to zero vanishes. -/
theorem eq_zero_of_eq_subst_left {m : ℕ} (hm : 2 ≤ m) {f : Ass K (Fin 2)}
    (hf : f ∈ lie K (Fin 2)) (hh : f ∈ homPart K (Fin 2) m) (h : f = subst ![gen 0, 0] f) :
    f = 0 := by
  have hs : strandSum K (![some 0, none] : Fin 2 → Option (Fin 2)) = ![gen 0, 0] := by
    funext l
    fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  refine Ass.ext fun w => ?_
  rw [h, ← hs, coeff_subst_strandSum, map_zero]
  split_ifs
  · refine coeff_eq_zero_of_forall_eq hm hf hh 0 fun b hb => ?_
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hb
    fin_cases a
    · exact (Option.some.inj ha).symm
    · exact (Option.some_ne_none b ha.symm).elim
  · rfl

/-- A homogeneous Lie series of degree at least two in two variables that does not change when
the first variable is put to zero vanishes. -/
theorem eq_zero_of_eq_subst_right {m : ℕ} (hm : 2 ≤ m) {f : Ass K (Fin 2)}
    (hf : f ∈ lie K (Fin 2)) (hh : f ∈ homPart K (Fin 2) m) (h : f = subst ![0, gen 1] f) :
    f = 0 := by
  have hs : strandSum K (![none, some 1] : Fin 2 → Option (Fin 2)) = ![0, gen 1] := by
    funext l
    fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  refine Ass.ext fun w => ?_
  rw [h, ← hs, coeff_subst_strandSum, map_zero]
  split_ifs
  · refine coeff_eq_zero_of_forall_eq hm hf hh 1 fun b hb => ?_
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hb
    fin_cases a
    · exact (Option.some_ne_none b ha.symm).elim
    · exact (Option.some.inj ha).symm
  · rfl

/-- A homogeneous Lie series of degree two in two variables `x`, `y` in which the word `y x`
has coefficient zero vanishes. -/
theorem eq_zero_of_coeff_one_zero_eq_zero {f : Ass K (Fin 2)} (hf : f ∈ lie K (Fin 2))
    (hh : f ∈ homPart K (Fin 2) 2) (h : coeff [1, 0] f = 0) : f = 0 := by
  refine Ass.ext fun w => ?_
  rw [map_zero]
  by_cases hw : w.length = 2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hw
    have h01 := coeff_pair_add_coeff_swap_of_mem_lie hf 0 1
    have h00 : coeff [0, 0] f = 0 := coeff_replicate_of_mem_lie hf 0 (k := 2) (by norm_num)
    have h11 : coeff [1, 1] f = 0 := coeff_replicate_of_mem_lie hf 1 (k := 2) (by norm_num)
    fin_cases a <;> fin_cases b
    · exact h00
    · rw [h, add_zero] at h01
      exact h01
    · exact h
    · exact h11
  · exact mem_homPart_iff_coeff.mp hh w hw

/-! ### Removing the first and the last member of a cocycle -/

/-- The member `0` of a cocycle `φ = (a, b, c)` minus the coboundary of
`(a(x, -x, x + y), -c(x + y, -y, y))` is `k(x + y, z)` with
`k = a(0, x, y) + a(x, -x, x + y)`. -/
private theorem sub_dTwo_apply_zero {φ : Fin 3 → Ass K (Fin 3)} (hd : dThree φ = 0) :
    φ 0 - dTwo ![subst ![gen 0, -gen 0, gen 0 + gen 1] (φ 0),
        -subst ![gen 0 + gen 1, -gen 1, gen 1] (φ 2)] 0 =
      subst ![gen 0 + gen 1, gen 2]
        (subst ![0, gen 0, gen 1] (φ 0) + subst ![gen 0, -gen 0, gen 0 + gen 1] (φ 0)) := by
  have S := cocycle_zero hd (s₀ := (gen 0 : Ass K (Fin 3))) (s₁ := -gen 0) (s₂ := gen 0 + gen 1)
    (s₃ := gen 2) (by simp [coeff_nil_gen]) (by simp [coeff_nil_gen]) (by simp [coeff_nil_gen])
    (by simp [coeff_nil_gen])
  rw [add_neg_cancel, neg_add_cancel_left, subst_vec_gen_three] at S
  rw [dTwo_apply_zero]
  simp only [Matrix.cons_val_zero, map_add, coeff_nil_gen, add_zero, subst_pair_one,
    subst_pair_three]
  simp only [add_assoc] at S ⊢
  linear_combination (norm := abel) S

/-- The member `2` of a cocycle `φ = (a, b, c)` minus the coboundary of
`(a(x, -x, x + y), -c(x + y, -y, y))` is `l(x, y + z)` with
`l = c(x, y, 0) + c(x + y, -y, y)`. -/
private theorem sub_dTwo_apply_two {φ : Fin 3 → Ass K (Fin 3)} (hd : dThree φ = 0) :
    φ 2 - dTwo ![subst ![gen 0, -gen 0, gen 0 + gen 1] (φ 0),
        -subst ![gen 0 + gen 1, -gen 1, gen 1] (φ 2)] 2 =
      subst ![gen 0, gen 1 + gen 2]
        (subst ![gen 0, gen 1, 0] (φ 2) + subst ![gen 0 + gen 1, -gen 1, gen 1] (φ 2)) := by
  have S := cocycle_three hd (s₀ := (gen 0 : Ass K (Fin 3))) (s₁ := gen 1 + gen 2) (s₂ := -gen 2)
    (s₃ := gen 2) (by simp [coeff_nil_gen]) (by simp [coeff_nil_gen]) (by simp [coeff_nil_gen])
    (by simp [coeff_nil_gen])
  rw [add_neg_cancel_right, neg_add_cancel, subst_vec_gen_three] at S
  rw [dTwo_apply_two]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_neg, coeff_nil_gen, add_zero,
    subst_pair_two, subst_pair_four]
  simp only [add_assoc] at S ⊢
  linear_combination (norm := abel) S

/-- If the member `0` of a cocycle is `k(x + y, z)` for a homogeneous Lie series `k` of degree
at least two, then `k = 0`. -/
private theorem eq_zero_of_apply_zero_eq_subst {m : ℕ} (hm : 2 ≤ m) {ψ : Fin 3 → Ass K (Fin 3)}
    (hd : dThree ψ = 0) {k : Ass K (Fin 2)} (hk : k ∈ lie K (Fin 2))
    (hh : k ∈ homPart K (Fin 2) m) (h : ψ 0 = subst ![gen 0 + gen 1, gen 2] k) : k = 0 := by
  have S := cocycle_zero hd (s₀ := (gen 0 : Ass K (Fin 2))) (s₁ := 0) (s₂ := 0) (s₃ := gen 1)
    (coeff_nil_gen 0) (map_zero _) (map_zero _) (coeff_nil_gen 1)
  simp only [add_zero, zero_add] at S
  rw [h, subst_add_left (coeff_nil_gen 0) (map_zero _) (coeff_nil_gen 1),
    subst_add_left (coeff_nil_gen 0) (map_zero _) (map_zero _), add_zero,
    subst_vec_gen_two] at S
  refine eq_zero_of_eq_subst_left hm hk hh ?_
  linear_combination (norm := abel) -S

/-- If the member `2` of a cocycle is `l(x, y + z)` for a homogeneous Lie series `l` of degree
at least two, then `l = 0`. -/
private theorem eq_zero_of_apply_two_eq_subst {m : ℕ} (hm : 2 ≤ m) {ψ : Fin 3 → Ass K (Fin 3)}
    (hd : dThree ψ = 0) {l : Ass K (Fin 2)} (hl : l ∈ lie K (Fin 2))
    (hh : l ∈ homPart K (Fin 2) m) (h : ψ 2 = subst ![gen 0, gen 1 + gen 2] l) : l = 0 := by
  have S := cocycle_three hd (s₀ := (gen 0 : Ass K (Fin 2))) (s₁ := 0) (s₂ := 0) (s₃ := gen 1)
    (coeff_nil_gen 0) (map_zero _) (map_zero _) (coeff_nil_gen 1)
  simp only [add_zero, zero_add] at S
  rw [h, subst_add_right (map_zero _) (map_zero _) (coeff_nil_gen 1),
    subst_add_right (coeff_nil_gen 0) (map_zero _) (coeff_nil_gen 1), zero_add,
    subst_vec_gen_two] at S
  refine eq_zero_of_eq_subst_right hm hl hh ?_
  linear_combination (norm := abel) -S

/-! ### Cocycles of the form `(0, b, 0)`, and the theorem -/

variable [CharZero K]

/-- A cocycle `(0, b, 0)` with `b` a homogeneous Lie series of degree `m ≥ 2`, on which the
functional `π` vanishes if `m = 2`, is zero. -/
theorem apply_one_eq_zero_of_dThree_eq_zero {m : ℕ} (hm : 2 ≤ m) {ψ : Fin 3 → Ass K (Fin 3)}
    (hd : dThree ψ = 0) (hψ : ψ 1 ∈ lie K (Fin 3)) (hh : ψ 1 ∈ homPart K (Fin 3) m)
    (h0 : ψ 0 = 0) (h2 : ψ 2 = 0) (hπ : m = 2 → piTwo ψ = 0) : ψ 1 = 0 := by
  have hlin : ∀ x, (![gen 0, 0, gen 1] : Fin 3 → Ass K (Fin 2)) x ∈ linForms K (Fin 2) := by
    simp [Fin.forall_fin_succ, gen_mem_linForms]
  have hl : subst ![gen 0, 0, gen 1] (ψ 1) ∈ lie K (Fin 2) :=
    subst_mem_lie_of_mem_linForms hlin hψ
  have hhh : subst ![gen 0, 0, gen 1] (ψ 1) ∈ homPart K (Fin 2) m :=
    subst_mem_homPart_of_mem_linForms hlin hh
  have c0 : coeff [] (gen 0 : Ass K (Fin 3)) = 0 := coeff_nil_gen 0
  have c1 : coeff [] (gen 1 : Ass K (Fin 3)) = 0 := coeff_nil_gen 1
  have c2 : coeff [] (gen 2 : Ass K (Fin 3)) = 0 := coeff_nil_gen 2
  have c01 : coeff [] (gen 0 + gen 1 : Ass K (Fin 3)) = 0 := by rw [map_add, c0, c1, add_zero]
  have c12 : coeff [] (gen 1 + gen 2 : Ass K (Fin 3)) = 0 := by rw [map_add, c1, c2, add_zero]
  have B1 := cocycle_one hd c0 (map_zero _) c1 c2
  have B2 := cocycle_two hd c0 c1 (map_zero _) c2
  simp only [h0, h2, map_zero, zero_add, add_zero, sub_zero, subst_vec_gen_three] at B1 B2
  have e1 := subst_pair_five c1 c2 (ψ 1)
  have e2 := subst_pair_five c01 c2 (ψ 1)
  have e3 := subst_pair_five c0 c12 (ψ 1)
  have e4 := subst_pair_five c0 c1 (ψ 1)
  have hb : ψ 1 = subst ![gen 0, gen 1 + gen 2] (subst ![gen 0, 0, gen 1] (ψ 1)) -
      subst ![gen 0, gen 1] (subst ![gen 0, 0, gen 1] (ψ 1)) := by
    rw [e3, e4]
    linear_combination (norm := abel) B1
  have hδ : subst ![gen 1, gen 2] (subst ![gen 0, 0, gen 1] (ψ 1)) -
      subst ![gen 0 + gen 1, gen 2] (subst ![gen 0, 0, gen 1] (ψ 1)) +
      subst ![gen 0, gen 1 + gen 2] (subst ![gen 0, 0, gen 1] (ψ 1)) -
      subst ![gen 0, gen 1] (subst ![gen 0, 0, gen 1] (ψ 1)) = (0 : Ass K (Fin 3)) := by
    rw [e1, e2, e3, e4]
    linear_combination (norm := abel) B2 - B1
  have key : subst ![gen 0, 0, gen 1] (ψ 1) = (0 : Ass K (Fin 2)) := by
    rcases Nat.lt_or_ge 2 m with h3 | h3
    · exact eq_zero_of_delta_eq_zero h3 hl hhh hδ
    · obtain rfl : m = 2 := le_antisymm h3 hm
      refine eq_zero_of_coeff_one_zero_eq_zero hl hhh ?_
      have hp := hπ rfl
      rw [piTwo_apply, h0, h2, map_zero, map_zero, zero_add, add_zero, hb,
        ← strandSum_zero_one_one, ← strandSum_zero_one_none, map_sub, coeff_subst_strandSum,
        coeff_subst_strandSum] at hp
      simpa using hp
  rw [hb, key, map_zero, map_zero, sub_zero]

/-- Theorem 3.1, `H^3`: a homogeneous cocycle of degree `m ≥ 2` in `tder_3` is a coboundary, if
in degree `2` the functional `π` vanishes on it. -/
theorem exists_dTwo_eq {m : ℕ} (hm : 2 ≤ m) {φ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3)
    (hh : φ ∈ tupleHom K 3 m) (hd : dThree φ = 0) (hπ : m = 2 → piTwo φ = 0) :
    ∃ v ∈ tder K 2, v ∈ tupleHom K 2 m ∧ dTwo v = φ := by
  have hφl : ∀ k, φ k ∈ lie K (Fin 3) := fun k => (mem_tder_iff.mp hφ k).1
  have hφh : ∀ k, φ k ∈ homPart K (Fin 3) m := mem_tupleHom_iff.mp hh
  have hb1 : ∀ x, (![gen 0, -gen 0, gen 0 + gen 1] : Fin 3 → Ass K (Fin 2)) x ∈
      linForms K (Fin 2) := by
    simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]
  have hb2 : ∀ x, (![gen 0 + gen 1, -gen 1, gen 1] : Fin 3 → Ass K (Fin 2)) x ∈
      linForms K (Fin 2) := by
    simp [Fin.forall_fin_succ, gen_mem_linForms, Submodule.add_mem]
  have hb3 : ∀ x, (![0, gen 0, gen 1] : Fin 3 → Ass K (Fin 2)) x ∈ linForms K (Fin 2) := by
    simp [Fin.forall_fin_succ, gen_mem_linForms]
  have hb4 : ∀ x, (![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2)) x ∈ linForms K (Fin 2) := by
    simp [Fin.forall_fin_succ, gen_mem_linForms]
  set v : Fin 2 → Ass K (Fin 2) := ![subst ![gen 0, -gen 0, gen 0 + gen 1] (φ 0),
    -subst ![gen 0 + gen 1, -gen 1, gen 1] (φ 2)] with hv
  have hvl : ∀ k, v k ∈ lie K (Fin 2) := by
    intro k
    fin_cases k
    · exact subst_mem_lie_of_mem_linForms hb1 (hφl 0)
    · exact neg_mem (subst_mem_lie_of_mem_linForms hb2 (hφl 2))
  have hvh : ∀ k, v k ∈ homPart K (Fin 2) m := by
    intro k
    fin_cases k
    · exact subst_mem_homPart_of_mem_linForms hb1 (hφh 0)
    · exact neg_mem (subst_mem_homPart_of_mem_linForms hb2 (hφh 2))
  have hvt : v ∈ tder K 2 := mem_tder_iff.mpr fun k =>
    ⟨hvl k, mem_homPart_iff_coeff.mp (hvh k) [k] (by rw [List.length_singleton]; omega)⟩
  have hvH : v ∈ tupleHom K 2 m := mem_tupleHom_iff.mpr hvh
  have hdt : dTwo v ∈ tder K 3 := by
    rw [dTwo_apply]
    exact sub_mem (add_mem (sub_mem (ins_mem_tder _ hvt) (ins_mem_tder _ hvt))
      (ins_mem_tder _ hvt)) (ins_mem_tder _ hvt)
  have hdH : dTwo v ∈ tupleHom K 3 m := by
    rw [dTwo_apply]
    exact sub_mem (add_mem (sub_mem (ins_mem_tupleHom _ hvH) (ins_mem_tupleHom _ hvH))
      (ins_mem_tupleHom _ hvH)) (ins_mem_tupleHom _ hvH)
  have hψd : dThree (φ - dTwo v) = 0 := by rw [map_sub, hd, dThree_dTwo, sub_zero]
  have h0 : (φ - dTwo v) 0 = 0 := by
    have e := sub_dTwo_apply_zero hd
    rw [← Pi.sub_apply] at e
    rw [e, eq_zero_of_apply_zero_eq_subst hm hψd
      (add_mem (subst_mem_lie_of_mem_linForms hb3 (hφl 0))
        (subst_mem_lie_of_mem_linForms hb1 (hφl 0)))
      (add_mem (subst_mem_homPart_of_mem_linForms hb3 (hφh 0))
        (subst_mem_homPart_of_mem_linForms hb1 (hφh 0))) e, map_zero]
  have h2 : (φ - dTwo v) 2 = 0 := by
    have e := sub_dTwo_apply_two hd
    rw [← Pi.sub_apply] at e
    rw [e, eq_zero_of_apply_two_eq_subst hm hψd
      (add_mem (subst_mem_lie_of_mem_linForms hb4 (hφl 2))
        (subst_mem_lie_of_mem_linForms hb2 (hφl 2)))
      (add_mem (subst_mem_homPart_of_mem_linForms hb4 (hφh 2))
        (subst_mem_homPart_of_mem_linForms hb2 (hφh 2))) e, map_zero]
  have h1 : (φ - dTwo v) 1 = 0 :=
    apply_one_eq_zero_of_dThree_eq_zero hm hψd (sub_mem (hφl 1) (mem_tder_iff.mp hdt 1).1)
      (sub_mem (hφh 1) (mem_tupleHom_iff.mp hdH 1)) h0 h2
      fun h => by rw [map_sub, hπ h, piTwo_dTwo hvl, sub_zero]
  refine ⟨v, hvt, hvH, ?_⟩
  funext i
  refine (sub_eq_zero.mp ?_).symm
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end KV
