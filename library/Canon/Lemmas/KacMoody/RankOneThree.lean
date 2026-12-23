/-
The three-dimensional representation of `sl₂` on Rouquier's 2-category, as a state model.
-/
import Canon.Lemmas.KacMoody.RankOne
import Canon.KacMoody.Grading
import Canon.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.Bicategory.PresentedStateTrace

/-!
# The three-dimensional representation of `sl₂` on Rouquier's 2-category

Rouquier's 2-category `KacMoody.A` of `sl₂` (one index, weights `ℤ`, simple root `2`, simple
coroot the identity, `Q = 0`) acts on the categories of modules over the algebras `k`,
`k[x]/(x²)`, `k` placed at the weights `-2`, `0`, `2`: the 1-morphisms `E 1_{-2}` and `F 1_2`
are induction from `k`, and `E 1_0` and `F 1_0` are restriction to `k`. This file writes this
representation as a state model (`Canon.Lemmas.Bicategory.PresentedStateModel`). The labels of
a region of weight `0` are the basis `1`, `x` of the algebra `k[x]/(x²)` (`some false` and
`some true`), and a region of weight `2` or `-2` has the single label `none`. A dot multiplies
a label by `x`, with the sign `-1` at the weight `-2`; the crossing of `E E 1_{-2}` sends `x` to
`1` and `1` to zero; the units and counits are the unit, the comultiplication, the Frobenius
form and the multiplication of `k[x]/(x²)`; and the entries of the inverses of the maps
`ρ_{i,λ}` are explicit (`KacMoody.RankOne.loc`).

With `1` in degree `-d` and `x` in degree `d`, for the symmetrizer `d`, the local operators
raise the degree of a state by the degree of the generator, so that the numbers of the states
of a given degree are additive invariants of the classes in the graded split Grothendieck
category.

* `KacMoody.RankOne.stateOp_rel`: the state model satisfies the relations of `KacMoody.A`.
* `KacMoody.RankOne.exists_stateCount_A`: for every integer `c` there is an additive map that
  sends the class `[f{t}]` to the number of the states of degree `c - t` of `f`.
* `KacMoody.RankOne.classOfShiftedIdem_E_E_shift_injective`: the class of `E E 1_{-2}{t}` is
  the class of `E E 1_{-2}` only if `t = 0`.
-/

namespace KacMoody.RankOne

open CategoryTheory Bicategory PresentedBicategory

variable {k : Type*} [CommRing k]

/-- The labels allowed in a region of weight `a` in the state model of the three-dimensional
representation of `sl₂`: the label `none` in the regions of weight `2` or `-2`, and the labels
`some false` and `some true`, standing for the basis `1`, `x` of the algebra `k[x]/(x²)`, in the
regions of weight `0`. -/
def okLabel (a : ℤ) : Option Bool → Prop
  | none => a = 2 ∨ a = -2
  | some _ => a = 0

/-- The states of the empty word: one label of the algebra of the weight, which is `1` or `x`
at the weight `0` and `none` at the weights `2` and `-2`. -/
theorem isState_nil_iff {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [] s ↔
      (b = 0 ∧ ∃ c, s = [some c]) ∨ ((b = 2 ∨ b = -2) ∧ s = [none]) := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.nil_append, List.forall₂_cons_left_iff,
      List.forall₂_nil_left_iff] at h
    obtain ⟨c₁, l₁, h₁, rfl, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> simp [okLabel] at h₁ ⊢ <;> omega
  · rintro (⟨rfl, c, rfl⟩ | ⟨h, rfl⟩)
    · simp [IsState, regions, regionsLeft, okLabel]
    · simp [IsState, regions, regionsLeft, okLabel, h]

/-- The states of the word `E`: the base weight is `-2` or `0`. -/
theorem isState_E_iff {i : Unit} {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [(1, i)] s ↔
      (b = -2 ∧ ∃ c, s = [some c, none]) ∨ (b = 0 ∧ ∃ c, s = [none, some c]) := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
    obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, rfl, rfl⟩, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;>
      simp [okLabel, act, root] at h₁ h₂ ⊢ <;> omega
  · rintro (⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩) <;>
      simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

/-- The states of the word `F`: the base weight is `2` or `0`. -/
theorem isState_F_iff {i : Unit} {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [(-1, i)] s ↔
      (b = 2 ∧ ∃ c, s = [some c, none]) ∨ (b = 0 ∧ ∃ c, s = [none, some c]) := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
    obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, rfl, rfl⟩, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;>
      simp [okLabel, act, root] at h₁ h₂ ⊢ <;> omega
  · rintro (⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩) <;>
      simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

/-- The states of the word `E E`: the base weight is `-2`, and the middle label is `1` or `x`. -/
theorem isState_EE_iff {i j : Unit} {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [(1, i), (1, j)] s ↔
      b = -2 ∧ ∃ c, s = [none, some c, none] := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
    obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, ⟨c₃, l₃, h₃, rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> rcases c₃ with _ | c₃ <;>
      simp [okLabel, act, root] at h₁ h₂ h₃ ⊢ <;> omega
  · rintro ⟨rfl, c, rfl⟩
    simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

/-- The states of the word `E F`: the base weight is `0` or `2`. -/
theorem isState_EF_iff {i j : Unit} {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [(1, i), (-1, j)] s ↔
      (b = 0 ∧ ∃ c₁ c₂, s = [some c₁, none, some c₂]) ∨
        (b = 2 ∧ ∃ c, s = [none, some c, none]) := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
    obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, ⟨c₃, l₃, h₃, rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> rcases c₃ with _ | c₃ <;>
      simp [okLabel, act, root] at h₁ h₂ h₃ ⊢ <;> omega
  · rintro (⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩) <;>
      simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

/-- The states of the word `F E`: the base weight is `0` or `-2`. -/
theorem isState_FE_iff {i j : Unit} {b : ℤ} {s : List (Option Bool)} :
    IsState (act root) okLabel b [(-1, i), (1, j)] s ↔
      (b = 0 ∧ ∃ c₁ c₂, s = [some c₁, none, some c₂]) ∨
        (b = -2 ∧ ∃ c, s = [none, some c, none]) := by
  constructor
  · intro h
    simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
    obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, ⟨c₃, l₃, h₃, rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> rcases c₃ with _ | c₃ <;>
      simp [okLabel, act, root] at h₁ h₂ h₃ ⊢ <;> omega
  · rintro (⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩) <;>
      simp [IsState, regions, regionsLeft, wordAct, okLabel, act, root]

/-- The word `E E E` has no state: the three-dimensional representation has three weights. -/
theorem not_isState_EEE {i j l : Unit} {b : ℤ} {s : List (Option Bool)} :
    ¬ IsState (act root) okLabel b [(1, i), (1, j), (1, l)] s := by
  intro h
  simp only [IsState, regions, regionsLeft, List.cons_append, List.nil_append,
    List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, wordAct_cons, wordAct_nil] at h
  obtain ⟨c₁, l₁, h₁, ⟨c₂, l₂, h₂, ⟨c₃, l₃, h₃, ⟨c₄, l₄, h₄, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> rcases c₃ with _ | c₃ <;>
    rcases c₄ with _ | c₄ <;> simp [okLabel, act, root] at h₁ h₂ h₃ h₄ <;> omega

section Local

variable (k)

/-- The local operator of a dot: multiplication by `x` in the region of weight `0`, with the
sign `-1` when this region is on the left of the strand. -/
noncomputable def locDot : List (Option Bool) → (List (Option Bool) →₀ k)
  | [some false, none] => -Finsupp.single [some true, none] 1
  | [none, some false] => Finsupp.single [none, some true] 1
  | _ => 0

/-- The local operator of a crossing of two strands `E E`, on the states at the weight `-2`. -/
noncomputable def locCross : List (Option Bool) → (List (Option Bool) →₀ k)
  | [none, some true, none] => Finsupp.single [none, some false, none] 1
  | _ => 0

/-- The local operator of the unit `η` in a region of weight `lam`. -/
noncomputable def locUnit (lam : ℤ) : List (Option Bool) → (List (Option Bool) →₀ k)
  | [none] => if lam = -2 then Finsupp.single [none, some false, none] 1 else 0
  | [some false] =>
    Finsupp.single [some false, none, some true] 1 + Finsupp.single [some true, none, some false] 1
  | [some true] => Finsupp.single [some true, none, some true] 1
  | _ => 0

/-- The local operator of the counit `ε`. -/
noncomputable def locCounit : List (Option Bool) → (List (Option Bool) →₀ k)
  | [none, some true, none] => Finsupp.single [none] 1
  | [some false, none, some c] => Finsupp.single [some c] 1
  | [some true, none, some false] => Finsupp.single [some true] 1
  | _ => 0

/-- The local operator of the generator `ψ`: the identity on the states at the weight `0`. -/
noncomputable def locPsi : List (Option Bool) → (List (Option Bool) →₀ k)
  | [some c₁, none, some c₂] => Finsupp.single [some c₁, none, some c₂] 1
  | _ => 0

/-- The local operator of the generator `φ_n` in the region of weight `2`. -/
noncomputable def locPhi (n : ℕ) : List (Option Bool) → (List (Option Bool) →₀ k)
  | [none] =>
    if n = 0 then Finsupp.single [none, some true, none] 1
    else Finsupp.single [none, some false, none] 1
  | _ => 0

/-- The local operator of the generator `χ_n` in the region of weight `-2`. -/
noncomputable def locChi (n : ℕ) : List (Option Bool) → (List (Option Bool) →₀ k)
  | [none, some false, none] => if n = 0 then Finsupp.single [none] 1 else 0
  | [none, some true, none] => if n = 0 then 0 else -Finsupp.single [none] 1
  | _ => 0

/-- The local operators of the state model of the three-dimensional representation of `sl₂`
on Rouquier's 2-category. -/
noncomputable def loc : Gen Unit ℤ (InvGen coroot) → List (Option Bool) →
    (List (Option Bool) →₀ k)
  | Sum.inl _ => locDot k
  | Sum.inr (Sum.inl _) => locCross k
  | Sum.inr (Sum.inr (Sum.inl (_, lam))) => locUnit k lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => locCounit k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => locPsi k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, n⟩))))) => locPhi k n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, n⟩))))) => locChi k n

variable {k}

/-- The local operators send states to combinations of states. -/
theorem loc_mem_states (g : Gen Unit ℤ (InvGen coroot)) (t : List (Option Bool))
    (ht : IsState (act root) okLabel (Gen.reg (invReg coroot) g) (Gen.dom (invDom coroot) g) t) :
    loc k g t ∈ Finsupp.supported k k {t' | IsState (act root) okLabel (Gen.reg (invReg coroot) g)
      (Gen.cod (invCod coroot) g) t'} := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · simp only [Gen.reg, Gen.dom, Gen.cod] at ht ⊢
    rcases isState_E_iff.1 ht with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> cases c <;>
      simp [loc, locDot, Finsupp.single_mem_supported, isState_E_iff]
  · simp only [Gen.reg, Gen.dom, Gen.cod] at ht ⊢
    obtain ⟨rfl, c, rfl⟩ := isState_EE_iff.1 ht
    cases c <;> simp [loc, locCross, Finsupp.single_mem_supported, isState_EE_iff]
  · simp only [Gen.reg, Gen.dom, Gen.cod] at ht ⊢
    rcases isState_nil_iff.1 ht with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · cases c <;>
        simp [loc, locUnit, Submodule.add_mem, Finsupp.single_mem_supported, isState_FE_iff]
    · simp [loc, locUnit]
    · simp [loc, locUnit, Finsupp.single_mem_supported, isState_FE_iff]
  · simp only [Gen.reg, Gen.dom, Gen.cod] at ht ⊢
    rcases isState_EF_iff.1 ht with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · cases c₁ <;> cases c₂ <;>
        simp [loc, locCounit, Finsupp.single_mem_supported, isState_nil_iff]
    · cases c <;> simp [loc, locCounit, Finsupp.single_mem_supported, isState_nil_iff]
  · simp only [Gen.reg, Gen.dom, Gen.cod, invReg, invDom, invCod] at ht ⊢
    rcases isState_FE_iff.1 ht with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · simp only [loc, locPsi]
      exact Finsupp.single_mem_supported k 1 (isState_EF_iff.2 (Or.inl ⟨rfl, c₁, c₂, rfl⟩))
    · simp [loc, locPsi]
  · simp only [Gen.reg, Gen.dom, Gen.cod, invReg, invDom, invCod] at ht ⊢
    rcases isState_nil_iff.1 ht with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · simp [loc, locPhi]
    · simp only [loc, locPhi]
      split_ifs <;> simp [Finsupp.single_mem_supported, isState_EF_iff]
    · exact (Nat.not_lt_zero _ n.2).elim
  · simp only [Gen.reg, Gen.dom, Gen.cod, invReg, invDom, invCod] at ht ⊢
    rcases isState_FE_iff.1 ht with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · simp [loc, locChi]
    · cases c <;> simp only [loc, locChi] <;> split_ifs <;>
        simp [Finsupp.single_mem_supported, isState_nil_iff]

/-- The degrees of the labels: the basis `1`, `x` of the algebra of the weight `0` is in the
degrees `-d` and `d`, for the symmetrizer `d`. -/
def ldeg (C : QuantumGroup.CartanDatum Unit) : Option Bool → ℤ
  | none => 0
  | some false => -(C.d () : ℤ)
  | some true => (C.d () : ℤ)

/-- The local operators raise the degree of a state by the degree of the generator. -/
theorem loc_mem_deg (C : QuantumGroup.CartanDatum Unit) (g : Gen Unit ℤ (InvGen coroot))
    (t : List (Option Bool))
    (ht : IsState (act root) okLabel (Gen.reg (invReg coroot) g) (Gen.dom (invDom coroot) g) t) :
    loc k g t ∈ Finsupp.supported k k {t' | labelsDeg (ldeg C) t' =
      labelsDeg (ldeg C) t + Gen.deg C coroot (invDeg C coroot) g} := by
  have hc : C.cartan () () = 2 := C.cartan_diag ()
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · simp only [Gen.reg, Gen.dom] at ht
    rcases isState_E_iff.1 ht with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> cases c <;>
      simp [loc, locDot, Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, two_mul]
  · simp only [Gen.reg, Gen.dom] at ht
    obtain ⟨rfl, c, rfl⟩ := isState_EE_iff.1 ht
    cases c <;>
      simp [loc, locCross, Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, hc, mul_two]
  · simp only [Gen.reg, Gen.dom] at ht
    rcases isState_nil_iff.1 ht with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · cases c <;> simp [loc, locUnit, Submodule.add_mem, Finsupp.single_mem_supported, labelsDeg,
        ldeg, Gen.deg, coroot]
    · simp [loc, locUnit]
    · simp [loc, locUnit, Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, coroot]
  · simp only [Gen.reg, Gen.dom] at ht
    rcases isState_EF_iff.1 ht with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · cases c₁ <;> cases c₂ <;>
        simp [loc, locCounit, Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, coroot]
    · cases c <;>
        simp [loc, locCounit, Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, coroot]
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at ht
    rcases isState_FE_iff.1 ht with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      simp [loc, locPsi, Finsupp.single_mem_supported, Gen.deg, invDeg]
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at ht
    rcases isState_nil_iff.1 ht with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · simp [loc, locPhi]
    · have hn : (n : ℕ) < 2 := n.2
      simp only [loc, locPhi]
      split_ifs with h0
      · simp [Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, invDeg, coroot, h0]
      · have h1 : (n : ℕ) = 1 := by omega
        simp [Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, invDeg, coroot, h1]
    · exact (Nat.not_lt_zero _ n.2).elim
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at ht
    rcases isState_FE_iff.1 ht with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · simp [loc, locChi]
    · have hn : (n : ℕ) < 2 := n.2
      cases c <;> simp only [loc, locChi] <;> split_ifs with h0
      · simp [Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, invDeg, coroot, h0]
      · simp
      · simp
      · have h1 : (n : ℕ) = 1 := by omega
        simp [Finsupp.single_mem_supported, labelsDeg, ldeg, Gen.deg, invDeg, coroot, h1]

/-- The product of two labels: `none` is the unit of the algebra `k` of the weights `2` and
`-2`, and `some false`, `some true` are the basis `1`, `x` of the algebra `k[x]/(x²)` of the
weight `0`; the value `none` stands for the product zero. -/
def labelMul : Option Bool → Option Bool → Option (Option Bool)
  | none, none => some none
  | some false, some c => some (some c)
  | some true, some false => some (some true)
  | _, _ => none

/-- The product of the labels is associative. -/
theorem labelMul_assoc : ∀ c₁ c d : Option Bool,
    (labelMul c₁ c).bind (labelMul · d) = (labelMul c d).bind (labelMul c₁ ·) := by
  decide

/-- The unit label of a region: `1` in the weight `0`. -/
def unitLabel (a : ℤ) : Option Bool := if a = 0 then some false else none

/-- The local operators are linear for the multiplication of the last label on the right. -/
theorem loc_append (g : Gen Unit ℤ (InvGen coroot)) (A : List (Option Bool)) (c : Option Bool)
    (h : IsState (act root) okLabel (Gen.reg (invReg coroot) g) (Gen.dom (invDom coroot) g)
      (A ++ [c])) :
    loc k g (A ++ [c]) = join k labelMul (loc k g (A ++ [unitLabel (Gen.reg (invReg coroot) g)]))
      (Finsupp.single [c] 1) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · simp only [Gen.reg, Gen.dom] at h ⊢
    rcases isState_E_iff.1 h with ⟨rfl, c', hs⟩ | ⟨rfl, c', hs⟩
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [some c'] ++ [none] from hs) rfl
      obtain rfl : c = none := by simpa using hc
      cases c' <;> simp [loc, locDot, unitLabel, join_single_single, joinSingle, labelMul]
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [none] ++ [some c'] from hs) rfl
      obtain rfl : c = some c' := by simpa using hc
      cases c' <;> simp [loc, locDot, unitLabel, join_single_single, joinSingle, labelMul]
  · simp only [Gen.reg, Gen.dom] at h ⊢
    obtain ⟨rfl, c', hs⟩ := isState_EE_iff.1 h
    obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [none, some c'] ++ [none] from hs) rfl
    obtain rfl : c = none := by simpa using hc
    cases c' <;> simp [loc, locCross, unitLabel, join_single_single, joinSingle, labelMul]
  · simp only [Gen.reg, Gen.dom] at h ⊢
    rcases isState_nil_iff.1 h with ⟨rfl, c', hs⟩ | ⟨hlam, hs⟩
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [] ++ [some c'] from hs) rfl
      obtain rfl : c = some c' := by simpa using hc
      cases c' <;> simp [loc, locUnit, unitLabel, join_single_single, joinSingle, labelMul]
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [] ++ [none] from hs) rfl
      obtain rfl : c = none := by simpa using hc
      rcases hlam with rfl | rfl <;>
        simp [loc, locUnit, unitLabel, join_single_single, joinSingle, labelMul]
  · simp only [Gen.reg, Gen.dom] at h ⊢
    rcases isState_EF_iff.1 h with ⟨rfl, c₁, c₂, hs⟩ | ⟨rfl, c', hs⟩
    · obtain ⟨rfl, hc⟩ :=
        List.append_inj' (show A ++ [c] = [some c₁, none] ++ [some c₂] from hs) rfl
      obtain rfl : c = some c₂ := by simpa using hc
      cases c₁ <;> cases c₂ <;>
        simp [loc, locCounit, unitLabel, join_single_single, joinSingle, labelMul]
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [none, some c'] ++ [none] from hs) rfl
      obtain rfl : c = none := by simpa using hc
      cases c' <;> simp [loc, locCounit, unitLabel, join_single_single, joinSingle, labelMul]
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at h ⊢
    rcases isState_FE_iff.1 h with ⟨rfl, c₁, c₂, hs⟩ | ⟨rfl, c', hs⟩
    · obtain ⟨rfl, hc⟩ :=
        List.append_inj' (show A ++ [c] = [some c₁, none] ++ [some c₂] from hs) rfl
      obtain rfl : c = some c₂ := by simpa using hc
      cases c₁ <;> cases c₂ <;>
        simp [loc, locPsi, unitLabel, join_single_single, joinSingle, labelMul]
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [none, some c'] ++ [none] from hs) rfl
      obtain rfl : c = none := by simpa using hc
      simp [loc, locPsi, unitLabel]
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at h ⊢
    rcases isState_nil_iff.1 h with ⟨rfl, c', hs⟩ | ⟨hlam, hs⟩
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [] ++ [some c'] from hs) rfl
      obtain rfl : c = some c' := by simpa using hc
      simp [loc, locPhi, unitLabel]
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [] ++ [none] from hs) rfl
      obtain rfl : c = none := by simpa using hc
      rcases hlam with rfl | rfl
      · have h2 : unitLabel 2 = none := rfl
        simp only [loc, locPhi, h2, List.nil_append]
        split_ifs <;> simp [join_single_single, joinSingle, labelMul]
      · exact (Nat.not_lt_zero _ n.2).elim
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at h ⊢
    rcases isState_FE_iff.1 h with ⟨rfl, c₁, c₂, hs⟩ | ⟨rfl, c', hs⟩
    · obtain ⟨rfl, hc⟩ :=
        List.append_inj' (show A ++ [c] = [some c₁, none] ++ [some c₂] from hs) rfl
      obtain rfl : c = some c₂ := by simpa using hc
      simp [loc, locChi, unitLabel]
    · obtain ⟨rfl, hc⟩ := List.append_inj' (show A ++ [c] = [none, some c'] ++ [none] from hs) rfl
      obtain rfl : c = none := by simpa using hc
      have h2 : unitLabel (-2) = none := rfl
      cases c' <;> simp only [loc, locChi, h2, List.cons_append, List.nil_append] <;>
        split_ifs <;> simp [join_single_single, joinSingle, labelMul]

/-- The local operators are linear for the multiplication of the first label on the left. -/
theorem loc_cons (g : Gen Unit ℤ (InvGen coroot)) (c : Option Bool) (B : List (Option Bool))
    (h : IsState (act root) okLabel (Gen.reg (invReg coroot) g) (Gen.dom (invDom coroot) g)
      (c :: B)) :
    loc k g (c :: B) = join k labelMul (Finsupp.single [c] 1)
      (loc k g (unitLabel (wordAct (act root) (Gen.dom (invDom coroot) g)
        (Gen.reg (invReg coroot) g)) :: B)) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · simp only [Gen.reg, Gen.dom] at h ⊢
    rcases isState_E_iff.1 h with ⟨rfl, c', hs⟩ | ⟨rfl, c', hs⟩
    · cases hs
      cases c' <;> simp [loc, locDot, unitLabel, join_single_single, joinSingle, labelMul,
        wordAct_cons, act, root]
    · cases hs
      cases c' <;> simp [loc, locDot, unitLabel, join_single_single, joinSingle, labelMul,
        wordAct_cons, act, root]
  · simp only [Gen.reg, Gen.dom] at h ⊢
    obtain ⟨rfl, c', hs⟩ := isState_EE_iff.1 h
    cases hs
    cases c' <;> simp [loc, locCross, unitLabel, join_single_single, joinSingle, labelMul,
      wordAct_cons, act, root]
  · simp only [Gen.reg, Gen.dom] at h ⊢
    rcases isState_nil_iff.1 h with ⟨rfl, c', hs⟩ | ⟨hlam, hs⟩
    · cases hs
      cases c' <;> simp [loc, locUnit, unitLabel, join_single_single, joinSingle, labelMul]
    · cases hs
      rcases hlam with rfl | rfl <;>
        simp [loc, locUnit, unitLabel, join_single_single, joinSingle, labelMul]
  · simp only [Gen.reg, Gen.dom] at h ⊢
    rcases isState_EF_iff.1 h with ⟨rfl, c₁, c₂, hs⟩ | ⟨rfl, c', hs⟩
    · cases hs
      cases c₁ <;> cases c₂ <;>
        simp [loc, locCounit, unitLabel, join_single_single, joinSingle, labelMul,
          wordAct_cons, act, root]
    · cases hs
      cases c' <;> simp [loc, locCounit, unitLabel, join_single_single, joinSingle, labelMul,
        wordAct_cons, act, root]
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at h ⊢
    rcases isState_FE_iff.1 h with ⟨rfl, c₁, c₂, hs⟩ | ⟨rfl, c', hs⟩
    · cases hs
      cases c₁ <;> cases c₂ <;>
        simp [loc, locPsi, unitLabel, join_single_single, joinSingle, labelMul,
          wordAct_cons, act, root]
    · cases hs
      simp [loc, locPsi, unitLabel, wordAct_cons, act, root]
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at h ⊢
    rcases isState_nil_iff.1 h with ⟨rfl, c', hs⟩ | ⟨hlam, hs⟩
    · cases hs
      simp [loc, locPhi, unitLabel]
    · cases hs
      rcases hlam with rfl | rfl
      · have h2 : unitLabel 2 = none := rfl
        simp only [loc, locPhi, wordAct_nil, h2]
        split_ifs <;> simp [join_single_single, joinSingle, labelMul]
      · exact (Nat.not_lt_zero _ n.2).elim
  · simp only [Gen.reg, Gen.dom, invReg, invDom] at h ⊢
    rcases isState_FE_iff.1 h with ⟨rfl, c₁, c₂, hs⟩ | ⟨rfl, c', hs⟩
    · cases hs
      simp [loc, locChi, unitLabel, wordAct_cons, act, root]
    · cases hs
      have hw : wordAct (act root) [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] (-2 : ℤ) = -2 := by
        simp [wordAct_cons, act, root]
      have h2 : unitLabel (-2) = none := rfl
      cases c' <;> simp only [loc, locChi, hw, h2] <;> split_ifs <;>
        simp [join_single_single, joinSingle, labelMul]

/-- The local operators satisfy the interchange law for two generators side by side. -/
theorem loc_exch (g g' : Gen Unit ℤ (InvGen coroot)) (t : List (Option Bool))
    (hg : Gen.reg (invReg coroot) g =
      wordAct (act root) (Gen.dom (invDom coroot) g') (Gen.reg (invReg coroot) g'))
    (hg' : wordAct (act root) (Gen.dom (invDom coroot) g') (Gen.reg (invReg coroot) g') =
      wordAct (act root) (Gen.cod (invCod coroot) g') (Gen.reg (invReg coroot) g'))
    (ht : IsState (act root) okLabel (Gen.reg (invReg coroot) g')
      (Gen.dom (invDom coroot) g ++ Gen.dom (invDom coroot) g') t) :
    labelOp (loc k) (Gen.cod (invCod coroot) g).length 0 g'
        (labelOp (loc k) 0 (Gen.dom (invDom coroot) g').length g (Finsupp.single t 1)) =
      labelOp (loc k) 0 (Gen.cod (invCod coroot) g').length g
        (labelOp (loc k) (Gen.dom (invDom coroot) g).length 0 g' (Finsupp.single t 1)) :=
  labelOp_labelOp_of_join loc_mem_states labelMul_assoc unitLabel loc_append loc_cons hg hg' ht

/-- The operators of the state model satisfy the relations common to both 2-categories. -/
theorem stateOp_coreRel (b : ℤ) (x y : List (Letter Unit))
    {ρ : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot))}
    (hρ : ρ ∈ coreRel k root (fun _ _ => 0) b x y) (s : List (Option Bool))
    (hs : IsState (act root) okLabel b x s) :
    stateOp (loc k) ρ (Finsupp.single s 1) = 0 := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · obtain ⟨rfl, c, rfl⟩ := isState_EE_iff.1 hs
    cases c <;>
      simp [gen, stateOp_mul, labelOp_single, loc, locCross, Gen.dot, Gen.cross,
        wordAct_cons, act, root, KLRAlgebra.evalTwo]
  · exact absurd rfl hij
  · exact absurd rfl hij
  · obtain ⟨rfl, c, rfl⟩ := isState_EE_iff.1 hs
    cases c <;>
      simp [gen, stateOp_mul, labelOp_single, loc, locDot, locCross, Gen.dot, Gen.cross,
        wordAct_cons, act, root]
  · obtain ⟨rfl, c, rfl⟩ := isState_EE_iff.1 hs
    cases c <;>
      simp [gen, stateOp_mul, labelOp_single, loc, locDot, locCross, Gen.dot, Gen.cross,
        wordAct_cons, act, root]
  · exact absurd hs not_isState_EEE
  · exact absurd hs not_isState_EEE
  · rcases isState_E_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> cases c <;>
      simp [gen, stateOp_mul, labelOp_single, loc, locUnit, locCounit, Gen.unit, Gen.counit,
        wordAct_cons, act, root]
  · rcases isState_F_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> cases c <;>
      simp [gen, stateOp_mul, labelOp_single, loc, locUnit, locCounit, Gen.unit, Gen.counit,
        wordAct_cons, act, root]

/-- A sum over the indices below `⟨h, 2⟩ = 2` has two terms. -/
theorem sum_coroot_two {M : Type*} [AddCommMonoid M] (i : Unit)
    (f : Fin (coroot i (2 : ℤ)).toNat → M) :
    ∑ n, f n = f ⟨0, Nat.zero_lt_two⟩ + f ⟨1, Nat.one_lt_two⟩ :=
  Fin.sum_univ_two f

/-- A sum over the indices below `-⟨h, -2⟩ = 2` has two terms. -/
theorem sum_neg_coroot_neg_two {M : Type*} [AddCommMonoid M] (i : Unit)
    (f : Fin (-coroot i (-2 : ℤ)).toNat → M) :
    ∑ n, f n = f ⟨0, Nat.zero_lt_two⟩ + f ⟨1, Nat.one_lt_two⟩ :=
  Fin.sum_univ_two f

/-- A sum over the indices below `⟨h, 0⟩ = 0` is empty. -/
theorem sum_coroot_zero {M : Type*} [AddCommMonoid M] (i : Unit)
    (f : Fin (coroot i (0 : ℤ)).toNat → M) : ∑ n, f n = 0 :=
  Fin.sum_univ_zero f

/-- A sum over the indices below `-⟨h, 0⟩ = 0` is empty. -/
theorem sum_neg_coroot_zero {M : Type*} [AddCommMonoid M] (i : Unit)
    (f : Fin (-coroot i (0 : ℤ)).toNat → M) : ∑ n, f n = 0 :=
  Fin.sum_univ_zero f

/-- An index below `⟨h, 2⟩ = 2` is zero or one. -/
theorem eq_coroot_two (i : Unit) (n : Fin (coroot i (2 : ℤ)).toNat) :
    n = ⟨0, Nat.zero_lt_two⟩ ∨ n = ⟨1, Nat.one_lt_two⟩ := by
  obtain ⟨n, hn⟩ := n
  have h2 : n < 2 := hn
  rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
  · obtain rfl : n = 0 := by omega
    exact Or.inl rfl
  · exact Or.inr rfl

/-- An index below `-⟨h, -2⟩ = 2` is zero or one. -/
theorem eq_neg_coroot_neg_two (i : Unit) (n : Fin (-coroot i (-2 : ℤ)).toNat) :
    n = ⟨0, Nat.zero_lt_two⟩ ∨ n = ⟨1, Nat.one_lt_two⟩ := by
  obtain ⟨n, hn⟩ := n
  have h2 : n < 2 := hn
  rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
  · obtain rfl : n = 0 := by omega
    exact Or.inl rfl
  · exact Or.inr rfl

/-- The operators of the state model satisfy the relations that invert the maps `σ` and `ρ`. -/
theorem stateOp_invRel (b : ℤ) (x y : List (Letter Unit))
    {ρ : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot))}
    (hρ : ρ ∈ invRel k root coroot b x y) (s : List (Option Bool))
    (hs : IsState (act root) okLabel b x s) :
    stateOp (loc k) ρ (Finsupp.single s 1) = 0 := by
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · exact absurd rfl hij
  · exact absurd rfl hij
  · rcases isState_EF_iff.1 hs with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · rw [sum_coroot_zero]
      cases c₁ <;> cases c₂ <;>
        simp [sigma, psi, gen, stateOp_mul, labelOp_single, loc, locUnit, locCounit, locCross,
          locPsi, Gen.unit, Gen.counit, Gen.cross, Gen.extra, wordAct_cons, act, root]
    · rw [sum_coroot_two]
      cases c <;>
        simp [sigma, psi, phi, gen, stateOp_mul, labelOp_single, loc, locUnit, locCounit,
          locPhi, locDot, Gen.unit, Gen.counit, Gen.cross, Gen.dot, Gen.extra,
          wordAct_cons, act, root]
  · rcases isState_FE_iff.1 hs with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩
    · rw [sum_neg_coroot_zero]
      cases c₁ <;> cases c₂ <;>
        simp [sigma, psi, gen, stateOp_mul, labelOp_single, loc, locUnit, locCounit, locCross,
          locPsi, Gen.unit, Gen.counit, Gen.cross, Gen.extra, wordAct_cons, act, root]
    · rw [sum_neg_coroot_neg_two]
      cases c <;>
        simp [sigma, psi, chi, gen, stateOp_mul, labelOp_single, loc, locUnit, locPsi, locChi,
          locDot, Gen.unit, Gen.counit, Gen.cross, Gen.dot, Gen.extra, wordAct_cons, act, root]
  · rcases isState_FE_iff.1 hs with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      exact (Nat.not_lt_zero _ n.2).elim
  · rcases isState_nil_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (Nat.not_lt_zero _ n.2).elim
    · rcases eq_coroot_two i n with rfl | rfl <;>
        simp [sigma, phi, gen, stateOp_mul, labelOp_single, loc, locUnit, locPhi, Gen.unit,
          Gen.counit, Gen.cross, Gen.extra, wordAct_cons, act, root]
    · exact (Nat.not_lt_zero _ n.2).elim
  · rcases isState_nil_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (Nat.not_lt_zero _ n.2).elim
    · rcases eq_coroot_two i n with rfl | rfl <;> rcases eq_coroot_two i m with rfl | rfl <;>
        first
        | exact absurd rfl hmn
        | simp [phi, gen, stateOp_mul, labelOp_single, loc, locCounit, locDot,
            locPhi, Gen.counit, Gen.dot, Gen.extra, wordAct_cons, act, root]
    · exact (Nat.not_lt_zero _ n.2).elim
  · rcases isState_nil_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (Nat.not_lt_zero _ n.2).elim
    · rcases eq_coroot_two i n with rfl | rfl <;>
        simp [phi, gen, stateOp_mul, labelOp_single, loc, locCounit, locDot,
          locPhi, Gen.counit, Gen.dot, Gen.extra, wordAct_cons, act, root]
    · exact (Nat.not_lt_zero _ n.2).elim
  · rcases isState_EF_iff.1 hs with ⟨rfl, c₁, c₂, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      exact (Nat.not_lt_zero _ n.2).elim
  · rcases isState_nil_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (Nat.not_lt_zero _ n.2).elim
    · exact (Nat.not_lt_zero _ n.2).elim
    · rcases eq_neg_coroot_neg_two i n with rfl | rfl <;>
        simp [psi, gen, stateOp_mul, labelOp_single, loc, locUnit, locDot, locPsi, Gen.unit,
          Gen.dot, Gen.extra]
  · rcases isState_nil_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (Nat.not_lt_zero _ n.2).elim
    · exact (Nat.not_lt_zero _ n.2).elim
    · rcases eq_neg_coroot_neg_two i n with rfl | rfl <;>
        rcases eq_neg_coroot_neg_two i m with rfl | rfl <;>
        first
        | exact absurd rfl hmn
        | simp [chi, gen, stateOp_mul, labelOp_single, loc, locUnit, locDot, locChi, Gen.unit,
            Gen.dot, Gen.extra]
  · rcases isState_nil_iff.1 hs with ⟨rfl, c, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (Nat.not_lt_zero _ n.2).elim
    · exact (Nat.not_lt_zero _ n.2).elim
    · rcases eq_neg_coroot_neg_two i n with rfl | rfl <;>
        simp [chi, gen, stateOp_mul, labelOp_single, loc, locUnit, locDot, locChi, Gen.unit,
          Gen.dot, Gen.extra]

/-- The operators of the state model satisfy all the relations of Rouquier's 2-category. -/
theorem stateOp_rel (b : ℤ) (x y : List (Letter Unit))
    (ρ : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot)))
    (hρ : ρ ∈ coreRel k root (fun _ _ => 0) b x y ∪ invRel k root coroot b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) b x y) (s : List (Option Bool))
    (hs : IsState (act root) okLabel b x s) :
    stateOp (loc k) ρ (Finsupp.single s 1) = 0 :=
  hρ.elim (fun h => stateOp_coreRel b x y h s hs) (fun h => stateOp_invRel b x y h s hs)

/-- The graded dimensions of the three-dimensional representation of `sl₂` on Rouquier's
2-category of `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the identity,
`Q = 0`, any symmetrizer): for every integer `c` there is an additive map from the morphisms
from `a` to `b` of the split Grothendieck category of the shifted 1-morphisms to `k` that sends
the class `[f{t}]` to the number of the states of degree `c - t` of the word `f`. -/
theorem exists_stateCount_A (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))
    (a b c : ℤ) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (A.obj k root coroot (fun _ _ => 0) a)) :
          SplitGrothendieck (Shifted (A k root coroot (fun _ _ => 0)))) ⟶
        SplitGrothendieck.mk (Shifted.mk (A.obj k root coroot (fun _ _ => 0) b))) →+ k,
      ∀ (f : A.obj k root coroot (fun _ _ => 0) a ⟶ A.obj k root coroot (fun _ _ => 0) b)
        (t : ℤ),
        χ (SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _)
            (Grading.id_mem _)) =
          ((statesOfDeg (act root) okLabel (ldeg C) a f.1 (c - t)).card : k) := by
  let _ := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
  obtain ⟨χ, hχ⟩ := exists_stateTrace (k := k) loc_mem_states loc_exch stateOp_rel
    (loc_mem_deg C)
    (fun lam x y _ hρ _ => hρ.elim
      (coreRel_homogeneous (invDeg C coroot) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
        (fun _ => rfl) lam x y) (invRel_homogeneous hα lam x y)) a b c
  refine ⟨χ, fun f t => ?_⟩
  exact (hχ f t (𝟙 f) _ _).trans (stateTrace_id _ _ _ _ _)

/-- The states of the word `E E` at the weight `-2` have the degrees `-d` and `d`. -/
theorem labelsDeg_of_isState_EE (C : QuantumGroup.CartanDatum Unit) {s : List (Option Bool)}
    (hs : IsState (act root) okLabel (-2 : ℤ) [(1, ()), (1, ())] s) :
    labelsDeg (ldeg C) s = -(C.d () : ℤ) ∨ labelsDeg (ldeg C) s = (C.d () : ℤ) := by
  obtain ⟨-, c, rfl⟩ := isState_EE_iff.1 hs
  cases c <;> simp [labelsDeg, ldeg]

/-- The word `E E` at the weight `-2` has exactly one state of degree `d`. -/
theorem card_statesOfDeg_EE (C : QuantumGroup.CartanDatum Unit) :
    (statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ()), (1, ())] (C.d () : ℤ)).card =
      1 := by
  have hd : (0 : ℤ) < (C.d () : ℤ) := by exact_mod_cast C.d_pos ()
  refine Finset.card_eq_one.2 ⟨[none, some true, none], ?_⟩
  ext s
  rw [mem_statesOfDeg, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hdeg⟩
    obtain ⟨-, c, rfl⟩ := isState_EE_iff.1 hs
    cases c
    · simp [labelsDeg, ldeg] at hdeg
      omega
    · rfl
  · rintro rfl
    exact ⟨isState_EE_iff.2 ⟨rfl, true, rfl⟩, by simp [labelsDeg, ldeg]⟩

/-- The word `E E` at the weight `-2` has exactly one state of degree `-d`. -/
theorem card_statesOfDeg_EE_neg (C : QuantumGroup.CartanDatum Unit) :
    (statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ()), (1, ())] (-(C.d () : ℤ))).card =
      1 := by
  have hd : (0 : ℤ) < (C.d () : ℤ) := by exact_mod_cast C.d_pos ()
  refine Finset.card_eq_one.2 ⟨[none, some false, none], ?_⟩
  ext s
  rw [mem_statesOfDeg, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hdeg⟩
    obtain ⟨-, c, rfl⟩ := isState_EE_iff.1 hs
    cases c
    · rfl
    · simp [labelsDeg, ldeg] at hdeg
      omega
  · rintro rfl
    exact ⟨isState_EE_iff.2 ⟨rfl, false, rfl⟩, by simp [labelsDeg, ldeg]⟩

/-- In Rouquier's 2-category of `sl₂` over a nontrivial commutative ring, for instance a field,
the 1-morphism `E E 1_{-2}` has not the class of one of its shifts in the graded split
Grothendieck category: `[E E 1_{-2}{t}] = [E E 1_{-2}]` only if `t = 0`. -/
theorem classOfShiftedIdem_E_E_shift_injective (k : Type*) [CommRing k] [Nontrivial k]
    (C : QuantumGroup.CartanDatum Unit) (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))
    (t : ℤ) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
          A.E k root coroot (fun _ _ => 0) () 0 2 rfl) t (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl ≫
          A.E k root coroot (fun _ _ => 0) () 0 2 rfl) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) → t = 0 := by
  intro h
  have hd : (0 : ℤ) < (C.d () : ℤ) := by exact_mod_cast C.d_pos ()
  have key : ∀ c : ℤ, c = (C.d () : ℤ) ∨ c = -(C.d () : ℤ) →
      c - t = -(C.d () : ℤ) ∨ c - t = (C.d () : ℤ) := by
    intro c hc
    obtain ⟨χ, hχ⟩ := exists_stateCount_A (k := k) C hα hQ (-2) 2 c
    have h1 := congrArg χ h
    rw [hχ, hχ, sub_zero] at h1
    have h2 : (statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ()), (1, ())] c).card =
        1 := by
      rcases hc with rfl | rfl
      · exact card_statesOfDeg_EE C
      · exact card_statesOfDeg_EE_neg C
    have h3 : (statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ()), (1, ())]
        (c - t)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h4 : ((statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ()), (1, ())]
          (c - t)).card : k) = 1 := by
        refine Eq.trans ?_ (h1.trans ?_)
        · rfl
        · have : ((statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ()), (1, ())]
              c).card : k) = 1 := by
            rw [h2, Nat.cast_one]
          exact this
      rw [h0, Finset.card_empty, Nat.cast_zero] at h4
      exact zero_ne_one h4
    obtain ⟨s, hs⟩ := h3
    obtain ⟨hs1, hs2⟩ := mem_statesOfDeg.1 hs
    rw [← hs2]
    exact labelsDeg_of_isState_EE C hs1
  have k1 := key _ (Or.inl rfl)
  have k2 := key _ (Or.inr rfl)
  omega

end Local

end KacMoody.RankOne
