import Canon.AlgebraicTopology.Operad.Colored
import Canon.Lemmas.FurtherNotions.KFlatTuples.Reorder
import Mathlib.Data.Sigma.Order

/-!
# The coloured operad of K-flat complexes

The multilinear maps from finitely many complexes of sheaves of modules on a scheme to a complex are
the operations of a coloured operad: their inputs can be numbered in another way, with the Koszul
sign of the change of order, and multilinear maps can be substituted in a multilinear map.

## Main definitions and results

* `FurtherNotions.KFlatTuples.Operation`: operations, with `Operation.relabel`, `Operation.id` and
  `Operation.comp`.
* `FurtherNotions.KFlatTuples.Operation.comp_numbered_app`: the values of a substitution.
* `FurtherNotions.KFlatTuples.colouredOperad`: the coloured operad of K-flat complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ComplexMultilinearMap

noncomputable section

namespace FurtherNotions.KFlatTuples

variable {X : Scheme.{u}} {κ κ' : Type} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- A numbering of a finite type. -/
abbrev numbering (I : Type) [Finite I] : Fin (Nat.card I) ≃ I :=
  (Finite.equivFin I).symm

/-- An operation from finitely many complexes of sheaves of modules to a complex: a multilinear map,
in the order of a fixed numbering of the inputs. -/
def Operation {I : Type} [Finite I] (K : I → CochainComplex X.Modules ℤ)
    (L : CochainComplex X.Modules ℤ) : Type u :=
  ComplexMultilinearMap (𝟙 X) (fun a => K (numbering I a)) L

namespace Operation

section Numberings

variable {I : Type} [Finite I] {K : I → CochainComplex X.Modules ℤ}
  {L : CochainComplex X.Modules ℤ}

/-- The multilinear map of an operation for a numbering of its inputs. -/
def numbered (φ : Operation K L) (e : κ ≃ I) : ComplexMultilinearMap (𝟙 X) (fun a => K (e a)) L :=
  reorder (numbering I) e φ

/-- The operation with a given multilinear map for a numbering of its inputs. -/
def ofNumbered (e : κ ≃ I) (ψ : ComplexMultilinearMap (𝟙 X) (fun a => K (e a)) L) :
    Operation K L :=
  reorder e (numbering I) ψ

theorem numbered_ofNumbered (e : κ ≃ I) (e' : κ' ≃ I)
    (ψ : ComplexMultilinearMap (𝟙 X) (fun a => K (e a)) L) :
    (ofNumbered e ψ).numbered e' = reorder e e' ψ :=
  reorder_reorder _ _ _ _

theorem ofNumbered_numbered (φ : Operation K L) (e : κ ≃ I) : ofNumbered e (φ.numbered e) = φ :=
  (reorder_reorder _ _ _ _).trans (reorder_self _ _)

theorem numbered_numbering (φ : Operation K L) : φ.numbered (numbering I) = φ :=
  reorder_self _ _

theorem reorder_numbered (φ : Operation K L) (e : κ ≃ I) (e' : κ' ≃ I) :
    reorder e e' (φ.numbered e) = φ.numbered e' :=
  reorder_reorder _ _ _ _

theorem numbered_injective (e : κ ≃ I) :
    Function.Injective fun φ : Operation K L => φ.numbered e := fun φ φ' h => by
  rw [← φ.ofNumbered_numbered e, show φ.numbered e = φ'.numbered e from h, ofNumbered_numbered]

/-- Operations with the same values for one numbering of the inputs are equal. -/
theorem ext_numbered {φ φ' : Operation K L} (e : κ ≃ I)
    (h : ∀ U (x : ∀ i, GradedSection (K i) U) n, (φ.numbered e).app U (fun a => x (e a)) n =
      (φ'.numbered e).app U (fun a => x (e a)) n) : φ = φ' :=
  numbered_injective e (ext_sections e h)

/-- In an order of the inputs the operations are the multilinear maps. -/
def equivMultilinear [Fintype I] [LinearOrder I] :
    Operation K L ≃ ComplexMultilinearMap (𝟙 X) K L where
  toFun φ := φ.numbered (.refl I)
  invFun := ofNumbered (.refl I)
  left_inv φ := φ.ofNumbered_numbered _
  right_inv _ := (numbered_ofNumbered _ _ _).trans (reorder_self _ _)

/-! ### Relabelling -/

variable {I' : Type} [Finite I']

/-- The operation with its inputs labelled by another type. -/
def relabel (r : I' ≃ I) (φ : Operation K L) : Operation (fun i => K (r i)) L :=
  φ.numbered ((numbering I').trans r)

theorem relabel_numbered (r : I' ≃ I) (φ : Operation K L) (e : κ ≃ I') :
    (relabel r φ).numbered e = φ.numbered (e.trans r) := by
  refine ext_sections (K := fun i => K (r i)) e fun U x n => ?_
  obtain ⟨x, rfl⟩ := exists_sections r x
  rw [← φ.reorder_numbered ((numbering I').trans r) (e.trans r)]
  refine (reorder_app (K := fun i => K (r i)) _ _ _ U (fun i => x (r i)) n).trans ?_
  refine Eq.trans ?_ (reorder_app (K := K) _ _ _ U x n).symm
  simp only [Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The values of a relabelled operation. -/
theorem relabel_numbered_app (r : I' ≃ I) (φ : Operation K L) (e : κ ≃ I') (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    ((relabel r φ).numbered e).app U (fun a => x (r (e a))) n =
      (φ.numbered (e.trans r)).app U (fun a => x (r (e a))) n :=
  congrArg (fun ψ : ComplexMultilinearMap (𝟙 X) (fun a => K (r (e a))) L =>
    ψ.app U (fun a => x (r (e a))) n) (relabel_numbered r φ e)

/-- The values of a relabelled operation, as homogeneous sections. -/
theorem relabel_numbered_out (r : I' ≃ I) (φ : Operation K L) (e : κ ≃ I') (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) :
    ((relabel r φ).numbered e).out U (fun a => x (r (e a))) =
      (φ.numbered (e.trans r)).out U fun a => x (r (e a)) :=
  congrArg (fun ψ : ComplexMultilinearMap (𝟙 X) (fun a => K (r (e a))) L =>
    ψ.out U fun a => x (r (e a))) (relabel_numbered r φ e)

theorem relabel_refl (φ : Operation K L) : relabel (.refl I) φ = φ :=
  numbered_injective (numbering I) (relabel_numbered (.refl I) φ (numbering I))

theorem relabel_relabel {I'' : Type} [Finite I''] (r : I' ≃ I) (s : I'' ≃ I')
    (φ : Operation K L) : relabel s (relabel r φ) = relabel (s.trans r) φ :=
  numbered_injective (numbering I'') <| (relabel_numbered s (relabel r φ) _).trans <|
    (relabel_numbered r φ _).trans (relabel_numbered (s.trans r) φ _).symm

end Numberings

/-! ### Identities -/

section Identities

/-- The identity operation of a complex. -/
def id (L : CochainComplex X.Modules ℤ) : Operation (fun _ : PUnit => L) L :=
  ofNumbered (.refl PUnit) (ofUnique fun _ : PUnit => L)

theorem id_numbered_app (L : CochainComplex X.Modules ℤ) (e : κ ≃ PUnit) (U : X.Opens)
    (x : GradedSection L U) (n : ℤ) :
    ((id L).numbered e).app U (fun _ => x) n = x.component n := by
  refine (congrArg (fun ψ : ComplexMultilinearMap (𝟙 X) (fun _ : κ => L) L =>
    ψ.app U (fun _ => x) n) (numbered_ofNumbered _ _ _)).trans ?_
  refine (reorder_app (K := fun _ : PUnit => L) _ _ _ U (fun _ => x) n).trans ?_
  rw [KFlatTuple.koszulExponent_eq_zero _ _ fun p q _ h => lt_irrefl _ h, Int.negOnePow_zero,
    one_smul]
  rfl

theorem id_numbered_out (L : CochainComplex X.Modules ℤ) (e : κ ≃ PUnit) (U : X.Opens)
    (x : GradedSection L U) : ((id L).numbered e).out U (fun _ => x) = x := by
  refine (out_eq _ U _ ((Equiv.sum_comp e fun _ => x.1).trans (Fintype.sum_unique _))).trans ?_
  exact Sigma.ext rfl
    (heq_of_eq ((id_numbered_app L e U x _).trans (GradedSection.component_self x)))

end Identities

/-! ### Numberings of pairs -/

section Pairs

variable {J : Type} {I : J → Type} {μ : Type} {σ : J → Type}

/-- The numbering of pairs in the lexicographic order. -/
def lexNumbering (b : μ ≃ J) (b' : ∀ j, σ j ≃ I j) : (Σₗ a : μ, σ (b a)) ≃ Σ j, I j :=
  ofLex.trans (Equiv.sigmaCongr b fun a => b' (b a))

theorem lexNumbering_symm (b : μ ≃ J) (b' : ∀ j, σ j ≃ I j) (a : μ) (k : σ (b a)) :
    (lexNumbering b b').symm ⟨b a, b' (b a) k⟩ = toLex ⟨a, k⟩ :=
  (Equiv.symm_apply_eq _).2 rfl

variable [LinearOrder μ] [∀ j, LinearOrder (σ j)] (b : μ ≃ J) (b' : ∀ j, σ j ≃ I j)

/-- Pairs with the same first entry have the order of their second entries. -/
theorem lexNumbering_lt_iff {j : J} {i i' : I j} :
    (lexNumbering b b').symm ⟨j, i⟩ < (lexNumbering b b').symm ⟨j, i'⟩ ↔
      (b' j).symm i < (b' j).symm i' := by
  obtain ⟨a, rfl⟩ := b.surjective j
  obtain ⟨k, rfl⟩ := (b' _).surjective i
  obtain ⟨k', rfl⟩ := (b' _).surjective i'
  rw [lexNumbering_symm, lexNumbering_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨?_, fun h => Sigma.Lex.right _ _ h⟩
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
  exacts [(lt_irrefl _ h).elim, h]

/-- Pairs with different first entries have the order of these. -/
theorem lexNumbering_lt_iff_of_ne {p q : Σ j, I j} (h : p.1 ≠ q.1) :
    (lexNumbering b b').symm p < (lexNumbering b b').symm q ↔ b.symm p.1 < b.symm q.1 := by
  obtain ⟨j, i⟩ := p
  obtain ⟨j', i'⟩ := q
  obtain ⟨a, rfl⟩ := b.surjective j
  obtain ⟨k, rfl⟩ := (b' _).surjective i
  obtain ⟨a', rfl⟩ := b.surjective j'
  obtain ⟨k', rfl⟩ := (b' _).surjective i'
  rw [lexNumbering_symm, lexNumbering_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨?_, fun h => Sigma.Lex.left _ _ h⟩
  rintro (⟨_, _, h'⟩ | ⟨_, _, h'⟩)
  exacts [h', (h rfl).elim]

/-- There is a numbering of pairs that is sorted by the first entries and, among pairs with the same
first entry, by the second ones. -/
theorem exists_sorted [Fintype μ] [∀ j, Fintype (σ j)] :
    ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (e : κ ≃ Σ j, I j),
      (∀ j (i i' : I j), e.symm ⟨j, i⟩ < e.symm ⟨j, i'⟩ ↔ (b' j).symm i < (b' j).symm i') ∧
      ∀ p q, e.symm p < e.symm q → ¬ b.symm q.1 < b.symm p.1 := by
  refine ⟨_, inferInstance, inferInstance, lexNumbering b b',
    fun _ _ _ => lexNumbering_lt_iff _ _, fun p q h => ?_⟩
  by_cases hj : p.1 = q.1
  · rw [hj]
    exact lt_irrefl _
  · exact lt_asymm ((lexNumbering_lt_iff_of_ne b b' hj).1 h)

/-- The Koszul sign that sorts the variables into blocks does not depend on the way in which they
are sorted: first all of them lexicographically, and then those of each block and the blocks. -/
theorem koszulExponent_lexNumbering {μ' : Type} {σ' : J → Type} [Fintype μ] [Fintype μ']
    [LinearOrder μ'] [∀ j, Fintype (σ j)] [∀ j, Fintype (σ' j)] [∀ j, LinearOrder (σ' j)]
    (c : μ' ≃ J) (c' : ∀ j, σ' j ≃ I j) (e : κ ≃ Σ j, I j)
    (h : ∀ j (i i' : I j), e.symm ⟨j, i⟩ < e.symm ⟨j, i'⟩ ↔ (b' j).symm i < (b' j).symm i')
    (d : (Σ j, I j) → ℤ) (D : J → ℤ) (hD : ∀ j, D j = ∑ k, d ⟨j, b' j k⟩) :
    (koszulExponent (fun a => (lexNumbering c c').symm (e a)) (fun a => d (e a)) +
        (∑ a, koszulExponent (fun k => (b' (c a)).symm (c' (c a) k)) fun k => d ⟨c a, c' (c a) k⟩) +
        koszulExponent (fun a => b.symm (c a)) fun a => D (c a)).negOnePow =
      (koszulExponent (fun a => b.symm (e a).1) fun a => d (e a)).negOnePow := by
  classical
  let : Fintype J := Fintype.ofEquiv μ b
  let (j : J) : Fintype (I j) := Fintype.ofEquiv (σ j) (b' j)
  have h₂ : (∑ a, koszulExponent (fun k => (b' (c a)).symm (c' (c a) k))
      fun k => d ⟨c a, c' (c a) k⟩) = ∑ p, ∑ q, if p.1 = q.1 ∧
        (lexNumbering c c').symm q < (lexNumbering c c').symm p ∧ e.symm p < e.symm q then
          d p * d q else 0 := by
    rw [Equiv.sum_comp c fun j => koszulExponent (fun k => (b' j).symm (c' j k))
      fun k => d ⟨j, c' j k⟩, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [koszulExponent_eq (b' j) (c' j) fun i => d ⟨j, i⟩]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single j (fun j' _ hj =>
      Finset.sum_eq_zero fun i' _ => if_neg fun h => hj h.1.symm) (by simp)]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [true_and, lexNumbering_lt_iff, h]
  have h₃ : (koszulExponent (fun a => b.symm (c a)) fun a => D (c a)) =
      ∑ p : Σ j, I j, ∑ q : Σ j, I j, if c.symm q.1 < c.symm p.1 ∧ b.symm p.1 < b.symm q.1 then
        d p * d q else 0 := by
    have hD' : ∀ j, D j = ∑ i, d ⟨j, i⟩ := fun j =>
      (hD j).trans (Equiv.sum_comp (b' j) fun i => d ⟨j, i⟩)
    rw [koszulExponent_eq b c D, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [hD', hD', Finset.sum_mul_sum]
    · simp
  have h₄ : (koszulExponent (fun a => b.symm (e a).1) fun a => d (e a)) =
      ∑ p, ∑ q, if e.symm q < e.symm p ∧ b.symm p.1 < b.symm q.1 then d p * d q else 0 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
  rw [koszulExponent_eq (lexNumbering c c') e d, h₂, h₃, h₄, Int.negOnePow_eq_iff]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine even_sum_sum _ (fun p => by simp) fun p q hpq => ?_
  have he := e.symm.injective.ne hpq
  by_cases hj : p.1 = q.1
  · have hl := (lexNumbering c c').symm.injective.ne hpq
    rcases he.lt_or_gt with he | he <;> rcases hl.lt_or_gt with hl | hl <;>
      simp [he, hl, he.not_gt, hl.not_gt, hj, mul_comm]
  · have hc := c.symm.injective.ne hj
    have hb := b.symm.injective.ne hj
    simp only [lexNumbering_lt_iff_of_ne _ _ hj, lexNumbering_lt_iff_of_ne _ _ (Ne.symm hj)]
    rcases he.lt_or_gt with he | he <;> rcases hb.lt_or_gt with hb | hb <;>
      rcases hc.lt_or_gt with hc | hc <;>
      simp [he, hb, hc, he.not_gt, hb.not_gt, hc.not_gt, hj, Ne.symm hj, mul_comm]

end Pairs

/-! ### Substitution -/

section Substitution

variable {J : Type} {I : J → Type} [Finite J] [∀ j, Finite (I j)]
  {K : ∀ j, I j → CochainComplex X.Modules ℤ} {M : J → CochainComplex X.Modules ℤ}
  {N : CochainComplex X.Modules ℤ}

theorem strictMono_toLex {α : Type} {β : α → Type} [Preorder α] [∀ a, Preorder (β a)] (a : α) :
    StrictMono fun k : β a => (toLex ⟨a, k⟩ : Σₗ a, β a) := fun _ _ h =>
  Sigma.Lex.right _ _ h

/-- Substitution of operations in an operation. -/
def comp (φ : ∀ j, Operation (K j) (M j)) (ω : Operation M N) :
    Operation (fun p : Σ j, I j => K p.1 p.2) N :=
  ofNumbered (lexNumbering (numbering J) fun j => numbering (I j))
    (ComplexMultilinearMap.comp (f := 𝟙 X) (g := 𝟙 X)
      (σ := fun a => Fin (Nat.card (I (numbering J a)))) (M := fun a => M (numbering J a)) toLex
      strictMono_toLex (fun a => φ (numbering J a)) ω)

variable {μ : Type} {σ : J → Type} [Fintype μ] [LinearOrder μ] [∀ j, Fintype (σ j)]
  [∀ j, LinearOrder (σ j)] (φ : ∀ j, Operation (K j) (M j)) (ω : Operation M N) (b : μ ≃ J)
  (b' : ∀ j, σ j ≃ I j) (e : κ ≃ Σ j, I j)
  (h : ∀ j (i i' : I j), e.symm ⟨j, i⟩ < e.symm ⟨j, i'⟩ ↔ (b' j).symm i < (b' j).symm i')
  (U : X.Opens) (x : ∀ j i, GradedSection (K j i) U)

include h

/-- The values of a substitution: the outer operation on the values of the inner ones, with the
Koszul sign that sorts the variables into blocks. -/
theorem comp_numbered_app (n : ℤ) :
    ((comp φ ω).numbered e).app U (fun a => x (e a).1 (e a).2) n =
      (koszulExponent (fun a => b.symm (e a).1) fun a => (x (e a).1 (e a).2).1).negOnePow •
        (ω.numbered b).app U
          (fun a => ((φ (b a)).numbered (b' (b a))).out U fun k => x (b a) (b' (b a) k)) n := by
  let c := numbering J
  let c' (j : J) := numbering (I j)
  let y (j : J) : GradedSection (M j) U := ((φ j).numbered (b' j)).out U fun k => x j (b' j k)
  let w (j : J) : ℤ := koszulExponent (fun k => (b' j).symm (c' j k)) fun k => (x j (c' j k)).1
  have hy : ∀ j, (((φ j).out U fun k => x j (c' j k)) : GradedSection (M j) U) =
      ⟨(y j).1, (w j).negOnePow • (y j).2⟩ := fun j => by
    let : Fintype (I j) := Fintype.ofFinite _
    have hs : ∑ k, (x j (c' j k)).1 = (y j).1 :=
      (Equiv.sum_comp (c' j) fun i => (x j i).1).trans
        (Equiv.sum_comp (b' j) fun i => (x j i).1).symm
    refine (out_eq (φ j) U _ hs).trans (Sigma.ext rfl (heq_of_eq ?_))
    have h := reorder_app (b' j) (c' j) ((φ j).numbered (b' j)) U (x j) (y j).1
    rwa [reorder_numbered, numbered_numbering] at h
  have h₁ : ((comp φ ω).numbered e).app U (fun a => x (e a).1 (e a).2) n =
      (koszulExponent (fun a => (lexNumbering c c').symm (e a))
        fun a => (x (e a).1 (e a).2).1).negOnePow •
        ω.app U (fun a => (φ (c a)).out U fun k => x (c a) (c' (c a) k)) n := by
    refine (congrArg (fun ψ : ComplexMultilinearMap (𝟙 X) (fun a => K (e a).1 (e a).2) N =>
      ψ.app U (fun a => x (e a).1 (e a).2) n) (numbered_ofNumbered _ _ _)).trans ?_
    refine (reorder_app (K := fun p : Σ j, I j => K p.1 p.2) _ _ _ U (fun p => x p.1 p.2)
      n).trans (congrArg _ ?_)
    refine (congrArg (fun t : ℤ => t.negOnePow • _) (KFlatTuple.koszulExponent_eq_zero _ _
      fun p q h h' => ?_)).trans ((congrArg (· • _) Int.negOnePow_zero).trans (one_smul _ _))
    rcases h with (⟨_, _, h⟩ | ⟨_, _, h⟩)
    exacts [lt_asymm h h', lt_irrefl _ h']
  have h₂ : ω.app U (fun a => y (c a)) n = (koszulExponent (fun a => b.symm (c a))
      fun a => (y (c a)).1).negOnePow • (ω.numbered b).app U (fun a => y (b a)) n := by
    have h := reorder_app b c (ω.numbered b) U y n
    rwa [reorder_numbered, numbered_numbering] at h
  rw [h₁, funext fun a => hy (c a)]
  refine (congrArg _ (app_negOnePow_smul ω U (fun a => y (c a)) (fun a => w (c a)) n)).trans ?_
  rw [h₂, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact congrArg (· • _) (koszulExponent_lexNumbering b b' c c' e h (fun p => (x p.1 p.2).1)
    (fun j => (y j).1) fun j => rfl)

variable (h' : ∀ p q, e.symm p < e.symm q → ¬ b.symm q.1 < b.symm p.1)

include h'

/-- The values of a substitution on variables that are sorted into blocks have no sign. -/
theorem comp_numbered_app_of_sorted (n : ℤ) :
    ((comp φ ω).numbered e).app U (fun a => x (e a).1 (e a).2) n =
      (ω.numbered b).app U
        (fun a => ((φ (b a)).numbered (b' (b a))).out U fun k => x (b a) (b' (b a) k)) n := by
  rw [comp_numbered_app φ ω b b' e h, KFlatTuple.koszulExponent_eq_zero _ _ fun p q hpq => h' _ _
    (by simpa using hpq), Int.negOnePow_zero, one_smul]

/-- The values of a substitution on variables that are sorted into blocks, as homogeneous
sections. -/
theorem comp_numbered_out_of_sorted :
    ((comp φ ω).numbered e).out U (fun a => x (e a).1 (e a).2) = (ω.numbered b).out U
      fun a => ((φ (b a)).numbered (b' (b a))).out U fun k => x (b a) (b' (b a) k) := by
  let : Fintype J := Fintype.ofFinite _
  let (j : J) : Fintype (I j) := Fintype.ofFinite _
  have hs : ∑ a, (x (e a).1 (e a).2).1 = ∑ a, ∑ k, (x (b a) (b' (b a) k)).1 := by
    rw [Equiv.sum_comp e fun p => (x p.1 p.2).1, Fintype.sum_sigma,
      Equiv.sum_comp b fun j => ∑ k, (x j (b' j k)).1]
    exact Finset.sum_congr rfl fun j _ => (Equiv.sum_comp (b' j) fun i => (x j i).1).symm
  exact (out_eq _ U _ hs).trans
    (Sigma.ext rfl (heq_of_eq (comp_numbered_app_of_sorted φ ω b b' e h U x h' _)))

end Substitution

/-! ### The laws of a coloured operad -/

section Laws

variable {J : Type} {I : J → Type} [Finite J] [∀ j, Finite (I j)]
  {K : ∀ j, I j → CochainComplex X.Modules ℤ} {M : J → CochainComplex X.Modules ℤ}
  {N : CochainComplex X.Modules ℤ}

theorem id_comp (ω : Operation M N) :
    comp (fun j => id (M j)) ω = relabel (Equiv.sigmaPUnit J) ω := by
  let e := (numbering J).trans (Equiv.sigmaPUnit J).symm
  refine ext_numbered (K := fun p : Σ _ : J, PUnit => M p.1) e fun U x n => ?_
  refine (comp_numbered_app_of_sorted (fun j => id (M j)) ω (numbering J) (fun _ => .refl PUnit) e
    (fun _ _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _)) U (fun j i => x ⟨j, i⟩)
    (fun _ _ => lt_asymm) n).trans ?_
  refine Eq.trans ?_ (relabel_numbered_app (Equiv.sigmaPUnit J) ω e U (fun j => x ⟨j, ⟨⟩⟩) n).symm
  exact congrArg (fun t => (ω.numbered (numbering J)).app U t n) (funext fun a =>
    id_numbered_out (M (numbering J a)) (.refl PUnit) U (x ⟨numbering J a, ⟨⟩⟩))

theorem comp_id {I : Type} [Finite I] {K : I → CochainComplex X.Modules ℤ} (φ : Operation K N) :
    comp (K := fun (_ : PUnit) i => K i) (fun _ : PUnit => φ) (id N) =
      relabel (⟨Sigma.snd, fun i => ⟨⟨⟩, i⟩, fun _ => rfl, fun _ => rfl⟩ : (Σ _ : PUnit, I) ≃ I)
        φ := by
  let s : (Σ _ : PUnit, I) ≃ I := ⟨Sigma.snd, fun i => ⟨⟨⟩, i⟩, fun _ => rfl, fun _ => rfl⟩
  let e := (numbering I).trans s.symm
  refine ext_numbered (K := fun p : Σ _ : PUnit, I => K p.2) e fun U x n => ?_
  refine (comp_numbered_app_of_sorted (K := fun (_ : PUnit) i => K i) (fun _ : PUnit => φ) (id N)
    (.refl PUnit) (fun _ => numbering I) e (fun _ _ _ => Iff.rfl) U (fun j i => x ⟨j, i⟩)
    (fun _ _ _ => lt_irrefl _) n).trans ?_
  refine Eq.trans ?_ (relabel_numbered_app s φ e U (fun i => x ⟨⟨⟩, i⟩) n).symm
  refine (id_numbered_app N (.refl PUnit) U ((φ.numbered (numbering I)).out U
    fun i => x ⟨⟨⟩, numbering I i⟩) n).trans ?_
  by_cases hn : ∑ i, (x ⟨⟨⟩, numbering I i⟩).1 = n
  · rw [out_eq _ U _ hn]
    exact GradedSection.component_self _
  · exact (GradedSection.component_of_ne _ hn).trans ((φ.numbered _).app_eq_zero U _ n hn).symm

theorem comp_assoc {A : Type} [Finite A] {J : A → Type} [∀ k, Finite (J k)]
    {I : ∀ k, J k → Type} [∀ k j, Finite (I k j)]
    {W : ∀ k j, I k j → CochainComplex X.Modules ℤ} {K : ∀ k, J k → CochainComplex X.Modules ℤ}
    {M : A → CochainComplex X.Modules ℤ} (φ : ∀ k j, Operation (W k j) (K k j))
    (χ : ∀ k, Operation (K k) (M k)) (ω : Operation M N) :
    comp (K := fun k (p : Σ j, I k j) => W k p.1 p.2) (fun k => comp (φ k) (χ k)) ω =
      relabel (K := fun p : Σ q : Σ k, J k, I q.1 q.2 => W p.1.1 p.1.2 p.2)
        (Equiv.sigmaAssoc I).symm
        (comp (K := fun (q : Σ k, J k) i => W q.1 q.2 i) (fun q => φ q.1 q.2) (comp χ ω)) := by
  choose κ' _ _ e' h h' using fun k => exists_sorted (numbering (J k)) fun j => numbering (I k j)
  obtain ⟨κ, _, _, e, he, he'⟩ := exists_sorted (numbering A) e'
  obtain ⟨μ, _, _, E, hE, hE'⟩ := exists_sorted (numbering A) fun k => numbering (J k)
  let s := (Equiv.sigmaAssoc I).symm
  have hs : ∀ p, (e.trans s).symm (s p) = e.symm p := fun p => by simp
  refine ext_numbered (K := fun p : Σ k, Σ j, I k j => W p.1 p.2.1 p.2.2) e fun U x n => ?_
  obtain ⟨x, rfl⟩ := exists_sections s
    (K := fun p : Σ q : Σ k, J k, I q.1 q.2 => W p.1.1 p.1.2 p.2) x
  refine (comp_numbered_app_of_sorted (K := fun k (p : Σ j, I k j) => W k p.1 p.2)
    (fun k => comp (φ k) (χ k)) ω (numbering A) e' e he U (fun k p => x ⟨⟨k, p.1⟩, p.2⟩) he'
    n).trans ?_
  refine Eq.trans ?_ ((relabel_numbered_app s _ e U x n).trans
    ((comp_numbered_app_of_sorted (K := fun (q : Σ k, J k) i => W q.1 q.2 i) (fun q => φ q.1 q.2)
      (comp χ ω) E (fun q => numbering (I q.1 q.2)) (e.trans s) (fun q i i' => ?_) U
      (fun q i => x ⟨q, i⟩) (fun p q hpq => ?_) n).trans
      (comp_numbered_app_of_sorted χ ω (numbering A) (fun k => numbering (J k)) E hE U
        (fun k j => ((φ k j).numbered (numbering (I k j))).out U
          fun i => x ⟨⟨k, j⟩, numbering (I k j) i⟩) hE' n))).symm
  · refine congrArg (fun t => (ω.numbered (numbering A)).app U t n) (funext fun a => ?_)
    exact comp_numbered_out_of_sorted (φ (numbering A a)) (χ (numbering A a))
      (numbering (J (numbering A a))) (fun j => numbering (I (numbering A a) j))
      (e' (numbering A a)) (h _) U (fun j i => x ⟨⟨numbering A a, j⟩, i⟩) (h' _)
  · exact (iff_of_eq (congrArg₂ (· < ·) (hs ⟨q.1, q.2, i⟩) (hs ⟨q.1, q.2, i'⟩))).trans
      ((he _ _ _).trans (h _ _ _ _))
  · obtain ⟨⟨k, j, i⟩, rfl⟩ := s.surjective p
    obtain ⟨⟨k', j', i'⟩, rfl⟩ := s.surjective q
    rw [hs, hs] at hpq
    intro hlt
    obtain rfl : k = k' := (numbering A).symm.injective
      (le_antisymm (not_lt.1 (he' _ _ hpq)) (not_lt.1 (hE' _ _ hlt)))
    exact h' k _ _ ((he k _ _).1 hpq) ((hE k _ _).1 hlt)

theorem comp_relabel_outer {J' : Type} [Finite J'] (r : J' ≃ J)
    (φ : ∀ j, Operation (K j) (M j)) (ω : Operation M N) :
    comp (fun j' => φ (r j')) (relabel r ω) =
      relabel (Equiv.sigmaCongrLeft r) (comp φ ω) := by
  obtain ⟨κ, _, _, e, h, h'⟩ := exists_sorted (numbering J') fun j' => numbering (I (r j'))
  let s := Equiv.sigmaCongrLeft (β := I) r
  have hs : ∀ p, (e.trans s).symm (s p) = e.symm p := fun p => by simp
  refine ext_numbered (K := fun p : Σ j', I (r j') => K (r p.1) p.2) e fun U x n => ?_
  obtain ⟨x, rfl⟩ := exists_sections s (K := fun p : Σ j, I j => K p.1 p.2) x
  refine (comp_numbered_app_of_sorted (fun j' => φ (r j')) (relabel r ω) (numbering J')
    (fun j' => numbering (I (r j'))) e h U (fun j' i => x ⟨r j', i⟩) h' n).trans ?_
  refine Eq.trans ?_ ((relabel_numbered_app s (comp φ ω) e U x n).trans
    (comp_numbered_app_of_sorted φ ω ((numbering J').trans r) (fun j => numbering (I j))
      (e.trans s) (fun j i i' => ?_) U (fun j i => x ⟨j, i⟩) (fun p q hpq => ?_) n)).symm
  · exact relabel_numbered_app r ω (numbering J') U
      (fun j => ((φ j).numbered (numbering (I j))).out U fun k => x ⟨j, numbering (I j) k⟩) n
  · obtain ⟨j', rfl⟩ := r.surjective j
    exact (iff_of_eq (congrArg₂ (· < ·) (hs ⟨j', i⟩) (hs ⟨j', i'⟩))).trans (h _ _ _)
  · obtain ⟨p, rfl⟩ := s.surjective p
    obtain ⟨q, rfl⟩ := s.surjective q
    rw [hs, hs] at hpq
    have hr : ∀ j', ((numbering J').trans r).symm (r j') = (numbering J').symm j' := by simp
    exact fun hlt => h' p q hpq (lt_of_eq_of_lt (hr q.1).symm (lt_of_lt_of_eq hlt (hr p.1)))

theorem comp_relabel_inner {I' : J → Type} [∀ j, Finite (I' j)] (r : ∀ j, I' j ≃ I j)
    (φ : ∀ j, Operation (K j) (M j)) (ω : Operation M N) :
    comp (fun j => relabel (r j) (φ j)) ω =
      relabel (Equiv.sigmaCongrRight r) (comp φ ω) := by
  obtain ⟨κ, _, _, e, h, h'⟩ := exists_sorted (numbering J) fun j => numbering (I' j)
  let s := Equiv.sigmaCongrRight r
  have hs : ∀ p, (e.trans s).symm (s p) = e.symm p := fun p => by simp
  refine ext_numbered (K := fun p : Σ j, I' j => K p.1 (r p.1 p.2)) e fun U x n => ?_
  obtain ⟨x, rfl⟩ := exists_sections s (K := fun p : Σ j, I j => K p.1 p.2) x
  refine (comp_numbered_app_of_sorted (K := fun j i => K j (r j i)) (fun j => relabel (r j) (φ j))
    ω (numbering J) (fun j => numbering (I' j)) e h U (fun j i => x ⟨j, r j i⟩) h' n).trans ?_
  refine Eq.trans ?_ ((relabel_numbered_app s (comp φ ω) e U x n).trans
    (comp_numbered_app_of_sorted φ ω (numbering J) (fun j => (numbering (I' j)).trans (r j))
      (e.trans s) (fun j i i' => ?_) U (fun j i => x ⟨j, i⟩) (fun p q hpq => ?_) n)).symm
  · refine congrArg (fun t => (ω.numbered (numbering J)).app U t n) (funext fun a => ?_)
    exact relabel_numbered_out (r (numbering J a)) (φ (numbering J a))
      (numbering (I' (numbering J a))) U fun i => x ⟨numbering J a, i⟩
  · obtain ⟨i, rfl⟩ := (r j).surjective i
    obtain ⟨i', rfl⟩ := (r j).surjective i'
    exact (iff_of_eq (congrArg₂ (· < ·) (hs ⟨j, i⟩) (hs ⟨j, i'⟩))).trans
      ((h j i i').trans (by simp))
  · obtain ⟨p, rfl⟩ := s.surjective p
    obtain ⟨q, rfl⟩ := s.surjective q
    rw [hs, hs] at hpq
    exact h' p q hpq

end Laws

end Operation

/-- The coloured operad of K-flat complexes of quasi-coherent sheaves on a scheme, with multilinear
maps as operations. -/
def colouredOperad (X : Scheme.{u}) : ColoredOperad.{u + 1, u} where
  Color := (isKFlatQuasicoherent X).FullSubcategory
  Mul I _ K L := Operation (fun i : I => (K i).obj) L.obj
  str :=
    { relabel := fun e φ => φ.relabel e
      id := fun K => .id K.obj
      comp := fun φ ω => .comp φ ω
      relabel_refl := fun φ => φ.relabel_refl
      relabel_trans := fun e f φ => φ.relabel_relabel f e
      id_comp := fun ω => Operation.id_comp ω
      comp_id := fun φ => Operation.comp_id φ
      comp_assoc := fun φ χ ω => Operation.comp_assoc φ χ ω
      comp_relabel_outer := fun e φ ω => Operation.comp_relabel_outer e φ ω
      comp_relabel_inner := fun e φ ω => Operation.comp_relabel_inner e φ ω }

end FurtherNotions.KFlatTuples

end
