import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.InvertibleComponent
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The double nerve of the natural numbers with indiscrete 2-morphisms

Consider the 2-category with one object whose 1-morphisms are the natural numbers under addition
and which has exactly one 2-morphism between any two 1-morphisms.  A chain of `k` composable
1-morphisms is a monotone potential on `Fin (k + 1)` starting at `0`, and the level `(k, l)` of
the double nerve is the set of families of `l + 1` such potentials.  Both directions are strict
Segal.  The first is complete, the natural numbers having no invertible element besides `0`; the
second, at one 1-morphism, is the nerve of an indiscrete category and is not.

The file is independent of the n-fold conditions, so that it can be used to refute altered forms
of them.

## Main definitions and results

* `HigherCat.potentialNerve`: the double nerve, with discrete levels.
* `HigherCat.isSegalSpace_potentialNerve_slice`, `HigherCat.bijective_potentialSet_freeze`: the
  Segal conditions and globularity.
* `HigherCat.isCompleteSegalSpace_potentialNerve_slice_zero`,
  `HigherCat.isCompleteSegalSpace_potentialNerve_slice_one_of_len`,
  `HigherCat.not_isCompleteSegalSpace_potentialNerve_slice_one`: completeness by direction.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- Monotone potentials on `Fin (k + 1)` starting at `0`: chains of `k` natural numbers. -/
def Potential (k : ℕ) : Type := {h : Fin (k + 1) →o ℕ // h 0 = 0}

namespace Potential

/-- Two potentials with the same values are equal. -/
theorem ext {k : ℕ} {p q : Potential k} (h : ∀ i, p.1 i = q.1 i) : p = q :=
  Subtype.ext (OrderHom.ext _ _ (funext h))

/-- The potential restricted along a monotone map and moved to start at `0`. -/
def reindex {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) (p : Potential k) : Potential k' :=
  ⟨⟨fun i => p.1 (θ i) - p.1 (θ 0), fun _ _ h => Nat.sub_le_sub_right (p.1.monotone (θ.monotone h)) _⟩,
    Nat.sub_self _⟩

/-- Restriction along the identity is the identity. -/
theorem reindex_id {k : ℕ} (p : Potential k) : reindex OrderHom.id p = p :=
  ext fun i => by
    show p.1 i - p.1 0 = p.1 i
    rw [p.2, Nat.sub_zero]

/-- Restriction along a composite is the composite of the restrictions. -/
theorem reindex_comp {k k' k'' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1))
    (η : Fin (k'' + 1) →o Fin (k' + 1)) (p : Potential k) :
    reindex (θ.comp η) p = reindex η (reindex θ p) :=
  ext fun i => by
    have h₁ : p.1 (θ 0) ≤ p.1 (θ (η 0)) := p.1.monotone (θ.monotone (Fin.zero_le _))
    have h₂ : p.1 (θ (η 0)) ≤ p.1 (θ (η i)) := p.1.monotone (θ.monotone (η.monotone (Fin.zero_le _)))
    show p.1 (θ (η i)) - p.1 (θ (η 0)) =
      p.1 (θ (η i)) - p.1 (θ 0) - (p.1 (θ (η 0)) - p.1 (θ 0))
    omega

/-- A potential of length `0` is the zero potential. -/
theorem eq_of_eq_zero {k : ℕ} (hk : k = 0) (p q : Potential k) : p = q := by
  subst hk
  exact ext fun i => by rw [Fin.fin_one_eq_zero i, p.2, q.2]

/-- The zero potential. -/
def zero (k : ℕ) : Potential k := ⟨⟨fun _ => 0, monotone_const⟩, rfl⟩

/-- The potential of one step of size `a`. -/
def single (a : ℕ) : Potential 1 :=
  ⟨⟨fun i => if i = 0 then 0 else a, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩, rfl⟩

/-- The potential with given steps. -/
def ofSteps {k : ℕ} (s : Fin k → ℕ) : Potential k :=
  ⟨⟨fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.castSucc < i), s j, fun (a b : Fin (k + 1)) (h : a ≤ b) =>
    Finset.sum_le_sum_of_subset fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans_le h⟩,
    show ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.castSucc < 0), s j = 0 by simp⟩

/-- The steps of the potential with given steps. -/
theorem ofSteps_succ {k : ℕ} (s : Fin k → ℕ) (j : Fin k) :
    (ofSteps s).1 j.succ = (ofSteps s).1 j.castSucc + s j := by
  have h : Finset.univ.filter (fun a : Fin k => a.castSucc < j.succ) =
      insert j (Finset.univ.filter fun a : Fin k => a.castSucc < j.castSucc) := by
    ext a
    simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt]
  show (∑ a ∈ Finset.univ.filter _, s a) = (∑ a ∈ Finset.univ.filter _, s a) + s j
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- Potentials with the same steps are equal. -/
theorem ext_of_steps {k : ℕ} {p q : Potential k}
    (h : ∀ j : Fin k, p.1 j.succ - p.1 j.castSucc = q.1 j.succ - q.1 j.castSucc) : p = q := by
  refine ext fun i => ?_
  induction i using Fin.induction with
  | zero => rw [p.2, q.2]
  | succ j ih =>
    have := h j
    have := p.1.monotone (Fin.castSucc_le_succ j)
    have := q.1.monotone (Fin.castSucc_le_succ j)
    omega

end Potential

/-- The bisimplicial set of families of potentials. -/
def potentialSet : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj k := Fin ((k.unop 1).len + 1) → Potential (k.unop 0).len
  map f := ↾fun c t => Potential.reindex (f.unop 0).toOrderHom (c ((f.unop 1).toOrderHom t))
  map_id k := by
    ext c t
    exact Potential.reindex_id _
  map_comp {a b c} f g := by
    ext x t
    exact Potential.reindex_comp (f.unop 0).toOrderHom (g.unop 0).toOrderHom _

/-- The double nerve of the 2-category with natural numbers as 1-morphisms and one 2-morphism
between any two, with discrete levels. -/
def potentialNerve : NUpleSimplicialSpace.{0} 2 := potentialSet ⋙ discrete

/-- The first direction, at `l + 1` potentials at a time. -/
def potentialColumn (l : ℕ) : SSet.{0} where
  obj a := Fin (l + 1) → Potential a.unop.len
  map θ := ↾fun c t => Potential.reindex θ.unop.toOrderHom (c t)
  map_id _ := by
    ext c t
    exact Potential.reindex_id _
  map_comp f g := by
    ext c t
    exact Potential.reindex_comp f.unop.toOrderHom g.unop.toOrderHom _

/-- The second direction at the length `m`: families of potentials of that length, one for each
vertex, which is the nerve of the indiscrete category on the potentials. -/
def potentialRow (m : ℕ) : SSet.{0} where
  obj a := Fin (a.unop.len + 1) → Potential m
  map θ := ↾fun c t => Potential.reindex OrderHom.id (c (θ.unop.toOrderHom t))
  map_id _ := by
    ext c t
    exact Potential.reindex_id _
  map_comp f g := by
    ext c t
    exact (Potential.reindex_id _).symm

/-- The first direction is strict Segal: potentials are given by their steps. -/
instance potentialColumn.isStrictSegal (l : ℕ) : (potentialColumn l).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      funext t
      refine Potential.ext_of_steps fun j => ?_
      exact congrArg (fun p => ((show Fin (l + 1) → Potential 1 from p.arrow j) t).1 1) h
    · intro p
      refine ⟨fun t => Potential.ofSteps fun j =>
        ((show Fin (l + 1) → Potential 1 from p.arrow j) t).1 1, ?_⟩
      apply SSet.Path.ext
      · funext i t
        exact Potential.eq_of_eq_zero rfl _ _
      · funext j t
        refine Potential.ext_of_steps fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        show ((Potential.ofSteps _).1 j.succ - (Potential.ofSteps _).1 j.castSucc) -
            ((Potential.ofSteps _).1 j.castSucc - (Potential.ofSteps _).1 j.castSucc) = _
        rw [Potential.ofSteps_succ, Nat.add_sub_cancel_left, Nat.sub_self, Nat.sub_zero]
        exact (congrArg (_ - ·) ((show Fin (l + 1) → Potential 1 from p.arrow j) t).2).trans
          (Nat.sub_zero _) |>.symm

/-- The second direction is strict Segal: a family is given by its values at the vertices. -/
instance potentialRow.isStrictSegal (m : ℕ) : (potentialRow m).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      funext t
      have h0 : Potential.reindex OrderHom.id ((show Fin (n + 1) → Potential m from c) t) =
          Potential.reindex OrderHom.id ((show Fin (n + 1) → Potential m from c') t) :=
        congrArg (fun p => (show Fin 1 → Potential m from p.vertex t) 0) h
      rwa [Potential.reindex_id, Potential.reindex_id] at h0
    · intro p
      refine ⟨fun t => (show Fin 1 → Potential m from p.vertex t) 0, ?_⟩
      apply SSet.Path.ext
      · funext i t
        obtain rfl : t = 0 := Fin.fin_one_eq_zero t
        exact Potential.reindex_id _
      · funext j t
        fin_cases t
        · exact (Potential.reindex_id _).trans ((congrArg
            (fun v => (show Fin 1 → Potential m from v) 0) (p.arrow_src j)).symm.trans
            (Potential.reindex_id _))
        · exact (Potential.reindex_id _).trans ((congrArg
            (fun v => (show Fin 1 → Potential m from v) 0) (p.arrow_tgt j)).symm.trans
            (Potential.reindex_id _))

/-- Every slice of the double nerve is a Segal space. -/
theorem isSegalSpace_potentialNerve_slice (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    IsSegalSpace (potentialNerve.slice i k) := by
  fin_cases i
  · exact @isSegalSpace_comp_discrete_of_isStrictSegal _ (potentialColumn.isStrictSegal (k 1).len)
  · exact @isSegalSpace_comp_discrete_of_isStrictSegal _
      (potentialRow.isStrictSegal (k 0).len)

/-- The double nerve does not depend on the second index where the first is `0`. -/
theorem bijective_potentialSet_freeze (i : Fin 2) (k l : Fin 2 → SimplexCategory) :
    Function.Bijective (potentialSet.map ((freezeFunctor i k).map (toZero l)).op) := by
  fin_cases i
  · exact ⟨fun a b _ => funext fun _ => Potential.eq_of_eq_zero rfl _ _, fun b =>
      ⟨fun _ => Potential.zero _, funext fun _ => Potential.eq_of_eq_zero rfl _ _⟩⟩
  · constructor
    · intro a b h
      funext t
      have h0 := congrFun h t
      change Potential.reindex OrderHom.id (a t) = Potential.reindex OrderHom.id (b t) at h0
      rwa [Potential.reindex_id, Potential.reindex_id] at h0
    · intro b
      exact ⟨b, funext fun t => Potential.reindex_id _⟩

/-- The first direction is complete at every level of the second: a step with an inverse is
zero. -/
theorem isCompleteSegalSpace_potentialNerve_slice_zero (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace (potentialNerve.slice 0 k) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible
    (potentialColumn (k 1).len)).2 ⟨inferInstance, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct _ e).1 he
    refine ⟨fun _ => Potential.zero 0, funext fun t => Potential.ext fun i => ?_⟩
    let C : Potential 2 := (show Fin ((k 1).len + 1) → Potential 2 from c.simplex) t
    have h₀₁ : C.1 1 - C.1 0 = ((show Fin ((k 1).len + 1) → Potential 1 from e) t).1 1 :=
      congrArg (fun x => ((show Fin ((k 1).len + 1) → Potential 1 from x) t).1 1) c.d₂
    have h₀₂ : C.1 2 - C.1 0 = 0 :=
      (congrArg (fun x => ((show Fin ((k 1).len + 1) → Potential 1 from x) t).1 1) c.d₁).trans
        (Nat.sub_self _)
    have hm : C.1 1 ≤ C.1 2 := C.1.monotone (by decide)
    fin_cases i
    · exact ((show Fin ((k 1).len + 1) → Potential 1 from e) t).2.symm
    · show 0 - 0 = ((show Fin ((k 1).len + 1) → Potential 1 from e) t).1 1
      omega
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate (X := potentialColumn _ ⋙ discrete) v

/-- The second direction is complete where the first index is `0`. -/
theorem isCompleteSegalSpace_potentialNerve_slice_one_of_len (k : Fin 2 → SimplexCategory)
    (hk : (k 0).len = 0) : IsCompleteSegalSpace (potentialNerve.slice 1 k) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible
    (potentialRow (k 0).len)).2 ⟨inferInstance, fun e =>
      ⟨fun _ => ⟨fun _ => Potential.zero _, funext fun _ => Potential.eq_of_eq_zero hk _ _⟩, ?_⟩⟩
  rintro ⟨v, rfl⟩
  exact isInvertible_degenerate (X := potentialRow _ ⋙ discrete) v

/-- The second direction is not complete at the first index `1`: the 1-morphisms `0` and `1` are
joined by an invertible 2-morphism. -/
theorem not_isCompleteSegalSpace_potentialNerve_slice_one (k : Fin 2 → SimplexCategory)
    (hk : k 0 = ⦋1⦌) : ¬ IsCompleteSegalSpace (potentialNerve.slice 1 k) := by
  intro h
  have h' : IsCompleteSegalSpace (potentialRow (k 0).len ⋙ discrete) := h
  rw [hk] at h'
  let Y := potentialRow 1
  let a := Potential.single 0
  let b := Potential.single 1
  let e : Y _⦋1⦌ := (![a, b] : Fin 2 → Potential 1)
  have he : IsInvertible (Y ⋙ discrete) e := by
    refine (isInvertible_comp_discrete_iff_exists_compStruct _ e).2 ⟨
      ⟨⟨(![b, a] : Fin 2 → Potential 1), ?_, ?_⟩, ⟨⟨(![a, b, a] : Fin 3 → Potential 1), ?_, ?_, ?_⟩⟩⟩,
      ⟨⟨(![b, a] : Fin 2 → Potential 1), ?_, ?_⟩, ⟨⟨(![b, a, b] : Fin 3 → Potential 1), ?_, ?_, ?_⟩⟩⟩⟩
    all_goals (funext t; fin_cases t <;> rfl)
  obtain ⟨v, hv⟩ := (((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible Y).1 h').2 e).1 he
  have h0 := congrArg (fun x => (show Fin 2 → Potential 1 from x) 0) hv
  have h1 := congrArg (fun x => (show Fin 2 → Potential 1 from x) 1) hv
  have hab : a = b := h0.symm.trans h1
  exact absurd (congrArg (fun p => p.1 1) hab) (by decide)

end HigherCat
