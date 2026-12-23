/-
First properties of the normal forms of the 2-morphisms to the empty word.
-/
import Canon.Lemmas.KacMoody.Spanning.Defs

/-!
# First properties of the normal forms

* `KacMoody.Spanning.NF.step_of_disjoint`: a normal form that starts with an operator standing
  on one side of an operator of spans of diagrams is moved past it by the interchange law.
* `KacMoody.Spanning.NF.nfAt`: a normal form at a word with two adjacent letters `E_i F_j` is a
  combination of normal forms that start with the sideways crossing or a cap at these two
  letters (`KacMoody.Spanning.NFat`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

section Lists

variable {A : Type*}

/-- Two decompositions of a list, the first with the shorter left part. -/
theorem exists_append_of_append_eq {p s p' s' : List A} (h : p ++ s = p' ++ s')
    (hl : p.length ≤ p'.length) : ∃ q, p' = p ++ q ∧ s = q ++ s' := by
  rcases List.append_eq_append_iff.1 h with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
  · exact ⟨q, h1, h2⟩
  · have hq : q = [] := by
      have := congrArg List.length h1
      rw [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hq
    exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩

/-- The relative position of two pairs of adjacent entries of a list, when the first entry of
each is not the second entry of the other: they are the same pair, or one lies on the right
of the other. -/
theorem pair_position {p p' s s' : List A} {x y x' y' : A}
    (h : p ++ x :: y :: s = p' ++ x' :: y' :: s') (hxy : x ≠ y') (hxy' : x' ≠ y) :
    (p = p' ∧ x = x' ∧ y = y' ∧ s = s') ∨
      (∃ q, p' = p ++ x :: y :: q ∧ s = q ++ x' :: y' :: s') ∨
        ∃ q, p = p' ++ x' :: y' :: q ∧ s' = q ++ x :: y :: s := by
  rcases Nat.le_total p.length p'.length with hl | hl
  · obtain ⟨q, rfl, h2⟩ := exists_append_of_append_eq h hl
    match q, h2 with
    | [], h2 =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simp, h2.1, h2.2.1, h2.2.2⟩
    | [z], h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      exact absurd h2.2.1.symm hxy'
    | z :: z' :: q, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨q, rfl, rfl⟩)
  · obtain ⟨q, rfl, h2⟩ := exists_append_of_append_eq h.symm hl
    match q, h2 with
    | [], h2 =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simp, h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩
    | [z], h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      exact absurd h2.2.1.symm hxy
    | z :: z' :: q, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr (Or.inr ⟨q, rfl, rfl⟩)

end Lists

/-- A letter `E_i` is not a letter `F_j`. -/
theorem E_ne_F (i j : I) : ((1, i) : Letter I) ≠ (-1, j) := fun h => by
  have h1 := congrArg (fun l : Letter I => ((l.1 : ℤˣ) : ℤ)) h
  simp at h1

/-- A letter of a word `E_x` is not a letter `F_j`. -/
theorem not_mem_Eword (j : I) (x : List I) : ((-1, j) : Letter I) ∉ Eword x := fun h => by
  obtain ⟨i, -, hi⟩ := List.mem_map.1 h
  exact E_ne_F i j hi

/-- A letter of a word `F_b` is not a letter `E_i`. -/
theorem not_mem_Fword (i : I) (b : List I) : ((1, i) : Letter I) ∉ Fword b := fun h => by
  obtain ⟨j, -, hj⟩ := List.mem_map.1 h
  exact E_ne_F i j hj.symm

/-- A word `F_b E_x` has no two adjacent letters `E_i F_j`. -/
theorem Fword_append_Eword_ne (br x : List I) (p : List (Letter I)) (i j : I)
    (q : List (Letter I)) : (Fword br).reverse ++ Eword x ≠ p ++ (1, i) :: (-1, j) :: q := by
  intro h
  rcases List.append_eq_append_iff.1 h with ⟨a', -, h2⟩ | ⟨c', h1, h2⟩
  · exact not_mem_Eword j x (h2 ▸ by simp)
  · match c', h1, h2 with
    | [], _, h2 => exact not_mem_Eword j x (by rw [← List.nil_append (Eword x), ← h2]; simp)
    | l :: c', h1, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      refine not_mem_Fword i br ?_
      rw [← List.mem_reverse, h1, ← h2.1]
      simp

/-- The operator of the cap `ε_i` with `t` dots on its strand `E_i`, removing `E_i F_i` between
the words `ur.reverse` and `v`. -/
noncomputable def Zcap (a : X) (ur : List (Letter I)) (i : I) (t : ℕ) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  Zdot a ur i ((-1, i) :: v) ^ t * Zcounit a ur i v

/-- The operator of a cap with dots, applied to a family. -/
theorem Zcap_apply (a : X) (ur : List (Letter I)) (i : I) (t : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    Zcap a ur i t v f = (Zdot a ur i ((-1, i) :: v) ^ t) (Zcounit a ur i v f) :=
  rfl

/-- The caps with dots are operators of spans of diagrams from `E_i F_i` to the empty word. -/
theorem isCellOp_cap (a : X) (i : I) (t : ℕ) :
    IsCellOp (α := α) (R := R) a (fun ur v => Zcap a ur i t v) [(1, i), (-1, i)] [] := by
  induction t with
  | zero =>
    have h := isCellOp_counit (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := R) a i
    refine ⟨h.target, ?_, fun ur v f => ?_, fun ur v f => ?_⟩
    · obtain ⟨m, hm, hTm⟩ := h.exists_cell
      exact ⟨m, hm, fun ur v => by rw [Zcap, pow_zero, one_mul]; exact hTm ur v⟩
    · rw [Zcap, pow_zero, one_mul]
      exact h.proj ur v f
    · rw [Zcap, pow_zero, one_mul]
      exact h.sees ur v f
  | succ t ih =>
    have hd := isCellOp_dot (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := R) a i
    have h := (hd.whisk [] [(-1, i)]).comp ih
    refine ⟨h.target, ?_, fun ur v f => ?_, fun ur v f => ?_⟩
    · obtain ⟨m, hm, hTm⟩ := h.exists_cell
      exact ⟨m, hm, fun ur v => by rw [Zcap, pow_succ', mul_assoc]; exact hTm ur v⟩
    · have e := h.proj ur v f
      rw [Zcap, pow_succ', mul_assoc]
      exact e
    · have e := h.sees ur v f
      rw [Zcap, pow_succ', mul_assoc]
      exact e

section NF

variable {a : X}

/-- A normal form at a word, at an equal word. -/
theorem NF.congr {w w' : List (Letter I)} {f : UFam k α R a} (hf : NF a w f) (hw : w = w') :
    NF a w' f :=
  hw ▸ hf

/-- A normal form equal to another family. -/
theorem NF.congr_fam {w : List (Letter I)} {f f' : UFam k α R a} (hf : NF a w f)
    (hf' : f = f') : NF a w f' :=
  hf' ▸ hf

/-- The negative of a normal form is a normal form. -/
theorem NF.neg {w : List (Letter I)} {f : UFam k α R a} (hf : NF a w f) : NF a w (-f) := by
  simpa using NF.smul w (-1 : k) f hf

/-- A difference of normal forms is a normal form. -/
theorem NF.sub {w : List (Letter I)} {f g : UFam k α R a} (hf : NF a w f) (hg : NF a w g) :
    NF a w (f - g) := by
  rw [sub_eq_add_neg]
  exact NF.add w f (-g) hf hg.neg

/-- A finite sum of normal forms is a normal form. -/
theorem NF.sum {ι : Type*} (s : Finset ι) {w : List (Letter I)} {f : ι → UFam k α R a}
    (hf : ∀ j ∈ s, NF a w (f j)) : NF a w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NF.zero w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact NF.add w _ _ (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj'))

/-- The normal form given by a sideways crossing, at a word given with an equality. -/
theorem NF.sigma' {w : List (Letter I)} (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    {f : UFam k α R a} (hf : NF a (ur.reverse ++ (-1, j) :: (1, i) :: v) f)
    (hw : w = ur.reverse ++ (1, i) :: (-1, j) :: v) : NF a w (Zsigma a ur i j v f) :=
  hw ▸ NF.sigma ur i j v f hf

/-- The normal form given by a cap with dots, at a word given with an equality. -/
theorem NF.cap' {w : List (Letter I)} (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (t : ℕ) {f : UFam k α R a} (hf : NF a (ur.reverse ++ v) f)
    (hw : w = ur.reverse ++ (1, i) :: (-1, i) :: v) : NF a w (Zcap a ur i t v f) :=
  hw ▸ NF.cap ur i v t f hf

/-- An operator of spans of diagrams can be moved past an operator of spans of diagrams from
`d'` to `c'` that stands on one of its sides and gives normal forms from normal forms. -/
theorem NF.step_of_disjoint
    {Z T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c d' c' : List (Letter I)} (hZ : IsSpanOp a Z d c) (hT' : IsSpanOp a T' d' c')
    (hNF : ∀ (ur₀ v₀ : List (Letter I)) (g : UFam k α R a),
      NF a (ur₀.reverse ++ c' ++ v₀) g → NF a (ur₀.reverse ++ d' ++ v₀) (T' ur₀ v₀ g))
    (ur v ur' v' : List (Letter I)) (f : UFam k α R a)
    (hw : ur.reverse ++ c ++ v = ur'.reverse ++ d' ++ v')
    (ih : ∀ ur₁ v₁ : List (Letter I), ur₁.reverse ++ c ++ v₁ = ur'.reverse ++ c' ++ v' →
      NF a (ur₁.reverse ++ d ++ v₁) (Z ur₁ v₁ f))
    (hdisj : ur.length + c.length ≤ ur'.length ∨ ur'.length + d'.length ≤ ur.length) :
    NF a (ur.reverse ++ d ++ v) (Z ur v (T' ur' v' f)) := by
  rcases hdisj with h1 | h1
  · obtain ⟨q, hq, hv⟩ := exists_append_of_append_eq (p := ur.reverse ++ c) (s := v)
      (p' := ur'.reverse) (s' := d' ++ v') (by simpa using hw) (by simpa using h1)
    have hur' : ur' = q.reverse ++ c.reverse ++ ur := by
      have := congrArg List.reverse hq
      simpa using this
    subst hv hur'
    have e := hZ.exch hT' ur q v' f
    simp only [List.append_assoc] at e ⊢
    rw [e]
    have h2 := ih ur (q ++ c' ++ v') (by simp)
    have h3 := hNF (q.reverse ++ d.reverse ++ ur) v' _ (h2.congr (by simp))
    simp only [List.append_assoc] at h3
    exact h3.congr (by simp)
  · obtain ⟨q, hq, hv⟩ := exists_append_of_append_eq (p := ur'.reverse ++ d') (s := v')
      (p' := ur.reverse) (s' := c ++ v) (by simpa using hw.symm) (by simpa using h1)
    have hur : ur = q.reverse ++ d'.reverse ++ ur' := by
      have := congrArg List.reverse hq
      simpa using this
    subst hv hur
    have e := hT'.exch hZ ur' q v f
    simp only [List.append_assoc] at e ⊢
    rw [← e]
    have h2 := ih (q.reverse ++ c'.reverse ++ ur') v (by simp)
    have h3 := hNF ur' (q ++ d ++ v) _ (h2.congr (by simp))
    simp only [List.append_assoc] at h3
    exact h3.congr (by simp)

end NF

/-- `NFat a ur i j v f`: the family `f` is a combination of normal forms at the word
`ur.reverse ++ E_i F_j ++ v` that start with the sideways crossing `σ_ij` at the two letters
`E_i F_j` or, when `i = j`, with a cap with dots at these two letters. -/
inductive NFat (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    UFam k α R a → Prop
  /-- A normal form that starts with the sideways crossing. -/
  | sigma (g : UFam k α R a) : NF a (ur.reverse ++ (-1, j) :: (1, i) :: v) g →
      NFat a ur i j v (Zsigma a ur i j v g)
  /-- A normal form that starts with a cap with dots. -/
  | cap (hij : i = j) (t : ℕ) (g : UFam k α R a) : NF a (ur.reverse ++ v) g →
      NFat a ur i j v (Zcap a ur i t v g)
  /-- A sum. -/
  | add (f g : UFam k α R a) : NFat a ur i j v f → NFat a ur i j v g → NFat a ur i j v (f + g)
  /-- A multiple. -/
  | smul (r : k) (f : UFam k α R a) : NFat a ur i j v f → NFat a ur i j v (r • f)
  /-- The zero family. -/
  | zero : NFat a ur i j v 0

section NFat

variable {a : X}

/-- An operator on the right of two letters `E_i F_j` that gives normal forms from normal forms
keeps the combinations of normal forms that start at these two letters. -/
theorem NFat.step_right {T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d' c' : List (Letter I)} (hT' : IsSpanOp a T' d' c')
    (hNF : ∀ (ur₀ v₀ : List (Letter I)) (g : UFam k α R a),
      NF a (ur₀.reverse ++ c' ++ v₀) g → NF a (ur₀.reverse ++ d' ++ v₀) (T' ur₀ v₀ g))
    (ur : List (Letter I)) (i j : I) (q v' : List (Letter I)) {g : UFam k α R a}
    (hg : NFat a ur i j (q ++ c' ++ v') g) :
    NFat a ur i j (q ++ d' ++ v') (T' (q.reverse ++ (-1, j) :: (1, i) :: ur) v' g) := by
  induction hg with
  | sigma g hg =>
    have e := (isCellOp_sigma (α := α) (R := R) a i j).isSpanOp.exch hT' ur q v' g
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.cons_append] at e ⊢
    rw [← e]
    refine NFat.sigma _ ?_
    have h3 := hNF (q.reverse ++ (1, i) :: (-1, j) :: ur) v' g (hg.congr (by simp))
    exact h3.congr (by simp)
  | cap hij t g hg =>
    subst hij
    have e := (isCellOp_cap (α := α) (R := R) a i t).isSpanOp.exch hT' ur q v' g
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.cons_append, List.append_nil] at e ⊢
    rw [← e]
    refine NFat.cap rfl t _ ?_
    have h3 := hNF (q.reverse ++ ur) v' g (hg.congr (by simp))
    exact h3.congr (by simp)
  | add f g _ _ ihf ihg =>
    rw [map_add]
    exact NFat.add _ _ ihf ihg
  | smul r f _ ih =>
    rw [map_smul]
    exact NFat.smul r _ ih
  | zero =>
    rw [map_zero]
    exact NFat.zero

/-- An operator on the left of two letters `E_i F_j` that gives normal forms from normal forms
keeps the combinations of normal forms that start at these two letters. -/
theorem NFat.step_left {T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d' c' : List (Letter I)} (hT' : IsSpanOp a T' d' c')
    (hNF : ∀ (ur₀ v₀ : List (Letter I)) (g : UFam k α R a),
      NF a (ur₀.reverse ++ c' ++ v₀) g → NF a (ur₀.reverse ++ d' ++ v₀) (T' ur₀ v₀ g))
    (ur' q : List (Letter I)) (i j : I) (v : List (Letter I)) {g : UFam k α R a}
    (hg : NFat a (q.reverse ++ c'.reverse ++ ur') i j v g) :
    NFat a (q.reverse ++ d'.reverse ++ ur') i j v (T' ur' (q ++ (1, i) :: (-1, j) :: v) g) := by
  generalize hu : q.reverse ++ c'.reverse ++ ur' = ur₁ at hg
  induction hg with
  | sigma g hg =>
    subst hu
    have e := hT'.exch (isCellOp_sigma (α := α) (R := R) a i j).isSpanOp ur' q v g
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e ⊢
    rw [e]
    have h3 := hNF ur' (q ++ (-1, j) :: (1, i) :: v) g (hg.congr (by simp))
    exact (NFat.sigma _ (h3.congr (by simp)))
  | cap hij t g hg =>
    subst hu hij
    have e := hT'.exch (isCellOp_cap (α := α) (R := R) a i t).isSpanOp ur' q v g
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e ⊢
    rw [e]
    have h3 := hNF ur' (q ++ v) g (hg.congr (by simp))
    exact (NFat.cap rfl t _ (h3.congr (by simp)))
  | add f g _ _ ihf ihg =>
    rw [map_add]
    exact NFat.add _ _ ihf ihg
  | smul r f _ ih =>
    rw [map_smul]
    exact NFat.smul r _ ih
  | zero =>
    rw [map_zero]
    exact NFat.zero

/-- A normal form at a word with two adjacent letters `E_i F_j` is a combination of normal
forms that start with the sideways crossing or a cap with dots at these two letters. -/
theorem NF.nfAt (ur : List (Letter I)) (i j : I) (v : List (Letter I)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ (1, i) :: (-1, j) :: v) f) : NFat a ur i j v f := by
  generalize hw : ur.reverse ++ (1, i) :: (-1, j) :: v = w at hf
  induction hf generalizing ur i j v with
  | base br x T B hT hB => exact absurd hw.symm (Fword_append_Eword_ne br x _ i j v)
  | sigma ur' i' j' v' f hf ih =>
    rcases pair_position hw (E_ne_F i j') (E_ne_F i' j) with ⟨h1, h2, h3, h4⟩ | ⟨q, h1, h2⟩ |
      ⟨q, h1, h2⟩
    · obtain rfl : ur = ur' := List.reverse_injective h1
      obtain rfl : i = i' := (Prod.mk.inj h2).2
      obtain rfl : j = j' := (Prod.mk.inj h3).2
      subst h4
      exact NFat.sigma f hf
    · have hur' : ur' = q.reverse ++ (-1, j) :: (1, i) :: ur := by
        have := congrArg List.reverse h1
        simpa using this
      subst h2 hur'
      have h5 := ih ur i j (q ++ (-1, j') :: (1, i') :: v') (by simp)
      have h6 := NFat.step_right (isCellOp_sigma a i' j').isSpanOp
        (fun ur₀ v₀ g hg => (NF.sigma ur₀ i' j' v₀ g (hg.congr (by simp))).congr (by simp))
        ur i j q v' (g := f)
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          List.reverse_cons, List.reverse_nil] using h5)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.reverse_cons, List.reverse_nil] using h6
    · have hur : ur = q.reverse ++ (-1, j') :: (1, i') :: ur' := by
        have := congrArg List.reverse h1
        simpa using this
      subst h2 hur
      have h5 := ih (q.reverse ++ (1, i') :: (-1, j') :: ur') i j v (by simp)
      have h6 := NFat.step_left (isCellOp_sigma a i' j').isSpanOp
        (fun ur₀ v₀ g hg => (NF.sigma ur₀ i' j' v₀ g (hg.congr (by simp))).congr (by simp))
        ur' q i j v (g := f)
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          List.reverse_cons, List.reverse_nil] using h5)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.reverse_cons, List.reverse_nil] using h6
  | cap ur' i' v' t f hf ih =>
    rcases pair_position hw (E_ne_F i i') (E_ne_F i' j) with ⟨h1, h2, h3, h4⟩ | ⟨q, h1, h2⟩ |
      ⟨q, h1, h2⟩
    · obtain rfl : ur = ur' := List.reverse_injective h1
      obtain rfl : i = i' := (Prod.mk.inj h2).2
      obtain rfl : j = i := (Prod.mk.inj h3).2
      subst h4
      exact NFat.cap rfl t f hf
    · have hur' : ur' = q.reverse ++ (-1, j) :: (1, i) :: ur := by
        have := congrArg List.reverse h1
        simpa using this
      subst h2 hur'
      have h5 := ih ur i j (q ++ v') (by simp)
      have h6 := NFat.step_right (isCellOp_cap a i' t).isSpanOp
        (fun ur₀ v₀ g hg => (NF.cap ur₀ i' v₀ t g (hg.congr (by simp))).congr (by simp))
        ur i j q v' (g := f)
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          List.reverse_cons, List.reverse_nil] using h5)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.reverse_cons, List.reverse_nil, Zcap_apply] using h6
    · have hur : ur = q.reverse ++ (-1, i') :: (1, i') :: ur' := by
        have := congrArg List.reverse h1
        simpa using this
      subst h2 hur
      have h5 := ih (q.reverse ++ ur') i j v (by simp)
      have h6 := NFat.step_left (isCellOp_cap a i' t).isSpanOp
        (fun ur₀ v₀ g hg => (NF.cap ur₀ i' v₀ t g (hg.congr (by simp))).congr (by simp))
        ur' q i j v (g := f)
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          List.reverse_cons, List.reverse_nil] using h5)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        List.reverse_cons, List.reverse_nil, Zcap_apply] using h6
  | add w f g _ _ ihf ihg => exact NFat.add _ _ (ihf ur i j v hw) (ihg ur i j v hw)
  | smul w r f _ ih => exact NFat.smul r _ (ih ur i j v hw)
  | zero w => exact NFat.zero

end NFat

end Spanning

end KacMoody
