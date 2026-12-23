/-
The normal forms are closed under the cup of the first duality.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedBub

/-!
# Closure of the normal forms under the cup `η`

A cup `η_i` that ends at a word `w'`, followed by a normal form at `w'`, is a normal form at
the word where it starts (`KacMoody.Spanning.closed_unit`), provided that the closure properties
`KacMoody.Spanning.Closed` hold at all smaller words and that the left partial trace
`KacMoody.Spanning.UnitBase` is known.

The proof is an induction on the normal form. At a word `F_b E_x` it is the partial trace. A
sideways crossing or a cap that does not meet the two letters `F_i E_i` made by the cup is moved
past it by the interchange law. A sideways crossing that meets them is turned around the cup by
a pitchfork (`KacMoody.Zunit_ZcrossF`, `KacMoody.Zunit_Zsigma`) and becomes a crossing of two
strands `F` or of two strands `E`, and a cap that meets them is straightened by a zigzag
relation and leaves dots on a strand (`KacMoody.Zunit_Zdots_Zcounit_left`,
`KacMoody.Zunit_Zdots_Zcounit_right`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

section Zigzag

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type*} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- A zigzag with dots: a unit on the left of a strand `F_i`, dots on the new strand `E_i`, and
the counit on this strand and the old strand `F_i` make the same number of dots on `F_i`. -/
theorem Zunit_Zdots_Zcounit_left [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (t : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i ((-1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((-1, i) :: v) ^ t)
        (Zcounit a ((-1, i) :: ur) i v f)) =
      (ZdotF a ur i v ^ t) (P a ur ((-1, i) :: v) f) := by
  induction t generalizing f with
  | zero => simpa using Zunit_Zcounit' a ur i v f
  | succ t ih =>
    have e1 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
      Zgen_ZdotF_exch (isGenFam_dot i) a ((-1, i) :: ur) [] v i g
    have e2 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
      Zgen_ZdotF_exch (isGenFam_unit i) a ur [] v i g
    simp only [List.nil_append, List.reverse_nil, List.reverse_cons, List.cons_append,
      Zgen_dot, Zgen_unit] at e1 e2
    rw [pow_succ, Module.End.mul_apply, ← ZdotF_Zcounit, pow_apply_comm_left e1, e2, ih,
      pow_succ', Module.End.mul_apply]

/-- A zigzag with dots: a unit on the right of a strand `E_i`, dots on this strand, and the
counit on it and the new strand `F_i` make the same number of dots on the new strand `E_i`. -/
theorem Zunit_Zdots_Zcounit_right [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (t : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ((1, i) :: ur) i v ((Zdot a ur i ((-1, i) :: (1, i) :: v) ^ t)
        (Zcounit a ur i ((1, i) :: v) f)) =
      (Zdot a ur i v ^ t) (P a ur ((1, i) :: v) f) := by
  rw [← pow_apply_comm_left (fun g => sw_dot_unit_0 a ur i i v g), Zunit_Zcounit]

end Zigzag

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

section Lists

variable {A : Type*}

/-- Two pairs of adjacent entries of a list that are not disjoint are the same pair, or the
second entry of one is the first entry of the other. -/
theorem pair_overlap {p p' s s' : List A} {x y x' y' : A}
    (h : p ++ x :: y :: s = p' ++ x' :: y' :: s')
    (hd : ¬(p.length + 2 ≤ p'.length ∨ p'.length + 2 ≤ p.length)) :
    (p = p' ∧ x = x' ∧ y = y' ∧ s = s') ∨ (p' = p ++ [x] ∧ y = x' ∧ s = y' :: s') ∨
      (p = p' ++ [x'] ∧ y' = x ∧ s' = y :: s) := by
  rcases Nat.le_total p.length p'.length with hl | hl
  · obtain ⟨q, rfl, h2⟩ := exists_append_of_append_eq h hl
    match q, h2 with
    | [], h2 =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simp, h2.1, h2.2.1, h2.2.2⟩
    | [z], h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | z :: z' :: q, _ => exact absurd (Or.inl (by simp)) hd
  · obtain ⟨q, rfl, h2⟩ := exists_append_of_append_eq h.symm hl
    match q, h2 with
    | [], h2 =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simp, h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩
    | [z], h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | z :: z' :: q, _ => exact absurd (Or.inr (by simp)) hd

end Lists

/-- A word `F_b E_x` with two adjacent letters `F_i E_i`: these are the last letter of `F_b`
and the first letter of `E_x`. -/
theorem Fword_append_Eword_eq {br x : List I} {ur : List (Letter I)} {i : I}
    {v : List (Letter I)}
    (h : (Fword br).reverse ++ Eword x = ur.reverse ++ (-1, i) :: (1, i) :: v) :
    ∃ br' x', br = i :: br' ∧ x = i :: x' ∧ ur = Fword br' ∧ v = Eword x' := by
  rcases List.append_eq_append_iff.1 h with ⟨a', -, h2⟩ | ⟨c', h1, h2⟩
  · exact absurd (h2 ▸ by simp) (not_mem_Eword i x)
  · match c', h1, h2 with
    | [], _, h2 =>
      exact absurd (by rw [← List.nil_append (Eword x), ← h2]; simp) (not_mem_Eword i x)
    | [l], h1, h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      have h3 : Fword br = (-1, i) :: ur := by
        have := congrArg List.reverse h1
        simpa using this
      match br, x, h3, h2 with
      | [], _, h3, _ => simp at h3
      | _ :: _, [], _, h2 => simp at h2
      | j :: br', j' :: x', h3, h2 =>
        rw [Fword_cons] at h3
        rw [Eword_cons] at h2
        obtain ⟨e3, rfl⟩ := List.cons.inj h3
        obtain ⟨e2, rfl⟩ := List.cons.inj h2
        obtain rfl : j = i := (Prod.mk.inj e3).2
        obtain rfl : j' = j := (Prod.mk.inj e2).2.symm
        exact ⟨br', x', rfl, rfl, rfl, rfl⟩
    | l :: l' :: c', h1, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      refine absurd ?_ (not_mem_Fword i br)
      rw [← List.mem_reverse, h1, ← h2.2.1]
      simp

/-- Moving a letter `F_j` before the two letters `F_i E_i` on its left makes a word smaller. -/
theorem lt_swap_left (p : List (Letter I)) (i j : I) (q : List (Letter I)) :
    Lt (p ++ (-1, j) :: (-1, i) :: (1, i) :: q) (p ++ (-1, i) :: (1, i) :: (-1, j) :: q) := by
  refine Or.inr ⟨by simp, ?_⟩
  simp only [inv_append, inv_cons_E, inv_cons_F, countF_cons_E, countF_cons_F]
  omega

/-- Moving a letter `E_j` behind the two letters `F_i E_i` on its right makes a word
smaller. -/
theorem lt_swap_right (p : List (Letter I)) (i j : I) (q : List (Letter I)) :
    Lt (p ++ (-1, i) :: (1, i) :: (1, j) :: q) (p ++ (1, j) :: (-1, i) :: (1, i) :: q) := by
  refine Or.inr ⟨by simp, ?_⟩
  simp only [inv_append, inv_cons_E, inv_cons_F, countF_cons_E, countF_cons_F]
  omega

/-- The normal forms are closed under the cup `η_i`: if the closure properties hold at all
words smaller than `w'` and the left partial trace is known, then a cup `η_i` that ends at
`w'`, followed by a normal form at `w'`, is a normal form at the word where the cup starts. -/
theorem closed_unit [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X) (w' : List (Letter I))
    (ih : ∀ w'', Lt w'' w' → Closed k α R a w'') (hU : UnitBase k α R a)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hw : ur.reverse ++ (-1, i) :: (1, i) :: v = w') (f : UFam k α R a) (hf : NF a w' f) :
    NF a (ur.reverse ++ v) (Zunit a ur i v f) := by
  have hZ := (isCellOp_unit (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := R) a i).isSpanOp
  induction hf generalizing ur v with
  | base br x T B hT hB =>
    obtain ⟨br', x', rfl, rfl, rfl, rfl⟩ := Fword_append_Eword_eq hw.symm
    exact hU br' x' i T B (fun m g hg =>
      (ih _ (by simpa using lt_remove (Fword br').reverse (-1, i) (1, i) (Eword x'))).bub
        (Fword br') i m (Eword x') rfl g hg) hT hB
  | sigma ur' i' j' v' f hf _ =>
    by_cases hd : ur.length + 2 ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · exact (NF.step_of_disjoint hZ (isCellOp_sigma a i' j').isSpanOp
        (fun ur₀ v₀ g hg => (NF.sigma ur₀ i' j' v₀ g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw)
        (fun ur₁ v₁ h₁ => ((ih _ (lt_swap ur'.reverse i' j' v')).unit ur₁ i v₁
          (by simpa using h₁) f hf).congr (by simp)) hd).congr (by simp)
    · rcases pair_overlap hw (by simpa using hd) with ⟨-, h2, -, -⟩ | ⟨h1, h2, rfl⟩ |
        ⟨h1, h2, rfl⟩
      · exact absurd h2.symm (E_ne_F i' i)
      · obtain rfl : ur' = (-1, i) :: ur := by
          have := congrArg List.reverse h1
          simpa using this
        obtain rfl : i = i' := (Prod.mk.inj h2).2
        rw [← Zunit_ZcrossF a ur j' i v' f]
        have h3 := (ih _ (lt_swap ((-1, i) :: ur).reverse i j' v')).crossF ur j' i
          ((1, i) :: v') (by simp) f hf
        exact ((ih _ (by simpa using lt_swap_left ur.reverse i j' v')).unit ((-1, j') :: ur) i v'
          (by simp) _ h3).congr (by simp)
      · obtain rfl : ur = (1, i') :: ur' := by
          have := congrArg List.reverse h1
          simpa using this
        obtain rfl : i = j' := (Prod.mk.inj h2).2.symm
        rw [Zunit_Zsigma a ur' i' i v f]
        have h3 := (ih _ (lt_swap ur'.reverse i' i ((1, i) :: v))).cross ((-1, i) :: ur') i i'
          v (by simp) f hf
        exact ((ih _ (by simpa using lt_swap_right ur'.reverse i i' v)).unit ur' i
          ((1, i') :: v) (by simp) _ (h3.congr (by simp))).congr (by simp)
  | cap ur' i' v' t f hf _ =>
    have hlt := lt_remove ur'.reverse (1, i') (-1, i') v'
    by_cases hd : ur.length + 2 ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · exact (NF.step_of_disjoint hZ (isCellOp_cap a i' t).isSpanOp
        (fun ur₀ v₀ g hg => (NF.cap ur₀ i' v₀ t g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw)
        (fun ur₁ v₁ h₁ =>
          ((ih _ hlt).unit ur₁ i v₁ (by simpa using h₁) f hf).congr (by simp))
        hd).congr (by simp)
    · rcases pair_overlap hw (by simpa using hd) with ⟨-, h2, -, -⟩ | ⟨h1, h2, rfl⟩ |
        ⟨h1, h2, rfl⟩
      · exact absurd h2.symm (E_ne_F i' i)
      · obtain rfl : ur' = (-1, i) :: ur := by
          have := congrArg List.reverse h1
          simpa using this
        obtain rfl : i = i' := (Prod.mk.inj h2).2
        rw [Zunit_Zdots_Zcounit_left a ur i v' t f, hf.proj ur ((-1, i) :: v') (by simp)]
        have hpow : ∀ n : ℕ, NF a (ur.reverse ++ (-1, i) :: v') ((ZdotF a ur i v' ^ n) f) := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, Module.End.one_apply]
            exact hf.congr (by simp)
          | succ n ihn =>
            rw [pow_succ', Module.End.mul_apply]
            exact ((ih _ hlt).dotF ur i v' (by simp) _ (ihn.congr (by simp))).congr (by simp)
        exact hpow t
      · obtain rfl : ur = (1, i') :: ur' := by
          have := congrArg List.reverse h1
          simpa using this
        obtain rfl : i = i' := (Prod.mk.inj h2).2.symm
        rw [Zunit_Zdots_Zcounit_right a ur' i v t f, hf.proj ur' ((1, i) :: v) rfl]
        have hpow : ∀ n : ℕ, NF a (ur'.reverse ++ (1, i) :: v) ((Zdot a ur' i v ^ n) f) := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, Module.End.one_apply]
            exact hf
          | succ n ihn =>
            rw [pow_succ', Module.End.mul_apply]
            exact (ih _ hlt).dot ur' i v rfl _ ihn
        exact (hpow t).congr (by simp)
  | add w₀ f g _ _ ihf ihg =>
    rw [map_add]
    exact NF.add _ _ _ (ihf ih ur v hw) (ihg ih ur v hw)
  | smul w₀ r f _ ihf =>
    rw [map_smul]
    exact NF.smul _ r _ (ihf ih ur v hw)
  | zero w₀ =>
    rw [map_zero]
    exact NF.zero _

end Spanning

end KacMoody
