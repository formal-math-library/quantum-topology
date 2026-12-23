/-
The normal forms are stable under the dots.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedBub

/-!
# Stability of the normal forms under the dots

Two of the closure properties `KacMoody.Spanning.Closed` of the normal forms at a word, given
the closure properties at all smaller words:

* `KacMoody.Spanning.closed_dot`: stability under the dot on a letter `E_i`;
* `KacMoody.Spanning.closed_dotF`: stability under the dot on a letter `F_i`.

A dot meets a sideways crossing or a cap of a normal form only on one of its two letters; it
then slides through the sideways crossing, up to a cap followed by a cup when the two colours
agree (`KacMoody.Zdot_Zsigma`, `KacMoody.ZdotF_Zsigma`, `KacMoody.Zdot_Zsigma_of_ne`,
`KacMoody.ZdotF_Zsigma_of_ne`), or is added to the dots of the cap.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- A dot on the strand `E_i` passes through the sideways crossing `σ_ij` of two strands of
different colours: `(x F_j) ; σ = σ ; (F_j x)`. -/
theorem Zdot_Zsigma_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (f : UFam k α R a) :
    Zdot a ur i ((-1, j) :: v) (Zsigma a ur i j v f) =
      Zsigma a ur i j v (Zdot a ((-1, j) :: ur) i v f) := by
  rw [Zsigma_apply, Zsigma_apply, ← sw_unit_dot_0, Zdot_Zcross_of_ne' a _ (Ne.symm hij),
    sw_dot_counit_0]

/-- A dot on the strand `F_j` passes through the sideways crossing `σ_ij` of two strands of
different colours: `(E_i x') ; σ = σ ; (x' E_i)`. -/
theorem ZdotF_Zsigma_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I)) (f : UFam k α R a) :
    ZdotF a ((1, i) :: ur) j v (Zsigma a ur i j v f) =
      Zsigma a ur i j v (ZdotF a ur j ((1, i) :: v) f) := by
  have e1 := fun g : UFam k α R a => Zgen_ZdotF_exch (isGenFam_unit j) a ur [(1, i)] v j g
  have e2 := fun g : UFam k α R a =>
    Zgen_ZdotF_exch (isGenFam_cross j i) a ((-1, j) :: ur) [] v j g
  have e3 := fun g : UFam k α R a =>
    ZdotF_Zgen_exch (isGenFam_cross j i) a ur [] ((-1, j) :: v) j g
  have e4 := fun g : UFam k α R a => ZdotF_Zgen_exch (isGenFam_counit j) a ur [(1, i)] v j g
  simp only [List.append_nil, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil, Zgen_unit, Zgen_cross, Zgen_counit] at e1 e2 e3 e4
  rw [Zsigma_apply, Zsigma_apply, ← e1, ← e2, ZdotF_Zcounit,
    ← Zdot_Zcross_of_ne a _ (Ne.symm hij), ← Zunit_ZdotF, e3, e4]

namespace Spanning

/-- A letter of a word that meets two adjacent letters of the word is one of them. -/
theorem letter_position {A : Type*} {p p' s s' : List A} {x y z : A}
    (h : p ++ z :: s = p' ++ x :: y :: s') (h1 : p'.length ≤ p.length)
    (h2 : p.length ≤ p'.length + 1) :
    (p = p' ∧ z = x ∧ s = y :: s') ∨ (p = p' ++ [x] ∧ z = y ∧ s = s') := by
  obtain ⟨q, rfl, hs⟩ := exists_append_of_append_eq h.symm h1
  match q, hs, h2 with
  | [], hs, _ =>
    simp only [List.nil_append, List.cons.injEq] at hs
    exact Or.inl ⟨by simp, hs.1.symm, hs.2.symm⟩
  | [x'], hs, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact Or.inr ⟨rfl, rfl, rfl⟩
  | _ :: _ :: q, _, h2 =>
    simp only [List.length_append, List.length_cons] at h2
    omega

variable {a : X}

/-- A cap `ε_i` followed by a normal form is a normal form. -/
theorem NF.counit (ur : List (Letter I)) (i : I) (v : List (Letter I)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ v) f) :
    NF a (ur.reverse ++ (1, i) :: (-1, i) :: v) (Zcounit a ur i v f) :=
  (NF.cap ur i v 0 f hf).congr_fam (by rw [pow_zero, Module.End.one_apply])

/-- The normal forms at a word are stable under the dot on a letter `E_i`, given the closure
properties at all smaller words. -/
theorem closed_dot [HasCoreRel α Q R] (a : X) (w' : List (Letter I))
    (ih : ∀ w'', Lt w'' w' → Closed k α R a w'')
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hw : ur.reverse ++ (1, i) :: v = w')
    (f : UFam k α R a) (hf : NF a w' f) : NF a w' (Zdot a ur i v f) := by
  subst hw
  have key := NF.of_spanOp_of_closed (Z := fun ur v => Zdot a ur i v)
    (isCellOp_dotU a i).isSpanOp
    (fun ur v br x T B hw hT hB => (NF.base_dot (by simpa using hw) hT hB).congr (by simp))
    (fun ur v ur' i' j v' f ih hw h1 h2 hf => by
      rcases letter_position (p := ur.reverse) (p' := ur'.reverse) (by simpa using hw)
        (by simpa using Nat.lt_succ_iff.1 h1) (by simpa using Nat.lt_succ_iff.1 h2) with
        ⟨e1, e2, rfl⟩ | ⟨-, e2, -⟩
      · obtain rfl : ur = ur' := List.reverse_injective e1
        obtain rfl : i = i' := (Prod.mk.inj e2).2
        have C₁ := ih _ (by simpa using lt_swap ur.reverse i j v')
        by_cases hij : i = j
        · subst hij
          rw [Zdot_Zsigma]
          exact ((NF.sigma ur i i v' _ (C₁.dot ((-1, i) :: ur) i v' (by simp) f hf)).sub
            (NF.counit ur i v' (C₁.unit ur i v' (by simp) f hf))).congr (by simp)
        · rw [Zdot_Zsigma_of_ne a ur hij]
          exact (NF.sigma ur i j v' _ (C₁.dot ((-1, j) :: ur) i v' (by simp) f hf)).congr
            (by simp)
      · exact absurd e2 (E_ne_F i j))
    (fun ur v ur' i' v' t f ih hw h1 h2 hf => by
      rcases letter_position (p := ur.reverse) (p' := ur'.reverse) (by simpa using hw)
        (by simpa using Nat.lt_succ_iff.1 h1) (by simpa using Nat.lt_succ_iff.1 h2) with
        ⟨e1, e2, rfl⟩ | ⟨-, e2, -⟩
      · obtain rfl : ur = ur' := List.reverse_injective e1
        obtain rfl : i = i' := (Prod.mk.inj e2).2
        have e : Zdot a ur i ((-1, i) :: v') (Zcap a ur i t v' f) = Zcap a ur i (t + 1) v' f := by
          rw [Zcap_apply, Zcap_apply, pow_succ', Module.End.mul_apply]
        rw [e]
        exact NF.cap' ur i v' (t + 1) hf (by simp)
      · exact absurd e2 (E_ne_F i i'))
    ur v f (by simpa using ih) (hf.congr (by simp))
  exact key.congr (by simp)

/-- The normal forms at a word are stable under the dot on a letter `F_i`, given the closure
properties at all smaller words. -/
theorem closed_dotF [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X) (w' : List (Letter I))
    (ih : ∀ w'', Lt w'' w' → Closed k α R a w'')
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hw : ur.reverse ++ (-1, i) :: v = w')
    (f : UFam k α R a) (hf : NF a w' f) : NF a w' (ZdotF a ur i v f) := by
  subst hw
  have key := NF.of_spanOp_of_closed (Z := fun ur v => ZdotF a ur i v)
    (isCellOp_dotF a i).isSpanOp
    (fun ur v br x T B hw hT hB => (NF.base_dotF (by simpa using hw) hT hB).congr (by simp))
    (fun ur v ur' i' j v' f ih hw h1 h2 hf => by
      rcases letter_position (p := ur.reverse) (p' := ur'.reverse) (by simpa using hw)
        (by simpa using Nat.lt_succ_iff.1 h1) (by simpa using Nat.lt_succ_iff.1 h2) with
        ⟨-, e2, -⟩ | ⟨e1, e2, rfl⟩
      · exact absurd e2.symm (E_ne_F i' i)
      · obtain rfl : ur = (1, i') :: ur' := by
          have := congrArg List.reverse e1
          simpa using this
        obtain rfl : i = j := (Prod.mk.inj e2).2
        have C₁ := ih _ (by simpa using lt_swap ur'.reverse i' i v)
        by_cases hij : i' = i
        · subst hij
          rw [ZdotF_Zsigma]
          exact ((NF.sigma ur' i' i' v _ (C₁.dotF ur' i' ((1, i') :: v) (by simp) f hf)).sub
            (NF.counit ur' i' v (C₁.unit ur' i' v (by simp) f hf))).congr (by simp)
        · rw [ZdotF_Zsigma_of_ne a ur' hij]
          exact (NF.sigma ur' i' i v _ (C₁.dotF ur' i ((1, i') :: v) (by simp) f hf)).congr
            (by simp))
    (fun ur v ur' i' v' t f ih hw h1 h2 hf => by
      rcases letter_position (p := ur.reverse) (p' := ur'.reverse) (by simpa using hw)
        (by simpa using Nat.lt_succ_iff.1 h1) (by simpa using Nat.lt_succ_iff.1 h2) with
        ⟨-, e2, -⟩ | ⟨e1, e2, rfl⟩
      · exact absurd e2.symm (E_ne_F i' i)
      · obtain rfl : ur = (1, i') :: ur' := by
          have := congrArg List.reverse e1
          simpa using this
        obtain rfl : i = i' := (Prod.mk.inj e2).2
        have ex := fun g : UFam k α R a => ((isCellOp_dotU (α := α) (R := R) a i).isSpanOp.exch
          (isCellOp_dotF a i).isSpanOp ur' [] v g).symm
        simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.cons_append]
          at ex
        have e : ZdotF a ((1, i) :: ur') i v (Zcap a ur' i t v f) = Zcap a ur' i (t + 1) v f := by
          rw [Zcap_apply, Zcap_apply, pow_apply_comm_right ex, ZdotF_Zcounit, pow_succ,
            Module.End.mul_apply]
        rw [e]
        exact NF.cap' ur' i v (t + 1) hf (by simp))
    ur v f (by simpa using ih) (hf.congr (by simp))
  exact key.congr (by simp)

end Spanning

end KacMoody
