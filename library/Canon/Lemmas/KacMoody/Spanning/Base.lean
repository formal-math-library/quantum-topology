/-
The normal forms at the words `F_b E_x` under dots, crossings and operators at the far right.
-/
import Canon.Lemmas.KacMoody.Spanning.Caps

/-!
# The normal forms at the words `F_b E_x`

A dot on a letter or a crossing of two adjacent letters `E` or `F` of a word `F_b E_x`, followed
by one of the families `T (capsOp a b.reverse (B (seed a)))` of the definition of the normal
forms, is again such a family: on the letters `E` the dot or the crossing is added to the
positive operator `T` (`KacMoody.Spanning.NF.base_dot`, `KacMoody.Spanning.NF.base_cross`); on
the letters `F` it is first moved through the nested caps by the cyclicity relations
(`KacMoody.ZdotF_Zlcounit`, `KacMoody.ZcrossF_Zlcounit_Zlcounit`), which gives
`KacMoody.Spanning.NF.base_dotF` and `KacMoody.Spanning.NF.base_crossF`.

An operator at the far right of the word that is a polynomial in the bubbles at the empty word
keeps the normal forms (`KacMoody.Spanning.NF.far`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- A dot slides around the cap `ε'`: `(x' E_i) ; ε' = (F_i x) ; ε'`. -/
theorem ZdotF_Zlcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZdotF a ur i ((1, i) :: v) (Zlcounit a ur i v f) =
      Zdot a ((-1, i) :: ur) i v (Zlcounit a ur i v f) := by
  have hl := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  have hd := (Spanning.isCellOp_dotU (α := α) (R := R) a i).isSpanOp
  have e1 := hl.exch hl ur [] v f
  have e2 := hd.exch hl ((-1, i) :: ur) [] v (Zlcounit a ur i v f)
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2
  rw [ZdotF_apply, Zunit_Zdot_Zcounit_eq_Zlunit_Zdot_Zlcounit, e1, e2, Zlunit_Zlcounit,
    P_Zdot a _ _ _ _ _ (by simp)]

/-- A crossing of two strands `F` followed by the nested caps `ε'` is the crossing of the two
strands `E` followed by the nested caps. -/
theorem ZcrossF_Zlcounit_Zlcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZcrossF a ur i j ((1, i) :: (1, j) :: v)
        (Zlcounit a ((-1, j) :: ur) i ((1, j) :: v) (Zlcounit a ur j v f)) =
      Zcross a ((-1, j) :: (-1, i) :: ur) i j v
        (Zlcounit a ((-1, i) :: ur) j ((1, i) :: v) (Zlcounit a ur i v f)) := by
  have hli := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  have hlj := (isCellOp_lcounit (α := α) (R := R) a j).isSpanOp
  have hx := (Spanning.isCellOp_crossU (α := α) (R := R) a i j).isSpanOp
  have hu := (isCellOp_lunit (α := α) (R := R) a j).isSpanOp
  -- the cap on the inner strands moves before the left mate of the crossing
  have e1 := fun g => hli.exch hli ur [(-1, j)] ((1, j) :: v) g
  have e2 := fun g => hlj.exch hli ((-1, i) :: ur) [(1, i), (-1, j)] ((1, j) :: v) g
  have e3 := fun g => hx.exch hli ((-1, j) :: (-1, i) :: ur) [(-1, j)] ((1, j) :: v) g
  have e4 := fun g => hu.exch hli ((1, i) :: (-1, j) :: (-1, i) :: ur) [] ((1, j) :: v) g
  -- the cap on the outer strands moves before the left mate of the crossing
  have e5 := fun g => hli.exch hlj ur [] v g
  have e6 := fun g => hlj.exch hlj ((-1, i) :: ur) [(1, i)] v g
  have e7 := fun g => hx.exch hlj ((-1, j) :: (-1, i) :: ur) [] v g
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2 e3 e4 e5 e6 e7
  have key := Zunit_Zunit_Zcross_Zcounit_Zcounit (h := h) (c := c) a ur i j
    ((1, i) :: (1, j) :: v) (Zlcounit a ((-1, j) :: ur) i ((1, j) :: v) (Zlcounit a ur j v f))
  rw [ZcrossF_apply, Zsigma_apply, key, e1, e2, e3, e4, Zlunit_Zlcounit, P_Zlunit a _ _ _ _ _
    (by simp), e5, e6, e7, Zlunit_Zlcounit, P_Zcross a _ _ _ _ _ _ (by simp)]

namespace Spanning

/-- The nested caps of a concatenation. -/
theorem capsP_append (a : X) (ur v : List (Letter I)) (br₁ br₂ : List I) :
    (capsP a ur v (br₁ ++ br₂) : Module.End k (UFam k α R a)) =
      capsP a (Fword br₂ ++ ur) (Eword br₂ ++ v) br₁ * capsP a ur v br₂ := by
  induction br₁ with
  | nil =>
    ext f : 1
    have e := (isSpanOp_capsP (α := α) (R := R) a br₂).proj ur v f
    rw [List.nil_append, Module.End.mul_apply, capsP]
    simp only [P, List.reverse_append, List.append_assoc] at e ⊢
    exact e.symm
  | cons j br₁ ih =>
    rw [List.cons_append, capsP, capsP, ih, mul_assoc]
    simp only [Fword_append, Eword_append, List.append_assoc]

section Base

variable {a : X}

/-- A dot on a letter `E_i` of a word `F_b E_x` gives a normal form from a normal form of the
definition. -/
theorem NF.base_dot {ur : List (Letter I)} {i : I} {v : List (Letter I)} {br x : List I}
    {T B : Module.End k (UFam k α R a)}
    (hw : ur.reverse ++ (1, i) :: v = (Fword br).reverse ++ Eword x)
    (hT : PosOp a (Fword br) x br T) (hB : B ∈ Algebra.adjoin k (farBub k α R a)) :
    NF a (ur.reverse ++ (1, i) :: v) (Zdot a ur i v (T (capsOp a br (B (seed k α R a))))) := by
  obtain ⟨x₁, x₂, rfl, rfl, rfl⟩ := exists_of_E_mem hw
  exact (NF.base br _ _ B (PosOp.dot x₁ i x₂ br T hT) hB).congr hw.symm

/-- A crossing of two letters `E` of a word `F_b E_x` gives a normal form from a normal form of
the definition. -/
theorem NF.base_cross {ur : List (Letter I)} {i j : I} {v : List (Letter I)} {br x : List I}
    {T B : Module.End k (UFam k α R a)}
    (hw : ur.reverse ++ (1, j) :: (1, i) :: v = (Fword br).reverse ++ Eword x)
    (hT : PosOp a (Fword br) x br T) (hB : B ∈ Algebra.adjoin k (farBub k α R a)) :
    NF a (ur.reverse ++ (1, i) :: (1, j) :: v)
      (Zcross a ur i j v (T (capsOp a br (B (seed k α R a))))) := by
  obtain ⟨x₁, x₂, rfl, rfl, h2⟩ := exists_of_E_mem hw
  obtain ⟨i', x₂', rfl, h3, rfl⟩ := List.map_eq_cons_iff.1 h2.symm
  obtain rfl : i' = i := (Prod.mk.inj h3).2
  exact (NF.base br _ _ B (PosOp.cross x₁ i' j x₂' br T hT) hB).congr (by simp [Eword])

/-- An operator of spans of diagrams from the empty word to itself, standing at the far right of
the word, that is a polynomial in the bubbles at the empty word, keeps the normal forms. -/
theorem NF.far {Z : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    (hZ : IsSpanOp a Z [] []) (hZ0 : Z [] [] ∈ Algebra.adjoin k (farBub k α R a))
    {w : List (Letter I)} {f : UFam k α R a} (hf : NF a w f) : NF a w (Z w.reverse [] f) := by
  induction hf with
  | base br x T B hT hB =>
    have hg : P a [] [] (B (seed k α R a)) = B (seed k α R a) :=
      P_adjoin_farBub a hB _ (P_seed a)
    have hg' : P a [] [] (Z [] [] (B (seed k α R a))) = Z [] [] (B (seed k α R a)) :=
      hZ.proj [] [] _
    have e1 := hT.exch_far hZ (capsOp a br (B (seed k α R a)))
    have e2 := (isSpanOp_capsP (α := α) (R := R) a br).exch hZ [] [] [] (B (seed k α R a))
    simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_append,
      List.reverse_reverse] at e2
    rw [capsOp_eq_capsP a br _ hg, ← e2, ← capsOp_eq_capsP a br _ hg'] at e1
    have e3 : ((Fword br).reverse ++ Eword x).reverse = (Eword x).reverse ++ Fword br := by
      simp
    rw [e3, capsOp_eq_capsP a br _ hg, ← e1]
    exact NF.base br x T (Z [] [] * B) hT (mul_mem hZ0 hB)
  | sigma ur i j v f _ ih =>
    have e := (isCellOp_sigmaU (α := α) (R := R) a i j).isSpanOp.exch hZ ur v [] f
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil, List.reverse_reverse, List.reverse_nil] at e ih ⊢
    rw [← e]
    exact NF.sigma ur i j v _ ih
  | cap ur i v t f _ ih =>
    have e := (isCellOp_cap (α := α) (R := R) a i t).isSpanOp.exch hZ ur v [] f
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil, List.reverse_reverse, List.reverse_nil,
      Zcap_apply] at e ih ⊢
    rw [← e]
    exact NF.cap ur i v t _ ih
  | add w f g _ _ ihf ihg =>
    rw [map_add]
    exact NF.add w _ _ ihf ihg
  | smul w r f _ ih =>
    rw [map_smul]
    exact NF.smul w r _ ih
  | zero w =>
    rw [map_zero]
    exact NF.zero w

/-- A dot on a letter `F_j` before the nested caps is the dot on the letter `E_j` at the other
end of its cap. -/
theorem ZdotF_capsOp [HasLeftRel α h Q c R] (br₁ : List I) (j : I) (br₂ : List I)
    (g : UFam k α R a) (hg : P a [] [] g = g) :
    ZdotF a (Fword br₂) j ((Fword br₁).reverse ++ Eword (br₁ ++ j :: br₂))
        (capsOp a (br₁ ++ j :: br₂) g) =
      Zdot a ((Eword br₁).reverse ++ Fword (br₁ ++ j :: br₂)) j (Eword br₂)
        (capsOp a (br₁ ++ j :: br₂) g) := by
  have hc := isSpanOp_capsP (α := α) (R := R) a br₁
  have hF := (isCellOp_dotF (α := α) (R := R) a j).isSpanOp
  have hd := (isCellOp_dotU (α := α) (R := R) a j).isSpanOp
  have e1 := fun f => hF.exch hc (Fword br₂) [] ((1, j) :: Eword br₂) f
  have e2 := fun f => hc.exch hd ((-1, j) :: Fword br₂) [] (Eword br₂) f
  rw [capsOp_eq_capsP a _ g hg, capsP_append, Module.End.mul_apply, capsP, Module.End.mul_apply]
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append, List.append_assoc, List.reverse_append, List.reverse_reverse,
    Eword_append, Eword_cons, Fword_append, Fword_cons] at e1 e2 ⊢
  rw [e1, ZdotF_Zlcounit, e2]

/-- A dot on a letter `F_j` of a word `F_b E_x` gives a normal form from a normal form of the
definition. -/
theorem NF.base_dotF [HasLeftRel α h Q c R] {ur : List (Letter I)} {j : I} {v : List (Letter I)}
    {br x : List I} {T B : Module.End k (UFam k α R a)}
    (hw : ur.reverse ++ (-1, j) :: v = (Fword br).reverse ++ Eword x)
    (hT : PosOp a (Fword br) x br T) (hB : B ∈ Algebra.adjoin k (farBub k α R a)) :
    NF a (ur.reverse ++ (-1, j) :: v) (ZdotF a ur j v (T (capsOp a br (B (seed k α R a))))) := by
  obtain ⟨br₁, br₂, rfl, rfl, rfl⟩ := exists_of_F_mem hw
  have hg : P a [] [] (B (seed k α R a)) = B (seed k α R a) :=
    P_adjoin_farBub a hB _ (P_seed a)
  obtain ⟨T', hT', e⟩ := PosOp.exch_left (isCellOp_dotF (α := α) (R := R) a j).isSpanOp
    (Fword br₂) (Fword br₁).reverse (x := x) (y := br₁ ++ j :: br₂) (T := T)
    (by simpa using hT)
  have hT'' : PosOp a (Fword (br₁ ++ j :: br₂)) x (br₁ ++ j :: br₂) T' := by
    simpa using hT'
  rw [e, ZdotF_capsOp br₁ j br₂ _ hg]
  exact (NF.base _ x _ B (hT''.mul_dot br₁ j br₂) hB).congr hw.symm

/-- A crossing of two letters `F` before the nested caps is the crossing of the two letters `E`
at the other ends of their caps. -/
theorem ZcrossF_capsOp [HasLeftRel α h Q c R] (br₁ : List I) (i j : I) (br₂ : List I)
    (g : UFam k α R a) (hg : P a [] [] g = g) :
    ZcrossF a (Fword br₂) i j ((Fword br₁).reverse ++ Eword (br₁ ++ i :: j :: br₂))
        (capsOp a (br₁ ++ i :: j :: br₂) g) =
      Zcross a ((Eword br₁).reverse ++ Fword (br₁ ++ j :: i :: br₂)) i j (Eword br₂)
        (capsOp a (br₁ ++ j :: i :: br₂) g) := by
  have hc := isSpanOp_capsP (α := α) (R := R) a br₁
  have hF := (isCellOp_crossFU (α := α) (R := R) a i j).isSpanOp
  have hd := (isCellOp_crossU (α := α) (R := R) a i j).isSpanOp
  have e1 := fun f => hF.exch hc (Fword br₂) [] ((1, i) :: (1, j) :: Eword br₂) f
  have e2 := fun f => hc.exch hd ((-1, j) :: (-1, i) :: Fword br₂) [] (Eword br₂) f
  rw [capsOp_eq_capsP a _ g hg, capsOp_eq_capsP a _ g hg, capsP_append, capsP_append,
    Module.End.mul_apply, Module.End.mul_apply, capsP, capsP, capsP, capsP,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply]
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append, List.append_assoc, List.reverse_append, List.reverse_reverse,
    Eword_append, Eword_cons, Fword_append, Fword_cons] at e1 e2 ⊢
  rw [e1, ZcrossF_Zlcounit_Zlcounit, e2]

/-- A crossing of two letters `F` of a word `F_b E_x` gives a normal form from a normal form of
the definition. -/
theorem NF.base_crossF [HasLeftRel α h Q c R] {ur : List (Letter I)} {i j : I}
    {v : List (Letter I)} {br x : List I} {T B : Module.End k (UFam k α R a)}
    (hw : ur.reverse ++ (-1, j) :: (-1, i) :: v = (Fword br).reverse ++ Eword x)
    (hT : PosOp a (Fword br) x br T) (hB : B ∈ Algebra.adjoin k (farBub k α R a)) :
    NF a (ur.reverse ++ (-1, i) :: (-1, j) :: v)
      (ZcrossF a ur i j v (T (capsOp a br (B (seed k α R a))))) := by
  have hw' : ((-1, j) :: ur).reverse ++ (-1, i) :: v = (Fword br).reverse ++ Eword x := by
    simpa using hw
  obtain ⟨br₁, br₂', rfl, h2, rfl⟩ := exists_of_F_mem hw'
  obtain ⟨j', br₂, rfl, h3, h4⟩ := List.map_eq_cons_iff.1 h2.symm
  obtain rfl : j' = j := (Prod.mk.inj h3).2
  obtain rfl : ur = Fword br₂ := h4.symm
  have hg : P a [] [] (B (seed k α R a)) = B (seed k α R a) :=
    P_adjoin_farBub a hB _ (P_seed a)
  obtain ⟨T', hT', e⟩ := PosOp.exch_left (isCellOp_crossFU (α := α) (R := R) a i j').isSpanOp
    (Fword br₂) (Fword br₁).reverse (x := x) (y := br₁ ++ i :: j' :: br₂) (T := T)
    (by simpa using hT)
  have hT'' : PosOp a (Fword (br₁ ++ j' :: i :: br₂)) x (br₁ ++ i :: j' :: br₂) T' := by
    simpa using hT'
  rw [e, ZcrossF_capsOp br₁ i j' br₂ _ hg]
  exact (NF.base _ x _ B (hT''.mul_cross br₁ i j' br₂) hB).congr (by simp [Fword])

end Base

end Spanning

end KacMoody
