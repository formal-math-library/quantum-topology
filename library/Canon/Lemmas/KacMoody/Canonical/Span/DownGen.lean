/-
The dots and crossings on downward strands as bent dots and crossings.
-/
import Canon.Lemmas.KacMoody.Canonical.Span.DownHom

/-!
# The bent generators

* `KacMoody.Spanning.downOp_halfDot`, `KacMoody.Spanning.downOp_halfCross`: a dot or a crossing
  of `B` bent to downward strands is the dot or the crossing on the letters `F`, by cyclicity.
* `KacMoody.Spanning.actsOn_ZdotF`, `KacMoody.Spanning.actsOn_ZcrossF`: the same for the
  2-morphisms.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- A dot on a letter `F_j` before nested caps is the dot on the letter `E_j` at the other end of
its cap. -/
theorem ZdotF_capsP [HasLeftRel α h Q c R] (a : X) (v : List (Letter I)) (x₁ : List I) (j : I)
    (x₂ : List I) (f : UFam k α R a) :
    ZdotF a (Fword x₂) j ((Fword x₁).reverse ++ (Eword (x₁ ++ j :: x₂) ++ v))
        (capsP a [] v (x₁ ++ j :: x₂) f) =
      Zdot a ((Eword x₁).reverse ++ Fword (x₁ ++ j :: x₂)) j (Eword x₂ ++ v)
        (capsP a [] v (x₁ ++ j :: x₂) f) := by
  have hc := isSpanOp_capsP (α := α) (R := R) a x₁
  have hF := (isCellOp_dotF (α := α) (R := R) a j).isSpanOp
  have hd := (isCellOp_dotU (α := α) (R := R) a j).isSpanOp
  have e1 := fun f => hF.exch hc (Fword x₂) [] ((1, j) :: (Eword x₂ ++ v)) f
  have e2 := fun f => hc.exch hd ((-1, j) :: Fword x₂) [] (Eword x₂ ++ v) f
  rw [capsP_append, Module.End.mul_apply, capsP, Module.End.mul_apply]
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append, List.append_assoc, List.reverse_append, List.reverse_reverse,
    Eword_append, Eword_cons, Fword_append, Fword_cons] at e1 e2 ⊢
  rw [e1, ZdotF_Zlcounit, e2]

/-- A crossing of two letters `F` before nested caps is the crossing of the two letters `E` at
the other ends of their caps. -/
theorem ZcrossF_capsP [HasLeftRel α h Q c R] (a : X) (v : List (Letter I)) (x₁ : List I) (i j : I)
    (x₂ : List I) (f : UFam k α R a) :
    ZcrossF a (Fword x₂) i j ((Fword x₁).reverse ++ (Eword (x₁ ++ i :: j :: x₂) ++ v))
        (capsP a [] v (x₁ ++ i :: j :: x₂) f) =
      Zcross a ((Eword x₁).reverse ++ Fword (x₁ ++ j :: i :: x₂)) i j (Eword x₂ ++ v)
        (capsP a [] v (x₁ ++ j :: i :: x₂) f) := by
  have hc := isSpanOp_capsP (α := α) (R := R) a x₁
  have hF := (isCellOp_crossFU (α := α) (R := R) a i j).isSpanOp
  have hd := (isCellOp_crossU (α := α) (R := R) a i j).isSpanOp
  have e1 := fun f => hF.exch hc (Fword x₂) [] ((1, i) :: (1, j) :: (Eword x₂ ++ v)) f
  have e2 := fun f => hc.exch hd ((-1, j) :: (-1, i) :: Fword x₂) [] (Eword x₂ ++ v) f
  rw [capsP_append, capsP_append, Module.End.mul_apply, Module.End.mul_apply, capsP, capsP, capsP,
    capsP, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply]
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append, List.append_assoc, List.reverse_append, List.reverse_reverse,
    Eword_append, Eword_cons, Fword_append, Fword_cons] at e1 e2 ⊢
  rw [e1, ZcrossF_Zlcounit_Zlcounit, e2]

section Gen

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- A bent dot is the dot on the letter `F`. -/
theorem downOp_halfDot [HasLeftRel α h Q c R] (a : X) (v : List (Letter I)) (x₁ : List I) (j : I)
    (x₂ : List I) :
    (downOp hQ0 hQs a [] v _ _ (Hom₂.mk _ (halfDot k x₁ j x₂) (halfDot_mem_cells' x₁ j x₂)) :
        Module.End k (UFam k α R a)) =
      ZdotF a (Fword x₂) j ((Fword x₁).reverse ++ v) *
        P a [] ((Fword (x₁ ++ j :: x₂)).reverse ++ v) := by
  ext f : 1
  have e := upCellOp_halfDot_mul (α := α) (R := R) a (Fword (x₁ ++ j :: x₂))
    ((Fword (x₁ ++ j :: x₂)).reverse ++ v) x₁ j x₂ 1
  rw [mul_one, upCellOp_one] at e
  have ex := (isCellOp_dotF (α := α) (R := R) a j).isSpanOp.exch
    (isSpanOp_cupsP a (x₁ ++ j :: x₂)) (Fword x₂) (Fword x₁).reverse v
    (capsP a [] ((Fword (x₁ ++ j :: x₂)).reverse ++ v) (x₁ ++ j :: x₂) f)
  rw [downOp_apply, upOp_mk, List.append_nil, e, Module.End.mul_apply, Module.End.mul_apply,
    Zdot_P a _ _ _ _ _ (by simp)]
  simp only [show (upWord : List I → List (Letter I)) = Eword from rfl]
  rw [← ZdotF_capsP (h := h) (c := c)]
  simp only [List.reverse_append, List.reverse_reverse, List.nil_append, List.append_nil,
    List.append_assoc, Fword_append, Fword_cons, Eword_append, Eword_cons, List.reverse_cons,
    List.cons_append, List.reverse_nil] at ex ⊢
  rw [← ex]
  have hz := cupsP_capsP (α := α) (R := R) (h := h) (c := c) a [] v (x₁ ++ j :: x₂) f
  simp only [List.reverse_append, List.nil_append, List.append_nil, List.append_assoc,
    Fword_append, Fword_cons, List.reverse_cons, List.cons_append] at hz
  rw [hz]

/-- A bent crossing is the crossing of the two letters `F`. -/
theorem downOp_halfCross [HasLeftRel α h Q c R] (a : X) (v : List (Letter I)) (x₁ : List I)
    (i j : I) (x₂ : List I) :
    (downOp hQ0 hQs a [] v _ _ (Hom₂.mk _ (halfCross k x₁ i j x₂)
        (halfCross_mem_cells' x₁ i j x₂)) : Module.End k (UFam k α R a)) =
      ZcrossF a (Fword x₂) i j ((Fword x₁).reverse ++ v) *
        P a [] ((Fword (x₁ ++ i :: j :: x₂)).reverse ++ v) := by
  ext f : 1
  have e := upCellOp_halfCross_mul (α := α) (R := R) a (Fword (x₁ ++ j :: i :: x₂))
    ((Fword (x₁ ++ i :: j :: x₂)).reverse ++ v) x₁ i j x₂ 1
  rw [mul_one, upCellOp_one] at e
  have ex := (isCellOp_crossFU (α := α) (R := R) a i j).isSpanOp.exch
    (isSpanOp_cupsP a (x₁ ++ i :: j :: x₂)) (Fword x₂) (Fword x₁).reverse v
    (capsP a [] ((Fword (x₁ ++ i :: j :: x₂)).reverse ++ v) (x₁ ++ i :: j :: x₂) f)
  rw [downOp_apply, upOp_mk, List.append_nil, e, Module.End.mul_apply, Module.End.mul_apply,
    Zcross_P a _ _ _ _ _ _ (by simp)]
  simp only [show (upWord : List I → List (Letter I)) = Eword from rfl]
  rw [← ZcrossF_capsP (h := h) (c := c)]
  simp only [List.reverse_append, List.reverse_reverse, List.nil_append, List.append_nil,
    List.append_assoc, Fword_append, Fword_cons, Eword_append, Eword_cons, List.reverse_cons,
    List.cons_append, List.reverse_nil] at ex ⊢
  rw [← ex]
  have hz := cupsP_capsP (α := α) (R := R) (h := h) (c := c) a [] v (x₁ ++ i :: j :: x₂) f
  simp only [List.reverse_append, List.nil_append, List.append_nil, List.append_assoc,
    Fword_append, Fword_cons, List.reverse_cons, List.cons_append] at hz
  rw [hz]

include hQ0 hQs in
/-- The dot on a letter `F` of a word acts by the bent dot of `B`. -/
theorem actsOn_ZdotF [HasLeftRel α h Q c R] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) (x₁ : List I) (j : I) (x₂ : List I) :
    ActsOn (ZdotF a (Fword x₂) j (Fword x₁).reverse : Module.End k (UFam k α R a))
      (Fword (x₁ ++ j :: x₂)).reverse (Fword (x₁ ++ j :: x₂)).reverse
      (downHom hQ0 hQs a _ _
        (Hom₂.mk _ (halfDot k x₁ j x₂) (halfDot_mem_cells' x₁ j x₂))) := by
  have e := actsOn_downOp (α := α) (R := R) hQ0 hQs C hα a
    (Hom₂.mk _ (halfDot k x₁ j x₂) (halfDot_mem_cells' x₁ j x₂))
  rw [downOp_halfDot (h := h) (c := c) hQ0 hQs a [] x₁ j x₂, List.append_nil,
    List.append_nil] at e
  intro g hg
  have := e g hg
  rwa [Module.End.mul_apply, P, List.reverse_nil, List.nil_append, hg] at this

include hQ0 hQs in
/-- The crossing of two letters `F` of a word acts by the bent crossing of `B`. -/
theorem actsOn_ZcrossF [HasLeftRel α h Q c R] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) (x₁ : List I) (i j : I) (x₂ : List I) :
    ActsOn (ZcrossF a (Fword x₂) i j (Fword x₁).reverse : Module.End k (UFam k α R a))
      (Fword (x₁ ++ j :: i :: x₂)).reverse (Fword (x₁ ++ i :: j :: x₂)).reverse
      (downHom hQ0 hQs a _ _
        (Hom₂.mk _ (halfCross k x₁ i j x₂) (halfCross_mem_cells' x₁ i j x₂))) := by
  have e := actsOn_downOp (α := α) (R := R) hQ0 hQs C hα a
    (Hom₂.mk _ (halfCross k x₁ i j x₂) (halfCross_mem_cells' x₁ i j x₂))
  rw [downOp_halfCross (h := h) (c := c) hQ0 hQs a [] x₁ i j x₂, List.append_nil,
    List.append_nil] at e
  intro g hg
  have := e g hg
  rwa [Module.End.mul_apply, P, List.reverse_nil, List.nil_append, hg] at this

end Gen

end Spanning

end KacMoody
