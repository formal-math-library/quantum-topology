/-
Spans of diagrams beside a window of upward strands.
-/
import Canon.Lemmas.FoamCategories.Invariance.WindowRep

/-!
# Spans of diagrams to the right of a window

A span of diagrams from `d` to `c` written on the right of every word of a window
(`FoamCat.besideOp`) passes through the action of the window: acting over `d` and applying the
span is applying the span and acting over `c` (`FoamCat.windowOp_exch`).  A diagram gives such a
span (`FoamCat.spanOp`, `FoamCat.isSpanOp_spanOp`).
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

section Span

variable (α R) in
/-- The projected operators of a family of diagrams from the word `d`, one for each weight. -/
def spanOp (a : X) (m : X → PreCell k (Letter I) (Gen I X (LeftGen I X))) (d : List (Letter I))
    (ur v : List (Letter I)) : Module.End k (UFam k α R a) :=
  P a ur (d ++ v) * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (whisk k ur.reverse v (m (wordAct (act α) v a)))

/-- A family of spans of diagrams gives projected operators of spans. -/
theorem isSpanOp_spanOp (a : X) {m : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    {d c : List (Letter I)}
    (hm : ∀ μ, m μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ d c)
    (ht : ∀ μ, wordAct (act α) d μ = wordAct (act α) c μ) :
    IsSpanOp (α := α) (R := R) a (spanOp α R a m d) d c :=
  ⟨ht, ⟨m, hm, fun _ _ => rfl⟩⟩

end Span

variable (ν) in
/-- The operators `S` behind every word of the window, added up. -/
def besideOp [Fintype (WordOf ν)] (a : X)
    (S : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a))
    (ur r : List (Letter I)) : Module.End k (UFam k α R a) :=
  ∑ y : WordOf ν, S ((upWord y.1).reverse ++ ur) r

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  [Fintype (WordOf ν)] {a : X}
  {S : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
  {d c : List (Letter I)}

omit [HasCoreRel α Q R] in
/-- A projection onto a word of the window picks the operator behind that word. -/
theorem P_mul_besideOp (hS : IsSpanOp a S d c) (ur r : List (Letter I)) (x : WordOf ν) :
    P a ur (upWord x.1 ++ (d ++ r)) * besideOp ν a S ur r = S ((upWord x.1).reverse ++ ur) r := by
  classical
  have hP : ∀ y : WordOf ν, P a ((upWord y.1).reverse ++ ur) (d ++ r) *
      S ((upWord y.1).reverse ++ ur) r = S ((upWord y.1).reverse ++ ur) r := fun y => by
    ext f : 1
    exact hS.proj _ _ f
  have hw : ∀ y : WordOf ν, (P a ((upWord y.1).reverse ++ ur) (d ++ r) :
      Module.End k (UFam k α R a)) = P a ur (upWord y.1 ++ (d ++ r)) := fun y => by
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [besideOp, Finset.mul_sum, Finset.sum_eq_single x
      (fun y _ hy => by
        rw [← hP y, hw y, ← mul_assoc,
          P_mul_P_of_ne a ur fun e => hy (Subtype.ext
            (upWord_injective (List.append_cancel_right e)).symm), zero_mul])
      (fun h => absurd (Finset.mem_univ x) h), ← hw x, hP x]

omit [HasCoreRel α Q R] in
/-- A projection onto a word of the window on the other side picks the operator behind that
word. -/
theorem besideOp_mul_P (hS : IsSpanOp a S d c) (ur r : List (Letter I)) (x : WordOf ν) :
    besideOp ν a S ur r * P a ur (upWord x.1 ++ (c ++ r)) = S ((upWord x.1).reverse ++ ur) r := by
  classical
  have hP : ∀ y : WordOf ν, S ((upWord y.1).reverse ++ ur) r *
      P a ((upWord y.1).reverse ++ ur) (c ++ r) = S ((upWord y.1).reverse ++ ur) r := fun y => by
    ext f : 1
    exact hS.sees _ _ f
  have hw : ∀ y : WordOf ν, (P a ((upWord y.1).reverse ++ ur) (c ++ r) :
      Module.End k (UFam k α R a)) = P a ur (upWord y.1 ++ (c ++ r)) := fun y => by
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [besideOp, Finset.sum_mul, Finset.sum_eq_single x
      (fun y _ hy => by
        rw [← hP y, hw y, mul_assoc,
          P_mul_P_of_ne a ur fun e => hy (Subtype.ext
            (upWord_injective (List.append_cancel_right e))), mul_zero])
      (fun h => absurd (Finset.mem_univ x) h), ← hw x, hP x]

/-- **Interchange**: acting on the window over the word `d` and applying a span from `d` to `c`
on its right is applying the span and acting over the word `c`. -/
theorem windowOp_exch (hS : IsSpanOp a S d c) (ur r : List (Letter I))
    (z : (KLRAlgebra Q ν)ᵐᵒᵖ) :
    windowOp hQ0 hQs a ur (d ++ r) z * besideOp ν a S ur r =
      besideOp ν a S ur r * windowOp hQ0 hQs a ur (c ++ r) z := by
  rw [windowOp_apply, windowOp_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← upOp_mul_P hQ0 hQs a ur (d ++ r), mul_assoc, P_mul_besideOp hS,
    ← P_mul_upOp hQ0 hQs a ur (c ++ r), ← mul_assoc, besideOp_mul_P hS]
  ext f : 1
  simpa using (isSpanOp_upOp hQ0 hQs a (y.2.trans x.2.symm) (homArrow x y z)).exch hS ur [] r f

end

end FoamCat
