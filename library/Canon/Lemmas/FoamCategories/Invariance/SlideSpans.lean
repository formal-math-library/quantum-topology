/-
The downward block and the cup beside a window.
-/
import Canon.Lemmas.FoamCategories.Invariance.MarkedWindow
import Canon.Lemmas.FoamCategories.Invariance.StringCalculus
import Canon.Lemmas.FoamCategories.Invariance.WindowExchange
import Canon.Lemmas.FoamCategories.Invariance.WindowExtension
import Canon.Lemmas.KacMoody.Canonical.Span.DownLift

/-!
# The downward block and the cup to the right of a window

The idempotent of `F_i ^ (s)` and the cup `η'_i` in its normalisation, as operators behind every
word of a window of `N` strands of colour `i` and one of colour `j`: the first commutes with the
window and is an idempotent, the second carries the window into the window of `N + 1` strands.

## Main results

* `FoamCat.slideDown`, `FoamCat.slideCup`, `FoamCat.slideDownShift`.
* `FoamCat.markedWindow_mul_slideDown`, `FoamCat.slideDown_mul_self`,
  `FoamCat.markedWindow_mul_slideDown_mul_slideCup`: the exchanges.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

variable (α R) in
/-- The idempotent of `F_i ^ (s)` between two words. -/
def downBlockOp (a : X) (i : I) (s : ℕ) (ur v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  spanOp α R a (fun μ => blockIdem k α μ (-1) i s [] []) (List.replicate s (-1, i)) ur v

variable (α R) in
/-- The cup `η'_i` divided by the bubble parameter of the region to its right, between two
words. -/
def scaledCupOp (c : X → I → kˣ) (a : X) (i : I) (ur v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  spanOp α R a (fun μ => ((c μ i)⁻¹ : kˣ) • gen k α μ [] (Gen.lunit i) []) [] ur v

/-- The idempotents of `F_i ^ (s)` are operators of spans. -/
theorem isSpanOp_downBlockOp (a : X) (i : I) (s : ℕ) :
    IsSpanOp (α := α) (R := R) a (downBlockOp α R a i s) (List.replicate s (-1, i))
      (List.replicate s (-1, i)) :=
  isSpanOp_spanOp (α := α) (R := R) a (m := fun μ => blockIdem k α μ (-1) i s [] [])
    (d := List.replicate s (-1, i)) (c := List.replicate s (-1, i)) (fun μ => by
    simpa using blockIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) μ (-1) i s [] []) fun _ => rfl

/-- The scaled cups are operators of spans. -/
theorem isSpanOp_scaledCupOp (c : X → I → kˣ) (a : X) (i : I) :
    IsSpanOp (α := α) (R := R) a (scaledCupOp α R c a i) [] [(1, i), (-1, i)] :=
  isSpanOp_spanOp (α := α) (R := R) a
    (m := fun μ => ((c μ i)⁻¹ : kˣ) • gen k α μ [] (Gen.lunit i) [])
    (d := []) (c := [(1, i), (-1, i)]) (fun μ => by
    refine Submodule.smul_mem _ ((c μ i)⁻¹ : kˣ).val ?_
    simpa using gen_lunit_mem_cells (k := k) (α := α) μ [] i [])
    fun μ => by simp [act]

/-- The idempotents of `F_i ^ (s)` are idempotents. -/
theorem downBlockOp_mul_self [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0) (a : X) (i : I) (s : ℕ)
    (ur v : List (Letter I)) :
    downBlockOp α R a i s ur v * downBlockOp α R a i s ur v = downBlockOp α R a i s ur v := by
  have hm := blockIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (wordAct (act α) v a) (-1) i s [] []
  simp only [List.nil_append, List.append_nil] at hm
  have hd := KacMoody.divIdem_comp_self (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    (R := R) Q (HasCoreRel.sub (α := α)) hQ0 [(-1, i, s)] (wordAct (act α) v a) _ rfl
  have hw : plainWord [((-1 : ℤˣ), i, s)] = List.replicate s ((-1 : ℤˣ), i) := by simp [plainWord]
  set m := blockIdem k α (wordAct (act α) v a) (-1) i s [] [] with hmdef
  have hseq : seqIdem (Ex := LeftGen I X) k α (wordAct (act α) v a) [(-1, i, s)] [] = m := by
    simp [seqIdem, plainWord, hmdef]
  simp only [KacMoody.divIdem, cell_comp_cell, hseq] at hd
  have h1 := P_mul_rep_whisk_eq
    (divHom [((-1 : ℤˣ), i, s)] (wordAct (act α) v a) _ rfl :
      (PresentedBicategory.mk (wordAct (act α) v a) : PresentedBicategory k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ _) a ur v
    (List.replicate s ((-1 : ℤˣ), i)) rfl hw (m := m * m) (m' := m)
    (by simpa [divHom, hw] using mul_mem_cells hm hm) (by simpa [divHom, hw] using hm)
    (by
      rw [toEnd_of_mem, toEnd_of_mem]
      exact hd)
  rw [map_mul, map_mul] at h1
  show P a ur _ * _ * (P a ur _ * _) = P a ur _ * _
  refine Eq.trans ?_ h1
  ext f : 1
  simp only [Module.End.mul_apply]
  exact P_rep_whisk_P ur v hm _

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (c : X → I → kˣ) (a : X) (ur r : List (Letter I)) (i j : I) (N s : ℕ)

attribute [local instance] fintypeWordOf

variable (α R) in
/-- The idempotent of `F_i ^ (s)` behind every word of the window. -/
def slideDown : Module.End k (UFam k α R a) :=
  besideOp (markedLetters i j N) a (downBlockOp α R a i s) ur r

variable (α R) in
/-- The idempotent of `F_i ^ (s)` behind every word of the window and one more `F_i`. -/
def slideDownShift : Module.End k (UFam k α R a) :=
  besideOp (markedLetters i j N) a (fun ur v => downBlockOp α R a i s ((-1, i) :: ur) v) ur r

variable (α R) in
/-- The cup behind every word of the window, before `F_i ^ s`. -/
def slideCup : Module.End k (UFam k α R a) :=
  besideOp (markedLetters i j N) a (scaledCupOp α R c a i) ur (List.replicate s (-1, i) ++ r)

omit [HasCoreRel α Q R] in
/-- The shifted idempotents are operators of spans. -/
theorem isSpanOp_downBlockOp_cons :
    IsSpanOp (α := α) (R := R) a (fun ur v => downBlockOp α R a i s ((-1, i) :: ur) v)
      (List.replicate (s + 1) (-1, i)) (List.replicate (s + 1) (-1, i)) := by
  simpa [List.replicate_succ] using
    (isSpanOp_downBlockOp (α := α) (R := R) a i s).whisk [((-1 : ℤˣ), i)] []

/-- The idempotent of the downward block commutes with the window. -/
theorem markedWindow_mul_slideDown (z : (KLRAlgebra Q (markedLetters i j N))ᵐᵒᵖ) :
    markedWindow hQ0 hQs a ur (List.replicate s (-1, i) ++ r) i j N z *
        slideDown α R a ur r i j N s =
      slideDown α R a ur r i j N s *
        markedWindow hQ0 hQs a ur (List.replicate s (-1, i) ++ r) i j N z :=
  windowOp_exch hQ0 hQs (isSpanOp_downBlockOp a i s) ur r z

/-- The shifted idempotent commutes with the window. -/
theorem markedWindow_mul_slideDownShift (z : (KLRAlgebra Q (markedLetters i j N))ᵐᵒᵖ) :
    markedWindow hQ0 hQs a ur (List.replicate (s + 1) (-1, i) ++ r) i j N z *
        slideDownShift α R a ur r i j N s =
      slideDownShift α R a ur r i j N s *
        markedWindow hQ0 hQs a ur (List.replicate (s + 1) (-1, i) ++ r) i j N z :=
  windowOp_exch hQ0 hQs (isSpanOp_downBlockOp_cons a i s) ur r z

include hQ0 in
/-- The idempotent of the downward block is an idempotent. -/
theorem slideDown_mul_self :
    slideDown α R a ur r i j N s * slideDown α R a ur r i j N s =
      slideDown α R a ur r i j N s := by
  conv_lhs => enter [1]; rw [slideDown, besideOp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := isSpanOp_downBlockOp (α := α) (R := R) a i s
  have e : downBlockOp α R a i s ((upWord y.1).reverse ++ ur) r =
      downBlockOp α R a i s ((upWord y.1).reverse ++ ur) r *
        P a ur (upWord y.1 ++ (List.replicate s (-1, i) ++ r)) := by
    ext f : 1
    rw [Module.End.mul_apply]
    have := h.sees ((upWord y.1).reverse ++ ur) r f
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc] at this ⊢
    exact this.symm
  rw [e, mul_assoc, slideDown, P_mul_besideOp h ur r y, ← e,
    downBlockOp_mul_self hQ0 a i s]

omit [HasCoreRel α Q R] in
/-- The idempotent of the downward block passes through the cup. -/
theorem slideDown_mul_slideCup :
    slideDown α R a ur r i j N s * slideCup α R c a ur r i j N s =
      slideCup α R c a ur r i j N s * slideDownShift α R a ur r i j (N + 1) s := by
  have hc := isSpanOp_scaledCupOp (α := α) (R := R) c a i
  have hd := isSpanOp_downBlockOp (α := α) (R := R) a i s
  have hd' := isSpanOp_downBlockOp_cons (α := α) (R := R) a i s
  rw [slideCup, besideOp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : (P a ur (upWord y.1 ++ (List.replicate s (-1, i) ++ r)) :
      Module.End k (UFam k α R a)) *
        scaledCupOp α R c a i ((upWord y.1).reverse ++ ur) (List.replicate s (-1, i) ++ r) =
      scaledCupOp α R c a i ((upWord y.1).reverse ++ ur) (List.replicate s (-1, i) ++ r) := by
    ext f : 1
    rw [Module.End.mul_apply]
    have := hc.proj ((upWord y.1).reverse ++ ur) (List.replicate s (-1, i) ++ r) f
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc,
      List.nil_append] at this ⊢
    exact this
  have hy : (((y.1 ++ [i]) : List I) : Multiset I) = markedLetters i j (N + 1) := by
    rw [← Multiset.coe_add, y.2, markedLetters, markedLetters, Multiset.replicate_succ,
      Multiset.cons_add, Multiset.coe_singleton, add_comm (Multiset.replicate N i),
      Multiset.singleton_add]
  have e2 : scaledCupOp α R c a i ((upWord y.1).reverse ++ ur) (List.replicate s (-1, i) ++ r) *
      P a ur (upWord (y.1 ++ [i]) ++ (List.replicate (s + 1) (-1, i) ++ r)) =
      scaledCupOp α R c a i ((upWord y.1).reverse ++ ur) (List.replicate s (-1, i) ++ r) := by
    ext f : 1
    rw [Module.End.mul_apply]
    have := hc.sees ((upWord y.1).reverse ++ ur) (List.replicate s (-1, i) ++ r) f
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc, upWord_append,
      upWord_cons, upWord_nil, List.cons_append, List.nil_append, List.replicate_succ] at this ⊢
    exact this
  rw [← e1, ← mul_assoc, slideDown, besideOp_mul_P hd ur r y, e1, ← e2, mul_assoc _ (P a ur _),
    slideDownShift, P_mul_besideOp hd' ur r ⟨_, hy⟩, e2]
  ext f : 1
  simpa [upWord_append] using (hc.exch hd ((upWord y.1).reverse ++ ur) [] r f).symm

/-- **The cup carries the window into the window before one more strand.** -/
theorem markedWindow_mul_slideDown_mul_slideCup
    (z : (KLRAlgebra Q (markedLetters i j N))ᵐᵒᵖ) :
    markedWindow hQ0 hQs a ur (List.replicate s (-1, i) ++ r) i j N z *
        slideDown α R a ur r i j N s * slideCup α R c a ur r i j N s =
      slideCup α R c a ur r i j N s *
        markedWindow hQ0 hQs a ur ((1, i) :: (List.replicate (s + 1) (-1, i) ++ r)) i j N z *
        slideDownShift α R a ur r i j (N + 1) s := by
  have h := windowOp_exch hQ0 hQs (isSpanOp_scaledCupOp (α := α) (R := R) c a i) ur
    (List.replicate s (-1, i) ++ r) z
  simp only [List.nil_append, List.cons_append] at h
  rw [mul_assoc, slideDown_mul_slideCup, ← mul_assoc, List.replicate_succ, List.cons_append]
  exact congrArg (· * slideDownShift α R a ur r i j (N + 1) s) h

end

end FoamCat
