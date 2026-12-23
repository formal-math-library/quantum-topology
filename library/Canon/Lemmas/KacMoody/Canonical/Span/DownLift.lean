/-
The lift of the arrows of Rouquier's category to downward strands by nested caps and cups.
-/
import Canon.Lemmas.KacMoody.Spanning.Base
import Canon.Lemmas.KacMoody.Spanning.UpOp

/-!
# The lift to downward strands

An arrow of Rouquier's category `B` from `x` to `y`, drawn on upward strands and bent by nested
cups `η'` and caps `ε'`, is an operator from the word `F_(y.reverse)` to `F_(x.reverse)`.

* `KacMoody.Spanning.cupsP`: the nested cups `η'`, and the two snakes
  `KacMoody.Spanning.cupsP_capsP`, `KacMoody.Spanning.cupsP_capsP'`.
* `KacMoody.Spanning.downOp`: the bent operator; `KacMoody.Spanning.downOp_one`,
  `KacMoody.Spanning.downOp_comp`: it reverses composition.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

section Whisk

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- A projected operator of spans of diagrams can be written between two words. -/
theorem IsSpanOp.whisk {a : X}
    {T : List (Letter I) → List (Letter I) →
      Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)}
    {d c : List (Letter I)} (hT : IsSpanOp a T d c) (p q : List (Letter I)) :
    IsSpanOp a (fun ur v => T (p.reverse ++ ur) (q ++ v)) (p ++ d ++ q) (p ++ c ++ q) := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  refine ⟨fun μ => ?_, ⟨fun μ => PresentedBicategory.whisk k p q (m (wordAct (act α) q μ)),
    fun μ => whisk_mem_cells p q (hm _), fun ur v => ?_⟩⟩
  · rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hT.target]
  · rw [hTm, whisk_whisk, wordAct_append, P, P, List.reverse_append, List.reverse_reverse]
    simp only [List.append_assoc]

end Whisk

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The nested cups `η'` from the empty word to `E_x F_(x.reverse)` between the words
`ur.reverse` and `v`, followed by the projection. -/
noncomputable def cupsP (a : X) (ur v : List (Letter I)) : List I → Module.End k (UFam k α R a)
  | [] => P a ur v
  | j :: x => Zlunit a ur j v * cupsP a ((1, j) :: ur) ((-1, j) :: v) x

/-- The nested cups are operators of spans of diagrams. -/
theorem isSpanOp_cupsP (a : X) (x : List I) :
    IsSpanOp (α := α) (R := R) a (fun ur v => cupsP a ur v x)
      [] (Eword x ++ (Fword x).reverse) := by
  induction x with
  | nil => exact isSpanOp_P a []
  | cons j x ih =>
    exact (((isCellOp_lunit (α := α) (R := R) a j).isSpanOp).comp
      (ih.whisk [(1, j)] [(-1, j)])).of_eq (fun ur v => rfl) rfl (by simp)

/-- The first snake: nested cups on the right of `F_(x.reverse)`, then nested caps. -/
theorem cupsP_capsP [HasLeftRel α h Q c R] (a : X) (ur v : List (Letter I)) (x : List I)
    (f : UFam k α R a) :
    cupsP a (Fword x ++ ur) v x (capsP a ur ((Fword x).reverse ++ v) x f) =
      P a ur ((Fword x).reverse ++ v) f := by
  induction x generalizing v f with
  | nil => exact P_P a ur v f
  | cons j x ih =>
    have e := (isCellOp_lcounit (α := α) (R := R) a j).isSpanOp.exch (isSpanOp_cupsP a x)
      (Fword x ++ ur) [] ((-1, j) :: v) (capsP a ur ((Fword x).reverse ++ (-1, j) :: v) x f)
    simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
      List.cons_append, List.append_assoc] at e
    simp only [cupsP, capsP, Module.End.mul_apply, Fword_cons, List.reverse_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [← e, Zlunit_Zlcounit', ih]
    simp only [P, List.reverse_append, List.append_assoc, wordProj_wordProj]

/-- The second snake: nested cups on the left of `E_x`, then nested caps. -/
theorem cupsP_capsP' [HasLeftRel α h Q c R] (a : X) (ur v : List (Letter I)) (x : List I)
    (f : UFam k α R a) :
    cupsP a ur (Eword x ++ v) x (capsP a ((Eword x).reverse ++ ur) v x f) =
      P a ur (Eword x ++ v) f := by
  induction x generalizing ur f with
  | nil => exact P_P a ur v f
  | cons j x ih =>
    have e := (isSpanOp_cupsP (α := α) (R := R) a x).exch
      (isCellOp_lcounit (α := α) (R := R) a j).isSpanOp
      ((1, j) :: ur) [] (Eword x ++ v) (capsP a ((Eword x).reverse ++ (1, j) :: ur) v x f)
    simp only [List.reverse_nil, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc, List.reverse_append, List.reverse_reverse] at e
    simp only [cupsP, capsP, Module.End.mul_apply, Eword_cons, List.reverse_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [e, ih, Zlcounit_P a _ _ _ _ _ rfl, Zlunit_Zlcounit]

section DownOp

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- The operator of an arrow of `B` from `x` to `y` bent to downward strands, from the word
`F_(y.reverse)` to the word `F_(x.reverse)` between the words `ur.reverse` and `v`. -/
noncomputable def downOp (a : X) (ur v : List (Letter I)) (x y : List I) :
    HalfHom Q x y →ₗ[k] Module.End k (UFam k α R a) :=
  LinearMap.mulLeft k (cupsP a (Fword y ++ ur) v x) ∘ₗ
    LinearMap.mulRight k (capsP a ur ((Fword x).reverse ++ v) y) ∘ₗ
      upOp hQ0 hQs a (Fword y ++ ur) ((Fword x).reverse ++ v) x y

/-- The bent operator, applied to a family. -/
theorem downOp_apply (a : X) (ur v : List (Letter I)) {x y : List I} (t : HalfHom Q x y)
    (f : UFam k α R a) :
    downOp hQ0 hQs a ur v x y t f = cupsP a (Fword y ++ ur) v x
      (upOp hQ0 hQs a (Fword y ++ ur) ((Fword x).reverse ++ v) x y t
        (capsP a ur ((Fword x).reverse ++ v) y f)) :=
  rfl

/-- The bent identity is the identity. -/
theorem downOp_one [HasLeftRel α h Q c R] (a : X) (ur v : List (Letter I)) (x : List I) :
    downOp hQ0 hQs a ur v x x (Hom₂.one _ () x) =
      (P a ur ((Fword x).reverse ++ v) : Module.End k (UFam k α R a)) := by
  ext f : 1
  have e := (isSpanOp_capsP (α := α) (R := R) a x).proj ur ((Fword x).reverse ++ v) f
  rw [downOp_apply, upOp_one]
  simp only [P, List.reverse_append, List.append_assoc] at e ⊢
  rw [show upWord x = Eword x from rfl, e]
  simpa only [P, List.append_assoc] using cupsP_capsP a ur v x f

/-- The bent operator of a composite is the composite in the opposite order. -/
theorem downOp_comp [HasLeftRel α h Q c R] (a : X) (ur v : List (Letter I)) {x y z : List I}
    (t : HalfHom Q x y) (t' : HalfHom Q y z) :
    (downOp hQ0 hQs a ur v x z (Hom₂.comp t t') : Module.End k (UFam k α R a)) =
      downOp hQ0 hQs a ur v y z t' * downOp hQ0 hQs a ur v x y t := by
  by_cases hyz : (z : Multiset I) = y
  swap
  · rw [halfHom_eq_zero_of_ne hyz t', Hom₂.comp_zero, map_zero, map_zero, zero_mul]
  ext f : 1
  have hcz := isSpanOp_capsP (α := α) (R := R) a z
  have hcy := isSpanOp_capsP (α := α) (R := R) a y
  have hux := isSpanOp_cupsP (α := α) (R := R) a x
  have huy := isSpanOp_cupsP (α := α) (R := R) a y
  have hup : IsSpanOp (α := α) (R := R) a (fun ur v => upOp hQ0 hQs a ur v y z t')
      (Eword y) (Eword z) := isSpanOp_upOp hQ0 hQs a hyz t'
  -- the caps of `z` go last
  have e1 := fun g => hcz.exch hux ur (Fword y).reverse v g
  have e2 := fun g => IsSpanOp.exch_upOp hQ0 hQs (hcz.whisk [] (Fword y).reverse) ur
    ((Fword x).reverse ++ v) t g
  have e3 := fun g => hcz.exch hcy ur [] ((Fword x).reverse ++ v) g
  -- the second arrow follows
  have e4 := fun g => hup.exch hux (Fword z ++ ur) (Fword y).reverse v g
  have e5 := fun g => IsSpanOp.exch_upOp hQ0 hQs (hup.whisk [] (Fword y).reverse)
    (Fword z ++ ur) ((Fword x).reverse ++ v) t g
  have e6 := fun g => hup.exch hcy (Fword z ++ ur) [] ((Fword x).reverse ++ v) g
  -- the cups of `y` meet its caps
  have e7 := fun g => huy.exch hux (Fword z ++ ur) [] v g
  have e8 := fun g => IsSpanOp.exch_upOp hQ0 hQs huy (Fword z ++ ur)
    ((Fword x).reverse ++ v) t g
  simp only [show ∀ l : List I, upWord l = Eword l from fun _ => rfl, List.reverse_append,
    List.reverse_reverse, List.reverse_nil, List.nil_append, List.append_nil,
    List.append_assoc] at e1 e2 e3 e4 e5 e6 e7 e8
  simp only [Module.End.mul_apply, downOp_apply]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, cupsP_capsP', upOp_comp, Module.End.mul_apply]
  exact congrArg _ (LinearMap.congr_fun (upOp_mul_P hQ0 hQs a (Fword z ++ ur) _ t) _).symm

end DownOp

end Spanning

end KacMoody
