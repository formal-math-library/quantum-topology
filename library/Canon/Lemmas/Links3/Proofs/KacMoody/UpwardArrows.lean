import Canon.Lemmas.KacMoody.Spanning.UpOp
import Canon.Lemmas.Links3.Proofs.KacMoody.UpwardOperators

/-!
# The operators of the arrows of the category `B`

The proof that the diagrams of Khovanov and Lauda span the 2-morphisms of their 2-category lets the
arrows of Rouquier's category `B` act on families of 2-morphisms.  An arrow acts by the composition
with the 2-morphism that draws it on upward strands, written between two words.  In the 2-category
of Khovanov and Lauda this 2-morphism is the image under the official functor.

## Main result

* `Published3.Links.UpwardArrows.upOp_apply`: the operator of an arrow.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

universe u v w

namespace Published3.Links.UpwardArrows

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R]

/-- **The operator of an arrow of `B`** from `x` to `y` between the words `ur.reverse` and `v`: at
the word that it leaves, it is the composition with the arrow on upward strands, with these words on
its sides, and it is zero at all other words. -/
theorem upOp_apply (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t)) (a mu : X)
    (ur v : List (Letter I)) {x y : List I}
    (hx : wordAct (act α) (upWord x) (wordAct (act α) v a) = mu)
    (hy : wordAct (act α) (upWord y) (wordAct (act α) v a) = mu)
    (η : B.word k Q x ⟶ B.word k Q y) (F : UFam k α R a) :
    (∀ z, upOp hQ0 hQs a ur v x y η F (ur.reverse ++ (upWord x ++ v)) z = Hom₂.comp
        (((homMk v rfl : mk a ⟶ mk (wordAct (act α) v a)) ◁
          B.up (f := B.word k Q x) (g := B.word k Q y) hQ0 hQs HasCoreRel.sub (wordAct (act α) v a)
            mu hx hy η) ▷
          (homMk ur.reverse rfl : mk mu ⟶ mk (wordAct (act α) ur.reverse mu)))
        (F (ur.reverse ++ (upWord y ++ v)) z)) ∧
      ∀ w, w ≠ ur.reverse ++ (upWord x ++ v) → upOp hQ0 hQs a ur v x y η F w = 0 := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  have hm' : halfUp k α (wordAct (act α) v a) m ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) v a) (upWord x) (upWord y) :=
    halfUp_mem_cells _ hm
  have hw : whisk k [] v (halfUp k α (wordAct (act α) v a) m) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a (upWord x ++ v) (upWord y ++ v) :=
    Hom₂.whisk_mem_cells_of_eq [] v rfl rfl rfl hm'
  have h : upOp hQ0 hQs a ur v x y (cell (B.word k Q x) (B.word k Q y) m hm) =
      (P a ur (upWord x ++ v) * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R a (whisk k ur.reverse [] (whisk k [] v
          (halfUp k α (wordAct (act α) v a) m))) : Module.End k (UFam k α R a)) := by
    refine (upOp_mk hQ0 hQs a ur v hm).trans ?_
    rw [upCellOp_apply, whisk_whisk, List.append_nil, List.append_nil]
    rfl
  have h' := (UpwardOperators.eq_P_mul_iff ur hw _).1 h F
  exact ⟨fun z => (h'.1 z).trans (congrArg (Hom₂.comp · _) (Hom₂.mk_congr rfl)), h'.2⟩

end Published3.Links.UpwardArrows
