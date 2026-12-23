import Canon.Published3.KacMoody.DottedCurl
import Canon.Lemmas.KacMoody.Spanning.PartialTrace

/-!
# The operator of a left curl

The proof that the diagrams of Khovanov and Lauda span the 2-morphisms of their 2-category computes
with operators on families of 2-morphisms.  The operator of the left curl with dots on its loop
composes the 2-morphisms that start at a word with an upward strand with the official dotted curl on
this strand, and it sends all other 2-morphisms to zero.

## Main results

* `Published3.Links.CurlOperator.curlOp_eq`: the operator of a left curl with dots.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace Published3.Links.CurlOperator

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)

/-- The operator of a left curl with dots is that of its diagram, with the words around it. -/
theorem curlOp_eq_rep
    {R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
    (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) (m n : ℕ) :
    (Spanning.curlOp a ur i v m n : Module.End k (UFam k α R a)) =
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse [] (whisk k [] v
          (gen k α (wordAct (act α) v a) [] (Gen.unit i) [(1, i)] *
            gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
            gen k α (wordAct (act α) v a) [(-1, i)] (Gen.cross i i) [] *
            gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [(1, i)] ^ n *
            gen k α (wordAct (act α) v a) [] (Gen.lcounit i) [(1, i)]))) := by
  rw [whisk_whisk, List.append_nil, List.append_nil]
  simp only [map_mul, map_pow, rep_whisk_gen k α a _ _ _ _ _ _ rfl, List.reverse_reverse]
  rfl

variable (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The operator of a left curl with dots composes the 2-morphisms that start at the word
`ur.reverse ++ (1, i) :: v` with the official left curl on the strand `E_i`, whiskered by the words
on both sides of the strand, and it sends all other 2-morphisms to zero. -/
theorem curlOp_eq (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) (m n : ℕ)
    (f : UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a) :
    (∀ z, Spanning.curlOp a ur i v m n f (ur.reverse ++ (1, i) :: v) z =
      Hom₂.comp (((homMk v rfl : U.obj k α h Q c a ⟶ U.obj k α h Q c (wordAct (act α) v a)) ◁
          (Published3.KacMoody.dottedCurls k α h Q c i (wordAct (act α) v a) m n).2) ▷
            (homMk ur.reverse rfl : U.obj k α h Q c (wordAct (act α) v a + α i) ⟶
              U.obj k α h Q c (wordAct (act α) ur.reverse (wordAct (act α) v a + α i))))
        (f (ur.reverse ++ (1, i) :: v) z)) ∧
      ∀ w, w ≠ ur.reverse ++ (1, i) :: v → Spanning.curlOp a ur i v m n f w = 0 := by
  refine ⟨fun z => ?_, fun w hw => ?_⟩
  · exact (congrFun (congrFun (congrArg (fun D => D f) (curlOp_eq_rep k α a ur i v m n)) _)
      z).trans (rep_apply_of_mem_cells _ f z)
  · rw [Spanning.curlOp_apply, ← P_Zunit a ur ur i ((1, i) :: v) ((1, i) :: v) rfl, P]
    funext z
    rw [wordProj_apply, if_neg hw]
    rfl

end Published3.Links.CurlOperator
