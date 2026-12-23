import Canon.Lemmas.KacMoody.Brundan.CyclicDot
import Canon.Lemmas.KacMoody.DividedPower
import Canon.Published3.KacMoody.DownwardDot

/-!
# The operator of a dot on a downward strand

The proof of Brundan's isomorphism computes with operators on families of 2-morphisms.  The operator
of the dot on a strand `F_i` between two words composes the 2-morphisms that start at the word with
this strand with the official dot, and it sends all other 2-morphisms to zero.

## Main results

* `Published3.Links.DownwardDot.ZdotF_eq`: the operator of a dot on a downward strand.
-/

universe u v w w'

open CategoryTheory Bicategory PresentedBicategory KacMoody

noncomputable section

namespace Published3.Links.DownwardDot

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The official dot on a downward strand is the class of a diagram: a cup, a dot on the upward
strand and a cap. -/
theorem downwardDot_eq_cell (i : I) (lam : X) :
    (KacMoody.downwardDot i lam : (Presented.F i lam : (mk (lam + α i) : PresentedBicategory k
      (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk lam) ⟶ Presented.F i lam) =
      cell _ _ (strandDot k α (lam + α i) (-1) i [] [])
        (by simpa [Presented.F] using strandDot_mem_cells (lam + α i) (-1) i [] []) := by
  simp only [KacMoody.downwardDot, Presented.unit_eq_cell, Presented.counit_eq_cell,
    Presented.dot_eq_cell, associator_inv_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine cell_congr ?_
  simp [strandDot, gen, wordAct, act, Presented.F, mul_assoc]

/-- The operator of a dot on a downward strand is that of its diagram, with the words around it. -/
theorem ZdotF_eq_rep (a lam : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hv : wordAct (act α) v a = lam + α i) :
    (ZdotF a ur i v : Module.End k
      (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a)) =
      rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
        (whisk k ur.reverse [] (whisk k [] v (strandDot k α (lam + α i) (-1) i [] []))) := by
  rw [whisk_whisk, List.append_nil, List.append_nil, strandDot, if_neg (by decide)]
  simp only [map_mul, rep_whisk_gen k α a _ _ _ _ _ _ hv, List.reverse_reverse]
  rfl

/-- **The operator of a dot on a downward strand** `F_i` between the words `ur.reverse` and `v`
composes the 2-morphisms that start at the word `ur.reverse ++ (-1, i) :: v` with the official dot
on this strand, whiskered by the words on both sides, and it sends all other 2-morphisms to zero. -/
theorem ZdotF_eq (a lam : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hv : wordAct (act α) v a = lam + α i)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (∀ z, ZdotF a ur i v f (ur.reverse ++ (-1, i) :: v) z =
      Hom₂.comp (((homMk v hv : (mk a : PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk (lam + α i)) ◁ KacMoody.downwardDot i lam) ▷
            (homMk ur.reverse rfl : mk lam ⟶ mk (wordAct (act α) ur.reverse lam)))
        (f (ur.reverse ++ (-1, i) :: v) z)) ∧
      ∀ w, w ≠ ur.reverse ++ (-1, i) :: v → ZdotF a ur i v f w = 0 := by
  refine ⟨fun z => ?_, fun w hw => ?_⟩
  · rw [downwardDot_eq_cell, whiskerLeft_cell, cell_whiskerRight, ZdotF_eq_rep a lam ur i v hv]
    exact rep_apply_of_mem_cells _ f z
  · rw [← P_ZdotF a ur ur i v ((-1, i) :: v) rfl, P]
    funext z
    rw [wordProj_apply, if_neg hw]
    rfl

end Published3.Links.DownwardDot
