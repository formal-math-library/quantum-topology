/-
The polynomial computed by Kauffman's skein-template algorithm satisfies the HOMFLY-PT relations.
-/
import Canon.Lemmas.LinkPoly.HomflyMonomialLength
import Canon.Lemmas.LinkPoly.HomflyTemplateLaws
import Canon.LinkPoly.HomflyPolynomial

/-!
# The skein-template polynomial satisfies the HOMFLY-PT relations

The decision tree of `LinkPoly.skeinTemplateLeaves` is the decision tree of the walk on the system
of arcs of the diagram (`LinkPoly.Template.leaves`), for which the relations are proved in
`Canon/Lemmas/LinkPoly/HomflyTemplateLaws.lean`.  Hence the polynomial `LinkPoly.homflyPT`
satisfies the relations `LinkPoly.IsHomflyPT` with the parameters `a` and `z`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial Template

/-- One step of the walk of `LinkPoly.skeinTemplateLeavesAux` is one step of the walk on the
system of arcs of the diagram, which records the arcs walked as arcs and not as darts. -/
theorem skeinTemplateLeavesAux_eq_walk (D : PD) (o : D.Orientation) (L : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List (Arc D o)) (d : Arc D o)
      (l : ℕ × ℕ × ℤ × ℕ),
      skeinTemplateLeavesAux D o L fuel sp vis (tr.map Subtype.val) d.1 l =
        walk (netOf D o) (arcList D o L) fuel sp vis tr d l := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l
    rfl
  | succ fuel ih =>
    intro sp vis tr d l
    have go : ∀ (sp' : List D.Crossing) (d' : Arc D o) (l : ℕ × ℕ × ℤ × ℕ), _ =
        contWith (arcList D o L)
          (walk (netOf D o) (arcList D o L) fuel sp' ((D.edge d.1).1 :: vis)) (d :: tr) d' l :=
      fun sp' d' l => contWith_arcList D o L (d :: tr) _
        (skeinTemplateLeavesAux D o L fuel sp' ((D.edge d.1).1 :: vis) (d.1 :: tr.map Subtype.val))
        d' l fun a l' _ => ih sp' _ (d :: tr) a l'
    rw [walk_succ]
    unfold stepWith
    rw [skeinTemplateLeavesAux]
    exact (congrArg₂ (fun a b => if (D.edge d.1).1 ∈ sp then a else b)
      (go sp ((netOf D o).turn d) _)
      (congrArg₂ (fun a b => if (D.edge d.1).1 ∈ vis ∨ D.isOver (D.edge d.1) = true then a else b)
        (go sp ((netOf D o).str d) _)
        (congrArg₂ (· ++ ·) (go sp ((netOf D o).str d) _) (go _ ((netOf D o).turn d) _))))

/-- The decision tree of Kauffman's skein-template algorithm, as `LinkPoly.skeinTemplateLeaves`
computes it, is the decision tree of the walk on the system of arcs of the diagram. -/
theorem skeinTemplateLeaves_eq_leaves (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    skeinTemplateLeaves D o ord = Template.leaves D o ord := by
  unfold skeinTemplateLeaves Template.leaves Start
  refine startWith_arcList D o _ [] _ _ _ fun a _ => ?_
  exact (skeinTemplateLeavesAux_eq_walk D o _ _ [] [] [] a _).trans
    (walk_eq_Walk _ _ _ _ _ _ _ _ List.not_mem_nil (by simpa using card_arc_le D o))

/-- The polynomial `LinkPoly.homflyPT` satisfies the relations of the HOMFLY-PT polynomial with
the parameters `a` and `z`, the two variables of `ℤ[a, a⁻¹][z, z⁻¹]`: it takes the same value on
two link diagrams that differ by a relabelling or by a Reidemeister move, it is `1` on the round
circle, and `a * P(L₊) - a⁻¹ * P(L₋) = z * P(L₀)` for every skein triple of link diagrams. -/
theorem isHomflyPT_homflyPT {a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) :
    IsHomflyPT a (T 1) fun X => homflyPT X.1 X.2 :=
  isHomflyPT_of_eq_sum_leaves ha fun X _ => ⟨[], by
    rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_eq_leaves]⟩

end LinkPoly
