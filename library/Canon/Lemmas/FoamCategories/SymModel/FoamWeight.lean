/-
The weights of the colouring model on the generating foams.
-/
import Canon.FoamCategories.Foam.Generators
import Canon.Lemmas.FoamCategories.SymModel.Successors
import Canon.Lemmas.FoamCategories.SymModel.WeightModel
import Canon.Lemmas.FoamCategories.SymModel.Decoration

/-!
# The colouring model on generating foams

A colouring of a web colours every sequence of labels between two vertices by pigments.  Below
`x` gives the value of each pigment.  In this model a cup, an unzip, a seam crossing and an
exchange of heights have weight `1`, a cap has the inverse of the product of the differences
front minus back, a zip has that product and a dot has an elementary function.

* `FoamCat.SymModel.webSucc`, `FoamCat.SymModel.webOk`: the colourings along webs.
* `FoamCat.SymModel.stepsAllowed_webSucc`: colourings follow the labels.
* `FoamCat.SymModel.foamWeight`, `FoamCat.SymModel.foamLoc`: the weights and local operators.
-/

namespace FoamCat.SymModel

variable {n : ℕ}

/-- The colourings beyond a vertex. -/
def webSucc : WebStep → List (Finset (Fin n)) → Finset (List (Finset (Fin n)))
  | .merge p => mergeSucc p
  | .split p a => splitSucc p a

/-- The colourings allowed at an object: those of its labels, none at the zero object. -/
def webOk (o : Option (List ℕ)) (c : List (Finset (Fin n))) : Prop :=
  ∃ l, o = some l ∧ Colours l c

/-- A colouring passes only the vertices that fit its labels, to a colouring of the new labels. -/
theorem apply_of_mem_webSucc {s : WebStep} {c c' : List (Finset (Fin n))} (h : c' ∈ webSucc s c) :
    s.apply n (c.map Finset.card) = some (c'.map Finset.card) := by
  cases s with
  | merge p =>
    obtain ⟨pre, A, B, post, rfl, hd, ⟨hA, hB⟩, rfl, rfl⟩ := mem_mergeSucc.1 h
    have hle : A.card + B.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hd]
      exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    simpa [webAct, Finset.card_union_of_disjoint hd] using
      webAct_merge (pre.map Finset.card) (post.map Finset.card) hA hB hle
  | split p a =>
    obtain ⟨pre, A, B, post, rfl, hd, ha, rfl, hB, rfl, rfl⟩ := mem_splitSucc.1 h
    simpa [webAct, Finset.card_union_of_disjoint hd] using
      webAct_split (n := n) (pre.map Finset.card) (post.map Finset.card) ha hB

/-- The colourings follow the action of the vertices on the labels. -/
theorem stepsAllowed_webSucc :
    StepsAllowed (succStep (webSucc (n := n))) webOk (webAct n) := by
  rintro s o c c' ⟨l, rfl, rfl⟩ h
  exact ⟨c'.map Finset.card, apply_of_mem_webSucc h, rfl⟩

variable {K : Type*} [Field K] (x : Fin n → K)

/-- The weight of a generating foam on a path `t` of the web below it. -/
noncomputable def foamWeight (g : FoamGen) (t _t' : List (List (Finset (Fin n)))) : K :=
  let p := g.left.length
  match g.piece with
  | .dot _ j => elemOn x (t.headI.getD p ∅) (j + 1)
  | .cap _ _ => (discriminant x (t.tail.headI.getD (p + 1) ∅) (t.tail.headI.getD p ∅))⁻¹
  | .zip _ _ => discriminant x (t.headI.getD (p + 1) ∅) (t.headI.getD p ∅)
  | _ => 1

/-- The local operators of the colouring model. -/
noncomputable def foamLoc :
    FoamGen → List (List (Finset (Fin n))) → (List (List (Finset (Fin n))) →₀ K) :=
  weightLoc webSucc FoamGen.cod (foamWeight x)

/-- The local operators keep the ends of paths. -/
theorem keepsEnds_foamLoc :
    KeepsEnds (succStep (webSucc (n := n))) webOk FoamGen.reg FoamGen.dom FoamGen.cod
      (foamLoc x) :=
  keepsEnds_weightLoc webSucc FoamGen.cod webOk FoamGen.reg FoamGen.dom (foamWeight x)

end FoamCat.SymModel
