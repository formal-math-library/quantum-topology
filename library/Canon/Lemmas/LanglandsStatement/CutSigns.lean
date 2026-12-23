import Canon.LanglandsStatement.RootedGlobalChain

/-!
# Changes of the signs of the roots at some cuts of a chain

* `LanglandsStatement.RootedGlobalChain.changeSigns`: the endomorphism of a chain that changes the
  signs of the roots at the cuts of a set and keeps the others.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.RootedGlobalChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

section

variable (A : RootedGlobalChain.{u, w} L) (T : Set (GlobalCut A.chain.operation))

open scoped Classical in
/-- The change of the sign of the root at a cut of a set, and the identity at other cuts. -/
def cutSign (c : GlobalCut A.chain.operation) : A.rootPoint c ⟶ A.rootPoint c :=
  if c ∈ T then (gerbeNeg L).hom.app (A.rootPoint c) else 𝟙 _

/-- It lies over the identity of the bundle. -/
theorem cutSign_point (c : GlobalCut A.chain.operation) :
    (cutSign A T c).point = 𝟙 (A.rootPoint c).point := by
  by_cases hc : c ∈ T
  · exact congrArg SquareRootPoint.Hom.point (if_pos hc)
  · exact congrArg SquareRootPoint.Hom.point (if_neg hc)

/-- The endomorphism over the identity of a chain that changes the signs of the roots at some cuts
and keeps the others. -/
def changeSigns : A ⟶ A where
  chain := GlobalChain.Hom.id A.chain
  root {D _} h := cutSign A T D ≫ castPoint (eq_of_eq_lift_id h)
  root_point {D _} h := by
    refine (SquareRootPoint.comp_point _ _).trans ?_
    rw [castPoint_point (eq_of_eq_lift_id h) (congrArg Subtype.val h).le, cutSign_point]
    exact Category.id_comp _

end

variable (A : RootedGlobalChain.{u, w} L) {T : Set (GlobalCut A.chain.operation)}
  {c : GlobalCut A.chain.operation}

/-- At a cut of the set the sign changes. -/
theorem changeSigns_of_mem (hc : c ∈ T) (h : c = c.lift (changeSigns A T).chain.operation)
    (x : A.root c) : ((changeSigns A T).root h).root x = -x :=
  congrArg (fun m : A.rootPoint c ⟶ A.rootPoint c => m.root x) (if_pos hc)

/-- At the other cuts it does not. -/
theorem changeSigns_of_notMem (hc : c ∉ T) (h : c = c.lift (changeSigns A T).chain.operation)
    (x : A.root c) : ((changeSigns A T).root h).root x = x :=
  congrArg (fun m : A.rootPoint c ⟶ A.rootPoint c => m.root x) (if_neg hc)

end LanglandsStatement.RootedGlobalChain

end
