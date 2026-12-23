import Canon.Published2.SimplicialAction.BalancedProduct

/-!
# The simplices of a balanced product

## Main results

* `Published2.SimplicialAction.balancedProduct_mk_eq_mk_iff`: two pairs give the same simplex of the
  balanced product exactly if a simplex of the group carries the one to the other.
-/

open CategoryTheory HigherCat

universe u

namespace Published2.SimplicialAction

/-- Two pairs give the same simplex of the balanced product exactly if a simplex of the group
carries the one to the other. -/
theorem balancedProduct_mk_eq_mk_iff (G P : SSet.{u}) [GrpObj G] [ModObj G P] (X : Mod SSet.{u} G)
    {n : SimplexCategoryᵒᵖ} (x y : X.X.obj n) (p q : P.obj n) :
    balancedProduct.mk G P X x p = balancedProduct.mk G P X y q ↔
      ∃ g : G.obj n, smulApp G X.X g x = y ∧ smulApp G P g p = q := by
  refine (Equivalence.quot_mk_eq_iff (r := fun x y : X.X.obj n × P.obj n =>
    ∃ g : G.obj n, (smulApp G X.X g x.1, smulApp G P g x.2) = y) ⟨fun x => ⟨oneApp G n, ?_⟩,
      fun {x y} h => ?_, fun {x y z} h h' => ?_⟩ (x, p) (y, q)).trans
        (exists_congr fun g => Prod.mk_inj)
  · rw [oneApp_smulApp, oneApp_smulApp]
  · obtain ⟨g, rfl⟩ := h
    exact ⟨invApp G g, by simp only [← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]⟩
  · obtain ⟨g, rfl⟩ := h
    obtain ⟨g', rfl⟩ := h'
    exact ⟨mulApp G g' g, by simp only [mulApp_smulApp]⟩

end Published2.SimplicialAction
