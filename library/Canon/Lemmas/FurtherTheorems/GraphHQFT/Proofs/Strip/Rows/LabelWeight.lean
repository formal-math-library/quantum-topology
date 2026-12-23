/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.CutLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.IsRowWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Swap

/-!
# The weight of a graph is an invariant weight of rows

## Main results

* `FurtherTheory.GraphHQFT.isRowWeight_labelWeight`: the weight of a graph is invariant.
-/

open Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- **The weight of a graph is invariant** if every arc has an end on a coupon, and strands pass
behind the objects of one degree naturally. -/
theorem isRowWeight_labelWeight {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} (hR : IsStandardReps R)
    (hγ : γ.IsGFusion k) (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {D : Type*}
    [Category* D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C)
    [F.Monoidal] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    (hE : Surjective fun l : Γ.Leg => l.tip.1) {U : Γ.Leg → D} {V : Fin Γ.arcs → D}
    {κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
      F.obj (signed (l.tip.2 != false) (U l)) ⊗ A}
    (hκ : ∀ l (g : G) (A B : C) (a : A ⟶ B), γ.component g A → γ.component g B →
      a ▷ _ ≫ κ l B = κ l A ≫ _ ◁ a)
    (f : ∀ c : Fin Γ.coupons,
      tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
        tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩)) :
    IsRowWeight R (labelWeight R F U V κ f) := by
  have e : (fun l m => Classical.propDecidable (l = m)) = (inferInstance : DecidableEq Γ.Leg) :=
    Subsingleton.elim _ _
  constructor
  · rw [e]
    exact labelWeight_swap F U V κ f hR hE
  · rw [e]
    exact fun r h X Y front L hL s _ _ hg hX =>
      labelWeight_cut hR hγ hd front L s F f hE hκ r h X Y hL hg hX

end FurtherTheory.GraphHQFT

end
