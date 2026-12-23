/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeTracks

/-!
# The surgery formula for other simple objects

The value of a surgery presentation is a sum over the colours of the link, taken from a
representative set of simple objects.  Isomorphic colours give the same summand, so every
representative set gives the same value.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.graphValue_of_iso`: isomorphic colours of the
  link.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.value_eq_value`: the value does not depend on
  the representative set.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open PivotalCategoryB (leftTrace)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ)
  {V V' : Fin Q.components → C} (e : ∀ i, V' i ≅ V i)

/-- Isomorphic colours of the link, over the neutral element. -/
def colourIsoOfIso : ∀ a, D.colour V' a ≅ (S.action.F 1).obj (D.colour V a)
  | (.inl _, _) => signedIso _ (S.action.unitIso.app _).symm rfl
  | (.inr i, _) => signedIso _ (e i ≪≫ (S.action.unitIso.app (V i)).symm) rfl

/-- The neutral element changes no label. -/
theorem gaugeLabel_one {ι : Type} : gaugeLabel (fun _ : ι => (1 : G)) = id :=
  funext fun s => by simp [gaugeLabel]

theorem labels_eq_map (top : Bool) (c) : GGraph.labels φ D.tracks D.turn (l := Q.components) top c =
    (GGraph.labels φ D.tracks D.turn top c).map (gaugeLabel fun _ => 1) := by
  rw [gaugeLabel_one, List.map_id]

theorem baseIso_of_iso (top : Bool) (c : Fin P.graph.coupons) :
    D.baseIso V' top c ≪≫
        gaugeRowIsoOf S (D.colourIsoOfIso e) (D.labels_eq_map top (.inl (.inl c))) =
      D.baseIso V top c := by
  refine (rowIso_gauge S (D.colourIsoOfIso e) (fun i => mul_one _) _ _).trans ?_
  refine congrArg (rowIso S _ rfl) (funext fun i => (signedIso_gaugeIso _ _ _ _).trans ?_)
  exact congrArg (signedIso _ · rfl)
    ((trans_gaugeIso _ _ _).trans (S.action.compIso_unitIso _ _))

variable [PivotalCategoryB C] (hS : S.IsGRibbon)

include hS in
theorem boxHom_of_iso : ∀ c, D.boxHom V' c ≫
    (gaugeRowIsoOf S (D.colourIsoOfIso e) (D.labels_eq_map true c)).hom =
      (gaugeRowIsoOf S (D.colourIsoOfIso e) (D.labels_eq_map false c)).hom ≫ D.boxHom V c
  | .inl (.inl c) => by
    have h₀ := congrArg Iso.hom (D.baseIso_of_iso e false c)
    have h₁ := congrArg Iso.hom (D.baseIso_of_iso e true c)
    simp only [Iso.trans_hom] at h₀ h₁
    simp only [boxHom, Category.assoc]
    rw [h₁, Iso.inv_comp_eq, reassoc_of% h₀, Iso.hom_inv_id_assoc]
  | .inl (.inr ⟨(r, false), ha⟩) => by
    have h₀ := gaugeRowIsoOf_nil (D.colourIsoOfIso e)
      (D.labels_eq_map false (.inl (.inr ⟨(r, false), ha⟩)))
    let a := D.turn ⟨(r, false), ha⟩
    have h₁ := gaugeRowIsoOf_pair (D.colourIsoOfIso e) (i := (.inl r, a.2)) (j := (.inl r, !a.2))
      (mul_one a.1) (mul_one a.1) (D.labels_eq_map true (.inl (.inr ⟨(r, false), ha⟩)))
    refine Eq.trans ?_ ((congrArg (· ≫ D.boxHom V (.inl (.inr ⟨(r, false), ha⟩))) h₀).trans
      (Category.id_comp _)).symm
    exact (congrArg (D.boxHom V' (.inl (.inr ⟨(r, false), ha⟩)) ≫ ·) h₁).trans
      (lowerTurn_gauge S (hS.isPivotalFunctor _) _ _ _)
  | .inl (.inr ⟨(r, true), ha⟩) => by
    have h₀ := gaugeRowIsoOf_nil (D.colourIsoOfIso e)
      (D.labels_eq_map true (.inl (.inr ⟨(r, true), ha⟩)))
    let a := D.turn ⟨(r, true), ha⟩
    have h₁ := gaugeRowIsoOf_pair (D.colourIsoOfIso e) (i := (.inl r, a.2)) (j := (.inl r, !a.2))
      (mul_one a.1) (mul_one a.1) (D.labels_eq_map false (.inl (.inr ⟨(r, true), ha⟩)))
    refine ((congrArg (D.boxHom V' (.inl (.inr ⟨(r, true), ha⟩)) ≫ ·) h₀).trans
      (Category.comp_id _)).trans ?_
    exact (upperTurn_gauge S (hS.isPivotalFunctor _) _ _ _).trans
      (congrArg (· ≫ D.boxHom V (.inl (.inr ⟨(r, true), ha⟩))) h₁).symm
  | .inr _ => (Category.id_comp _).trans (Category.comp_id _).symm

include e in
/-- Isomorphic colours of the link give the same value of the coloured graph in space. -/
theorem graphValue_of_iso (hV hV') : Q.graphValue D V' hS hV' = Q.graphValue D V hS hV := by
  have key : ∀ (page) (_ : page = D.page.map (Sum.map id (gaugeLabel fun _ => (1 : G)))) (h₁ h₁'),
      leftTrace (couponBraidHom (D.colour_mem V' hS hV') (D.boxHom V') D.word page D.label h₁ h₁') =
        Q.graphValue D V hS hV := by
    rintro _ rfl h₁ h₁'
    exact leftTrace_couponBraidHom_gauge (D.colourIsoOfIso e) (fun a => by simp) _ _
      (D.labels_eq_map false) (D.labels_eq_map true) _ _ (D.boxHom_of_iso e hS)
      _ _ _ _ _ _ _ _
  exact key D.page (by rw [gaugeLabel_one, Sum.map_id_id, List.map_id]) _ _

/-- **The value does not depend on the representative set** of simple objects. -/
theorem value_eq_value (hS : IsAnomalyFree S) {n n' : G → ℕ} {J : ∀ a, Fin (n a) → C}
    {J' : ∀ a, Fin (n' a) → C} (hJ : S.grading.IsRepresentativeSet k n J)
    (hJ' : S.grading.IsRepresentativeSet k n' J') : Q.value D hS hJ = Q.value D hS hJ' := by
  choose σ hσ using fun a =>
    KirbyColour.exists_equiv (hJ.isRepresentativeSimples a) (hJ'.isRepresentativeSimples a)
  refine congrArg (_ * ·) (Fintype.sum_equiv
    (Equiv.piCongrRight fun i => σ (Q.linkDegree φ D.linkTrack i)) _ _
      fun l => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl fun i _ =>
      PivotalCategoryB.scalarDim_eq_of_iso k (hσ _ (l i)).some
  · exact congrArg (endScalar k) (D.graphValue_of_iso (fun i => (hσ _ (l i)).some) _ _ _)

end FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing

end
