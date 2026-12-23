/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainTrace
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Presentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightDrawing
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightValue

/-!
# The value of a surgery presentation

A surgery presentation of a coloured graph in a closed manifold has the same value as the
presentation of the filling that is read along its tracks.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.value_byInputs`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace PlainPresentation

variable {P : ColouredXGraph S φ} (Q : PlainPresentation φ P.toXGraph) (hP : P.IsFilling)

/-- The comparison of a base of a coupon with its row, for both ways to name the arcs. -/
theorem baseIso_heq (V : Fin Q.components → C) (c : Fin P.graph.coupons) (top : Bool) {n : ℕ}
    (h : (P.graph.legs c top).length = n) {l : Fin n → G × hP.2.byInputs.Arc}
    (hl : ∀ i, (GGraph.elem φ ((GGraph.leg (Q.tracks (.inr c)).2 top i).trans
        (Q.tracks (.inl _)).2.symm), ((P.graph.legs c top).get i).1) =
      Prod.map id (hP.2.legEquiv false) (l (i.cast h)))
    (e : ∀ i, signed (((P.graph.legs c top).get i).2 != top)
      ((S.action.F (quot φ (MappedGraph.imageLeg
          (P := (P.withMap Q.map).toMappedGraph)
          (GGraph.image Q.map (Q.tracks (.inr c)).2) top i)
        (GGraph.image Q.map (Q.tracks (.inl _)).2))).obj
          (P.colouring.colour (Q.tracks (.inl _)).2)) =
      (S.action.F (l (i.cast h)).1).obj
        (P.colouring.colour (Q.tracks (.inl (hP.2.legEquiv false (l (i.cast h)).2))).2)) :
    (Colouring.baseIsoOfTracks (P := (P.withMap Q.map).toMappedGraph) P.colouring
        (fun e => (Q.tracks e).2) c top ≪≫ S.action.unitIso.app _ ≪≫
      rowIso S (fun a => P.colouring.colour (Q.tracks (.inl (hP.2.legEquiv false a))).2) h
        (fun i => eqToIso (e i))) ≍ ColouredXGraph.plainBaseIso hP.2 Q.tracks V top c := by
  have key : ∀ {ε : Bool} (_ : ε = true) {A B B' B'' : C} (x : A ≅ (S.action.F 1).obj B)
      {y : A ≅ B''} (_ : x ≪≫ S.action.unitIso.app B ≍ y) (_ : B = B'') (h₀ : signed ε A = A)
      (h : signed ε B = B'), eqToIso h₀ ≪≫ y ≍
        signedIso (S.action.F 1) x (rfl : ε = ε) ≪≫ S.action.unitIso.app (signed ε B) ≪≫
          eqToIso h := by
    rintro _ rfl A B B' B'' x y hy rfl h₀ h
    obtain rfl : B = B' := h
    obtain rfl := eq_of_heq hy
    exact heq_of_eq ((Iso.refl_trans _).trans (congrArg (x ≪≫ ·) (Iso.trans_refl _).symm))
  refine (heq_of_eq (tensorIso_unitIso_rowIso _ h _ _)).trans
    (rowIso_rename (V' := P.plainColour Q.tracks V)
      (fun a => Sum.inl (hP.2.legEquiv false a)) (fun _ => rfl) h rfl (fun i => ?_)
      fun i => key ?_ _ (ColouredMappedGraph.leg_heq (P := P.withMap Q.map) Q.tracks
        c top i) ?_ _ _).symm
  · exact congrArg (Prod.map id Sum.inl) (hl i)
  · rw [hP.2.end_eq (List.get_mem (P.graph.legs c top) i)]
    cases top <;> rfl
  · exact congrArg (fun a => (S.action.F a).obj _) (ColouredMappedGraph.elem_leg_track
      (P := P.withMap Q.map) Q.tracks c top i).symm

variable {A : ∀ r, Path x (Q.map.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image Q.map (Q.tracks (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap Q.map).toMappedGraph) r)))
  {T : ∀ c, Path x (Q.map.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image Q.map (Q.tracks (.inr c)).2)

/-- The morphism of a coupon in a drawing, for both ways to name the arcs. -/
theorem drawnHom_heq {n : G → ℕ} (J : ∀ a, Fin (n a) → C) (l : ∀ i, Fin (n (Q.degree (.inr i))))
    (c : Fin P.graph.coupons) :
    (Q.byInputs hP hA hT).drawnHom n J l c ≍
      ColouredXGraph.plainHom hP.2 Q.tracks (fun i => J _ (l i)) c := by
  have key : ∀ {A A' B B' D D' E E' R T : C} (p : E = D) (q : D' = E')
      {b : A ≅ (S.action.F 1).obj B} {b' : A' ≅ (S.action.F 1).obj B'} {i : B ≅ D} {o : B' ≅ D'}
      {I : A ≅ R} {O : A' ≅ T}
      (m : A ⟶ A') (_ : b ≪≫ S.action.unitIso.app B ≪≫ i ≍ I)
      (_ : b' ≪≫ S.action.unitIso.app B' ≪≫ o ≍ O) (_ : D = R) (_ : D' = T),
      eqToHom p ≫ (i.inv ≫ (S.action.unitIso.inv.app B ≫ b.inv ≫ m ≫ b'.hom ≫
        S.action.unitIso.hom.app B') ≫ o.hom) ≫ eqToHom q ≍ I.inv ≫ m ≫ O.hom := by
    rintro A A' B B' D D' _ _ _ _ rfl rfl b b' i o I O m hI hO rfl rfl
    obtain rfl := eq_of_heq hI
    obtain rfl := eq_of_heq hO
    exact heq_of_eq (by simp)
  have hl := ColouredMappedGraph.elem_leg_track (P := P.withMap Q.map) Q.tracks c
  have ho := hP.2.legEquiv_false_perm_symm c
  refine key _ _ _ (Q.baseIso_heq hP _ c false rfl (fun i => ?_) _)
    (Q.baseIso_heq hP _ c true (hP.2.2 c).1 (fun i => ?_) _) ?_ ?_
  · exact Prod.ext (hl false i) rfl
  · exact Prod.ext (hl true i) (ho i).symm
  · refine (rowObj_rename (V' := P.plainColour Q.tracks fun i => J _ (l i))
      (fun a => Sum.inl (hP.2.legEquiv false a)) (fun _ => rfl) rfl rfl fun i => ?_).symm
    exact Prod.ext (hl false i) rfl
  · refine (rowObj_rename (V' := P.plainColour Q.tracks fun i => J _ (l i))
      (fun a => Sum.inl (hP.2.legEquiv false a)) (fun _ => rfl) (hP.2.2 c).1 rfl fun i => ?_).symm
    exact Prod.ext (hl true i) (congrArg Sum.inl (ho i).symm)

end PlainPresentation

variable [PivotalCategoryB C] {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph}
  (D : Q.Drawing φ) (hP : P.IsFilling)
  {A : ∀ r, Path x (Q.map.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image Q.map (D.tracks (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap Q.map).toMappedGraph) r)))
  {T : ∀ c, Path x (Q.map.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image Q.map (D.tracks (.inr c)).2)

/-- **The value of a presentation is that of the presentation of the filling.** -/
theorem SurgeryPresentation.Drawing.value_byInputs (d : k) (hS : S.IsGRibbon) {n : G → ℕ}
    {J : ∀ a, Fin (n a) → C} (hJ : S.grading.IsRepresentativeSet k n J) :
    ((D.toPlainPresentation hP.2).byInputs hP hA hT).value d n J hJ.mem =
      d ^ (-(Q.components : ℤ) - 1) * Q.colourSum D hS hJ := by
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_)
  let R := D.toPlainPresentation hP.2
  refine ((SurgeryPresentation.endScalar_graphValue hP.2 D (fun i => J _ (l i)) hS
    (fun i => hJ.mem _ (l i)) (D.map_plainPage hP.2) ?_ R.wordRow_layer).trans
      (couponBraidTrace_eq S (hP.2.names Q.components) ?_
        (ColouredMappedGraph.degree_names (P := P.withMap Q.map) hP hA hT R.degree_arc)
        (ColouredMappedGraph.map_drawnInputs (P := P.withMap Q.map) hP hA hT _)
        (ColouredMappedGraph.map_drawnOutputs (P := P.withMap Q.map) hP hA hT _)
        (fun c => (R.drawnHom_heq hP hA hT J l c).symm) _ _ _ (R.map_segments hP) _ _)).symm
  · exact Sum.rec (fun r => P.colouring.colour_mem (D.tracks (.inl r)).2) fun i => hJ.mem _ (l i)
  · rintro (a | i) <;> rfl

end FurtherTheory.GraphHQFT

end
