/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reading
import Canon.Lemmas.FurtherTheory.GraphHQFT.RowRename
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightLabels

/-!
# Fillings read along tracks in the manifold

A coloured graph that fills a surface is read along one track of every stratum as a filling in the
sense of `FieldTheoryResults.SurgeryHQFT.Filling`, with its arcs named by the inputs.  The labels of its
coupons in a drawing are those of the graph, with other names.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.trackFilling`: the filling that is read.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.names`: the two ways to name the labels.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (layerTop layerBottom)

/-- The names of labels that are arcs named by the inputs, or components of a link, as arcs of the
graph or components of the link. -/
def RibbonGraph.IsUpright.names {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)
    (l : ℕ) : h.byInputs.Arc ⊕ Fin l ≃ Fin Γ.arcs ⊕ Fin l :=
  (h.legEquiv false).sumCongr (.refl _)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredMappedGraph

variable {P : ColouredMappedGraph S φ} {t : P.TrackSystem} (hP : P.IsFilling)
  {A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (MappedGraph.image (t (.inl r)).2).trans (.mk (MappedGraph.startPath r)))
  {T : ∀ c, Path x (P.map (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = MappedGraph.image (t (.inr c)).2)

/-- The filling that is read along a system of tracks in the manifold. -/
abbrev trackFilling : FieldTheoryResults.SurgeryHQFT.Filling S φ :=
  (Reading.ofTracks hA hT).toFilling hP

/-- The first slot of a coupon, for both ways to name the arcs. -/
theorem firstSlot_trackFilling {l : ℕ} {β : Type*} (f : G × (Fin P.graph.arcs ⊕ Fin l) → β)
    (c : Fin P.graph.coupons) : ∀ page,
    (trackFilling hP hA hT).firstSlot (page.map (Sum.map id f)) c =
      firstSlot (fun c => GGraph.plainLabels φ t (l := l) false (.inl c)) page c
  | [] => rfl
  | .inl c' :: page => by
    by_cases hc : c' = c
    · subst hc
      exact (if_pos rfl).trans (firstSlot_cons_self _).symm
    · refine ((if_neg hc).trans (congrArg _ (firstSlot_trackFilling f c page))).trans ?_
      rw [firstSlot_cons (by simpa using hc)]
      exact congrArg (· + _) List.length_ofFn.symm
  | .inr _ :: page => by
    refine (congrArg _ (firstSlot_trackFilling f c page)).trans ?_
    rw [firstSlot_cons (by simp)]
    rfl

variable (t) in
theorem elem_leg_track (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    GGraph.elem φ ((GGraph.leg (t (.inr c)).2 top i).trans
        (t (.inl ((P.graph.legs c top).get i).1)).2.symm) =
      quot φ (MappedGraph.imageLeg (MappedGraph.image (t (.inr c)).2) top i)
        (MappedGraph.image (t (.inl ((P.graph.legs c top).get i).1)).2) :=
  (MappedGraph.elem_trans_symm φ _ _).trans (congrArg (quot φ · _) (MappedGraph.image_trans _ _))

variable (t) in
/-- The comparison of the colour of a leg, over the neutral element. -/
theorem leg_heq (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    ((P.colouring.toPrecolouring.frameOfTracks fun r => (t (.inl r)).2).leg _
        (t (.inr c)).2 1 (quot_self φ _) top i ≪≫ S.action.unitIso.app _) ≍
      P.colouring.iso ((GGraph.leg (t (.inr c)).2 top i).trans
          (t (.inl ((P.graph.legs c top).get i).1)).2.symm)
        (t (.inl ((P.graph.legs c top).get i).1)).2
        (GGraph.leg (t (.inr c)).2 top i) (MappedGraph.trans_symm_trans _ _) _ rfl := by
  have h₁ : ∀ {b d : G} (h : 1 * b = d) {Y Z : C}
      (f : Y ≅ (S.action.F 1).obj ((S.action.F b).obj Z)),
      f ≪≫ S.action.unitIso.app _ ≍ S.action.compIso h f (Iso.refl _) := by
    intro b d h Y Z f
    obtain rfl : b = d := (one_mul b).symm.trans h
    exact heq_of_eq ((S.action.one_compIso h f _).trans (Iso.trans_refl _)).symm
  have h₂ := Precolouring.Frame.compIso_leg_refl
    (P.colouring.toPrecolouring.frameOfTracks fun r => (t (.inl r)).2) _
    (t (.inr c)).2 1 (quot_self φ _) top i
    ((one_mul _).trans (congrArg (quot φ · _) (MappedGraph.image_trans _ _).symm))
  have h₃ : ∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r))
      (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') {a a' : G} (ha : GGraph.elem φ β = a)
      (ha' : GGraph.elem φ β = a'),
      P.colouring.iso β γ γ' hγ a ha ≍ P.colouring.iso β γ γ' hγ a' ha' := by
    rintro p q r β γ γ' hγ _ _ rfl rfl
    rfl
  exact (h₁ _ _).trans ((heq_of_eq h₂).trans (h₃ _ _ _ _ _ _))

/-- The labels of the inputs of a coupon, for both ways to name the arcs. -/
theorem map_drawnInputs (l : ℕ) (c : Fin P.graph.coupons) :
    ((trackFilling hP hA hT).drawnInputs c).map (Prod.map id (hP.2.names l)) =
      GGraph.plainLabels φ t false (.inl c) := by
  refine (List.map_map ..).trans (List.map_ofFn.trans (congrArg List.ofFn (funext fun i => ?_)))
  exact Prod.ext (elem_leg_track t c false i).symm rfl

/-- The labels of the outputs of a coupon, for both ways to name the arcs. -/
theorem map_drawnOutputs (l : ℕ) (c : Fin P.graph.coupons) :
    ((trackFilling hP hA hT).drawnOutputs c).map (Prod.map id (hP.2.names l)) =
      GGraph.plainLabels φ t true (.inl c) := by
  have key : ∀ {m n : ℕ} (h : m = n) {α : Type _} {f : Fin m → α} {g : Fin n → α},
      (∀ i, f i = g (i.cast h)) → List.ofFn g = List.ofFn f := by
    rintro m _ rfl α f g h
    exact congrArg List.ofFn (funext h).symm
  refine (List.map_map ..).trans (List.map_ofFn.trans (key (hP.2.2 c).1 fun i => ?_))
  exact Prod.ext (elem_leg_track t c true i)
    (congrArg Sum.inl (hP.2.legEquiv_false_perm_symm c i).symm)

variable {l : ℕ} (shift : Fin P.graph.coupons → G)
  (page : List (Fin P.graph.coupons ⊕ (G × (hP.2.byInputs.Arc ⊕ Fin l))))

/-- The row above the coupons, for both ways to name the arcs. -/
theorem map_layerTop :
    (layerTop (trackFilling hP hA hT).drawnInputs shift page).map (Prod.map id (hP.2.names l)) =
      layerTop (fun c => GGraph.plainLabels φ t false (.inl c)) shift
        (page.map (Sum.map id (Prod.map id (hP.2.names l)))) :=
  (layerTop_rename (hP.2.names l) page).symm.trans
    (congrArg (layerTop · _ _) (funext (map_drawnInputs hP hA hT l)))

/-- The row below the coupons, for both ways to name the arcs. -/
theorem map_layerBottom :
    (layerBottom (trackFilling hP hA hT).drawnOutputs shift page).map
        (Prod.map id (hP.2.names l)) =
      layerBottom (fun c => GGraph.plainLabels φ t true (.inl c)) shift
        (page.map (Sum.map id (Prod.map id (hP.2.names l)))) :=
  (layerBottom_rename (hP.2.names l) page).symm.trans
    (congrArg (layerBottom · _ _) (funext (map_drawnOutputs hP hA hT l)))

/-- The degrees of the labels, for both ways to name the arcs. -/
theorem degree_names {d : Fin P.graph.arcs ⊕ Fin l → G}
    (hd : ∀ r, d (.inl r) = GGraph.degree φ (t (.inl r)).2) (a : hP.2.byInputs.Arc ⊕ Fin l) :
    Sum.elim (trackFilling hP hA hT).colouring.degree (fun i => d (.inr i)) a =
      d (hP.2.names l a) := by
  rcases a with a | i
  · exact (MappedGraph.imageDegree_image _).trans (hd _).symm
  · rfl

end ColouredMappedGraph

end FurtherTheory.GraphHQFT

end
