/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrackFilling

/-!
# Surgery presentations of fillings read along tracks

A surgery presentation without coupons on the link, of a coloured graph in a closed manifold, is one
of the filling that is read along its tracks.

## Main definitions

* `FurtherTheory.GraphHQFT.PlainPresentation.byInputs`: the presentation of the filling.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (layerTop layerBottom spacePoint drawnCoupon LiesAlong box)

/-- Labels with other names are injective in the labels. -/
theorem map_names_injective {α β γ : Type*} (f : α ≃ β) :
    Function.Injective (List.map (Prod.map (id : γ → γ) f)) :=
  List.map_injective_iff.2 (Function.injective_id.prodMap f.injective)

namespace PlainPresentation

/-- The line over the middle of a drawn coupon, from the viewer to its parallel copy. -/
theorem drawnCoupon_middle_line (n a b : ℕ) (s : ℝ) :
    drawnCoupon n a b (1 / 2, 1 / 2, 8 - 7 * s) =
      spacePoint n (((a : ℝ) - 3 / 8 + ((b : ℝ) - 1 / 4) / 2 : ℝ) -
        (1 - 7 / 8 * s : ℝ) * Complex.I) 0 := by
  have h : Real.pi / 4 * (1 - 2 * (1 / 2)) = 0 := by ring
  rw [drawnCoupon, h]
  congr 3
  · congr 1
    ring
  · congr 1
    ring

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

section Graph

variable {P : GGraph X x} (Q : PlainPresentation φ P)

/-- The first slot of a coupon. -/
abbrev first (c : Fin P.graph.coupons) : ℕ :=
  firstSlot (fun c => GGraph.plainLabels φ Q.tracks (l := Q.components) false (.inl c)) Q.page c

/-- The viewer joins the track of a coupon by the neutral element. -/
theorem exists_shift (c : Fin P.graph.coupons) :
    ∃ p : Path x (Q.viewed (P.graph.copy (.inr c))),
      LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
        (((Q.first c : ℝ) - 3 / 8 + (((P.graph.legs c false).length : ℝ) - 1 / 4) / 2 : ℝ) -
          (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p ∧
      φ (.op (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk
        (p.trans (Q.homotopy.evalAt (P.graph.copy (.inr c))).symm)).trans
          (GGraph.image Q.map (Q.tracks (.inr c)).2).symm))) = 1 := by
  obtain ⟨p, hp, h⟩ := Q.track_eq c
  simp only [drawnCoupon_middle_line] at hp
  refine ⟨p, hp, ?_⟩
  rw [← h]
  exact quot_self φ _

end Graph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C} {P : ColouredXGraph S φ}
  (Q : PlainPresentation φ P.toXGraph) (hP : P.IsFilling)
  {A : ∀ r, Path x (Q.map.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image Q.map (Q.tracks (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap Q.map).toMappedGraph) r)))
  {T : ∀ c, Path x (Q.map.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image Q.map (Q.tracks (.inr c)).2)

/-- The filling that is read along the tracks of the presentation. -/
abbrev filling : FieldTheoryResults.SurgeryHQFT.Filling S φ :=
  ColouredMappedGraph.trackFilling (P := P.withMap Q.map) hP hA hT

/-- The page with the arcs named by the inputs. -/
def segments : List (Fin P.graph.coupons ⊕ (G × (hP.2.byInputs.Arc ⊕ Fin Q.components))) :=
  Q.page.map (Sum.map id (Prod.map id (hP.2.names Q.components).symm))

theorem map_segments :
    (Q.segments hP).map (Sum.map id (Prod.map id (hP.2.names Q.components))) = Q.page := by
  rw [segments, List.map_map, Sum.map_comp_map, Prod.map_comp_map, Equiv.self_comp_symm]
  simp

theorem firstSlot_segments (c : Fin P.graph.coupons) :
    (Q.filling hP hA hT).firstSlot (Q.segments hP) c = Q.first c :=
  ColouredMappedGraph.firstSlot_trackFilling (P := P.withMap Q.map) hP hA hT _ c Q.page

theorem filterMap_segments : ((Q.segments hP).filterMap Sum.getLeft?).Perm
    (List.finRange P.graph.coupons) := by
  refine (List.Perm.of_eq ?_).trans Q.page_perm
  rw [segments, List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun a => by cases a <;> rfl)

/-- The row above the coupons, with the arcs named by the inputs. -/
theorem map_layerTop_segments :
    (layerTop (Q.filling hP hA hT).drawnInputs (fun _ => 1) (Q.segments hP)).map
      (Prod.map id (hP.2.names Q.components)) = List.ofFn Q.label :=
  (ColouredMappedGraph.map_layerTop (P := P.withMap Q.map) hP hA hT _ (Q.segments hP)).trans
    ((congrArg _ (Q.map_segments hP)).trans ((layerTop_one _).trans Q.row_eq))

theorem layerTop_segments :
    layerTop (Q.filling hP hA hT).drawnInputs (fun _ => 1) (Q.segments hP) =
      List.ofFn fun i => Prod.map id (hP.2.names Q.components).symm (Q.label i) := by
  refine map_names_injective (hP.2.names Q.components)
    ((Q.map_layerTop_segments hP hA hT).trans ?_)
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext rfl (Equiv.apply_symm_apply _ _).symm)

theorem getElem?_segments (i : Fin Q.slots) :
    (layerTop (Q.filling hP hA hT).drawnInputs (fun _ => 1) (Q.segments hP))[(i : ℕ)]? =
      some (Prod.map id (hP.2.names Q.components).symm (Q.label i)) :=
  (congrArg (fun l : List (G × (hP.2.byInputs.Arc ⊕ Fin Q.components)) => l[(i : ℕ)]?)
    (Q.layerTop_segments hP hA hT)).trans (by simp)

/-- The braid word leads from the outputs of the coupons to their inputs. -/
theorem wordRow_segments :
    wordRow (Sum.elim (Q.filling hP hA hT).colouring.degree fun i => Q.degree (.inr i)) Q.word
        (layerBottom (Q.filling hP hA hT).drawnOutputs (fun _ => 1) (Q.segments hP)) =
      layerTop (Q.filling hP hA hT).drawnInputs (fun _ => 1) (Q.segments hP) := by
  refine map_names_injective (hP.2.names _) (Eq.trans ?_ (Q.map_layerTop_segments hP hA hT).symm)
  refine (congrArg (fun d => (wordRow d Q.word _).map _) (funext
    (ColouredMappedGraph.degree_names (P := P.withMap Q.map) hP hA hT
      Q.degree_arc))).trans ?_
  refine (wordRow_rename (hP.2.names _) Q.degree Q.word _).symm.trans ?_
  refine (congrArg (wordRow _ _) ((ColouredMappedGraph.map_layerBottom
    (P := P.withMap Q.map) hP hA hT _ _).trans
      ((congrArg _ (Q.map_segments hP)).trans (layerBottom_one _)))).trans ?_
  exact Q.wordRow_eq

/-- The surgery presentation of the filling that is read. -/
def byInputs : FieldTheoryResults.SurgeryHQFT.SurgeryPresentation (Q.filling hP hA hT) where
  slots := Q.slots
  components := Q.components
  word := Q.word
  segments := Q.segments hP
  segments_perm := Q.filterMap_segments hP
  shift _ := 1
  linkDegree i := Q.degree (.inr i)
  length_eq := (congrArg List.length (Q.layerTop_segments hP hA hT)).trans List.length_ofFn
  row_eq := Q.wordRow_segments hP hA hT
  slot a := Q.slot (hP.2.legEquiv false a)
  slot_eq a := (Q.slot_eq a.1 a.2).trans
    (congrArg (· + (a.2 : ℕ)) (Q.firstSlot_segments hP hA hT a.1).symm)
  turns a := Q.turns (hP.2.legEquiv false a)
  turns_pos a := Q.turns_pos _
  turns_end a := by
    obtain ⟨⟨c, i⟩, rfl⟩ := hP.2.perm.symm.surjective a
    obtain ⟨i, rfl⟩ : ∃ j : Fin (P.graph.legs c true).length, i = j.cast (hP.2.2 c).1 :=
      ⟨i.cast (hP.2.2 c).1.symm, rfl⟩
    refine Fin.ext ?_
    rw [hP.2.legEquiv_false_perm_symm]
    refine (Q.slot_end c i).trans ((Q.slot_eq c (i.cast (hP.2.2 c).1)).symm.trans ?_)
    exact congrArg (fun a => (Q.slot (hP.2.legEquiv false a) : ℕ))
      (hP.2.perm.apply_symm_apply ⟨c, i.cast (hP.2.2 c).1⟩).symm
  turns_between a i h₀ h₁ a' := Q.slot_ne _ i h₀ h₁ _
  componentSlot := Q.componentSlot
  componentSlot_label c := ⟨1, (Q.getElem?_segments hP hA hT _).trans
    (congrArg (fun a => some (Prod.map id (hP.2.names _).symm a)) (Q.label_componentSlot c))⟩
  componentSlot_unique c c' := Q.componentSlot_unique
  cover i := (Q.cover i).imp_left fun ⟨r, j, hj, h⟩ => by
    obtain ⟨a, rfl⟩ := (hP.2.legEquiv false).surjective r
    exact ⟨a, j, hj, h⟩
  link := Q.link
  link_eq := Q.link_eq
  tube := Q.tube
  framing_eq := Q.framing_eq
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  coupon_eq c q hq := (Q.coupon_eq c q hq).trans
    (congrArg (fun s => Q.surgery (Knot.stereoInv (drawnCoupon Q.slots s _ q)))
      (Q.firstSlot_segments hP hA hT c).symm)
  arc_eq a := Q.arc_eq _
  viewed := Q.viewed.comp ⟨hP.2.complement, hP.2.complement.continuous⟩
  homotopy := Q.homotopy.compContinuousMap _
  viewed_high p hp h := Q.viewed_high p hp _
  meridian i := by
    obtain ⟨p, hp, h⟩ := Q.meridian i
    refine ⟨p, _, Q.getElem?_segments hP hA hT i, fun s => ?_, h.trans ?_⟩
    · obtain ⟨h, e⟩ := hp s
      exact ⟨fun h' => h (hP.2.support_byInputs.subset h'), e⟩
    · refine congrArg (fun d => (Q.label i).1 * d * (Q.label i).1⁻¹) (Eq.trans ?_
        (ColouredMappedGraph.degree_names (P := P.withMap Q.map) hP hA hT
          Q.degree_arc _).symm)
      exact congrArg Q.degree (Equiv.apply_symm_apply _ _).symm
  shift_eq c := by
    obtain ⟨p, hp, h⟩ := Q.exists_shift c
    refine ⟨p, ?_, Eq.trans ?_ h⟩
    · have key : ∀ n : ℕ, n = Q.first c →
          LiesAlong (Q.viewed.comp ⟨hP.2.complement, hP.2.complement.continuous⟩)
            (fun s => Q.surgery (Knot.stereoInv (spacePoint Q.slots
              (((n : ℝ) - 3 / 8 + (((P.graph.legs c false).length : ℝ) - 1 / 4) / 2 : ℝ) -
                (1 - 7 / 8 * s : ℝ) * Complex.I) 0))) p := by
        rintro _ rfl s
        obtain ⟨h, e⟩ := hp s
        exact ⟨fun h' => h (hP.2.support_byInputs.subset h'), e⟩
      exact key _ (Q.firstSlot_segments hP hA hT c)
    · exact congrArg (fun q => φ (.op (FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk (p.trans (Q.homotopy.evalAt _).symm)).trans q.symm)))) (hT c)

end PlainPresentation

end FurtherTheory.GraphHQFT

end
