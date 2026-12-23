/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoopView
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainTrace

/-!
# The surgery presentation of the round loop

The round loop in the 3-sphere is drawn on one strand, without a surgery link.  Its value is the
trace of the colour of its coupon.

## Main definitions

* `FurtherTheory.GraphHQFT.roundLoop.plainPresentation`: the presentation.

## Main results

* `FurtherTheory.GraphHQFT.roundLoop.endScalar_graphValue`: the value of the coloured loop.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT Set
open PivotalCategoryB (scalarTrace)
open FieldTheoryResults.SurgeryHQFT (turnBox turnBox_eq spacePoint drawnPoint drawnCoupon drawnArc drawnAngle
  spaceSphere sphereTube sphereSurgery spaceEmptyLink isSurgeryMap_sphereSurgery moveLabel
  rowAppendIso rowMoveIso couponBraidTrace)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Trace

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {d : ι → G} {V : ι → C} (hV : ∀ a, S.grading.component (d a) (V a)) [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A coupon on one closed strand has the trace of its colour. -/
theorem couponBraidTrace_one {n : ℕ} {i : ι} {inputs outputs : Fin 1 → List (G × ι)}
    (hi : ∀ c, inputs c = [(1, i)]) (ho : ∀ c, outputs c = [(1, i)])
    (f : (S.action.F 1).obj (V i) ⟶ (S.action.F 1).obj (V i))
    {g : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)}
    (hg : ∀ c, g c = (rowStrand S (hi c)).hom ≫ f ≫ (rowStrand S (ho c)).inv) (h) :
    couponBraidTrace S V inputs outputs (fun _ => 1) g d hV (n := n) [] [.inl 0] h =
      scalarTrace k f := by
  obtain rfl : inputs = fun _ => [(1, i)] := funext hi
  obtain rfl : outputs = fun _ => [(1, i)] := funext ho
  obtain rfl : g = fun _ => (rowStrand S rfl).hom ≫ f ≫ (rowStrand S rfl).inv := funext hg
  have key : ∀ {A B D : C} (a : A ≅ B ⊗ 𝟙_ C) (b : B ≅ (S.action.F 1).obj D)
      (e : D ≅ (S.action.F 1).obj (V i)), scalarTrace k (𝟙 A ≫ eqToHom rfl ≫ a.hom ≫
        ((b.hom ≫ (S.action.F 1).map (e.hom ≫ f ≫ e.inv) ≫ b.inv) ⊗ₘ 𝟙 (𝟙_ C)) ≫ a.inv) =
          scalarTrace k f := by
    intro A B D a b e
    let c : A ≅ (S.action.F 1).obj (V i) := a ≪≫ ρ_ B ≪≫ b ≪≫ S.action.neutralIso rfl D ≪≫ e
    refine Eq.trans (congrArg (scalarTrace k) (?_ : _ = c.hom ≫ f ≫ c.inv)) ?_
    · rw [S.action.map_eq_neutralIso rfl]
      simp [c]
    · rw [PivotalCategoryB.scalarTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact key (rowAppendIso S V [(1 * 1, i)] []) (rowMoveIso S V 1 [(1, i)]) (rowStrand S rfl)

end Trace

namespace roundLoop

open MappedGraph GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

theorem isUpright : roundLoop.IsUpright :=
  RibbonGraph.isUpright_ofInputs _

theorem isLoop : (xGraph p).IsLoop φ (track p) fun _ => 1 where
  isUpright := isUpright
  eq_arc _ _ := Subsingleton.elim (α := Fin 1) _ _
  length_legs c top := RibbonGraph.length_legsOfInputs (Γ := FieldTheoryResults.SurgeryHQFT.loopGraph) c top
  elem_eq := elem_track p φ

theorem labels_eq {l : ℕ} (top : Bool) (c : Fin (xGraph p).graph.coupons) :
    GGraph.plainLabels φ (fun e => ⟨point p, track p e⟩) (l := l) top (.inl c) =
      [(1, .inl (0 : Fin 1))] :=
  (isLoop p φ).labels_eq (0 : Fin 1) c top

theorem pageLabels_labels {l : ℕ} (top : Bool) :
    pageLabels (fun c => GGraph.plainLabels φ (fun e => ⟨point p, track p e⟩) (l := l) top (.inl c))
      [.inl (0 : Fin 1)] = [(1, .inl (0 : Fin 1))] :=
  (List.append_nil _).trans (labels_eq p φ top (0 : Fin 1))

theorem firstSlot_eq {α : Type*} (l : Fin roundLoop.coupons → List α) (c : Fin roundLoop.coupons) :
    firstSlot l [.inl (0 : Fin 1)] c = 0 := by
  rw [show c = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) c 0]
  exact firstSlot_cons_self _

/-- The straight line from the viewer to the coupon. -/
theorem drawnCoupon_viewer {a b : ℕ} (ha : a = 0) (hb : b = 1) (s : ℝ) :
    drawnCoupon 1 a b (1 / 2, 1 / 2, 8 - 7 * s) =
      Braid.ClosedBraid.cyl (1, 1 - 7 / 8 * s) (0 * s) := by
  subst ha hb
  simp only [drawnCoupon, spacePoint, Braid.ClosedBraid.pagePos]
  congr 1
  · refine Prod.ext ?_ ?_ <;> simp <;> ring
  · ring

/-- If the map rests along a track of a coupon, the viewer sees this track. -/
theorem image_eq_of_rest {P : MappedGraph X x} {q : P.Point} {c : Fin P.graph.coupons}
    (γ : Path q.1 (P.graph.copy (.inr c))) (h : ∀ s, P.map (γ s) = x)
    (hc : P.map (P.graph.copy (.inr c)) = x) :
    MappedGraph.image (.mk γ) = .mk (((Path.refl x).cast rfl hc).trans
      ((ContinuousMap.Homotopy.refl P.map).evalAt (P.graph.copy (.inr c))).symm) := by
  have h' : ∀ {y : X} (γ : Path x y) (δ : Path y y) (_ : ∀ s, δ s = y),
      Path.Homotopic.Quotient.mk (γ.trans δ.symm) = .mk γ := fun γ δ hδ => by
    obtain rfl : δ = Path.refl _ := Path.ext (funext hδ)
    rw [Path.refl_symm]
    exact Path.Homotopic.Quotient.trans_refl (.mk γ)
  exact (MappedGraph.image_of_rest h).trans (h' _ _ fun _ => by rfl).symm

/-- The round loop is drawn on one strand. -/
def plainPresentation : PlainPresentation φ (xGraph p).toGGraph where
  isUpright := isUpright
  components := 0
  link := spaceEmptyLink
  tube := sphereTube
  surgery := sphereSurgery
  isSurgeryMap := isSurgeryMap_sphereSurgery
  map := (xGraph p).rep
  viewed := (xGraph p).map
  homotopy := .refl _
  viewed_high q hq h := view_eq p (by linarith) h
  slots := 1
  word := []
  tracks e := ⟨point p, track p e⟩
  page := [.inl (0 : Fin 1)]
  page_perm := .refl _
  degree := Sum.elim (fun r => GGraph.degree φ (track p (.inl r))) fun c => c.elim0
  degree_arc _ := rfl
  label _ := (1, .inl (0 : Fin 1))
  row_eq := (pageLabels_labels p φ false).trans (by simp)
  wordRow_eq := (pageLabels_labels p φ true).trans (by simp)
  componentSlot c := c.elim0
  label_componentSlot c := c.elim0
  link_eq c := c.elim0
  framing_eq c := c.elim0
  slot _ := 0
  turns _ := 1
  slot_eq c i := (congrArg₂ (· + ·) (firstSlot_eq _ c)
    (Nat.lt_one_iff.1 (i.isLt.trans_eq ((isLoop p φ).length_legs c false)))).symm
  slot_end c i := (Fin.val_eq_zero _).trans (congrArg₂ (· + ·) (firstSlot_eq _ c)
    (Nat.lt_one_iff.1 (i.isLt.trans_eq ((isLoop p φ).length_legs c true)))).symm
  turns_pos _ := one_pos
  slot_ne _ i h₀ h₁ := absurd h₀ (by omega)
  cover i := .inl ⟨(0 : Fin 1), 0, one_pos, Subsingleton.elim _ _⟩
  coupon_eq c q _ := by
    change turnBox _ _ _ _ q = spaceSphere (drawnCoupon 1 _ _ q)
    rw [turnBox_eq]
    refine congrArg spaceSphere (Eq.trans ?_ (congrArg₂ (drawnCoupon 1 · · q) (firstSlot_eq _ c)
      ((isLoop p φ).length_legs c false)).symm)
    simp only [drawnCoupon, spacePoint, Braid.ClosedBraid.pagePos]
    congr 1
    · refine Prod.ext ?_ ?_ <;> simp
      ring
    · ring
  arc_eq r q _ := by
    change turnBox _ _ _ _ q = spaceSphere (drawnArc _ _ _ q)
    rw [turnBox_eq]
    refine congrArg spaceSphere ?_
    have hv : ∀ θ, drawnPoint ([] : List (Fin (1 - 1) × Bool)) (0 : Fin 1) θ = 0 := fun θ => by
      simp [drawnPoint, Braid.strand, Fin.val_eq_zero]
    simp only [drawnArc, spacePoint, hv, drawnAngle, Braid.ClosedBraid.pagePos]
    congr 1
    · refine Prod.ext ?_ ?_ <;> simp
      ring
    · simp
      ring
  meridian i := by
    obtain ⟨q, hq, h⟩ := exists_path_slotLoop p
    refine ⟨q, fun s => ?_, ?_⟩
    · rw [Subsingleton.elim i (0 : Fin 1)]
      exact ⟨slotLoop_notMem s, h s⟩
    · refine (congrArg (fun q => φ (.op (FundamentalGroup.fromPath q)))
        (Quotient.sound hq)).trans ?_
      refine (degree_track p φ (0 : Fin 1)).symm.trans ?_
      rw [strandDegree, one_mul, inv_one, mul_one]
      rfl
  track_eq c := by
    have hc : view p (roundLoop.copy (.inr c)) = x :=
      view_copyPoint p _ (by norm_num [RibbonGraph.centre])
    refine ⟨(Path.refl x).cast rfl hc, fun s => ?_,
      image_eq_of_rest (P := xGraph p) (q := point p) (drop (.inr c)) (view_drop p (.inr c)) hc⟩
    have h := congrArg spaceSphere (drawnCoupon_viewer
      (firstSlot_eq (fun c => GGraph.plainLabels φ (fun e => ⟨point p, track p e⟩)
        (l := 0) false (.inl c))
        c) ((isLoop p φ).length_legs c false) s)
    refine ⟨Eq.subst (motive := fun w => w ∈ roundLoop.supportᶜ) h.symm (drop (.inr c) s).2, ?_⟩
    exact (view_drop p (.inr c) s).symm.trans (congrArg (view p) (Subtype.ext h.symm))

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] (S : BraidedGCrossed k G C) {V : C}
  (hV : S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) (f : V ⟶ V)

/-- The round loop over the loop `p`, coloured by an endomorphism `f` of an object of its degree. -/
def coloured : ColouredXGraph S φ where
  toXGraph := (xGraph p).toGGraph
  colouring := (isLoop p φ).colouring S (fun r => degree_track p φ r ▸ hV) ((S.action.F 1).map f)

/-- The colour of the arc along its straight track. -/
abbrev colourIso (r : Fin (xGraph p).graph.arcs) :
    (coloured p φ S hV f).colouring.colour (track p (.inl r)) ≅ V :=
  (isLoop p φ).colourIso S (fun r => degree_track p φ r ▸ hV) ((S.action.F 1).map f) r

/-- The colour of the coupon in the drawing. -/
theorem plainHom_coloured (U : Fin (plainPresentation p φ).components → C)
    (c : Fin (coloured p φ S hV f).graph.coupons) :
    ColouredXGraph.plainHom (P := coloured p φ S hV f) isUpright (plainPresentation p φ).tracks U
        c =
      (rowStrand S (V := (coloured p φ S hV f).plainColour (plainPresentation p φ).tracks U)
        (labels_eq p φ false c)).hom ≫ ((S.action.F 1).map (colourIso p φ S hV f (0 : Fin 1)).hom ≫
          (S.action.F 1).map f ≫ (S.action.F 1).map (colourIso p φ S hV f (0 : Fin 1)).inv) ≫
            (rowStrand S (V := (coloured p φ S hV f).plainColour (plainPresentation p φ).tracks U)
              (labels_eq p φ true c)).inv :=
  (isLoop p φ).hom_drawn S _ _ U (0 : Fin 1) c

variable [PivotalCategoryB C]

/-- **The value of the round loop** over any loop in the target is the trace of the colour of its
coupon. -/
theorem endScalar_graphValue (U : Fin (plainPresentation p φ).components → C) (hS hU) :
    endScalar k ((plainPresentation p φ).toSurgeryPresentation.graphValue
      (P := coloured p φ S hV f) (plainPresentation p φ).drawing U hS hU) = scalarTrace k f := by
  refine ((plainPresentation p φ).endScalar_graphValue (P := coloured p φ S hV f) hS hU).trans
    ((couponBraidTrace_one _ (labels_eq p φ false) (labels_eq p φ true) _
      (fun c => plainHom_coloured p φ S hV f _ c) _).trans ?_)
  have key : ∀ {A : C} (e : A ≅ V), scalarTrace k ((S.action.F 1).map e.hom ≫ (S.action.F 1).map f ≫
      (S.action.F 1).map e.inv) = scalarTrace k f := fun e => by
    rw [PivotalCategoryB.scalarTrace_comp_comm, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id,
      S.action.map_eq_neutralIso rfl, PivotalCategoryB.scalarTrace_comp_comm, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact key _

end roundLoop

end FurtherTheory.GraphHQFT
