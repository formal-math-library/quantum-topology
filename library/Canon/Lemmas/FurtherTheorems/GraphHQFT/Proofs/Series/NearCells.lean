/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.FirstSide
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Local
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Slits
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Cover

/-!
# Labels on the triangles at an erased coupon

A coupon with one slot is squeezed into its port and a collar is inserted there.  The labels and the
states of the collar are labels and states of the squeezed triangles at the coupon.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.extend_sheet_erased`, `extend_sheet_next`: these labels
  and states.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.tubeDeg_slit`, `tubeDeg_cut`, `tubeDeg_bottom_of_eq`: the
  degrees of the collar, by those of the strand and the elements at the two coupons.
-/

open Function Set CategoryTheory TensorCat HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open FieldTheoryResults.CutExterior FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The side from the bottom to the top before the first slot is on the edge of the page. -/
theorem couponRamp_stdFace_first {r : ℕ} (hr : 0 < r) : couponRamp r
    (stdFace hr (cellTriangle ⟨0, hr⟩ 0) (sideMiddlePoint 1) : ℂ) = 0 := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := (wholeSegment hr).firstSide_spec [] (q := sideMiddlePoint 1)
    (by simp [sideMiddlePoint_apply])
  exact (couponRamp_stdMoved_eq_zero_iff hr _ _).2
    ((congrArg (fun z => (wholeSegment hr).gauge ((wholeSegment hr).coord z))
      (stdTri_cellTriangle hr _ _ _)).trans h)

/-- The triangles on the sheets. -/
theorem CutGraph.cellFace_apply {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) (i : Γ.Cell)
    (q : stdSimplex ℝ (Fin 3)) : Γ.cellFace i q =
      Γ.sheet i.1 i.2.1 (stdFace (Γ.size_pos i.1) (cellTriangle i.2.2.1 i.2.2.2) q) :=
  ContinuousMap.comp_apply _ _ _

/-- The two sheets of a coupon meet in the side before the first slot. -/
theorem CutGraph.sheet_first {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) (c : Fin Γ.coupons)
    (b : Bool) : Γ.cellFace ⟨c, b, ⟨0, Γ.size_pos c⟩, 0⟩ (sideMiddlePoint 1) =
      Γ.cellFace ⟨c, !b, ⟨0, Γ.size_pos c⟩, 0⟩ (sideMiddlePoint 1) :=
  Γ.sheet_eq_of_ramp c b (!b) (couponRamp_stdFace_first (Γ.size_pos c))

namespace CutGraph.IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

/-- The slit of the strand that goes through the place of the erased coupon. -/
theorem slitSide_slot (d : Bool) :
    h.erase.slitSide (h.erase.legStrand (!e) h.slot).1.1 (h.erase.legStrand (!e) h.slot).1.2 d =
      h.erase.cellFace (h.changed (cond d 1 2)) (sideMiddlePoint (cond d 2 0)) := by
  have hs : h.erase.legStrand (!e) h.slot = h.erase.strand h.joined !e := by
    rw [← h.sideArc_slot]
    cases e <;> rfl
  rw [hs, slitSide_strand, slitSide_eq]
  rfl

end CutGraph.IsErasable

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredCutGraph S φ}
  {D : Fin P.graph.coupons} {K : P.graph.Squeeze D} {e : Bool} {h : P.graph.IsErasable D e}
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {g : C(↥h.erase.supportᶜ, X)}
  {η : ∀ q, Path (g q) x} {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W}
  {N : (P.erased h f η).Model} (F : (P.insertion K h η hf).Filling N)

/-- **The squeezed annuli at the erased coupon** are on the collar. -/
theorem map_nearCell {o b : Bool} (ho : (o, b) ≠ (false, !e)) (m : Fin 4)
    (q : stdSimplex ℝ (Fin 3)) :
    K.map 1 (P.graph.cellFace (h.nearCell o b m) q) = F.place (slotFace o (!b) m q) := by
  refine Eq.trans ?_ (F.place_new o (!b) m q (by simpa [insertion] using ho)).symm
  show _ = h.annuli K o (!!b) m q
  rw [Bool.not_not, h.annuli_new K ho]
  rfl

section Extend

variable {A : Type*} {μ : slotPattern.Space → A} {χ : P.space.W → A}

/-- The labels on the squeezed annuli at the erased coupon are those on the collar. -/
theorem extend_nearCell {o b : Bool} (ho : (o, b) ≠ (false, !e)) (m : Fin 4)
    (q : stdSimplex ℝ (Fin 3)) :
    extend F.place μ χ (K.map 1 (P.graph.cellFace (h.nearCell o b m) q)) =
      μ (slotFace o (!b) m q) :=
  (congrArg (extend F.place μ χ) (map_nearCell F ho m q)).trans
    (F.injective_place.extend_apply μ χ _)

/-- The labels on the sheets of the erased coupon are those on the outer end of the collar. -/
theorem extend_sheet_erased (b : Bool) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    ((extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet D b)
      (stdFace (P.graph.size_pos D) (cellTriangle (P.graph.first D).2 m) q) =
        μ (slotFace true (!b) m q) :=
  (congrArg (extend F.place μ χ ∘ K.map 1)
    (P.graph.cellFace_apply (h.nearCell true b m) q)).symm.trans (extend_nearCell F (by simp) m q)

/-- The labels on the other side of the strand between the two coupons are those on the inner end of
the collar. -/
theorem extend_sheet_next (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    ((extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet (P.graph.keep D h.slot.1) (!e))
      (stdFace (P.graph.size_pos (P.graph.keep D h.slot.1)) (cellTriangle h.slot.2 m) q) =
        μ (slotFace false (!e) m q) :=
  (congrArg (extend F.place μ χ ∘ K.map 1)
    (P.graph.cellFace_apply (h.nearCell false e m) q)).symm.trans (extend_nearCell F (by simp) m q)

end Extend

section Degrees

variable {F} {η₀ : ∀ q, Path (P.map q) x} (hP : (P.region f η₀).IsRegular)
  (hg : ∀ q, P.map q = g (h.offErase q))
  (hη : ∀ i l, (η₀ ⟨_, hP.vertex_notMem i l⟩).Homotopic
    ((((K.way h (h.offErase ⟨_, hP.vertex_notMem i l⟩)).map g.continuous).trans
      (η _)).cast (hg _) rfl))
  (hη₀ : ∀ v, (η₀ ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
  {V : (P.squeezed K h f η).System φ}

include hη hη₀

/-- **The slit of the collar** has the degree of the strand between the two coupons. -/
theorem tubeDeg_slit : F.tubeDeg V (slotFace false (!e) 1 (sideMiddlePoint 2)) =
    (P.colouring.degree (P.graph.legStrand e (P.graph.first D)))⁻¹ := by
  refine tubeDeg_nearCell hP hg hη (by simp) ?_
  have hs := P.isSideDegree_upperSlit hP.isProper hη₀ (P.graph.keep D h.slot.1) (!e) h.slot.2
  rw [h.sideArc_keep_slot] at hs
  rw [Bool.not_not, h.legStrand_first (!e)]
  cases e <;> exact hs

/-- **The side at the slit** has the inverse of the element of the coupon next to the erased one. -/
theorem tubeDeg_cut : F.tubeDeg V (slotFace false (!e) 3 (sideMiddlePoint 2)) =
    (cond (!e) (P.colouring.outElem (P.graph.keep D h.slot.1) h.slot.2)
      (P.colouring.inElem (P.graph.keep D h.slot.1) h.slot.2))⁻¹ := by
  refine tubeDeg_nearCell hP hg hη (by simp) ?_
  rw [Bool.not_not]
  exact P.isSideDegree_cut hP.isProper hη₀ (P.graph.keep D h.slot.1) (!e) h.slot.2

/-- **The bottom of the collar** has degree one if the elements of the two coupons at the strand
between them are the same. -/
theorem tubeDeg_bottom_of_eq
    (hu : cond (!e) (P.colouring.outElem (P.graph.keep D h.slot.1) h.slot.2)
        (P.colouring.inElem (P.graph.keep D h.slot.1) h.slot.2) =
      cond e (P.colouring.outElem D (P.graph.first D).2)
        (P.colouring.inElem D (P.graph.first D).2)) :
    F.tubeDeg V ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1 :=
  tubeDeg_bottom hP hg hη (P.isSideDegree_leg hP.isProper hη₀ D e (P.graph.first D).2)
    (hu ▸ P.isSideDegree_leg hP.isProper hη₀ (P.graph.keep D h.slot.1) (!e) h.slot.2)

end Degrees

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
