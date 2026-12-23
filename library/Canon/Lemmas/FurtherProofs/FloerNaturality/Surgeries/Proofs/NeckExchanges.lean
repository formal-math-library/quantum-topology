/-
The exchange of the circle of a neck for a dual one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction

/-!
# Necks and surgeries

Let a pair of handlebodies have one more handle on both sides, over which the circle of a cut
bounds.  If this circle is exchanged for a dual one in the second handlebody, then the closed
manifold loses a summand `S¹ × S²`.  This is a surgery, and so is the exchange back.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.isCircleExchange`: one circle is exchanged.
* `FurtherProofs.FloerNaturality.BodyPair.isUpperSurgery_neck`: both surgeries.
-/

open Set Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- Over one more handle the circle of the cut is exchanged for a dual one. -/
theorem Cut.Dual.isCircleExchange (e : K.Dual) {X : Body K.base}
    (hX : ∃ (g : ℕ) (b : Fin g → SimpleClosedCurve (𝓡 2) K.base), X.IsCompleteSystem b) :
    IsCircleExchange (K.addCut X) (K.addDual e X) e.curve := by
  obtain ⟨g, b, hb⟩ := hX
  have hd : Dense (⋃ i, (b i).range)ᶜ := by
    have h := dense_compl (F := K.base) (finite_range fun i => (b i).range).countable (P := ∅)
      countable_empty (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    rwa [union_empty, sUnion_range] at h
  obtain ⟨k, hk, hkb⟩ := e.exists_diffeo_disjoint_arc
    (isClosed_iUnion_of_finite fun i => (b i).isCompact_range.isClosed) hd
  have h1 := hb.map k fun i => ((b i).range_mapDiffeomorph _).symm
  rw [hk, Subgroup.map_id] at h1
  have hlift : ∀ i, ∃ γ : SimpleClosedCurve (𝓡 2) F,
      Disjoint γ.range (K.curve.range ∪ e.curve.range) ∧
        ∀ t, (b i).mapDiffeomorph k.toDiffeomorph t = K.cap.toFun (γ t) := fun i => by
    have h2 : Disjoint ((b i).mapDiffeomorph k.toDiffeomorph).range e.arc := by
      rw [range_mapDiffeomorph]
      exact hkb.mono_left (image_mono (subset_iUnion (fun i => (b i).range) i))
    obtain ⟨γ, h3, h4⟩ := exists_curve_invFun K.cap _ (h2.mono_right subset_union_left).symm
    refine ⟨γ, disjoint_left.2 ?_, h4⟩
    rintro _ ⟨t, rfl⟩ hx
    have hxK := disjoint_left.1 h3 ⟨t, rfl⟩
    exact disjoint_left.1 h2 ⟨t, h4 t⟩ (.inr (mem_image_of_mem _ ⟨hx.resolve_left hxK, hxK⟩))
  choose β hβ hβt using hlift
  have hr : ∀ i, K.cap.toFun '' (β i).range = ((b i).mapDiffeomorph k.toDiffeomorph).range :=
    fun i => (range_comp K.cap.toFun _).symm.trans (congrArg Set.range (funext (hβt i)).symm)
  have hK : ∀ i, Disjoint (β i).range (K.curve.range ∪ K.curve.range) := fun i =>
    (union_self K.curve.range).symm ▸ (hβ i).mono_right subset_union_left
  obtain ⟨x, hx⟩ := e.crossing
  have h2 : IsExchangeSystem (K.addCut X) (K.addDual e X) (K.addCut X)
      (Fin.cons e.curve β : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F)
      (Fin.cons K.curve β : Fin (g + 1) → SimpleClosedCurve (𝓡 2) F) :=
    (IsExchangeSystem.refl h1).cons (K.isOfSystem_add (some e) h1.isOfSystem hβ hr)
      (by rw [Cut.addCut_eq_add]; exact K.isOfSystem_add none h1.isOfSystem hK hr) hK hβ hβt hβt
      (.inr ⟨K.bounds_addCut X, e.isTransverse.symm, x, (inter_comm _ _).trans hx⟩)
  refine ⟨g + 1, _, _, 0, rfl, (h2.mono le_top).symm, fun i hi => ?_, e.isTransverse, x, hx⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
  rfl

/-- **Necks and surgeries**: the circle of a cut, which bounds on both sides, is exchanged for a
dual one, and no winding dies on both sides that did not before. -/
theorem BodyPair.isUpperSurgery_neck (e : K.Dual) {P : BodyPair K.base} (hP : P.IsTorsion) :
    (P.sum K).IsUpperSurgery (P.bend K e) ∧ (P.bend K e).IsUpperSurgery (P.sum K) ∧
      IsCircleExchange (P.sum K).upper (P.bend K e).upper e.curve ∧
      (P.sum K).lower.windings ⊓ (P.bend K e).upper.windings ≤ (P.sum K).upper.windings := by
  have h := (IsUpperSurgery.refl hP).bend_sum K e
  refine ⟨⟨rfl, h.right, h.left, h.isSurgery.symm⟩, h, e.isCircleExchange P.exists_upper, ?_⟩
  rintro L ⟨hL, hL'⟩
  obtain ⟨M, -, h₁⟩ := Cut.mem_windings_addCut.1 hL
  obtain ⟨M', hM', L₁, h₁', m, rfl⟩ := Cut.mem_windings_addDual.1 hL'
  have h₂ := h₁'.mono subset_union_left
  rw [h₂.dual_eq_zero h₁, zero_smul, add_zero]
  exact Cut.mem_windings_addCut.2 ⟨M', hM', h₂⟩

end FurtherProofs.FloerNaturality

end
