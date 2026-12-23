/-
Ribbon graphs some of whose coupons are turned by half a turn.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reverse
import Canon.Lemmas.FurtherTheory.GraphHQFT.ToFilling

/-!
# Ribbon graphs with turned coupons

A coupon with one arc on each base can be turned by half a turn about its framing: its bases are
exchanged, and the graph keeps its points, its framing and its arcs.  If the arcs pass the coupon
upwards, they pass the turned one downwards.

## Main definitions

* `FurtherTheorems.GraphHQFT.turn`: a ribbon graph with some coupons turned.

## Main results

* `FurtherTheorems.GraphHQFT.support_turn`: the turned graph has the same points.
* `FurtherTheorems.GraphHQFT.legPath_turn`: and the same paths from the coupons to their arcs.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The box, turned by half a turn about its third axis if `b` is true. -/
def halfTurn (b : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  if b then subBox 1 (-1) 1 (-1) else id

theorem mapsTo_halfTurn (b : Bool) : MapsTo (halfTurn b) box box := by
  cases b
  · exact mapsTo_id _
  · exact mapsTo_flip

theorem halfTurn_halfTurn (b : Bool) (p : ℝ × ℝ × ℝ) : halfTurn b (halfTurn b p) = p := by
  cases b
  · rfl
  · refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [halfTurn, subBox]

theorem halfTurn_image (b : Bool) : halfTurn b '' box = box :=
  (mapsTo_halfTurn b).image_subset.antisymm fun p hp =>
    ⟨_, mapsTo_halfTurn b hp, halfTurn_halfTurn b p⟩

theorem halfTurn_image_square (b : Bool) : halfTurn b '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) =
    Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} := by
  have h : MapsTo (halfTurn b) (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
    rintro p ⟨h₁, h₂, h₃⟩
    obtain ⟨h₁, h₂, -⟩ := mapsTo_halfTurn b (x := p) ⟨h₁, h₂, by
      rw [mem_singleton_iff.1 h₃]
      norm_num⟩
    refine ⟨h₁, h₂, ?_⟩
    cases b <;> exact h₃
  exact h.image_subset.antisymm fun p hp => ⟨_, h hp, halfTurn_halfTurn b p⟩

variable {W : HQFT.Cobordism.{0} 2}

theorem isThick_comp_halfTurn {f : ℝ × ℝ × ℝ → W.W} (h : IsThick W ∅ f) (b : Bool) :
    IsThick W ∅ (f ∘ halfTurn b) := by
  cases b
  · exact h
  · exact h.flip fun _ => Iff.rfl

/-- The joint of an arc on a base of a coupon that may be turned if it has one arc there. -/
theorem joint_halfTurn {n i : ℕ} (b : Bool) (h : b = true → n = 1 ∧ i = 0) (e top : Bool)
    (s t z : ℝ) : halfTurn b (joint n i e top s t z) = joint n i e (b ^^ top) s t z := by
  cases b
  · cases top <;> rfl
  · obtain ⟨rfl, rfl⟩ := h rfl
    cases e <;> cases top <;>
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp [halfTurn, subBox, joint, portPlace, level] <;> ring

variable (Γ : RibbonGraph W) (T : Fin Γ.coupons → Bool)
  (hT : ∀ c, T c = true → ∀ top, (Γ.legs c top).length = 1)

/-- The ribbon graph `Γ` with the coupons in `T` turned by half a turn. -/
def turn : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs c top := Γ.legs c (T c ^^ top)
  arc := Γ.arc
  coupon c := Γ.coupon c ∘ halfTurn (T c)
  isThick_arc r := by
    convert Γ.isThick_arc r using 3 with e
    refine forall_congr' fun c => ⟨fun h top => ?_, fun h top => h _⟩
    have := h (T c ^^ top)
    rwa [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
  isThick_coupon c := isThick_comp_halfTurn (Γ.isThick_coupon c) _
  arc_eq_coupon c top i := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c (T c ^^ top) i
    refine ⟨δ, hδ, fun s hs z hz t ht => (H s hs z hz t ht).trans (congrArg (Γ.coupon c) ?_)⟩
    refine (joint_halfTurn _ (fun hc => ?_) _ _ _ _ _).symm
    have hn := hT c hc (T c ^^ top)
    exact ⟨hn, by have := i.2; omega⟩
  coupon_disjoint c c' h := by
    rw [image_comp, image_comp, halfTurn_image, halfTurn_image]
    exact Γ.coupon_disjoint c c' h
  arc_disjoint := Γ.arc_disjoint
  arc_coupon r c p hp q hq h := by
    obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p hp _ (mapsTo_halfTurn _ hq) h
    refine ⟨e, T c ^^ top, ?_, he⟩
    rwa [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  end_notMem r e h := Γ.end_notMem r e fun c top hm => h c (T c ^^ top) (by
    rwa [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor])

/-- The turned graph has the same points. -/
theorem support_turn : (turn Γ T hT).support = Γ.support := by
  refine congrArg (· ∪ _) (iUnion_congr fun c => ?_)
  exact (image_comp (Γ.coupon c) (halfTurn (T c)) _).trans (congrArg _ (halfTurn_image_square _))

/-- The complement of the graph, which is that of the turned one. -/
def complement : ↥(turn Γ T hT).supportᶜ ≃ₜ ↥Γ.supportᶜ :=
  .setCongr (congrArg _ (support_turn Γ T hT))

/-- The path in the parallel copy of a coupon from its middle to the place of an arc. -/
theorem halfTurn_lineMap {n : ℕ} (i : Fin n) (b : Bool) (h : b = true → n = 1) (top : Bool)
    (s : ℝ) : halfTurn b
      ((AffineMap.lineMap RibbonGraph.centre.1 (RibbonGraph.legPlace i top).1 s : ℝ × ℝ).1,
        (AffineMap.lineMap RibbonGraph.centre.1 (RibbonGraph.legPlace i top).1 s : ℝ × ℝ).2, 1) =
      ((AffineMap.lineMap RibbonGraph.centre.1 (RibbonGraph.legPlace i (b ^^ top)).1 s : ℝ × ℝ).1,
        (AffineMap.lineMap RibbonGraph.centre.1
          (RibbonGraph.legPlace i (b ^^ top)).1 s : ℝ × ℝ).2, 1) := by
  cases b
  · rw [Bool.false_xor]
    rfl
  · obtain rfl := h rfl
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases top <;>
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp [halfTurn, subBox, RibbonGraph.centre, RibbonGraph.legPlace, AffineMap.lineMap_apply,
        portPlace, level] <;> ring

/-- The paths from a turned coupon to its arcs are the same. -/
theorem legPath_turn (c : Fin Γ.coupons) (top : Bool) (i : Fin ((turn Γ T hT).legs c top).length)
    (s : I) : ((turn Γ T hT).legPath c top i s : W.W) = Γ.legPath c (T c ^^ top) i s := by
  unfold RibbonGraph.legPath
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact congrArg (Γ.coupon c) (halfTurn_lineMap i _ (fun hc => hT c hc _) top _)
  · rfl

end FurtherTheorems.GraphHQFT
