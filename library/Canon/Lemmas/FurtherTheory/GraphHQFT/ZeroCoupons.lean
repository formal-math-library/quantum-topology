/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Coupons without arcs

Every component of a 3-manifold contains a coupon without arcs, which can be coloured by zero.

## Main definitions

* `FurtherTheory.GraphHQFT.spreadCoupons`: coupons without arcs in different components.
* `FurtherTheory.GraphHQFT.zeroCoupons`: the same, coloured by zero.

## Main results

* `FurtherTheory.GraphHQFT.exists_isThick`: every component contains an embedded box.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Every component of a 3-manifold contains an embedded box. -/
theorem exists_isThick (W : HQFT.Cobordism.{0} 2) (w : W.W) :
    ∃ f : ℝ × ℝ × ℝ → W.W, IsThick W ∅ f ∧ ∀ p, f p ∈ connectedComponent w := by
  have : LocallyConnectedSpace W.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) W.W
  obtain ⟨x, hxw, hx⟩ :=
    (ModelWithCorners.dense_interior (I := 𝓡∂ (2 + 1)) (M := W.W)).inter_open_nonempty _
      (isOpen_connectedComponent (x := w)) ⟨w, mem_connectedComponent⟩
  obtain ⟨e, -, -, hU, het, hes, hei, hint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡∂ (2 + 1))
      (.refl ℝ (EuclideanSpace ℝ (Fin (2 + 1)))) hx (isOpen_connectedComponent.mem_nhds hxw)
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    .ofFinrankEq (finrank_space.trans (by simp))
  have hes' : ∀ v, e.symm v ∈ e.source := fun v => e.map_target (het ▸ mem_univ v)
  have hg : ∀ p ∈ within ∅, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (L.symm ∘ e)
      ((e.symm ∘ L) p) := fun p _ =>
    ((L.symm.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _).comp _
      ((hes.contMDiffAt (e.open_source.mem_nhds (hes' _))).mdifferentiableAt (by simp))
  have hgf : LeftInvOn (L.symm ∘ e) (e.symm ∘ L) (within ∅) := fun p _ => by
    simp only [comp_apply]
    rw [e.right_inv (het ▸ mem_univ _), L.symm_apply_apply]
  have hb : ∀ p ∈ within ∅, (e.symm ∘ L) p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      ∃ e ∈ (∅ : Set Bool), p.2.1 = RibbonGraphB.level e := fun p _ => by
    refine iff_of_false (fun h => ?_) (by simp)
    rw [← ModelWithCorners.compl_interior] at h
    exact h (hint _ (hes' _))
  rcases isThick_or_mirror (hei.comp L.contDiff.contMDiff).contMDiffOn hg hgf hb with h | h
  exacts [⟨_, h, fun p => hU (hes' _)⟩, ⟨_, h, fun p => hU (hes' _)⟩]

/-- Coupons without arcs in different components of a 3-manifold. -/
def spreadCoupons (W : HQFT.Cobordism.{0} 2) {n : ℕ} {z : Fin n → W.W}
    (hz : Pairwise (Disjoint on fun i => connectedComponent (z i))) : RibbonGraph W where
  arcs := 0
  coupons := n
  legs _ _ := []
  arc := Fin.elim0
  coupon i := (exists_isThick W (z i)).choose
  isThick_arc r := r.elim0
  isThick_coupon i := (exists_isThick W (z i)).choose_spec.1
  arc_eq_coupon _ _ i := i.elim0
  coupon_disjoint i j h := (hz h).mono
    (by rintro _ ⟨p, -, rfl⟩; exact (exists_isThick W (z i)).choose_spec.2 p)
    (by rintro _ ⟨p, -, rfl⟩; exact (exists_isThick W (z j)).choose_spec.2 p)
  arc_disjoint r := r.elim0
  arc_coupon r := r.elim0
  end_notMem r := r.elim0

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- Coupons without arcs that are coloured by zero, in different components of a cobordism without
closed components. -/
def zeroCoupons (W : XCobordism.{0} X x 2) {n : ℕ} {z : Fin n → W.W}
    (hz : Pairwise (Disjoint on fun i => connectedComponent (z i)))
    (hW : ∀ w : W.W, ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W)) :
    ColouredXGraph S φ where
  space := W.toCobordism
  graph := spreadCoupons W.toCobordism hz
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w _ h := (hW w h).elim
  mapClass := .mk ⟨W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩, by
    rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
    exacts [W.charMap_basepoint₀ m hm, W.charMap_basepoint₁ m hm, hp.elim]⟩
  colouring :=
    { colour := fun {_ r} _ => r.elim0
      colour_mem := fun {_ r} _ => r.elim0
      iso := fun {_ _ r} _ _ _ _ _ _ => r.elim0
      iso_refl := fun {_ r} _ => r.elim0
      iso_trans := fun {_ _ _ r} _ _ _ _ _ _ _ => r.elim0
      hom := fun _ => 0
      hom_natural := fun _ _ _ _ a _ => by
        have h : (S.action.F a).map (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
          rw [← zero_smul k (0 : 𝟙_ C ⟶ 𝟙_ C), S.map_smul, zero_smul]
        exact Limits.zero_comp.trans (Limits.comp_zero.symm.trans (congrArg _ h.symm)) }

variable {S φ}

/-- A surface without marked points is the end of such a coloured graph, over a point. -/
def zeroCouponsEnd [Subsingleton X] {W : XCobordism.{0} X x 2} {n : ℕ} {z : Fin n → W.W}
    (hz : Pairwise (Disjoint on fun i => connectedComponent (z i)))
    (hW : ∀ w : W.W, ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary W.W))
    (M : ColouredSurface S φ) (hM : M.marks = ∅) (f : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ W.base₁.M)
    (hf : M.orientation.IsPreserving W.base₁.orientation f)
    (hp : f '' M.basepoints = W.base₁.basepoints) : M.EndIso (zeroCoupons S φ W hz hW) true :=
  haveI : IsEmpty M.marks := isEmpty_coe_sort.2 hM
  { toDiffeomorph := f
    isPreserving := hf
    image_basepoints := hp
    mem_marks := fun m => by
      refine iff_of_false ?_ fun h => isEmptyElim (⟨m, h⟩ : M.marks)
      rintro (h | h)
      · obtain ⟨c, p, hp, h⟩ := mem_iUnion.1 h
        obtain ⟨U, -, hU, -, -, H⟩ := (zeroCoupons S φ W hz hW).graph.isThick_coupon c
        obtain ⟨_, h, -⟩ := (H p ⟨hU ⟨hp.1, hp.2.1, by rw [mem_singleton_iff.1 hp.2.2]; simp⟩,
          by simp [within]⟩).2.1.1
          (h ▸ W.range_union ▸ .inr ⟨_, rfl⟩)
        exact h
      · exact (mem_iUnion.1 h).choose.elim0
    tip := isEmptyElim
    apply_mark := isEmptyElim
    direction_eq := isEmptyElim
    sign_eq := isEmptyElim
    mapClass_eq := (Quotient.exists_rep (zeroCoupons S φ W hz hW).mapClass).elim fun h hh =>
      (Quotient.exists_rep M.mapClass).elim fun g hg =>
        ⟨⟨g, hg⟩, ⟨h, hh⟩, fun _ _ _ => Subsingleton.elim _ _⟩
    colourIso := fun {_ _ a} => isEmptyElim a
    colourIso_comp := fun {_ _ a} => isEmptyElim a }

end FurtherTheory.GraphHQFT

end
