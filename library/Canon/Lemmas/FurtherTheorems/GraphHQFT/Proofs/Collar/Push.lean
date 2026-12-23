/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.MarkedEnd

/-!
# Motions along a collar that follows the arcs

The points of a collar that follows the arcs of a graph are moved along its lines.  Then the points
of an arc stay on the lines of the arc, and the coupons stay fixed.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.push`: the manifold pushed into itself, away from the
  cylinder in the collar.
-/

open Set Function Manifold HQFT RibbonGraphB AlgebraicTopology
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- An injection that preserves the orientation at a point carries local classes along. -/
theorem isLocalCycleAt_of_preservesAt {V W : HQFT.Cobordism.{0} 2} {f : C(V.W, W.W)}
    (hi : Injective f) {v : V.W} (hv : (𝓡∂ (2 + 1)).IsInteriorPoint v)
    (hf : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f v)
    (hp : V.orientation.toOrientation.PreservesAt W.orientation.toOrientation f v)
    {z : singularChain V.W 3} (hz : IsLocalCycleAt V.orientation.toOrientation z v) :
    IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 f z) (f v) := by
  obtain ⟨A, hA, -⟩ := id hp
  exact hz.push (by simp) f hv (hf.isInteriorPoint_of_surjective_mfderiv (fun w => by
    obtain ⟨u, rfl⟩ := A.surjective w
    exact ⟨u, (hA u).symm⟩) hv) hf hp fun _ h => hi h

namespace CutGraph.MarkedEnd

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}
  {L : TiledSurface X x} {o : Bool} (E : Γ.MarkedEnd L o) (c : Γ.Collar E.incl)

section Twist

variable {φ : ℝ → ℝ}

theorem twist_coupon (d : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    collarTwist c.map φ (Γ.coupon d p) = Γ.coupon d p :=
  collarTwist_of_notMem_range (fun ⟨⟨t, m⟩, h⟩ => E.map_notMem_coupon c t m d ⟨p, hp, h.symm⟩) φ

/-- The points of a strand stay on its lines. -/
theorem twist_thick (h₀ : ∀ t, 0 ≤ t → 0 ≤ φ t) (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (∃ a, E.strand a = r ∧ ∃ t, 0 ≤ t ∧ p.2.1 = E.strandHeight c a t ∧
      collarTwist c.map φ (Γ.thick r p) = Γ.thick r (p.1, E.strandHeight c a (φ t), p.2.2)) ∨
    (∀ a, E.strand a = r → ∀ t, 0 ≤ t → p.2.1 ≠ E.strandHeight c a t) ∧
      collarTwist c.map φ (Γ.thick r p) = Γ.thick r p := by
  by_cases h : Γ.thick r p ∈ range c.map
  · obtain ⟨⟨t, m⟩, h⟩ := h
    obtain ⟨a, rfl, rfl, e⟩ := E.exists_of_map_eq c hp h
    refine .inl ⟨a, rfl, _, halfLineCoord_nonneg t, e, ?_⟩
    rw [← h, collarTwist_apply c.injective, E.map_tile c a (q := (p.1, p.2.2)) ⟨hp.1, hp.2.2⟩,
      halfLineCoord_map (h₀ _ (halfLineCoord_nonneg t))]
  · refine .inr ⟨?_, collarTwist_of_notMem_range h φ⟩
    rintro a rfl t ht e
    refine h ⟨(halfLineMk t, L.tile a (p.1, p.2.2)), ?_⟩
    rw [E.map_tile c a (q := (p.1, p.2.2)) ⟨hp.1, hp.2.2⟩, halfLineCoord_mk_of_nonneg ht, ← e]

end Twist

/-- The function by which the heights in the collar are pushed up. -/
def pushHeight : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  (exists_diffeomorph_shift_eq_id one_pos).choose

theorem strictMono_pushHeight : StrictMono pushHeight :=
  (exists_diffeomorph_shift_eq_id one_pos).choose_spec.1

theorem pushHeight_of_le {t : ℝ} (ht : t ≤ 1) : pushHeight t = t + 1 :=
  (exists_diffeomorph_shift_eq_id one_pos).choose_spec.2.1 t ht

theorem pushHeight_of_ge {t : ℝ} (ht : 3 ≤ t) : pushHeight t = t :=
  (exists_diffeomorph_shift_eq_id one_pos).choose_spec.2.2 t (by linarith)

theorem pushHeight_zero : pushHeight 0 = 1 := by
  rw [pushHeight_of_le zero_le_one, zero_add]

theorem one_le_pushHeight {t : ℝ} (ht : 0 ≤ t) : 1 ≤ pushHeight t :=
  pushHeight_zero ▸ strictMono_pushHeight.monotone ht

/-- **The manifold pushed into itself**, away from the cylinder in the collar. -/
def push : C(W.W, W.W) :=
  ⟨collarTwist c.map pushHeight, (contMDiff_collarTwist c.isLocalDiffeomorph c.injective
    pushHeight.contMDiff.contDiff (fun _ ht => zero_le_one.trans (one_le_pushHeight ht))
      fun _ => pushHeight_of_ge).continuous⟩

theorem injective_push : Injective (E.push c) :=
  injective_collarTwist c.injective (fun _ ht => zero_le_one.trans (one_le_pushHeight ht))
    pushHeight.injective.injOn

theorem isLocalCycleAt_push {v : W.W} (hv : (𝓡∂ (2 + 1)).IsInteriorPoint v)
    {z : singularChain W.W 3} (hz : IsLocalCycleAt W.orientation.toOrientation z v) :
    IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 (E.push c) z) (E.push c v) := by
  have h₀ : (0 : ℝ) ≤ pushHeight 0 := pushHeight_zero ▸ zero_le_one
  have hv' : v ∉ c.map '' {q | halfLineCoord q.1 = 0} := by
    rintro ⟨⟨t, m⟩, ht, rfl⟩
    obtain rfl : t = halfLineMk 0 := by rw [← show halfLineCoord t = 0 from ht, halfLineMk_coord]
    exact (𝓡∂ (2 + 1)).disjoint_interior_boundary.ne_of_mem hv (E.isEnd.mem_boundary m)
      (c.map_zero m)
  refine isLocalCycleAt_of_preservesAt (E.injective_push c) hv ?_
    (Orientation.preservesAt_collarTwist_of_notMem_zero _ c.isLocalDiffeomorph c.injective
      pushHeight strictMono_pushHeight h₀ (fun _ => pushHeight_of_ge) hv') hz
  exact (isLocalDiffeomorphAt_collarTwist_of_notMem_zero c.isLocalDiffeomorph c.injective
    pushHeight strictMono_pushHeight h₀ (fun _ => pushHeight_of_ge) hv').mdifferentiableAt (by simp)

/-- A point of the cylinder, in the coordinates of the collar. -/
def chart (v : L.bare.cylinderCobordism.W) : EuclideanHalfSpace 1 × L.M :=
  (halfLineMk (inward o (FurtherTheory.GraphHQFT.pair (M := L.bare) v).1),
    (FurtherTheory.GraphHQFT.pair (M := L.bare) v).2)

theorem cylinderMap_eq : E.cylinderMap c = c.map ∘ chart (o := o) :=
  funext fun v => E.cylinderMap_slice c (FurtherTheory.GraphHQFT.pair (M := L.bare) v).1
    (FurtherTheory.GraphHQFT.pair (M := L.bare) v).2

theorem range_chart : range (chart (L := L) (o := o)) = {q | halfLineCoord q.1 ≤ 1} := by
  refine Subset.antisymm (range_subset_iff.2 fun v => ?_) fun ⟨t, m⟩ ht => ?_
  · have h := inward_mem (e := o) (FurtherTheory.GraphHQFT.pair (M := L.bare) v).1.2
    exact (halfLineCoord_mk_of_nonneg h.1).trans_le h.2
  · refine ⟨L.bare.slice ⟨inward o (halfLineCoord t), inward_mem ⟨halfLineCoord_nonneg t, ht⟩⟩ m,
      Prod.ext ?_ rfl⟩
    exact (congrArg halfLineMk (inward_inward o _)).trans (halfLineMk_coord t)

/-- The cylinder in the collar and the manifold pushed into itself are everything. -/
theorem range_union : range (E.cylinderMap c) ∪ range (E.push c) = univ := by
  rw [cylinderMap_eq, union_comm]
  exact range_collarTwist_union_range_comp c.injective pushHeight strictMono_pushHeight one_pos
    pushHeight_zero range_chart

/-- They meet in the other end of the cylinder, which is the pushed surface. -/
theorem cylinderMap_eq_push_iff {v : L.bare.cylinderCobordism.W} {w : W.W} :
    E.cylinderMap c v = E.push c w ↔
      ∃ m, L.bare.slice (unitLevel !o) m = v ∧ E.incl m = w := by
  rw [eq_comm, cylinderMap_eq]
  refine (collarTwist_eq_comp_iff c.injective pushHeight strictMono_pushHeight one_pos
    pushHeight_zero range_chart w v).trans (exists_congr fun m => ?_)
  rw [c.map_zero, eq_comm, and_comm]
  have h₁ : inward o (level !o) = 1 := by
    rw [inward_level]
    cases o <;> rfl
  refine and_congr_left' ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨t, m'⟩, rfl⟩ : ∃ q : Icc (0 : ℝ) 1 × L.M, L.bare.slice q.1 q.2 = v :=
      ⟨FurtherTheory.GraphHQFT.pair (M := L.bare) v, rfl⟩
    obtain ⟨e, rfl⟩ := Prod.mk.inj (show (halfLineMk (inward o t), m') = (halfLineMk 1, m) from h)
    have h := congrArg halfLineCoord e
    rw [halfLineCoord_mk_of_nonneg (inward_mem t.2).1, halfLineCoord_mk_of_nonneg zero_le_one] at h
    exact congrArg (L.bare.slice · m') (Subtype.ext (by
      rw [← inward_inward o t, h, ← h₁, inward_inward]
      rfl))
  · rintro rfl
    exact Prod.ext (congrArg halfLineMk h₁) rfl

end CutGraph.MarkedEnd

end FurtherTheorems.GraphHQFT

end
