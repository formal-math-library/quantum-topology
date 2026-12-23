/-
The crossings of a layered triangle at which other links of its shadow are switched.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Passage.Drawings
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Agree

/-!
# Switching a layered triangle

A link with the shadow of a layered triangle and other ranks of its arcs is drawn by the drawing of
the layered link switched at the places of the pairs whose ranks are reversed.  The crossings
inside are then positive exactly at the other places.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.IsReversedPair`, `reversedPlaces`: the pairs and their places.
* `FurtherProofs.LasagnaBraid.draws_reversedPlaces`: the drawing of the other link.
* `FurtherProofs.LasagnaBraid.crossingSign_reversedPlaces`: its signs inside.
-/

noncomputable section

open Set GlFoam FoamCat
open Diagram (SameParam PlaneDiagram vertProj)
open FloerLinks FloerLinks.MovePlacement FloerLinks.ThirdMove FloerLinks.MoveStep
open FloerLinks.Picture (toPlane)
open Knot (Link)
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {D : Fin 2 → PlaneDiagram n}
  {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}

/-- The ranks order the two arcs other than `z` against their numbering, in which the lesser is
the higher. -/
def IsReversedPair (rk : Fin 3 → ℕ) (z : Fin 3) : Prop :=
  ¬(rk (z + 2) < rk (z + 1) ↔ z + 1 < z + 2)

/-- The places inside at which the pair of a standard side is reversed. -/
def reversedPlaces (F : DrawnDiagram) (m : ℕ) (rk : Fin 3 → ℕ) (j : Bool) :
    Finset (Fin F.numCrossings) :=
  open scoped Classical in
  Finset.univ.filter fun k => ∃ v : Fin 3, (k : ℕ) = m + v ∧ IsReversedPair rk (sidePair j v)

/-- If an arc is first or last in the numbering and in the ranks, the two pairs with it are both
reversed or both not. -/
theorem isReversedPair_iff_of_extreme {rk : Fin 3 → ℕ} {z : Fin 3} (hz : z ≠ 1)
    (hext : (∀ v, v ≠ z → rk v < rk z) ∨ ∀ v, v ≠ z → rk z < rk v) {u u' : Fin 3} (hu : u ≠ z)
    (hu' : u' ≠ z) : IsReversedPair rk u ↔ IsReversedPair rk u' := by
  rcases hext with h | h <;> fin_cases z <;> first | exact absurd rfl hz | skip
  all_goals
    fin_cases u <;> fin_cases u' <;> first | exact absurd rfl hu | exact absurd rfl hu' | skip
  all_goals
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [IsReversedPair] at * <;> omega

/-- The reversed places are inside. -/
theorem le_of_mem_reversedPlaces {F : DrawnDiagram} {m : ℕ} {rk : Fin 3 → ℕ} {j : Bool}
    {k : Fin F.numCrossings} (hk : k ∈ reversedPlaces F m rk j) : m ≤ (k : ℕ) := by
  simp only [reversedPlaces, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨v, hv, -⟩ := hk
  omega

variable {A : OrientedAffine} {j : Bool} {F : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- A diagram that is a standard side inside has three crossings there. -/
theorem numCrossings_of_sameInside (h : SameInside (A.diagram (side j)) F U 0 m) :
    F.numCrossings = m + 3 := by
  have h₁ := h.2.1
  have h₂ : (A.diagram (side j)).numCrossings = 3 := by cases j <;> rfl
  omega

/-- The crossings of such a diagram inside are positive. -/
theorem crossingSign_of_sameInside (h : SameInside (A.diagram (side j)) F U 0 m)
    {k : Fin F.numCrossings} (hk : m ≤ (k : ℕ)) : F.crossingSign k = 1 := by
  have hlt := k.isLt
  have hn : (A.diagram (side j)).numCrossings = 3 := by cases j <;> rfl
  have hkl : (k : ℕ) - m < (A.diagram (side j)).numCrossings := by
    have := numCrossings_of_sameInside h
    omega
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h.2.2 ⟨k - m, hkl⟩ k (Nat.zero_le _)
    (by show (k : ℕ) - m + m = k + 0; omega)
  refine if_pos ?_
  have := (A.isPositive_diagram (side j) ⟨k - m, hkl⟩).2 (isPositive_side j _)
  unfold DrawnDiagram.IsPositive at this ⊢
  rwa [a₁, a₂, a₃, a₄] at this

/-- The signs inside after switching at the reversed places. -/
theorem crossingSign_reversedPlaces (h : SameInside (A.diagram (side j)) F U 0 m)
    (rk : Fin 3 → ℕ) {k : Fin F.numCrossings} {v : Fin 3} (hk : (k : ℕ) = m + v)
    [Decidable (IsReversedPair rk (sidePair j v))] :
    (switchAt F (reversedPlaces F m rk j)).crossingSign k =
      if IsReversedPair rk (sidePair j v) then -1 else 1 := by
  rw [crossingSign_switchAt, crossingSign_of_sameInside h (k := k) (by omega)]
  refine if_congr ?_ rfl rfl
  simp only [reversedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hr => ⟨v, hk, hr⟩⟩
  rintro ⟨v', hv', hr⟩
  obtain rfl : v = v' := Fin.ext (by omega)
  exact hr

/-- **The link with other ranks is drawn by the switched drawing.** -/
theorem draws_reversedPlaces (h : IsShadowTriangle D c r I lo hi pt) (e : Fin 2)
    {L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hL : Draws F L χ) (hfit : FitsDisc F U m) (hin : SameInside (A.diagram (side j)) F U 0 m)
    (himg : χ '' U = roundDisc (toPlane c) r)
    (hplace : ∀ (k : Fin F.numCrossings) (v : Fin 3), (k : ℕ) = m + v → ∀ p,
      Placement.IsCrossPoint F k p → χ p = toPlane (pairPoint D I pt e (sidePair j v)))
    (hproj : ∀ i s, planeProj (L i s) = toPlane (D e i s))
    (hshadow : ∀ i s, planeProj (K i s) = planeProj (L i s))
    (hkeep : ∀ i s, D e i s ∉ Metric.ball c r → L i s = K i s)
    (hlay : ∀ v w, v < w → L (I w) (pt e w v) 2 < L (I v) (pt e v w) 2)
    {rk : Fin 3 → ℕ} (hrk : Function.Injective rk)
    (hK : ∀ v w, v ≠ w → rk w < rk v → K (I w) (pt e w v) 2 < K (I v) (pt e v w) 2) :
    Draws (switchAt F (reversedPlaces F m rk j)) K χ := by
  refine draws_switchAt hL hshadow fun k p i s i' t hp hi hi' hlt => ?_
  have heq : D e i s = D e i' t := Picture.toPlane_injective (by rw [← hproj, ← hproj, hi, hi'])
  simp only [reversedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk : (k : ℕ) < m
  · have hout : D e i s ∉ Metric.ball c r := fun hb => by
      have hint : p ∈ interior U := by
        have := (toPlane_mem_roundDisc h.pos).2.2 (Metric.mem_ball.1 hb)
        rw [← hproj, hi, ← himg, ← χ.image_interior] at this
        exact χ.injective.mem_set_image.1 this
      refine Set.eq_empty_iff_forall_notMem.1 (hfit.2.2.1 k hk) _ ⟨?_, hint⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp [corners]))
        (subset_convexHull ℝ _ (by simp [corners])) hp.1
    rw [hkeep i s hout, hkeep i' t (heq ▸ hout)] at hlt
    exact iff_of_false hlt.not_gt fun ⟨v, hv, _⟩ => by omega
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, (k : ℕ) = m + v :=
    ⟨⟨k - m, by have := numCrossings_of_sameInside hin; omega⟩, by simp; omega⟩
  set z := sidePair j v
  have hpz : D e i s = pairPoint D I pt e z :=
    Picture.toPlane_injective (by rw [← hproj, hi, hplace k v hv p hp])
  have hne : ¬ SameParam i i' s t := fun hs =>
    hlt.ne (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (apply_eq_of_apply_eq L hs))
  have hvz : z + 1 ≠ z + 2 := (add_right_injective z).ne (by decide)
  obtain ⟨v', w', hvw, es, et⟩ := h.exists_pair
    (hpz ▸ Metric.ball_subset_closedBall (h.inside e _ _ hvz)) heq hne
  rw [apply_eq_of_apply_eq L es, apply_eq_of_apply_eq L et] at hlt
  rw [apply_eq_of_apply_eq K es, apply_eq_of_apply_eq K et]
  have hidx : w' < v' := (lt_or_gt_of_ne hvw).resolve_left fun hh =>
    (hlay v' w' hh).not_gt hlt
  have hKiff : K (I w') (pt e w' v') 2 < K (I v') (pt e v' w') 2 ↔ rk w' < rk v' :=
    ⟨fun hh => (lt_or_gt_of_ne (hrk.ne hvw.symm)).resolve_right fun hh' =>
      (hK w' v' hvw.symm hh').not_gt hh, hK v' w' hvw⟩
  rw [hKiff]
  refine Iff.trans ?_ (show IsReversedPair rk z ↔ _ from
    ⟨fun hr => ⟨v, hv, hr⟩, fun ⟨v₁, hv₁, hr⟩ => by
      obtain rfl : v = v₁ := Fin.ext (by omega)
      exact hr⟩)
  have hpair : v' = z + 1 ∧ w' = z + 2 ∨ v' = z + 2 ∧ w' = z + 1 :=
    h.eq_of_apply_eq hvw hvz (((D e).apply_eq_of_sameParam es).symm.trans hpz)
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [IsReversedPair, hidx.not_gt]
  · have := hrk.ne hvz
    simp only [IsReversedPair, hidx, iff_true, not_lt]
    omega

end FurtherProofs.LasagnaBraid

end
