/-
Strands, places and colours of an embedded ribbon graph with free ends.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Combinatorics
import Canon.Bridge.Proofs.Skein.Ribbon.Combinatorics
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Labelling
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces

/-!
# Embedded ribbon graphs and abstract ribbon graphs

The strands of an embedded ribbon graph with free ends in a manifold (`Canon.EmbeddedRibbonGraph`)
are the ribbons of an abstract ribbon graph (`Canon.EmbeddedRibbonGraph.openGraph`), whose coupons
have the ends at their places as legs. This file colours the abstract graph, and says where strands
meet each other and the coupons.

## Main definitions

* `Published2.Links.RibbonGraph.openLabelling`: the colours and labels of the graph.

## Main results

* `Published2.Links.RibbonGraph.exists_sortedLT_forall₂`: the ends along a side of a coupon.
* `Published2.Links.RibbonGraph.exists_end_of_curve_eq_coupon`: strands meet coupons in ends.
* `Published2.Links.RibbonGraph.eq_of_curve_eq`: strands are disjoint and embedded.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour EmbeddedRibbonGraph)
open RibbonGraphB (level unitSquare)
open RibbonSkein.OtherBridge (labelArrow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Combinatorics

variable {κ : Type u} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v}
  (G : EmbeddedRibbonGraph κ Coupon I M)

/-- The ends along one side of a coupon, at increasing places inside it. -/
theorem exists_sortedLT_forall₂ {c : Fin G.numCoupons} {top : Bool}
    {P : Fin (G.numLoops + G.numEdges) × Bool → ℝ → Prop}
    (h : ∀ p : (G.label c).Port, p.isRight = top →
      P (G.portBase ⟨c, p⟩) ((G.label c).portPoint p).1) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ P (G.portBases c top) xs := by
  have key : ∀ (n : ℕ) (g : Fin n → (G.label c).Port), (∀ j, (g j).isRight = top) →
      (∀ j : Fin n, ((G.label c).portPoint (g j)).1 = ((j : ℕ) + 1 : ℝ) / (n + 1)) →
      ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
        List.Forall₂ P (List.ofFn fun j => G.portBase ⟨c, g j⟩) xs := by
    intro n g hg hx
    refine ⟨List.ofFn fun j => ((G.label c).portPoint (g j)).1, ?_, ?_, ?_⟩
    · refine List.sortedLT_ofFn_iff.2 fun i j hij => ?_
      simp only [hx]
      gcongr
      exact hij
    · intro x hxm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hxm
      rw [hx]
      have hj : ((j : ℕ) + 1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 hj⟩
    · refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact h _ (hg _)
  cases top
  · exact key _ Sum.inl (fun _ => rfl) fun _ => rfl
  · exact key _ Sum.inr (fun _ => rfl) fun _ => rfl

/-- A place of a coupon is a point of its square on the side of the place. -/
theorem portPoint_mem_side {l : Canon.CouponLabel κ Coupon} (p : l.Port) :
    l.portPoint p ∈ unitSquare ∧ (l.portPoint p).2 = level p.isRight := by
  refine ⟨RibbonSkein.OtherBridge.unitSquare_eq ▸ l.portPoint_mem p, ?_⟩
  rcases p with j | j <;> simp [Canon.CouponLabel.portPoint, level]

/-- The core of a strand meets a coupon only by an end of an arc at its place. -/
theorem exists_end_of_curve_eq_coupon {e : G.Strand} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {c : Fin G.numCoupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare) (h : G.curve e s = G.coupon c q) :
    ∃ (i : Fin G.numEdges) (k : Fin 2) (p : (G.label c).Port),
      e = Sum.inr i ∧ s = ((k : ℕ) : ℝ) ∧ G.endpoint (i, k) = Sum.inl ⟨c, p⟩ ∧
        q = (G.label c).portPoint p := by
  have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 := RibbonSkein.OtherBridge.unitSquare_eq ▸ hq
  rcases e with i | i
  · exact absurd ⟨q, hq', h.symm⟩ (G.loop_notMem_coupon i s c)
  obtain ⟨k, rfl⟩ : ∃ k : Fin 2, s = ((k : ℕ) : ℝ) := by
    by_contra! hne
    have h0 : s ≠ 0 := by simpa using hne 0
    have h1 : s ≠ 1 := by simpa using hne 1
    exact G.edge_notMem_coupon i s
      ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩ c ⟨q, hq', h.symm⟩
  cases hx : G.endpoint (i, k) with
  | inr j => exact absurd ⟨q, hq', h.symm⟩ (G.end_notMem_coupon i k _ hx c)
  | inl x =>
    obtain ⟨c', p⟩ := x
    obtain ⟨-, -, hproj, -⟩ := G.attached i k c' p hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@G.injOn_coupon (c, q) hq'
      (c', (G.label c').portPoint p) ((G.label c').portPoint_mem p) (h.symm.trans hproj))
    exact ⟨i, k, p, rfl, rfl, hx, rfl⟩

/-- Strands are disjoint and embedded, except that closed ones return after the time one. -/
theorem eq_of_curve_eq {e e' : G.Strand} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : G.curve e s = G.curve e' s') :
    e = e' ∧ (s = s' ∨ e.isLeft = true ∧ |s - s'| = 1) := by
  rcases e with i | i <;> rcases e' with j | j
  · obtain ⟨rfl, k, hk⟩ := G.isFramedLinkBand.injective i j s s' h
    refine ⟨rfl, ?_⟩
    have h1 : (k : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
    have h2 : (-1 : ℝ) ≤ k := by linarith [hs.2, hs'.1]
    have h1' : k ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ k := by exact_mod_cast h2
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    · exact .inl (by simp [hk])
    all_goals exact .inr ⟨rfl, by simp [hk]⟩
  · exact absurd h (G.loop_ne_edge i j s s' hs')
  · exact absurd h.symm (G.loop_ne_edge j i s' s hs)
  · have h1 := @G.injOn_edge (i, s) hs (j, s') hs' h
    simp only [Prod.mk.injEq] at h1
    exact ⟨congrArg Sum.inr h1.1, .inl h1.2⟩

end Combinatorics

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The colours and labels of a graph as a labelling of its abstract ribbon graph. -/
def openLabelling (G : EmbeddedRibbonGraph V (CouponColour V) I M) :
    G.openGraph.Labelling V (CouponColour V) where
  col ρ := G.strandColour (G.ribbonEquiv.symm ρ)
  lab := G.label
  bottom_eq c := ((G.map_portBases id c false).trans (List.map_id _)).symm
  top_eq c := ((G.map_portBases id c true).trans (List.map_id _)).symm

/-- The colour of a coupon under the colouring of a labelling is that of its label. -/
theorem arrow_labellingEquivColouring {Γ : RibbonGraphB} (Λ : Γ.Labelling V (CouponColour V))
    (c : Fin Γ.coupons) :
    Arrow.mk ((labellingEquivColouring V Γ Λ).coupon c) = labelArrow (Λ.lab c) :=
  RibbonSkein.OtherBridge.arrow_mk_eqToHom_comp _ _ _

end Published2.Links.RibbonGraph

end
