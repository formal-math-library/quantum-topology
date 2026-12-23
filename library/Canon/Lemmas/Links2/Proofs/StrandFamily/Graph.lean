/-
The ribbon graph of a system of circles and arcs between places of coupons and two faces.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.OpenGraph
import Canon.Lemmas.Links3.Proofs.Skein.Strands

/-!
# Systems of circles and arcs as coloured ribbon graphs

The proofs about ribbon graphs record how circles and arcs run between the places of coupons and the
ends on two faces.  Such a system is a ribbon graph: the circles are its annuli, the arcs are its
other ribbons, and the legs of a coupon are the ends of the arcs at its places, in their order.

## Main definitions

* `Published2.Links.StrandFamily.strandGraph K`: the ribbon graph of the system `K`.
* `Published2.Links.StrandFamily.strandColouring K`: its colouring, for colours in a category with
  duals.

## Main results

* `Published2.Links.StrandFamily.isFree_strandGraph_iff`: the free bases are those at the faces.
* `Published2.Links.StrandFamily.arrow_strandColouring`: the coupons have the colours of their
  labels.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.StrandFamily

open Canon (TangleEnd CouponColour)
open Canon.Skein.RibbonLevel
open Published3.Links.StrandGraph (side sidePort stopBase strandColour)

section Graph

variable {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type w}
  (K : Strands V Coupon)

/-- The ribbon graph of a system of circles and arcs.  All ribbons are directed from their first to
their last parameter. -/
def strandGraph : RibbonGraphB where
  ribbons := K.numLoops + K.numEdges
  coupons := K.numCoupons
  dir _ := true
  annular r := (finSumFinEquiv.symm r).isLeft
  legs c top := List.ofFn fun j : Fin (side (K.label c) top).length =>
    stopBase K (.inl ⟨c, sidePort _ ⟨top, j⟩⟩)
  legs_nodup c top := List.nodup_ofFn.2 fun i j h => by
    have h1 := Sum.inl_injective (Published3.Links.StrandGraph.stopBase_injective h)
    have h2 := (sidePort _).injective (eq_of_heq (Sigma.mk.inj h1).2)
    exact eq_of_heq (Sigma.mk.inj h2).2
  legs_disjoint c top c' top' hne x hx hx' := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨j, h⟩ := List.mem_ofFn.1 hx'
    have h1 := Sum.inl_injective (Published3.Links.StrandGraph.stopBase_injective h)
    obtain rfl : c' = c := congrArg Sigma.fst h1
    have h2 := (sidePort _).injective (eq_of_heq (Sigma.mk.inj h1).2)
    exact hne (Prod.ext rfl (congrArg Sigma.fst h2).symm)
  annular_not_leg r e c top hr hx := by
    obtain ⟨i, h⟩ := List.mem_ofFn.1 hx
    have h1 := Published3.Links.StrandGraph.numLoops_le_stopBase (K := K)
      (.inl ⟨c, sidePort _ ⟨top, i⟩⟩)
    rw [h] at h1
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r
    rcases x with j | j
    · exact absurd j.2 (not_lt.2 h1)
    · simp at hr

variable {K}

/-- The base of an arc at a place of a coupon is a leg of the coupon. -/
theorem stopBase_mem_legs (c : Fin K.numCoupons) (x : Σ b, Fin (side (K.label c) b).length) :
    stopBase K (.inl ⟨c, sidePort _ x⟩) ∈ (strandGraph K).legs c x.1 :=
  List.mem_ofFn.2 ⟨x.2, rfl⟩

/-- **The free bases** are the ends of the arcs at the faces. -/
theorem isFree_strandGraph_iff (a : Stop K.label K.numBottom K.numTop) :
    (strandGraph K).IsFree (stopBase K a) ↔ a.isRight = true := by
  constructor
  · rintro ⟨-, h⟩
    rcases a with ⟨c, p⟩ | x
    · refine absurd ?_ (h c ((sidePort _).symm p).1)
      have h1 := stopBase_mem_legs c ((sidePort (K.label c)).symm p)
      rwa [Equiv.apply_symm_apply] at h1
    · rfl
  · intro ha
    refine ⟨?_, fun c top hx => ?_⟩
    · rcases Published3.Links.StrandGraph.stop_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [Published3.Links.StrandGraph.stopBase_head]
        exact congrArg Sum.isLeft (finSumFinEquiv.symm_apply_apply (.inr i))
      · rw [Published3.Links.StrandGraph.stopBase_tail]
        exact congrArg Sum.isLeft (finSumFinEquiv.symm_apply_apply (.inr i))
    · obtain ⟨j, h⟩ := List.mem_ofFn.1 hx
      rw [← Published3.Links.StrandGraph.stopBase_injective h] at ha
      simp at ha

end Graph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  (K : Strands V (CouponColour V))

/-- The ends of the arcs at a side of a coupon, with the colours and directions that the label of
the coupon lists there. -/
theorem side_eq (c : Fin K.numCoupons) (top : Bool) :
    side (K.label c) top = ((strandGraph K).legs c top).map fun b =>
      (strandColour K b.1, (strandGraph K).upward b !top) := by
  refine Eq.trans ?_ List.map_ofFn.symm
  refine (List.ofFn_get _).symm.trans (congrArg List.ofFn (funext fun j => ?_))
  have h : (side (K.label c) top).get j =
      stopEnd K.bottom K.top (.inl ⟨c, sidePort _ ⟨top, j⟩⟩) := by
    cases top <;> rfl
  refine h.trans (Prod.ext (Published3.Links.StrandGraph.stopEnd_fst _) ?_)
  have h2 := Published3.Links.StrandGraph.stopArrives_eq (K := K) (.inl ⟨c, sidePort _ ⟨top, j⟩⟩)
  show (stopEnd K.bottom K.top (.inl ⟨c, sidePort _ ⟨top, j⟩⟩)).2 =
    (((stopBase K (.inl ⟨c, sidePort _ ⟨top, j⟩⟩)).2 == true) == !top)
  rw [← h2]
  cases top
  · exact (by simp : ∀ x : Bool, x = ((x == true) == !false)) _
  · exact (by simp : ∀ x : Bool, x = (((!x) == true) == !true)) _

/-- The colours and labels of a system of circles and arcs as a labelling of its ribbon graph. -/
def strandLabelling : (strandGraph K).Labelling V (CouponColour V) where
  col := strandColour K
  lab := K.label
  bottom_eq c := side_eq K c false
  top_eq c := side_eq K c true

/-- The colouring of the ribbon graph of a system of circles and arcs. -/
def strandColouring : (strandGraph K).Colouring V :=
  RibbonGraph.labellingEquivColouring V _ (strandLabelling K)

/-- The ribbons have the colours of the circles and arcs. -/
theorem ribbon_strandColouring (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    (strandColouring K).ribbon (finSumFinEquiv e) = Sum.elim K.loopColour K.edgeColour e := by
  show strandColour K (finSumFinEquiv e) = _
  rcases e with i | i <;> simp [strandColour]

/-- The coupons have the colours of their labels. -/
theorem arrow_strandColouring (c : Fin K.numCoupons) :
    Arrow.mk ((strandColouring K).coupon c) = RibbonSkein.OtherBridge.labelArrow (K.label c) :=
  RibbonGraph.arrow_labellingEquivColouring (strandLabelling K) c

end Published2.Links.StrandFamily
