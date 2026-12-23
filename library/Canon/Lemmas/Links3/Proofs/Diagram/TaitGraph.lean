import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Other.Proofs.KnotPolynomial.TaitGraph
import Canon.Published3.LinkDiagram.TaitGraph
import Mathlib.Combinatorics.Graph.Maps

/-!
# Regions, checkerboard colourings and Tait graphs in the two codes of link diagrams

A planar code `Canon.UnorientedDiagram` is read as an official code by `Diagram.PD.ofUnoriented`.
The corners of its crossings are named in the same way in the two codes, and its regions, shadings,
positive edges and Tait graphs are the official ones.  A region of the other code is the set of its
corners; the sides of the circles without crossings are named as in the official code.

## Main definitions

In the namespace `Published3.Links.TaitGraph`:

* `corners`: the set of the corners of a region, or the side of a circle without crossings.
* `shadingEquiv`: the shadings are the official checkerboard colourings.

## Main results

* `corners_regionAt`, `injective_corners`: the regions agree.
* `isPositiveEdge_iff`: the positive edges agree.
* `taitGraph_eq_map`: the Tait graphs agree.
-/

namespace Published3.Links.TaitGraph

open Diagram Diagram.PD LinkDiagram

variable {D : Canon.UnorientedDiagram} (h : D.IsPlanar)

/-! ### Regions -/

/-- A corner lies in the face of another one exactly when the two are corners of one region. -/
theorem mem_face_iff (x y : Fin D.numCrossings × Fin 4) :
    y ∈ D.face x ↔ regionAt (ofUnoriented D h) x = regionAt (ofUnoriented D h) y := by
  set σ := (ofUnoriented D h).nextCorner
  have hσ : ∀ x, σ x = D.turn (D.edge x) := fun _ => rfl
  have hinj : Function.Injective fun y => D.turn (D.edge y) := σ.injective
  refine (Canon.mem_closureUnder_iff hinj Function.injective_id).trans
    (Iff.trans ⟨fun hxy => ?_, ?_⟩ regionAt_eq_iff.symm)
  · induction hxy with
    | rel a b h => exact h.elim (fun h => ⟨1, h⟩) fun h => h ▸ .refl σ a
    | refl a => exact .refl σ a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · intro hxy
    obtain ⟨k, -, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (f := σ) hxy
    clear hxy
    induction k with
    | zero => exact .refl _
    | succ k ih => exact .trans _ _ _ ih (.rel _ _ (Or.inl (by rw [pow_succ']; rfl)))

/-- Two corners lie in one face exactly when they lie in one region. -/
theorem face_eq_face_iff (x y : Fin D.numCrossings × Fin 4) :
    D.face x = D.face y ↔ regionAt (ofUnoriented D h) x = regionAt (ofUnoriented D h) y := by
  refine ⟨fun e => (mem_face_iff h x y).1 (e ▸ (mem_face_iff h y y).2 rfl), fun e => ?_⟩
  ext z
  rw [mem_face_iff h, mem_face_iff h, e]

/-- A region as the set of its corners in the other code, or as a side of a circle without
crossings. -/
def corners : Region (ofUnoriented D h) →
    Finset (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles × Bool :=
  Sum.map (Quotient.lift (fun x => D.face x) fun x y hxy =>
    (face_eq_face_iff h x y).2 (regionAt_eq_iff.2 hxy)) id

/-- **Regions agree**: the region of a corner in the other code is the set of the corners of its
region in the official sense. -/
theorem corners_regionAt (x : Fin D.numCrossings × Fin 4) :
    corners h (regionAt (ofUnoriented D h) x) = .inl (D.face x) :=
  rfl

/-- Different regions have different sets of corners, and so have different names. -/
theorem injective_corners : Function.Injective (corners h) :=
  Sum.map_injective.2 ⟨Quotient.ind fun x => Quotient.ind fun y hxy =>
    Sum.inl_injective ((face_eq_face_iff h x y).1 hxy), Function.injective_id⟩

/-! ### Checkerboard colourings -/

/-- A colouring of the corners is a checkerboard colouring exactly when it changes along the edges
and round the crossings. -/
theorem isCheckerboardColouring_iff (χ : Fin D.numCrossings × Fin 4 → Bool) :
    (ofUnoriented D h).IsCheckerboardColouring χ ↔
      (∀ x, χ (D.edge x) = !χ x) ∧ ∀ x, χ (D.turn x) = !χ x :=
  ⟨fun hχ => ⟨hχ.2, (ofUnoriented D h).checkerboard_rot hχ.1 hχ.2⟩,
    fun hχ => ⟨fun x => (hχ.2 _).trans ((congrArg not (hχ.1 x)).trans (Bool.not_not _)), hχ.1⟩⟩

/-- **Shadings agree**: the shadings of the code are its checkerboard colourings in the official
sense, the shaded corners being the black ones. -/
def shadingEquiv : D.Shading ≃
    {χ : (ofUnoriented D h).Dart → Bool // (ofUnoriented D h).IsCheckerboardColouring χ} where
  toFun s := ⟨s.shaded, (isCheckerboardColouring_iff h _).2 ⟨s.shaded_edge, s.shaded_turn⟩⟩
  invFun χ := ⟨χ.1, ((isCheckerboardColouring_iff h _).1 χ.2).1,
    ((isCheckerboardColouring_iff h _).1 χ.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The shaded corners are the black ones. -/
theorem shadingEquiv_apply (s : D.Shading) : (shadingEquiv h s).1 = s.shaded := rfl

/-- **Positive edges agree**: a crossing is a positive edge in the other code exactly when it is one
in the official sense. -/
theorem isPositiveEdge_iff (s : D.Shading) (c : Fin D.numCrossings) :
    s.IsPositiveEdge c ↔ IsPositiveEdge (ofUnoriented D h) (shadingEquiv h s).1 c := by
  have hsm : ∀ i : Fin 4, (ofUnoriented D h).smooth (fun _ => false) (c, i) =
      (c, (![1, 0, 3, 2] : Fin 4 → Fin 4) i) := fun i =>
    (congrFun (CodeSmoothing.smooth_ofUnoriented D h false) (c, i)).trans
      (congrArg (Prod.mk c) (if_neg (Finset.notMem_empty c)))
  have key : ∀ f : Fin 4 → Bool, (∀ i, f (i + 1) = !f i) →
      (f 0 = true ↔ ∀ i, f i = true → (![1, 0, 3, 2] : Fin 4 → Fin 4) i = i + 1) := by decide
  refine (key (fun i => s.shaded (c, i)) fun i => s.shaded_turn (c, i)).trans
    (forall₂_congr fun i _ => ?_)
  exact (Prod.mk_right_injective c).eq_iff.symm.trans (iff_of_eq (congrArg (· = _) (hsm i).symm))

/-! ### Tait graphs -/

/-- **Tait graphs agree**: the Tait graph of the other code is the official one, with every region
named by the set of its corners, or by the circle without crossings that it has as its boundary. -/
theorem taitGraph_eq_map (s : D.Shading) :
    D.taitGraph s = (taitGraph (ofUnoriented D h) (shadingEquiv h s).2).map
      fun r => Sum.map id Prod.fst (corners h r) := by
  refine Graph.ext (Set.ext fun v => ?_) fun c u v => ?_
  · constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨regionAt _ x, .inl ⟨x, hx, rfl⟩, rfl⟩
      · exact ⟨loopSide _ j true, .inr ⟨j, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨x, hx, rfl⟩ | ⟨j, rfl⟩, rfl⟩
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr ⟨j, rfl⟩
  · constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨_, _, ⟨i, hi, rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨i, hi, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨i, hi, rfl, rfl⟩

end Published3.Links.TaitGraph
