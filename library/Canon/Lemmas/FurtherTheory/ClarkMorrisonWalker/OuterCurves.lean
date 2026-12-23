/-
The curves outside the hole of an interaction that bound the regions of its surface.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActConnects
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.OutsideEntries

/-!
# The boundary curves outside the hole of an interaction

Outside the hole of an interaction the surface between two states is a product, so its regions are
bounded by two copies of the curves that run along the arcs there and along the arcs of the
crossings smoothed along the directions.  They stop at the other crossings, and go through the hole
where a given involution of its ends says so.

## Main definitions and results

* `FurtherTheory.OuterPoint`, `FurtherTheory.outerArc`, `FurtherTheory.outerSeam`: the marked points
  outside the hole and the two involutions that make the curves.
* `FurtherTheory.OuterCurve`: the curves, where points are joined by a relation such as
  `FurtherTheory.OuterStep`.
* `FurtherTheory.exists_outerCurve`: the points of the composite diagram lie on these curves.
* `FurtherTheory.exists_outerPlace`: a point of the composite diagram is on such a curve, or it is a
  dart in the hole.
-/

noncomputable section

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD _root_.ClarkMorrisonWalker Function
  OutsideEntries
  Sum

section Composite

variable {d : ℕ} {ss : Fin d → List Bool} {D : OrientedPlanarArcCode (Fin d) ss []}
  {P : ∀ i, OrientedTangleDiagram (ss i)} {m : ℕ} {J : D.PieceRegion P → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop P)) ≃ D.SeamLoop P} {hJ : D.IsRegionGluing P J}

/-- A function of the marked points that is constant on strands, with values on the closed curves of
the pieces, gives a function of the points of the composite diagram. -/
theorem exists_apply_eq_of_isAtPlace {β : Type*} (g : PiecePoint P → β)
    (hga : ∀ z, g (substArc D.toPlanarArcCode.toArcDiagram (fun i => (P i).arcs) z) = g z)
    (hgs : ∀ z, g (substSeam z) = g z)
    (ℓ : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ (Σ i, Fin (P i).arcs.loops) → β) :
    ∃ G : CodePoint (D.composite P J ν hJ).toCode → β,
      (∀ u w, IsAtPlace D P J ν hJ u w → G u = g w) ∧
        ∀ x, G (inr ((D.loopKind P ν).symm (inl x))) = ℓ x := by
  have hg : ∀ {z w}, (pieceSetoid D P).r z w → g z = g w := apply_eq_of_curveSetoid _ _ g hga hgs
  refine ⟨Sum.elim (fun y => g (dartPoint (fun i => (P i).toTangleDiagram) y)) fun n =>
    Sum.elim ℓ (fun δ => Quotient.lift g (fun _ _ h => hg h) δ.1) (D.loopKind P ν n), ?_, ?_⟩
  · rintro (y | n) w h
    · exact (hg h).symm
    · obtain ⟨δ, hδ, hw⟩ := h
      show Sum.elim ℓ _ (D.loopKind P ν n) = _
      rw [hδ]
      show Quotient.lift g _ δ.1 = _
      rw [← hw]
      rfl
  · intro x
    show Sum.elim ℓ _ (D.loopKind P ν ((D.loopKind P ν).symm (inl x))) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- The ends of an arc of the composite are at one place. -/
theorem isAtPlace_edge (y : (D.composite P J ν hJ).toCode.1.Dart) :
    IsAtPlace D P J ν hJ (inl ((D.composite P J ν hJ).toCode.1.edge y))
      (dartPoint (fun i => (P i).toTangleDiagram) y) := by
  show (pieceSetoid D P).r _ (dartPoint _ _)
  rw [dartPoint_edge]
  exact curveSetoid_through _ _ rfl

end Composite

section Outer

variable {d : ℕ} (s₀ : List Bool) {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  (K : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The marked points outside the hole `0`: those of the planar arc diagram and those of the
diagrams in the other holes. -/
abbrev OuterPoint : Type :=
  ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) ([] : List Bool).length ⊕
    Σ j : Fin d, ArcEnd (Fin (T j).numCrossings) (fun _ => 4) (ss j).length

variable {s₀ T}

/-- A marked point outside the hole among all marked points, the diagram `K` being in the hole. -/
def outerPlace : OuterPoint s₀ T → PiecePoint (withActive K T)
  | inl z => inl z
  | inr ⟨j, x⟩ => inr ⟨j.succ, x⟩

/-- The other end of an arc outside the hole. -/
def outerArc : OuterPoint s₀ T → OuterPoint s₀ T
  | inl z => inl (D.toPlanarArcCode.toArcDiagram.pair z)
  | inr ⟨j, x⟩ => inr ⟨j, (T j).arcs.pair x⟩

/-- From an arc outside the hole to the next one along a curve that bounds a region: across the
boundary of a hole, along an arc of a crossing smoothed along the directions, or through the hole
`0`, as `τ` says.  A curve stops at a crossing smoothed against the directions. -/
def outerSeam (τ : Fin s₀.length → Fin s₀.length) (b : (Σ j, Fin (T j).numCrossings) → Bool) :
    OuterPoint s₀ T → OuterPoint s₀ T
  | inl (inl q) => inl (inl q)
  | inl (inr ⟨j, p⟩) => Fin.cases (motive := fun j =>
      Fin (withActiveString s₀ ss j).length → OuterPoint s₀ T)
      (fun q => inl (inr ⟨0, τ q⟩)) (fun j p => inr ⟨j, inl p⟩) j p
  | inr ⟨j, inl p⟩ => inl (inr ⟨j.succ, p⟩)
  | inr ⟨j, inr ⟨c, p⟩⟩ => inr ⟨j, inr ⟨c, if b ⟨j, c⟩ = orientedAt (T j) c then
      (crossingSmoothing ((T j).oddOver c) (b ⟨j, c⟩)).pair p else p⟩⟩

theorem outerPlace_outerArc (x : OuterPoint s₀ T) :
    outerPlace K (outerArc D x) =
      substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive K T i).arcs)
        (outerPlace K x) := by
  rcases x with z | ⟨j, x⟩ <;> rfl

theorem outerArc_involutive : Involutive (outerArc (T := T) D) := by
  rintro (z | ⟨j, x⟩)
  · exact congrArg inl (ArcDiagram.pair_pair _ z)
  · exact congrArg (fun x => (inr ⟨j, x⟩ : OuterPoint s₀ T)) ((T j).arcs.pair_pair x)

theorem outerSeam_involutive {τ : Fin s₀.length → Fin s₀.length} (hτ : Involutive τ)
    (b : (Σ j, Fin (T j).numCrossings) → Bool) : Involutive (outerSeam (T := T) τ b) := by
  rintro ((q | ⟨j, p⟩) | ⟨j, (p | ⟨c, p⟩)⟩)
  · rfl
  · cases j using Fin.cases
    · exact congrArg (fun q => (inl (inr ⟨0, q⟩) : OuterPoint s₀ T)) (hτ p)
    · rfl
  · rfl
  · refine congrArg (fun p => (inr ⟨j, inr ⟨c, p⟩⟩ : OuterPoint s₀ T)) ?_
    split_ifs
    · exact Smoothing.pair_pair _ p
    · rfl

/-- From a point outside the hole to the next points on its curve. -/
abbrev OuterStep (τ : Fin s₀.length → Fin s₀.length) (b : (Σ j, Fin (T j).numCrossings) → Bool)
    (u v : OuterPoint s₀ T) : Prop :=
  outerArc D u = v ∨ outerSeam τ b u = v

variable (r : OuterPoint s₀ T → OuterPoint s₀ T → Prop) (n : ℕ)

/-- The classes of points outside the hole, the curves without crossings there, and `n` more. -/
abbrev OuterCurve : Type :=
  Quot r ⊕ ((Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ j, Fin (T j).arcs.loops) ⊕ Fin n)

variable {D K r n} {τ : Fin s₀.length → Fin s₀.length}
  {b : (Σ j, Fin (T j).numCrossings) → Bool}

/-- The curve through a point outside the hole. -/
def outsideCurve : (Σ j, Fin (T j).numCrossings × ZMod 4) ⊕
    (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ j, Fin (T j).arcs.loops) → OuterCurve D r n
  | inl y => inl (Quot.mk _ (inr ⟨y.1, inr ⟨y.2.1, y.2.2⟩⟩))
  | inr l => inr (inl l)

/-- The curve named by an end of the hole or by one of the further curves. -/
def holeCurve : Fin s₀.length ⊕ Fin n → OuterCurve D r n :=
  Sum.map (fun q => Quot.mk _ (inl (inr ⟨0, q⟩))) inr

/-- The curve outside the hole at a marked point, the diagram in the hole being read by `f`. -/
def pieceCurve (f : ArcEnd (Fin K.numCrossings) (fun _ => 4) s₀.length → Fin s₀.length ⊕ Fin n) :
    PiecePoint (withActive K T) → OuterCurve D r n
  | inl z => inl (Quot.mk _ (inl z))
  | inr ⟨j, x⟩ => Fin.cases (motive := fun j => ArcEnd (Fin (withActive K T j).numCrossings)
      (fun _ => 4) (withActiveString s₀ ss j).length → OuterCurve D r n)
      (fun x => holeCurve (f x)) (fun j x => inl (Quot.mk _ (inr ⟨j, x⟩))) j x

theorem exists_outerCurve (hr : ∀ u v, OuterStep D τ b u v → r u v)
    {f : ArcEnd (Fin K.numCrossings) (fun _ => 4) s₀.length → Fin s₀.length ⊕ Fin n}
    (hf : ∀ x, f (K.arcs.pair x) = f x)
    (hq : ∀ q, f (inl q) = inl q ∨ f (inl q) = inl (τ q)) (h0 : K.arcs.loops = 0) {m : ℕ}
    (J : D.PieceRegion (withActive K T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive K T))) ≃ D.SeamLoop (withActive K T))
    (hJ : D.IsRegionGluing (withActive K T) J) :
    ∃ G : CodePoint (D.composite (withActive K T) J ν hJ).toCode → OuterCurve D r n,
      (∀ u w, IsAtPlace D (withActive K T) J ν hJ u w → G u = pieceCurve f w) ∧
        ∀ x, G (outsidePoint D T J ν hJ x) = outsideCurve x := by
  have sound : ∀ {u v}, OuterStep D τ b u v → Quot.mk r v = Quot.mk r u := fun h =>
    (Quot.sound (hr _ _ h)).symm
  have hgs : ∀ z, pieceCurve (D := D) (T := T) (r := r) f (substSeam z) = pieceCurve f z := by
    have key : ∀ q : Fin s₀.length, pieceCurve (D := D) (T := T) (r := r) f
        (inr ⟨0, inl q⟩ : PiecePoint (withActive K T)) =
          pieceCurve f (inl (inr ⟨0, q⟩) : PiecePoint (withActive K T)) := fun q => by
      show holeCurve (f (inl q)) = _
      rcases hq q with h | h
      · rw [h]; rfl
      · rw [h]
        exact congrArg inl (sound (.inr rfl))
    rintro ((q | ⟨j, p⟩) | ⟨j, (p | ⟨c, p⟩)⟩)
    · rfl
    · cases j using Fin.cases
      · exact key p
      · exact congrArg inl (sound (.inr rfl))
    · cases j using Fin.cases
      · exact (key p).symm
      · exact congrArg inl (sound (.inr rfl))
    · rfl
  have hga : ∀ z, pieceCurve (D := D) (T := T) (r := r) f
      (substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive K T i).arcs) z) =
      pieceCurve f z := by
    rintro (z | ⟨j, x⟩)
    · exact congrArg inl (sound (.inl rfl))
    · cases j using Fin.cases
      · exact congrArg holeCurve (hf x)
      · exact congrArg inl (sound (.inl rfl))
  obtain ⟨G, h1, h2⟩ := exists_apply_eq_of_isAtPlace (J := J) (ν := ν) (hJ := hJ) _ hga hgs
    (Sum.elim (fun l => inr (inl (inl l))) fun y => Fin.cases (motive := fun j =>
      Fin (withActive K T j).arcs.loops → OuterCurve D r n)
      (fun l => (Fin.cast h0 l).elim0) (fun j l => inr (inl (inr ⟨j, l⟩))) y.1 y.2)
  refine ⟨G, h1, ?_⟩
  rintro (⟨j, c, p⟩ | l | y)
  · refine (h1 _ (inr ⟨j.succ, inr ⟨c, p⟩⟩) ?_)
    exact (dartPoint_piece (P := withActive K T) j.succ c p).symm ▸ (pieceSetoid D _).refl _
  · exact h2 (inl l)
  · exact h2 (inr ⟨y.1.succ, y.2⟩)

end Outer

section Step

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {K : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive K T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive K T))) ≃ D.SeamLoop (withActive K T)}
  {hJ : D.IsRegionGluing (withActive K T) J}
  {a : Fin (D.composite (withActive K T) J ν hJ).numCrossings → Bool}

/-- The smoothing of a crossing outside the hole. -/
theorem smooth_outsideCrossing (y : Σ j, Fin (T j).numCrossings) (p : ZMod 4) :
    (D.composite (withActive K T) J ν hJ).toCode.1.smooth a ((holeCrossing K T).symm (inr y), p) =
      ((holeCrossing K T).symm (inr y), (crossingSmoothing ((T y.1).oddOver y.2)
        (a ((holeCrossing K T).symm (inr y)))).pair p) := by
  rw [← oddOver_outsideCrossing (D := D) (J := J) (ν := ν) (hJ := hJ) (L := K) y]
  exact (apply_ite (Prod.mk _) _ _ _).symm

/-- The crossings outside the hole that are smoothed against the directions. -/
theorem isDisorientedAt_outsideCrossing (y : Σ j, Fin (T j).numCrossings) :
    (D.composite (withActive K T) J ν hJ).toCode.1.IsDisorientedAt
        (D.composite (withActive K T) J ν hJ).toCode.2 a ((holeCrossing K T).symm (inr y)) ↔
      a ((holeCrossing K T).symm (inr y)) ≠ orientedAt (T y.1) y.2 := by
  rw [← orientedState_outsideCrossing (D := D) (J := J) (ν := ν) (hJ := hJ) (L := K) y]
  rfl

/-- The curves are kept by the arcs of the crossings smoothed along the directions. -/
theorem apply_markStop {r : OuterPoint s₀ T → OuterPoint s₀ T → Prop}
    {τ : Fin s₀.length → Fin s₀.length} {b : (Σ j, Fin (T j).numCrossings) → Bool}
    (hr : ∀ u v, OuterStep D τ b u v → r u v) {n : ℕ}
    {f : ArcEnd (Fin K.numCrossings) (fun _ => 4) s₀.length → Fin s₀.length ⊕ Fin n}
    (hf : ∀ c p, ¬IsDisorientedIn K (holeState K T a) c →
      f (inr ⟨c, (crossingSmoothing (K.oddOver c) (holeState K T a c)).pair p⟩) = f (inr ⟨c, p⟩))
    (hb : ∀ y, a ((holeCrossing K T).symm (inr y)) = b y)
    {G : CodePoint (D.composite (withActive K T) J ν hJ).toCode → OuterCurve D r n}
    (h1 : ∀ c p, G (inl ((holeCrossing K T).symm (inl c), p)) = holeCurve (f (inr ⟨c, p⟩)))
    (h2 : ∀ x, G (outsidePoint D T J ν hJ x) = outsideCurve x) (y) :
    G (inl ((D.composite (withActive K T) J ν hJ).toCode.1.markStop
      (D.composite (withActive K T) J ν hJ).toCode.2 a y)) = G (inl y) := by
  obtain ⟨k, p⟩ := y
  obtain ⟨x, rfl⟩ := (holeCrossing K T).symm.surjective k
  by_cases hd : (D.composite (withActive K T) J ν hJ).toCode.1.IsDisorientedAt
      (D.composite (withActive K T) J ν hJ).toCode.2 a ((holeCrossing K T).symm x)
  · exact congrArg (fun d => G (inl d)) (if_pos hd)
  refine (congrArg (fun d => G (inl d)) (if_neg hd)).trans ?_
  rcases x with c | y
  · refine (congrArg (fun d => G (inl d)) (smooth_holeCrossing c p)).trans ((h1 _ _).trans ?_)
    exact (congrArg holeCurve (hf c p fun h =>
      hd ((isDisorientedAt_holeCrossing D T J ν hJ c).2 h))).trans (h1 _ _).symm
  · refine (congrArg (fun d => G (inl d)) (smooth_outsideCrossing y p)).trans
      ((h2 (inl ⟨y.1, y.2, _⟩)).trans (Eq.trans ?_ (h2 (inl ⟨y.1, y.2, p⟩)).symm))
    refine congrArg inl (Quot.sound (hr _ _ (.inr ?_))).symm
    have ho : b y = orientedAt (T y.1) y.2 :=
      (hb y).symm.trans (not_not.1 fun h => hd ((isDisorientedAt_outsideCrossing y).2 h))
    exact congrArg (fun q => (inr ⟨y.1, inr ⟨y.2, q⟩⟩ : OuterPoint s₀ T)) ((if_pos ho).trans
      (congrArg (fun v => (crossingSmoothing ((T y.1).oddOver y.2) v).pair p) (hb y).symm))

variable {β : Type*} {f : CodePoint (D.composite (withActive K T) J ν hJ).toCode → β}
  (he : ∀ y, f (inl ((D.composite (withActive K T) J ν hJ).toCode.1.edge y)) = f (inl y))

include he

/-- The value at a dart outside the hole. -/
theorem placeValue_outsideDart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    placeValue f (outerPlace K (inr ⟨j, inr ⟨c, p⟩⟩)) =
      f (inl ((holeCrossing K T).symm (inr ⟨j, c⟩), p)) := by
  refine placeValue_eq he (u := inl _) ?_
  show (pieceSetoid D (withActive K T)).r (inr ⟨j.succ, inr ⟨c, p⟩⟩) _
  exact (dartPoint_piece (P := withActive K T) j.succ c p).symm ▸ (pieceSetoid D _).refl _

/-- The arcs outside the hole keep the value. -/
theorem placeValue_outerArc (x : OuterPoint s₀ T) :
    placeValue f (outerPlace K (outerArc D x)) = placeValue f (outerPlace K x) := by
  rw [outerPlace_outerArc]
  exact placeValue_congr he (curveSetoid_arc _ _ _)

/-- The value at a marked point on the boundary of the hole. -/
theorem placeValue_holeEnd (q : Fin s₀.length) :
    placeValue f (outerPlace K (inl (inr ⟨0, q⟩) : OuterPoint s₀ T)) =
      placeValue f (inr ⟨0, inl q⟩) :=
  placeValue_congr he (curveSetoid_seam _ _ (inr ⟨0, inl q⟩ : PiecePoint (withActive K T)))

/-- The curves outside the hole keep the value, if the curves in the hole do. -/
theorem placeValue_outerSeam
    (hs : ∀ y, f (inl ((D.composite (withActive K T) J ν hJ).toCode.1.markStop
      (D.composite (withActive K T) J ν hJ).toCode.2 a y)) = f (inl y))
    {τ : Fin s₀.length → Fin s₀.length} (hτ : ∀ q, placeValue f (inr ⟨0, inl (τ q)⟩) =
      placeValue f (inr ⟨0, inl q⟩)) {b : (Σ j, Fin (T j).numCrossings) → Bool}
    (hb : ∀ y, a ((holeCrossing K T).symm (inr y)) = b y) (x : OuterPoint s₀ T) :
    placeValue f (outerPlace K (outerSeam τ b x)) = placeValue f (outerPlace K x) := by
  rcases x with (q | ⟨j, p⟩) | ⟨j, (p | ⟨c, p⟩)⟩
  · rfl
  · cases j using Fin.cases with
    | zero => exact (placeValue_holeEnd he _).trans ((hτ p).trans (placeValue_holeEnd he p).symm)
    | succ j =>
      exact placeValue_congr he
        (curveSetoid_seam _ _ (inl (inr ⟨j.succ, p⟩) : PiecePoint (withActive K T)))
  · exact placeValue_congr he
      (curveSetoid_seam _ _ (inr ⟨j.succ, inl p⟩ : PiecePoint (withActive K T)))
  · by_cases hc : b ⟨j, c⟩ = orientedAt (T j) c
    · refine (congrArg (fun q => placeValue f (outerPlace K (inr ⟨j, inr ⟨c, q⟩⟩)))
        (if_pos hc)).trans ((placeValue_outsideDart he j c _).trans
          (Eq.trans ?_ (placeValue_outsideDart he j c p).symm))
      rw [← hb]
      refine (congrArg (fun y => f (inl y)) (smooth_outsideCrossing ⟨j, c⟩ p).symm).trans
        ((congrArg (fun y => f (inl y)) (if_neg ?_).symm).trans (hs _))
      exact fun h => (isDisorientedAt_outsideCrossing ⟨j, c⟩).1 h ((hb _).trans hc)
    · exact congrArg (fun q => placeValue f (outerPlace K (inr ⟨j, inr ⟨c, q⟩⟩))) (if_neg hc)

/-- A point of the composite lies on a curve outside the hole, is a closed curve there, or is a
dart in the hole. -/
theorem exists_outerPlace (h0 : K.arcs.loops = 0)
    (u : CodePoint (D.composite (withActive K T) J ν hJ).toCode) :
    (∃ x : OuterPoint s₀ T, placeValue f (outerPlace K x) = f u) ∨
      (∃ l, outsidePoint D T J ν hJ (inr l) = u) ∨
        ∃ c p, inl ((holeCrossing K T).symm (inl c), p) = u := by
  rcases u with ⟨k, p⟩ | n
  · obtain ⟨x, rfl⟩ := (holeCrossing K T).symm.surjective k
    rcases x with c | ⟨j, c⟩
    · exact .inr (.inr ⟨c, p, rfl⟩)
    · exact .inl ⟨_, placeValue_outsideDart he j c p⟩
  · obtain ⟨k, rfl⟩ := (D.loopKind _ ν).symm.surjective n
    rcases k with (l | ⟨i, l⟩) | δ
    · exact .inr (.inl ⟨inl l, rfl⟩)
    · cases i using Fin.cases
      · exact (Fin.cast h0 l).elim0
      · exact .inr (.inl ⟨inr ⟨_, l⟩, rfl⟩)
    · obtain ⟨z, hz⟩ : ∃ z, Quotient.mk (pieceSetoid D (withActive K T)) (inl z) = δ.1 := by
        obtain ⟨w, hw⟩ := Quotient.exists_rep δ.1
        rcases w with z | ⟨i, (p | y)⟩
        · exact ⟨z, hw⟩
        · exact ⟨inr ⟨i, p⟩, (Quotient.sound (curveSetoid_seam _ _ _)).symm.trans hw⟩
        · exact absurd rfl (δ.2 _ hw)
      exact .inl ⟨inl z, placeValue_eq he (u := inr _) ⟨δ, Equiv.apply_symm_apply _ _, hz⟩⟩

end Step

end FurtherTheory
