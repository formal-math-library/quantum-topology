import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerCycle

/-!
# The monodromy at a corner of an ideal triangulation

The corners of the faces of an ideal triangulation that lie at one puncture follow each other in a
cycle.  The proofs about framed local systems multiply the transports across the sides between
them, and call the product `GarsideBaxter.DonaldsonThomas.cornerLoop`.  It is the official monodromy
of the loop that crosses these sides in turn.

## Main definitions and results

* `Published3.Links.CornerLoop.loopClass`: the class of the loop round the marked point of a corner.
* `Published3.Links.CornerLoop.cornerLoop_eq`: the product of the transports is its monodromy.
-/

open Surface FockGoncharov GarsideBaxter.DonaldsonThomas Function
open scoped MatrixGroups

noncomputable section

namespace Published3.Links.CornerLoop

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- Glued sides have the same midpoint. -/
theorem faceMap_triangleMid {q q' : F × Fin 3} (h : T.IsMate q q') :
    T.faceMap q.1 (triangleMid q.2) = T.faceMap q'.1 (triangleMid q'.2) :=
  T.sideMid_eq h.1 h.2

/-- The class of the path from the centre of a face, through the midpoint of a side, to the centre
of the face on the other side. -/
def crossingClass {q q' : F × Fin 3} (h : T.IsMate q q') :
    Path.Homotopic.Quotient (T.faceMap q.1 triangleCentre) (T.faceMap q'.1 triangleCentre) :=
  (T.faceClass q.1 triangleCentre (triangleMid q.2)).trans
    ((T.faceClass q'.1 (triangleMid q'.2) triangleCentre).cast (faceMap_triangleMid h) rfl)

/-- The class of the path that starts at the centre of the face of a corner and crosses the sides
after the first `n` corners round the marked point. -/
def chainClass {q : F × Fin 3} (hq : IsClosedCorner T q) : ∀ n,
    Path.Homotopic.Quotient (T.faceMap q.1 triangleCentre)
      (T.faceMap ((nextCorner T)^[n] q).1 triangleCentre)
  | 0 => .refl _
  | n + 1 => ((chainClass hq n).trans (crossingClass (hq.iterate n).mate)).cast rfl (by
      rw [iterate_succ_apply', nextCorner_eq (hq.iterate n).mate])

open Classical in
variable (T) in
/-- The class of the **loop round the marked point of a corner**: it starts at the centre of the
face and crosses the sides after the corners at the marked point in turn.  It is trivial if the
corners do not form a cycle. -/
def loopClass (q : F × Fin 3) :
    FundamentalGroup ↥((P : Set M)ᶜ) (T.faceMap q.1 triangleCentre) :=
  if hq : IsClosedCorner T q then
    FundamentalGroup.fromPath ((chainClass hq (minimalPeriod (nextCorner T) q)).cast rfl (by
      rw [iterate_minimalPeriod]))
  else 1

variable (L : FramedLocalSystem K m P)

/-- The transport across a side is the transport of the class of the path. -/
theorem classTransport_crossingClass {q q' : F × Fin 3} (h : T.IsMate q q') :
    classTransport L.localSystem (crossingClass h) = glueCrossing T L q := by
  rw [crossingClass, classTransport_trans, classTransport_cast, glueCrossing_eq h, centreCrossing]

/-- The transports across the sides along a chain of corners. -/
theorem classTransport_chainClass {q : F × Fin 3} (hq : IsClosedCorner T q) (n : ℕ) :
    classTransport L.localSystem (chainClass hq n) =
      chainProduct (fun t => glueCrossing T L ((nextCorner T)^[t] q)) n := by
  induction n with
  | zero => exact classTransport_refl _ _
  | succ n ih =>
    rw [chainClass, classTransport_cast, classTransport_trans, ih, classTransport_crossingClass,
      chainProduct]

/-- **The monodromy at a corner is the official monodromy** of the loop round its marked point. -/
theorem cornerLoop_eq (f : F) (i : Fin 3) :
    cornerLoop T L f i = L.monodromy (T.faceMap f triangleCentre) (loopClass T (f, i)) := by
  by_cases h : IsClosedCorner T (f, i)
  · rw [cornerLoop, if_pos h, loopClass, dif_pos h, ← classTransport_chainClass]
    exact (classTransport_cast _ _ _ _).symm
  · rw [cornerLoop, if_neg h, loopClass, dif_neg h, map_one]

end Published3.Links.CornerLoop
