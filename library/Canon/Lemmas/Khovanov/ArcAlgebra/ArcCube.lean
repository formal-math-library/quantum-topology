/-
The closures of a tangle diagram code by two matchings as cubes of circles.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Lemmas.Khovanov.ArcAlgebra.CircleCube
import Canon.Lemmas.Khovanov.ArcAlgebra.CircleKernel
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedBigon
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedTriangle

/-!
# The cubes of the closures by two matchings

Two crossingless matchings `a` below and `c` above form one crossingless pairing of the end
points of a tangle diagram code, and the circles of its closures are those of the code closed up
by that pairing.  So the moves of closed tangle codes are moves of these cubes.

## Main definitions and results

* `KhovanovArc.boundaryPairing a c`, `KhovanovArc.isDiagram_boundaryPairing`.
* `KhovanovArc.mk_eq_iff_closedCircle`: the circles of the two descriptions agree.
* `KhovanovArc.arcCube D a c`: the cube of the closures of `D` by `a` and `c`.
* `KhovanovArc.isFace_arcCube_of_relabel`, `KhovanovArc.isCurl_arcCube`,
  `KhovanovArc.exists_isBigon_arcCube`, `KhovanovArc.isTrianglePair_arcCube`: the moves.
-/

open TangleB TemperleyLiebB Function

namespace KhovanovArc

variable {m n : ℕ}

/-- The pairing of all end points given by a matching below and a matching above. -/
def boundaryPairing (a : Matching n) (c : Matching m) :
    Fin (2 * n) ⊕ Fin (2 * m) → Fin (2 * n) ⊕ Fin (2 * m) :=
  Sum.map a.partner c.partner

/-- The arcs of two matchings on the two lines do not cross. -/
theorem isDiagram_boundaryPairing (a : Matching n) (c : Matching m) :
    IsDiagram (boundaryPairing a c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> simp [boundaryPairing, Matching.partner_partner]
  · rintro (i | i) <;> simp [boundaryPairing, Matching.partner_ne]
  · rintro (i | i) (j | j) h1 h2 h3
    · refine a.2.2.2 (Sum.inr (a.partner j)) (Sum.inr (a.partner i)) ?_ ?_ ?_
      all_goals simp only [a.apply_inr, a.partner_partner, boundaryPairing, Sum.map_inl,
        boundaryPos] at h1 h2 h3 ⊢
      all_goals have := (a.partner i).isLt
      all_goals have := (a.partner j).isLt
      all_goals have := i.isLt
      all_goals have := j.isLt
      all_goals omega
    · simp only [boundaryPairing, Sum.map_inl, boundaryPos] at h2
      have := (a.partner i).isLt
      omega
    · simp only [boundaryPos] at h1
      have := j.isLt
      omega
    · refine c.2.2.2 (Sum.inr i) (Sum.inr j) ?_ ?_ ?_
      all_goals simp only [c.apply_inr, boundaryPairing, Sum.map_inr, boundaryPos] at h1 h2 h3 ⊢
      all_goals omega

/-- The circles of the closures by `a` and `c` are those of the code closed up by their
pairing. -/
theorem mk_eq_iff_closedCircle (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n)
    (c : Matching m) (x y : Point D) :
    Quotient.mk (circleSetoid D (closing D s a c)) x = Quotient.mk _ y ↔
      D.toRaw.closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw s x =
        D.toRaw.closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw s y := by
  have hf : ∀ d, Sum.map (D.toRaw.smooth s) (boundaryPairing a c) d = closing D s a c d := by
    rintro (d | i | i) <;> rfl
  constructor
  · intro h
    have h' : Relation.EqvGen (Linked D (closing D s a c)) x y := Quotient.exact h
    induction h' with
    | rel x y hxy =>
      rcases x with x | l <;> rcases y with y | l'
      · refine (RawPD.closedCircle_inl_eq_iff _ D.toRaw D.isPlanar_toRaw s x y).2 ?_
        rcases hxy with rfl | rfl
        · exact Diagram.linked_left _ _ _
        · exact Relation.EqvGen.rel _ _ (Or.inr (hf x).symm)
      all_goals exact hxy.elim
    | refl => rfl
    | symm _ _ _ ih => exact ((ih (Quotient.sound (by assumption))).symm)
    | trans x y z h1 h2 ih ih' => exact (ih (Quotient.sound h1)).trans (ih' (Quotient.sound h2))
  · intro h
    rcases x with x | l <;> rcases y with y | l'
    · have h' := (RawPD.closedCircle_inl_eq_iff _ D.toRaw D.isPlanar_toRaw s x y).1 h
      refine Diagram.Linked.rec_on
        (r := fun u v => Quotient.mk (circleSetoid D (closing D s a c)) (Sum.inl u) =
          Quotient.mk _ (Sum.inl v))
        ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
        (fun u => Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl)))
        (fun u => Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (hf u)))) h'
    · exact absurd h (RawPD.closedCircle_inl_ne_inr _ D.toRaw D.isPlanar_toRaw s x l')
    · exact absurd h.symm (RawPD.closedCircle_inl_ne_inr _ D.toRaw D.isPlanar_toRaw s y l)
    · rw [(RawPD.closedCircle_inr_eq_iff _ D.toRaw D.isPlanar_toRaw s l l').1 h]

/-- Every circle passes through a point. -/
theorem surjective_mk (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) :
    Surjective (Quotient.mk (circleSetoid D (closing D s a c))) :=
  Quotient.mk_surjective

/-- Every saddle of the closures merges two circles or splits one. -/
theorem mergeOrSplit_mk (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m) (s : D.State)
    (k : D.Crossing) (hs : s k = false) :
    KhovanovB.CubeCommutes.MergeOrSplit (Quotient.mk (circleSetoid D (closing D s a c)))
      (Quotient.mk (circleSetoid D (closing D (update s k true) a c)))
      (D.toRaw.markFirst k) (D.toRaw.markSecond k) :=
  (D.toRaw.mergeOrSplit_closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw s k
    hs).congr_kernel (fun x y => (mk_eq_iff_closedCircle D s a c x y).symm)
    fun x y => (mk_eq_iff_closedCircle D _ a c x y).symm

/-- The cube of the closures of a code by the matching `a` below and `c` above. -/
def arcCube (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m) :
    KhovanovB.CircleCube D.numCrossings where
  Pt := Point D
  Circle s := Circle D s a c
  circ s x := Quotient.mk _ x
  p := D.toRaw.markFirst
  q := D.toRaw.markSecond
  surj s := surjective_mk D s a c
  ms s k hs := mergeOrSplit_mk D a c s k hs
  sq := by
    ext x z
    rw [Matrix.mul_apply]
    exact KhovanovB.CubeCommutes.cubeIncidence_comp_self
      (fun s x => Quotient.mk (circleSetoid D (closing D s a c)) x) D.toRaw.markFirst
      D.toRaw.markSecond (fun s => surjective_mk D s a c)
      (fun s k hs => (mergeOrSplit_mk D a c s k hs).imp (fun h => ⟨h.1, h.2.1, h.2.2⟩)
        fun h => ⟨h.2.1, h.1, h.2.2⟩) x z

/-- Points lie on one circle of the cube exactly when they do in the closed code. -/
theorem circ_arcCube_eq_iff (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m)
    (s : D.State) (x y : Point D) :
    D.toRaw.closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw s x =
        D.toRaw.closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw s y ↔
      (arcCube D a c).circ s x = (arcCube D a c).circ s y :=
  (mk_eq_iff_closedCircle D s a c x y).symm

variable {D D' : PD (2 * n) (2 * m)}

open KhovanovB.CubeFace in
/-- **A relabelling** gives faces without further crossings of all the cubes. -/
theorem isFace_arcCube_of_relabel {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.toRaw.ErasesVia [] D.toRaw f r) (σ : D'.State)
    (z : Fin D.loops → D'.Crossing × ZMod 4) (a : Matching n) (c : Matching m) :
    IsFace (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q (arcCube D' a c).circ
      (arcCube D' a c).p (arcCube D' a c).q f (RawPD.extendState (D := D.toRaw) (D' := D'.toRaw)
        f σ) (RawPD.pointMap (D := D.toRaw) (D' := D'.toRaw) f r z) ∅ :=
  (RawPD.isFace_closedCircle_of_relabel (isDiagram_boundaryPairing a c) D.isPlanar_toRaw
    D'.isPlanar_toRaw h σ z).congr_kernel (circ_arcCube_eq_iff D a c) (circ_arcCube_eq_iff D' a c)
    (arcCube D a c).surj (arcCube D' a c).surj

open KhovanovB.CubeFace in
/-- **A curl** gives curls of all the cubes. -/
theorem isCurl_arcCube {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    {d : D'.Crossing × ZMod 4} (hd : D'.edge (Sum.inl d) = Sum.inl (D'.toRaw.rot d))
    (h : D'.toRaw.ErasesVia [d.1] D.toRaw f r) (a : Matching n) (c : Matching m) :
    IsCurl (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q (arcCube D' a c).circ
      (arcCube D' a c).p (arcCube D' a c).q f d.1
      (fun v => RawPD.extendState (D := D.toRaw) (D' := D'.toRaw) f fun _ => v)
      (RawPD.pointMap (D := D.toRaw) (D' := D'.toRaw) f r fun _ => D'.toRaw.opp d)
      {Sum.inl (Sum.inl d), Sum.inl (Sum.inl (D'.toRaw.rot d))} (D'.toRaw.curlMark d)
      (D'.toRaw.isOver d) :=
  (RawPD.isCurl_closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw
    D'.isPlanar_toRaw hd h).congr_kernel (circ_arcCube_eq_iff D a c) (circ_arcCube_eq_iff D' a c)
    (arcCube D a c).surj (arcCube D' a c).surj

open KhovanovB.CubeFace in
/-- **A bigon** gives bigons of all the cubes, with one map of points for all. -/
theorem exists_isBigon_arcCube {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    {p q : D'.Crossing × ZMod 4} (hne : p.1 ≠ q.1)
    (hab : D'.edge (Sum.inl (D'.toRaw.rot p)) = Sum.inl q)
    (hba : D'.edge (Sum.inl (D'.toRaw.rot q)) = Sum.inl p) (hop : D'.toRaw.isOver p = true)
    (hoq : D'.toRaw.isOver q = false) (h : D'.toRaw.ErasesVia [p.1, q.1] D.toRaw f r) :
    ∃ z : Fin D.loops → D'.Crossing × ZMod 4, ∀ (a : Matching n) (c : Matching m),
      ReidemeisterII.IsBigon (arcCube D' a c).circ (arcCube D' a c).p (arcCube D' a c).q p.1 q.1
          (D'.toRaw.bigonPoints p q) (D'.toRaw.curlMark p) (D'.toRaw.curlMark q) ∧
        IsFace (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q (arcCube D' a c).circ
          (arcCube D' a c).p (arcCube D' a c).q f
          (RawPD.extendState (D := D.toRaw) (D' := D'.toRaw) f (D'.toRaw.bigonState p))
          (RawPD.pointMap (D := D.toRaw) (D' := D'.toRaw) f r z) ∅ := by
  obtain ⟨z, hz⟩ := RawPD.exists_isBigon_closedCircle D.isPlanar_toRaw D'.isPlanar_toRaw hne hab
    hba hop hoq h
  refine ⟨z, fun a c => ?_⟩
  obtain ⟨hB, hF⟩ := hz _ (isDiagram_boundaryPairing a c)
  exact ⟨hB.congr_kernel (circ_arcCube_eq_iff D' a c) (arcCube D' a c).surj,
    hF.congr_kernel (circ_arcCube_eq_iff D a c) (circ_arcCube_eq_iff D' a c) (arcCube D a c).surj
      (arcCube D' a c).surj⟩

open KhovanovR3 in
/-- **A triangle move** gives triangle pairs of all the cubes, the crossings of the second code
named through the bijection. -/
theorem isTrianglePair_arcCube {p q s : D.Crossing × ZMod 4} (hpq : p.1 ≠ q.1)
    (hqs : q.1 ≠ s.1) (hps : p.1 ≠ s.1) (h₁ : D.edge (Sum.inl (D.toRaw.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.toRaw.rot q)) = Sum.inl s)
    (h₃ : D.edge (Sum.inl (D.toRaw.rot s)) = Sum.inl p)
    (hop : D.toRaw.isOver p = true) (hos : D.toRaw.isOver s = false)
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (hl : D.loops = D'.loops)
    (hedge : ∀ d : (D.toRaw.flipTriangle p q s).Dart,
      D'.toRaw.edge
          (@RawPD.dartMap (2 * n) (2 * m) (D.toRaw.flipTriangle p q s) D'.toRaw e r d) =
        @RawPD.dartMap (2 * n) (2 * m) (D.toRaw.flipTriangle p q s) D'.toRaw e r
          ((D.toRaw.flipTriangle p q s).edge d))
    (hov : ∀ x : D.Crossing × ZMod 4,
      D'.toRaw.isOver (e x.1, x.2 + r x.1) = D.toRaw.isOver x)
    (a : Matching n) (c : Matching m) :
    IsTrianglePair (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q
      (pullCircle e (arcCube D' a c).circ) ((arcCube D' a c).p ∘ e) ((arcCube D' a c).q ∘ e)
      p.1 s.1 q.1 (D.toRaw.isOver q) (D.toRaw.trianglePoints p q s)
      (D'.toRaw.trianglePoints (RawPD.flipEnd (D := D.toRaw) (D' := D'.toRaw) e r p)
        (RawPD.flipEnd (D := D.toRaw) (D' := D'.toRaw) e r q)
        (RawPD.flipEnd (D := D.toRaw) (D' := D'.toRaw) e r s))
      (Subtype.val : {y : Point D // y ∉ D.toRaw.trianglePoints p q s} → Point D)
      (fun y => RawPD.flipPoint (D := D.toRaw) (D' := D'.toRaw) e r p q s hl y.1) :=
  (RawPD.isTrianglePair_closedCircle (isDiagram_boundaryPairing a c) D.isPlanar_toRaw
    D'.isPlanar_toRaw hpq hqs hps h₁ h₂ h₃ hop hos hl hedge hov).congr_kernel
    (circ_arcCube_eq_iff D a c) (fun t => circ_arcCube_eq_iff D' a c (t ∘ e.symm))
    (arcCube D a c).surj (surjective_pullCircle e (arcCube D' a c).surj)

end KhovanovArc
