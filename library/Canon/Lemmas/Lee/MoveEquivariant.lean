/-
The filtered Lee homology of a planar diagram code under relabellings and Reidemeister moves,
compatibly with the changes of the labels of the circles.
-/
import Canon.Lemmas.Khovanov.MoveInvariance
import Canon.Lemmas.Khovanov.CubeEquivariant
import Canon.Lemmas.Lee.Canonical
import Canon.Diagram.Component

/-!
# Filtered Lee homology under moves, with label changes

For an arc `e` of a planar diagram code, changing the label of the circle through `e` is a chain
map of Lee's complex (`KhovanovB.leeFlip`).  This file shows that the identifications of filtered
Lee homology under relabellings and under the three Reidemeister moves
(`Canon.Lemmas.Khovanov.MoveInvariance`) can be chosen compatibly with these operators, in the
sense of `FilteredComplex.FilteredEquivOver`: the operator of an arc of the smaller code
corresponds to the operator of the arc of the larger code at the relabelled dart, and the
operator of an arc off the sides of the triangle of the third move corresponds to the operator
of the same arc after the move.  Since Lee's canonical generators are the common eigenvectors of
these operators, this determines what the identifications do to them.

## Main definitions

* `KhovanovB.arc`: the arc at a dart, or the component without crossings of a given number.
* `KhovanovB.erasedArc`: the arc of the larger code that corresponds to a dart or a component
  without crossings of a code obtained by erasing crossings.

## Main results

* `KhovanovB.filteredEquivOver_cube`: Lee's complex and the cube of resolutions.
* `KhovanovB.filteredEquivOver_cube_of_isIsoVia`, `KhovanovB.filteredEquivOver_of_isIsoVia`:
  relabellings.
* `KhovanovB.filteredEquivOver_cube_of_curl`, `KhovanovB.filteredEquivOver_of_curl`: the first
  Reidemeister move.
* `KhovanovB.filteredEquivOver_cube_of_bigon`, `KhovanovB.filteredEquivOver_of_bigon`: the second
  Reidemeister move.
* `KhovanovB.filteredEquivOver_cube_of_isFlipVia`, `KhovanovB.filteredEquivOver_of_isFlipVia`: the
  third Reidemeister move.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes CubeFace ReidemeisterII

section Cube

variable {D D' : PD}

/-- The change of the label of the circle through an arc, as a permutation of the enhanced
states. -/
def EnhancedState.flipPerm (e : D.Edge) : Equiv.Perm (EnhancedState D) :=
  Function.Involutive.toPerm (EnhancedState.flip e) (EnhancedState.flip_flip e)

/-- **The filtered Lee complex and the cube of resolutions, with label changes.**  The filtered
Lee complex of a planar diagram has the filtered homology of the abstract cube of resolutions of
the diagram compatibly with the changes of the label of the circle through each arc. -/
theorem filteredEquivOver_cube (o : D.Orientation) (h : D.IsPlanar) :
    FilteredEquivOver
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        (fun x => CubeDegree.qDegree x +
          (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))))
      (fun e : D.Edge => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D.circleOf e))
      (leeDifferential D) (qFiltration D o) (fun e => leeFlip e) := by
  have key := filteredEquivOver_reindex
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (Matrix.of fun x y : EnhancedState D => (leeIncidence D x y : ℚ))
    (EnhancedState.equivSigma D) (fun _ => 1)
    (fun x y => by
      simp only [Units.val_one, one_mul, mul_one, Matrix.of_apply]
      unfold leeIncidence
      rw [cubeIncidence_eq_of_isPlanar h])
    (fun x => CubeDegree.qDegree x +
      (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    (fun e : D.Edge => CubeDegree.flipPerm D.circleOf e)
    (fun e : D.Edge => EnhancedState.flipPerm e)
    (fun e g g' => by
      simp only [Matrix.of_apply, CubeDegree.flipPerm_apply]
      rw [CubeDegree.cubeIncidence_flip D.circleOf _ _ (mergeOrSplit_of_isPlanar h) leeMulCoeff
        leeComulCoeff (by decide) (by decide) (by decide) (by decide)])
    (fun e x => rfl) (fun e x => rfl)
  have hq : qFiltration D o = degreeFiltration (Pi.basisFun ℚ (EnhancedState D))
      (fun x => CubeDegree.qDegree (EnhancedState.equivSigma D x) +
        (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) := by
    rw [qFiltration_eq_degreeFiltration]
    congr 1
    funext x
    rw [← qDegree_eq_cube]
    ring
  rw [hq]
  exact key

end Cube

section Iso

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The relabelling of the enhanced states carries the change of the label of the circle through
an arc to the change of the label of the circle through its image. -/
theorem PlanarCube.isoEquiv_flip (h : D.IsIsoVia D' e r) (a : D.Edge)
    (x : Σ s : D.State, D.Circle s → Bool) :
    PlanarCube.isoEquiv h (CubeDegree.flip D.circleOf a x) =
      CubeDegree.flip D'.circleOf (h.edgeMap a) (PlanarCube.isoEquiv h x) := by
  have key : ∀ y y2 : Σ s : D'.State, D'.Circle s → Bool,
      y.1 = CubeRelabel.relabelState e x.1 → y2.1 = CubeRelabel.relabelState e x.1 →
      (∀ z, y.2 (D'.circleOf y.1 (h.edgeMap z)) = x.2 (D.circleOf x.1 z)) →
      (∀ z, y2.2 (D'.circleOf y2.1 (h.edgeMap z)) =
        (CubeDegree.flip D.circleOf a x).2 (D.circleOf x.1 z)) →
      y2 = CubeDegree.flip D'.circleOf (h.edgeMap a) y := by
    rintro ⟨s, ℓ⟩ ⟨s2, ℓ2⟩ hs hs2 hy hy2
    dsimp only at hs hs2 hy hy2
    subst hs
    subst hs2
    refine gen_ext D'.circleOf_surjective rfl fun z' => ?_
    obtain ⟨z, rfl⟩ := h.edgeMap_surjective z'
    have h4 := h.circleOf_edgeMap_eq_iff x.1 z a
    show ℓ2 (D'.circleOf (CubeRelabel.relabelState e x.1) (h.edgeMap z)) =
      Function.update ℓ (D'.circleOf (CubeRelabel.relabelState e x.1) (h.edgeMap a))
        (!ℓ (D'.circleOf (CubeRelabel.relabelState e x.1) (h.edgeMap a)))
        (D'.circleOf (CubeRelabel.relabelState e x.1) (h.edgeMap z))
    rw [hy2]
    show Function.update x.2 (D.circleOf x.1 a) (!x.2 (D.circleOf x.1 a)) (D.circleOf x.1 z) = _
    by_cases hz : D.circleOf x.1 z = D.circleOf x.1 a
    · rw [hz, h4.1 hz, Function.update_self, Function.update_self, hy]
    · rw [Function.update_of_ne hz, Function.update_of_ne (fun hc => hz (h4.2 hc)), hy]
  exact key _ _ rfl rfl (PlanarCube.isoEquiv_snd h x)
    (PlanarCube.isoEquiv_snd h (CubeDegree.flip D.circleOf a x))

/-- **The cube of resolutions of a relabelled diagram, with label changes.**  The cubes of
resolutions of a planar code `D` and of a relabelling `D'` of it, with Lee's structure
constants, have the same filtered homology for the same shift of the degree, compatibly with the
changes of the label of the circle through an arc of `D` and through its image in `D'`. -/
theorem filteredEquivOver_cube_of_isIsoVia (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : D.IsIsoVia D' e r) (k : ℤ) :
    FilteredEquivOver
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun a : D.Edge => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D'.circleOf (h.edgeMap a)))
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun a : D.Edge => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D.circleOf a)) := by
  have hinc : ∀ x y : Σ s : D.State, D.Circle s → Bool,
      CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (PlanarCube.isoEquiv h x)
          (PlanarCube.isoEquiv h y) =
        CubeRelabel.reorderSign e x.1 * CubeRelabel.reorderSign e y.1 *
          CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
            (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y := fun x y =>
    CubeRelabel.cubeIncidence_enhancedEquiv D.circleOf_surjective D'.circleOf_surjective
      h.edgeMap_surjective h.circleOf_edgeMap_eq_iff (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
      leeMulCoeff leeComulCoeff (by decide) (by decide) (fun s c => h.circleOf_marked_cases s c)
      (fun s c hs hne => by
        rcases hD.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
        · exact h2
        · exact absurd h1 hne)
      x y
  have hρ : ∀ s : D.State, (CubeRelabel.reorderSign e s : ℚ) * (CubeRelabel.reorderSign e s : ℚ)
      = 1 := fun s => by exact_mod_cast CubeRelabel.reorderSign_mul_self e s
  have key := filteredEquivOver_reindex
    (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (PlanarCube.isoEquiv h)
    (fun x => Units.mkOfMulEqOne (CubeRelabel.reorderSign e x.1 : ℚ)
      (CubeRelabel.reorderSign e x.1 : ℚ) (hρ x.1))
    (fun x y => by
      rw [Matrix.of_apply, Matrix.of_apply, hinc]
      show (CubeRelabel.reorderSign e x.1 : ℚ) * _ = _ * (CubeRelabel.reorderSign e y.1 : ℚ)
      push_cast
      linear_combination (CubeRelabel.reorderSign e y.1 : ℚ) *
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ) * hρ x.1)
    (fun x => CubeDegree.qDegree x + k)
    (fun a : D.Edge => CubeDegree.flipPerm D'.circleOf (h.edgeMap a))
    (fun a : D.Edge => CubeDegree.flipPerm D.circleOf a)
    (fun a g g' => by
      simp only [Matrix.of_apply, CubeDegree.flipPerm_apply]
      rw [CubeDegree.cubeIncidence_flip D'.circleOf _ _ (mergeOrSplit_of_isPlanar hD')
        leeMulCoeff leeComulCoeff (by decide) (by decide) (by decide) (by decide)])
    (fun a x => PlanarCube.isoEquiv_flip h a x) (fun a x => rfl)
  have hdeg : (fun x : Σ s : D.State, D.Circle s → Bool =>
      CubeDegree.qDegree (PlanarCube.isoEquiv h x) + k) = fun x => CubeDegree.qDegree x + k := by
    funext x
    rw [PlanarCube.qDegree_isoEquiv]
  rw [hdeg] at key
  exact key

end Iso

section Erase

variable {D D' : PD}

/-- Two darts lie on one component exactly when they are joined by the arcs and the passages
straight across the crossings. -/
theorem _root_.Diagram.PD.componentOf_eq_iff_linked (D : PD) (d d' : D.Dart) :
    D.componentOf d = D.componentOf d' ↔ Linked D.edge D.opp d d' :=
  ⟨fun h => Quotient.exact (Sum.inl_injective h),
    fun h => congrArg Sum.inl (Quotient.sound (s := D.componentSetoid) h)⟩

/-- The arc of a diagram at a dart, or the component without crossings of a given number. -/
def arc (D : PD) : D.Dart ⊕ Fin D.loops → D.Edge :=
  Sum.elim D.edgeOf Sum.inr

/-- The arc of the diagram `D'` that corresponds to a dart or to a component without crossings
of a diagram `D` obtained from `D'` by erasing crossings: the arc at the relabelled dart; the
component without crossings with the same number, if there is one; otherwise, for a strand of
`D'` that has closed up, the arc at a chosen dart `u l` of this strand. -/
def erasedArc (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (u : Fin D.loops → D'.Dart) : D.Dart ⊕ Fin D.loops → D'.Edge :=
  Sum.elim (fun x => D'.edgeOf (relabelDart f r x))
    fun l => if hl : l.val < D'.loops then Sum.inr ⟨l.val, hl⟩ else D'.edgeOf (u l)

/-- **The cube of resolutions of a diagram with a curl, with label changes.**  In the situation
of `KhovanovB.filteredEquiv_cube_of_curl`, the two cubes have the same filtered homology
compatibly with the changes of the label of the circle through a dart or a component without
crossings of `D` and through the corresponding arc of `D'`; a strand of `D'` that closes up when
the curl is removed corresponds to the arc at the dart opposite to `d`. -/
theorem filteredEquivOver_cube_of_curl (hD : D.IsPlanar) (hD' : D'.IsPlanar) {d : D'.Dart}
    (hd : D'.edge d = D'.rot d) {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia [d.1] D f r) (k : ℤ) :
    FilteredEquivOver
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + (k + if D'.isOver d then -2 else 1))
      (fun i => LinearMap.funLeft ℚ ℚ
        (CubeDegree.flip D'.circleOf (erasedArc f r (fun _ => D'.opp d) i)))
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D.circleOf (arc D i))) := by
  obtain ⟨ext, φ, Z, hC, hφd, hφl, hφc, hne⟩ := exists_isCurl_of_erasesVia_relabelDart hd h
  have hMS' := isMergeSplit_of_isPlanar hD'
  -- a point outside the small circle that lies on the circle of an image point in the states
  -- without small circle does so in all states
  have key : ∀ (z' : D'.Edge) (z : D.Edge), z' ≠ D'.edgeOf d →
      (∀ s, D'.circleOf (ext (!D'.isOver d) s) z' = D'.circleOf (ext (!D'.isOver d) s) (φ z)) →
      ∀ t s, D'.circleOf (ext t s) z' = D'.circleOf (ext t s) (φ z) := by
    intro z' z hz' hz t s
    by_cases ht : t = D'.isOver d
    · subst ht
      exact ((hC.absorb hMS' s).1 z' hz' (φ z) (hC.notMem z)).1 (hz s)
    · have ht' : t = !D'.isOver d := by
        revert ht
        cases t <;> cases D'.isOver d <;> simp
      subst ht'
      exact hz s
  refine hC.filteredEquivOver (isMergeSplit_of_isPlanar hD) hMS' D'.circleOf_surjective
    (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (hD'.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ fun _ _ => rfl) k
    (arc D) (erasedArc f r fun _ => D'.opp d) ?_
  rintro (x | l)
  · refine key _ _ (fun hx => ?_) fun s => (hφd s x).symm
    have hκ : f x.1 ≠ d.1 := (h.2.2.1 d.1).1 (List.mem_singleton.2 rfl) x.1
    rcases (edgeOf_eq_edgeOf_iff (D := D') (relabelDart f r x) d).1 hx with h1 | h1
    · exact hκ (congrArg Prod.fst h1).symm
    · have h2 : relabelDart f r x = D'.rot d := by rw [← hd, h1, D'.edge_edge]
      exact hκ (congrArg Prod.fst h2)
  · by_cases hl : l.val < D'.loops
    · have e : erasedArc f r (fun _ => D'.opp d) (Sum.inr l) = Sum.inr ⟨l.val, hl⟩ :=
        dif_pos hl
      have e2 : φ (arc D (Sum.inr l)) = Sum.inr ⟨l.val, hl⟩ := hφl l hl
      intro t s
      rw [e, e2]
    · have e : erasedArc f r (fun _ => D'.opp d) (Sum.inr l) = D'.edgeOf (D'.opp d) :=
        dif_neg hl
      rw [e]
      exact key _ _ hne fun s => (hφc l hl s).symm

/-- **The cube of resolutions of a diagram with a bigon, with label changes.**  In the situation
of `KhovanovB.filteredEquiv_cube_of_bigon`, let `a`, `b` be the darts of the bigon and let the
strands of `D'` that close up when the bigon is removed be matched with the new components
without crossings of `D`: for each such component `l` let `u l` be a dart of `D'`, not one of
the four ends of the two arcs of the bigon, whose component meets no crossing other than the two
of the bigon, different components `l` giving different components of `D'`.  Then the two cubes
have the same filtered homology compatibly with the changes of the label of the circle through
a dart or a component without crossings of `D` and through the corresponding arc of `D'`. -/
theorem filteredEquivOver_cube_of_bigon (hD : D.IsPlanar) (hD' : D'.IsPlanar) {a b : D'.Dart}
    (hne : a.1 ≠ b.1) (hab : D'.edge (D'.rot a) = b) (hba : D'.edge (D'.rot b) = a)
    (hov : D'.isOver a ≠ D'.isOver b) {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hE : D'.ErasesVia [a.1, b.1] D f r) (u : Fin D.loops → D'.Dart)
    (hu : ∀ l : Fin D.loops, D'.loops ≤ l.val →
      u l ≠ a ∧ u l ≠ D'.rot a ∧ u l ≠ b ∧ u l ≠ D'.rot b)
    (hcl : ∀ l : Fin D.loops, D'.loops ≤ l.val → ∀ w : D'.Dart,
      D'.componentOf w = D'.componentOf (u l) → w.1 = a.1 ∨ w.1 = b.1)
    (hinj : ∀ l l' : Fin D.loops, D'.loops ≤ l.val → D'.loops ≤ l'.val →
      D'.componentOf (u l) = D'.componentOf (u l') → l = l') (k : ℤ) :
    FilteredEquivOver
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + (k - 1))
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D'.circleOf (erasedArc f r u i)))
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D.circleOf (arc D i))) := by
  have hloops := hE.1
  have hcs : ([a.1, b.1] : List D'.Crossing).Nodup :=
    List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton b.1⟩
  have hlt : ∀ i : Fin (D'.closedStrands [a.1, b.1]), D'.loops + i.val < D.loops := fun i => by
    have := i.2
    omega
  -- the closed strands, numbered by the new components without crossings
  have hrep := hE.closed_representatives hcs (fun i => u ⟨D'.loops + i.val, hlt i⟩)
    (fun i w hw => by
      have h1 := hcl ⟨D'.loops + i.val, hlt i⟩ (Nat.le_add_right _ _) w
        ((D'.componentOf_eq_iff_linked _ _).2 (Linked.symm hw))
      rcases h1 with h1 | h1 <;> simp [h1])
    (fun i i' hl => by
      have h1 := hinj ⟨D'.loops + i.val, hlt i⟩ ⟨D'.loops + i'.val, hlt i'⟩
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) ((D'.componentOf_eq_iff_linked _ _).2 hl)
      exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj h1)))
  obtain ⟨a', b', W, A, B, ext, φ, hB, hF, hFa, hFb, hcases, hW, hφd, hφl, hφc, -⟩ :=
    exists_isBigon_face_of_erasesVia hD' hne hab hba hov hE _ hrep
  have hea : D'.edge a = D'.rot b := by rw [← hba, D'.edge_edge]
  have heb : D'.edge b = D'.rot a := by rw [← hab, D'.edge_edge]
  refine filteredEquivOver_of_isBigon hB hF hFa hFb hcases (isMergeSplit_of_isPlanar hD)
    (isMergeSplit_of_isPlanar hD') (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (hD'.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ fun _ _ => rfl) k
    (arc D) (erasedArc f r u) ?_ ?_
  · rintro (x | l) s
    · exact (hφd s x).symm
    · by_cases hl : l.val < D'.loops
      · have e : erasedArc f r u (Sum.inr l) = Sum.inr ⟨l.val, hl⟩ := dif_pos hl
        have e2 : φ (arc D (Sum.inr l)) = Sum.inr ⟨l.val, hl⟩ := hφl l hl
        rw [e, e2]
      · have e : erasedArc f r u (Sum.inr l) = D'.edgeOf (u l) := dif_neg hl
        have hl' : l.val - D'.loops < D'.closedStrands [a.1, b.1] := by
          have := l.2
          omega
        have hul : u ⟨D'.loops + (l.val - D'.loops), hlt ⟨_, hl'⟩⟩ = u l :=
          congrArg u (Fin.ext (by show D'.loops + (l.val - D'.loops) = l.val; omega))
        obtain ⟨h1, h2, h3, h4⟩ := hu l (Nat.le_of_not_lt hl)
        have h5 := hφc l hl hl' s
        rw [hul, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4,
          Equiv.swap_apply_of_ne_of_ne h1 h2] at h5
        rw [e]
        exact h5.symm
  · rintro (x | l) hx
    · have hκa : f x.1 ≠ a.1 := (hE.2.2.1 a.1).1 (by simp) x.1
      have hκb : f x.1 ≠ b.1 := (hE.2.2.1 b.1).1 (by simp) x.1
      rcases hW _ hx with h1 | h1
      · rcases (edgeOf_eq_edgeOf_iff (D := D') (relabelDart f r x) a).1 h1 with h2 | h2
        · exact hκa (congrArg Prod.fst h2).symm
        · have h3 : relabelDart f r x = D'.rot b := by rw [← hea, h2, D'.edge_edge]
          exact hκb (congrArg Prod.fst h3)
      · rcases (edgeOf_eq_edgeOf_iff (D := D') (relabelDart f r x) b).1 h1 with h2 | h2
        · exact hκb (congrArg Prod.fst h2).symm
        · have h3 : relabelDart f r x = D'.rot a := by rw [← heb, h2, D'.edge_edge]
          exact hκa (congrArg Prod.fst h3)
    · by_cases hl : l.val < D'.loops
      · have e : erasedArc f r u (Sum.inr l) = Sum.inr ⟨l.val, hl⟩ := dif_pos hl
        rw [e] at hx
        rcases hW _ hx with h1 | h1 <;> exact Sum.inr_ne_inl h1
      · have e : erasedArc f r u (Sum.inr l) = D'.edgeOf (u l) := dif_neg hl
        obtain ⟨h1, h2, h3, h4⟩ := hu l (Nat.le_of_not_lt hl)
        rw [e] at hx
        rcases hW _ hx with h5 | h5
        · rcases (edgeOf_eq_edgeOf_iff (D := D') (u l) a).1 h5 with h6 | h6
          · exact h1 h6.symm
          · exact h4 (by rw [← hea, h6, D'.edge_edge])
        · rcases (edgeOf_eq_edgeOf_iff (D := D') (u l) b).1 h5 with h6 | h6
          · exact h3 h6.symm
          · exact h2 (by rw [← heb, h6, D'.edge_edge])

end Erase

section Oriented

variable {X Y : Σ D : PD, D.Orientation}

/-- **Filtered Lee homology of a relabelled diagram, with label changes.**  Two oriented planar
codes that differ by a relabelling carrying the directions have the same filtered Lee homology,
compatibly with the changes of the label of the circle through an arc of the first and through
its image in the second. -/
theorem filteredEquivOver_of_isIsoVia (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    {e : X.1.Crossing ≃ Y.1.Crossing} {r : X.1.Crossing → ZMod 4} (h : X.1.IsIsoVia Y.1 e r)
    (hdir : ∀ c i, Y.2.out (e c, i + r c) = X.2.out (c, i)) :
    FilteredEquivOver (leeDifferential Y.1) (qFiltration Y.1 Y.2)
      (fun z : X.1.Edge => leeFlip (h.edgeMap z)) (leeDifferential X.1) (qFiltration X.1 X.2)
      (fun z => leeFlip z) := by
  have hiso : IsoCarrying X.1 Y.1 X.2.out Y.2.out := ⟨h.1, e, r, h.2.1, h.2.2, hdir⟩
  have hp := hiso.card_filter_sign 1
  have hn := hiso.card_filter_sign (-1)
  have key := filteredEquivOver_cube_of_isIsoVia hX hY h
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have key' := ((filteredEquivOver_cube Y.2 hY).comap h.edgeMap).symm
  rw [hp, hn] at key'
  exact (key'.trans key).trans (filteredEquivOver_cube X.2 hX)

/-- **Filtered Lee homology and the first Reidemeister move, with label changes.**  Let the
oriented planar code `Y` be the oriented planar code `X` with a curl added at the dart `d`, the
relabelling `f`, `r` matching the crossings of `X` with the other crossings of `Y` and carrying
the directions.  Then the two codes have the same filtered Lee homology, compatibly with the
changes of the label of the circle through a dart or a component without crossings of `X` and
through the corresponding arc of `Y`; a strand of `Y` that closes up when the curl is removed
corresponds to the arc at the dart opposite to `d`. -/
theorem filteredEquivOver_of_curl (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) {d : Y.1.Dart}
    (hd : Y.1.edge d = Y.1.rot d) {f : X.1.Crossing → Y.1.Crossing}
    {r : X.1.Crossing → ZMod 4} (h : Y.1.ErasesVia [d.1] X.1 f r)
    (hdir : ∀ x i, Y.2.out (f x, i + r x) = X.2.out (x, i)) :
    FilteredEquivOver (leeDifferential Y.1) (qFiltration Y.1 Y.2)
      (fun i => leeFlip (erasedArc f r (fun _ => Y.1.opp d) i)) (leeDifferential X.1)
      (qFiltration X.1 X.2) (fun i => leeFlip (arc X.1 i)) := by
  have hE : Y.1.ErasesCarrying [d.1] X.1 Y.2.out X.2.out := ⟨f, r, h, hdir⟩
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_of_edge_eq_rot Y.2 d hd
  have key := filteredEquivOver_cube_of_curl hX hY hd h
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have hk : (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ)) +
        (if Y.1.isOver d then -2 else 1) =
      ((Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card : ℤ) := by
    rw [hp, hn, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.filter_singleton,
      Finset.filter_singleton, hs]
    cases Y.1.isOver d <;> simp <;> ring
  rw [hk] at key
  exact ((((filteredEquivOver_cube Y.2 hY).comap _).symm).trans key).trans
    ((filteredEquivOver_cube X.2 hX).comap _)

/-- **Filtered Lee homology and the second Reidemeister move, with label changes.**  Let the
oriented planar code `Y` be the oriented planar code `X` with one strand pushed over another,
`a` and `b` being the darts of the new face with two sides and the relabelling `f`, `r` matching
the crossings of `X` with the other crossings of `Y` and carrying the directions.  Let the
strands of `Y` that close up when the face is removed be matched with the new components
without crossings of `X`: for each such component `l` let `u l` be a dart of `Y`, not one of the
four ends of the two sides of the face, whose component meets no crossing other than the two of
the face, different components `l` giving different components of `Y`.  Then the two codes have
the same filtered Lee homology, compatibly with the changes of the label of the circle through a
dart or a component without crossings of `X` and through the corresponding arc of `Y`. -/
theorem filteredEquivOver_of_bigon (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) {a b : Y.1.Dart}
    (hne : a.1 ≠ b.1) (hab : Y.1.edge (Y.1.rot a) = b) (hba : Y.1.edge (Y.1.rot b) = a)
    (hov : Y.1.isOver a ≠ Y.1.isOver b) {f : X.1.Crossing → Y.1.Crossing}
    {r : X.1.Crossing → ZMod 4} (h : Y.1.ErasesVia [a.1, b.1] X.1 f r)
    (hdir : ∀ x i, Y.2.out (f x, i + r x) = X.2.out (x, i)) (u : Fin X.1.loops → Y.1.Dart)
    (hu : ∀ l : Fin X.1.loops, Y.1.loops ≤ l.val →
      u l ≠ a ∧ u l ≠ Y.1.rot a ∧ u l ≠ b ∧ u l ≠ Y.1.rot b)
    (hcl : ∀ l : Fin X.1.loops, Y.1.loops ≤ l.val → ∀ w : Y.1.Dart,
      Y.1.componentOf w = Y.1.componentOf (u l) → w.1 = a.1 ∨ w.1 = b.1)
    (hinj : ∀ l l' : Fin X.1.loops, Y.1.loops ≤ l.val → Y.1.loops ≤ l'.val →
      Y.1.componentOf (u l) = Y.1.componentOf (u l') → l = l') :
    FilteredEquivOver (leeDifferential Y.1) (qFiltration Y.1 Y.2)
      (fun i => leeFlip (erasedArc f r u i)) (leeDifferential X.1) (qFiltration X.1 X.2)
      (fun i => leeFlip (arc X.1 i)) := by
  have hE : Y.1.ErasesCarrying [a.1, b.1] X.1 Y.2.out X.2.out := ⟨f, r, h, hdir⟩
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_add_sign_of_bigon Y.2 a b hab hba hov
  have key := filteredEquivOver_cube_of_bigon hX hY hne hab hba hov h u hu hcl hinj
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have hcard : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List Y.1.Crossing).toFinset.filter fun c' => Y.1.sign Y.2 c' = ε).card =
        1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Y.1.sign_eq_one_or Y.2 a.1 with ha | ha <;>
      rcases Y.1.sign_eq_one_or Y.2 b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hs <;> simp [ha, hb] at hs ⊢
  have hk : (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ)) - 1 =
      ((Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card : ℤ) := by
    rw [hp, hn, hcard 1 (Or.inl rfl), hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  rw [hk] at key
  exact ((((filteredEquivOver_cube Y.2 hY).comap _).symm).trans key).trans
    ((filteredEquivOver_cube X.2 hX).comap _)

end Oriented

section Triangle

variable {D D' : PD} {a b c : D.Dart} {e : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

/-- **The cubes of resolutions of the two diagrams of a third Reidemeister move, with label
changes.**  Let `a`, `b`, `c` be the corner darts of a triangular face of a planar code `D`
whose three sides do not alternate, and let the planar code `D'` be `D` with a strand moved
across the triangle.  The cubes of resolutions of `D` and `D'`, with Lee's structure constants
and the same shift of the degree, have the same filtered homology compatibly with the changes of
the label of the circle through an arc of `D` off the sides of the triangle and through the
corresponding arc of `D'`. -/
theorem filteredEquivOver_cube_of_isFlipVia (hT : KhovanovR3.IsTriangle D a b c)
    (hF : KhovanovR3.IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) (k : ℤ) :
    FilteredEquivOver
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun y : KhovanovR3.Outer D a b c => LinearMap.funLeft ℚ ℚ
        (CubeDegree.flip D.circleOf (KhovanovR3.outerEdge D a b c y)))
      (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D'.State, D'.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun y => LinearMap.funLeft ℚ ℚ
        (CubeDegree.flip D'.circleOf (KhovanovR3.flipOuterEdge Φ hl y))) := by
  classical
  obtain ⟨K, K', Wt, _, _, _, _, _, e₁, e₂, ε, ε', u, hε1, hε1', hu, hε, hε', hB, hK, hK', hW,
    hflip⟩ := KhovanovR3.exists_cube_matchings_of_isFlipVia_flip hT hF hl hD hD' hov
      (m := leeMulCoeff) (Δ := leeComulCoeff) (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩
  choose σK σK' σW h1 h2 h3 h4 h5 h6 h7 using hflip
  have unit : ∀ z : ℤ, z * z = 1 → ∃ v : ℚˣ, (v : ℚ) = z ∧ ((v⁻¹ : ℚˣ) : ℚ) = z := by
    intro z hz
    have hz' : (z : ℚ) * z = 1 := by exact_mod_cast hz
    exact ⟨⟨z, z, hz', hz'⟩, rfl, rfl⟩
  choose εu hεu hεu' using fun k => unit (ε k) (hε1 k)
  choose εu' hεu1 hεu1' using fun k => unit (ε' k) (hε1' k)
  choose uu huu _ using fun w => unit (u w) (hu w)
  have hmono : ∀ {E : Diagram.PD} (hE : E.IsPlanar) (n : ℤ)
      (g g' : Σ s : E.State, E.Circle s → Bool),
      (Matrix.of fun x y : Σ s : E.State, E.Circle s → Bool =>
        (CubeCommutes.cubeIncidence E.circleOf (fun c => E.edgeOf (c, 0))
          (fun c => E.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)) g g' ≠ 0 →
      CubeDegree.qDegree g + n ≤ CubeDegree.qDegree g' + n := by
    intro E hE n g g' hne
    have hne' : CubeCommutes.cubeIncidence E.circleOf (fun c => E.edgeOf (c, 0))
        (fun c => E.edgeOf (c, 2)) leeMulCoeff leeComulCoeff g g' ≠ 0 := by
      intro h0
      apply hne
      simp [Matrix.of_apply, h0]
    have := (CubeDegree.qDegree_of_cubeIncidence_ne_zero E.circleOf (fun c => E.edgeOf (c, 0))
      (fun c => E.edgeOf (c, 2)) E.circleOf_surjective
      (CubeCommutes.mergeOrSplit_of_forall E.circleOf (fun c => E.edgeOf (c, 0))
        (fun c => E.edgeOf (c, 2)) (fun s c hs => hE.circleOf_merge_or_split s c hs))
      leeMulCoeff leeComulCoeff (by decide) (by decide) hne').2
    omega
  exact filteredEquivOver_of_two_matchings
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (hD.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ (fun _ _ => rfl))
    (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (hD'.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ (fun _ _ => rfl))
    e₁ e₂ εu εu'
    (fun k k' => by
      rw [Matrix.of_apply, hε, hεu]
      split <;> simp)
    (fun k k' => by
      rw [Matrix.of_apply, hε', hεu1]
      split <;> simp)
    uu
    (fun w w' => by
      simp only [Matrix.of_apply, hεu', hεu1', huu]
      exact_mod_cast hB w w')
    (fun x => CubeDegree.qDegree x + k) (fun x => CubeDegree.qDegree x + k)
    (fun g g' hne => hmono hD _ g g' hne) (fun g g' hne => hmono hD' _ g g' hne)
    (fun k => by rw [hK]) (fun k => by rw [hK'])
    (fun w => by rw [(hW w).2])
    (fun y => CubeDegree.flipPerm D.circleOf (KhovanovR3.outerEdge D a b c y))
    (fun y => CubeDegree.flipPerm D'.circleOf (KhovanovR3.flipOuterEdge Φ hl y)) σK σK' σW
    (fun y g g' => by
      simp only [Matrix.of_apply, CubeDegree.flipPerm_apply]
      rw [CubeDegree.cubeIncidence_flip D.circleOf _ _ (mergeOrSplit_of_isPlanar hD) leeMulCoeff
        leeComulCoeff (by decide) (by decide) (by decide) (by decide)])
    (fun y g g' => by
      simp only [Matrix.of_apply, CubeDegree.flipPerm_apply]
      rw [CubeDegree.cubeIncidence_flip D'.circleOf _ _ (mergeOrSplit_of_isPlanar hD')
        leeMulCoeff leeComulCoeff (by decide) (by decide) (by decide) (by decide)])
    h1 h2 h3 h4 h5 h6
    (fun y w => Units.ext (by rw [huu, huu, h7]))

end Triangle

section OrientedTriangle

variable {X Y : Σ D : PD, D.Orientation} {a b c : X.1.Dart} {e : X.1.Crossing ≃ Y.1.Crossing}
  {Φ : X.1.Dart ≃ Y.1.Dart}

/-- **Filtered Lee homology and the third Reidemeister move, with label changes.**  Let `a`,
`b`, `c` be the corner darts of a triangular face of an oriented planar code `X` whose three
sides do not alternate, and let the oriented planar code `Y`, with the same numbers of positive
and of negative crossings, be `X` with a strand moved across the triangle.  Then the two codes
have the same filtered Lee homology, compatibly with the changes of the label of the circle
through an arc of `X` off the sides of the triangle and through the corresponding arc of `Y`. -/
theorem filteredEquivOver_of_isFlipVia (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar)
    (hT : KhovanovR3.IsTriangle X.1 a b c) (hF : KhovanovR3.IsFlipVia X.1 Y.1 a b c e Φ)
    (hl : X.1.loops = Y.1.loops)
    (hov : ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c))
    (hpos : (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card =
      (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card)
    (hneg : (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card =
      (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card) :
    FilteredEquivOver (leeDifferential X.1) (qFiltration X.1 X.2)
      (fun y : KhovanovR3.Outer X.1 a b c => leeFlip (KhovanovR3.outerEdge X.1 a b c y))
      (leeDifferential Y.1) (qFiltration Y.1 Y.2)
      (fun y => leeFlip (KhovanovR3.flipOuterEdge Φ hl y)) := by
  have key := filteredEquivOver_cube_of_isFlipVia hT hF hl hX hY hov
    (((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ))
  have key' := (filteredEquivOver_cube Y.2 hY).comap
    (KhovanovR3.flipOuterEdge (a := a) (b := b) (c := c) Φ hl)
  rw [hpos, hneg] at key'
  exact ((((filteredEquivOver_cube X.2 hX).comap
    (KhovanovR3.outerEdge X.1 a b c)).symm).trans key).trans key'

end OrientedTriangle

end KhovanovB
