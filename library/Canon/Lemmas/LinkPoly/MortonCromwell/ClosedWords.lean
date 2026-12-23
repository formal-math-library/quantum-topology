/-
The diagrams of the Conway and Kinoshita–Terasaka knots as closed braids.
-/
import Canon.Knot.ConwayKnot
import Canon.Knot.SphereMirror
import Canon.Lemmas.Braid.CyclicRewrite
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.ReidemeisterOfProjections
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror
import Canon.Lemmas.LinkPoly.MortonCromwell.Words

/-!
# The two knots as closed braids on four strands

The mirrored diagram of the Conway knot is a closed braid on four strands, and that of the
Kinoshita–Terasaka knot becomes one by a single Vogel step.  Lists of moves on cyclic words, with
one stabilisation and one destabilisation for the second knot, carry these braids to
`conwayWord` and `kinoshitaTerasakaWord`.

## Main results

* `LinkPoly.MortonCromwell.exists_closureDiagram_of_isConwayKnot`: the mirror image of a Conway
  knot, with one of its directions, has the closure of `conwayWord` as a diagram.
* `LinkPoly.MortonCromwell.exists_closureDiagram_of_isKinoshitaTerasakaKnot`: the same for the
  Kinoshita–Terasaka knot.
-/

open scoped Manifold

namespace LinkPoly.MortonCromwell

open Diagram Braid

/-! ### Braids and diagrams of knots -/

variable {n : ℕ} {P : PD} {o : P.Orientation}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot with a diagram that is the closure diagram of a word, up to relabelling, is a closure
of the word. -/
theorem isClosure_of_isoCarrying {w : List (Fin (n - 1) × Bool)} (h : P.IsDiagramOf o L)
    (hi : PD.IsoCarrying P (closureDiagram w) o.out (closureOrientation w).out) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L := by
  have hc := h.of_isoCarrying hi
  obtain ⟨B, hB⟩ := ClosedBraid.exists_isClosedBraid_of_card w hc.toSphere.card_component
  exact (ClosedBraid.isClosure_of_isClosedBraid hB).of_equivalent (hB.isDiagramOf.equivalent hc)

/-- A knot that is a closure of a word has the closure diagram of this word as a diagram. -/
theorem isDiagramOf_of_isClosure {w : List (Fin (n - 1) × Bool)}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) :
    (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  obtain ⟨B, hB⟩ := ClosedBraid.exists_isClosedBraid w
  have hm : ClosedBraid.numCycles (strandPerm w) = 1 :=
    (ClosedBraid.isClosure_of_isClosedBraid hB).card_eq.symm.trans h.card_eq
  revert B hB
  rw [hm]
  intro B hB
  exact hB.isDiagramOf.of_isotopic
    (Knot.Link.equivalent_iff_isotopic_of_one.1
      ((ClosedBraid.isClosure_of_isClosedBraid hB).equivalent h))

/-- Moves on cyclic words followed by a turn keep the closures. -/
theorem isClosure_of_rewrite_rotate {w w' : List (Fin (n - 1) × Bool)}
    {ms : List (ℕ × ℕ × List (Fin (n - 1) × Bool))} {k : ℕ}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L)
    (hms : (cyclicRewrite w ms).map (List.rotate · k) = some w') :
    IsClosure (BraidGroup.mk n (FreeGroup.mk w')) L := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hms
  exact (h.of_cyclicRewrite hu).rotate k

/-- If some direction of a code gives a diagram of a knot of the sphere, then the mirrored code,
with any of its directions, is a diagram of the mirror image of the knot or of its reverse. -/
theorem exists_isDiagramOf_mirror {K : Knot.Link (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : ∃ o : P.Orientation, P.IsDiagramOfSphere o K) (t : P.mirror.Orientation) :
    ∃ (L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (t' : P.mirror.Orientation), (K' = K.sphereMirror ∨ K' = K.sphereMirror.reverse) ∧
        K'.IsotopicB L₁.toSphere ∧ (∀ d, t'.out d = t.out d) ∧ P.mirror.IsDiagramOf t' L₁ := by
  obtain ⟨o, L, hK, hL⟩ := h
  have hm := hL.mirror
  have hiso : K.sphereMirror.IsotopicB L.mirror.toSphere := by
    rw [toSphere_mirror]
    exact isotopic_sphereMirror hK
  rcases P.mirror.out_eq_or_ne_of_numComponents_eq_one hm.numComponents_eq _ t with hd | hd
  · exact ⟨L.mirror, _, _, Or.inl rfl, hiso, hd, hm⟩
  · refine ⟨L.mirror.reverse, _, t, Or.inr rfl, ?_, fun _ => rfl,
      hm.reverse fun d => Bool.eq_not.2 fun e => hd d e.symm⟩
    rw [Knot.Link.toSphere_reverse]
    exact hiso.reverse

/-- An orientation of a code without free circles is fixed by the directions of its darts. -/
theorem orientation_eq {t t' : P.Orientation} (hl : P.loops = 0)
    (h : ∀ d, t'.out d = t.out d) : t' = t := by
  obtain ⟨o₁, _, _, l₁⟩ := t
  obtain ⟨o₂, _, _, l₂⟩ := t'
  obtain rfl : o₂ = o₁ := funext h
  have : IsEmpty (Fin P.loops) := hl ▸ Fin.isEmpty'
  obtain rfl : l₂ = l₁ := Subsingleton.elim _ _
  rfl

/-! ### The Conway knot -/

/-- The directions on the mirrored diagram of the Conway knot in which it is a closed braid. -/
def conwayOut : Fin 11 → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, false, true], ![true, true, false, false],
    ![true, true, false, false], ![true, true, false, false], ![true, false, false, true],
    ![true, false, false, true], ![true, false, false, true], ![true, true, false, false],
    ![true, false, false, true], ![true, true, false, false]]

/-- The mirrored diagram of the Conway knot, directed by `conwayOut`. -/
def conwayMirrorOrientation : Knot.conwayKnotDiagram.mirror.Orientation where
  out d := conwayOut d.1 d.2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The word of the mirrored diagram of the Conway knot. -/
def conwayTableWord : List (Fin (4 - 1) × Bool) :=
  [(0, false), (1, true), (1, true), (1, true), (0, false), (2, true), (1, false), (2, true),
    (1, false), (1, false), (2, true)]

/-- The moves from `conwayTableWord` to `conwayWord`. -/
def conwayMoves : List (ℕ × ℕ × List (Fin (4 - 1) × Bool)) :=
  [(0, 0, [(1, true), (1, false)]), (1, 0, [(2, true), (2, false)]),
    (13, 3, [(1, true), (2, true), (1, true)]), (14, 2, []), (2, 0, [(2, true), (2, false)]),
    (13, 3, [(1, true), (2, true), (1, true)]), (14, 2, []), (11, 0, [(2, true), (2, false)]),
    (1, 0, [(1, true), (1, false)]), (1, 3, [(2, false), (1, false), (2, false)]), (2, 2, []),
    (13, 0, [(1, true), (1, false)]), (1, 3, [(2, false), (1, false), (2, false)]), (2, 2, []),
    (14, 2, []), (7, 2, [(2, true), (0, false)]), (1, 2, [(2, true), (0, false)]),
    (7, 0, [(0, true), (0, false)]), (1, 3, [(1, false), (0, false), (1, false)]), (2, 2, []),
    (9, 2, [(0, true), (2, false)]), (12, 2, [(0, true), (2, false)]),
    (12, 2, [(0, true), (2, false)]), (10, 0, [(1, true), (1, false)]),
    (1, 0, [(0, true), (0, false)]), (1, 3, [(1, false), (0, false), (1, false)]), (2, 2, []),
    (2, 0, [(1, true), (1, false)]), (15, 3, [(0, true), (1, true), (0, true)]), (16, 2, []),
    (14, 2, []), (5, 0, [(0, true), (0, false)]), (1, 3, [(1, false), (0, false), (1, false)]),
    (2, 2, []), (11, 0, [(0, true), (0, false)]), (1, 3, [(1, false), (0, false), (1, false)]),
    (2, 2, []), (12, 2, [(2, true), (0, false)]), (1, 2, [(2, true), (0, false)]),
    (4, 0, [(1, true), (1, false)]), (13, 3, [(0, true), (1, true), (0, true)]), (14, 2, []),
    (7, 2, [(0, true), (2, false)]), (1, 2, [(0, true), (2, false)]),
    (1, 0, [(1, true), (1, false)]), (1, 3, [(2, false), (1, false), (2, false)]), (2, 2, []),
    (2, 0, [(2, true), (2, false)]), (13, 3, [(1, true), (2, true), (1, true)]), (14, 2, []),
    (12, 2, []), (7, 2, [(0, true), (2, false)]), (1, 2, [(0, true), (2, false)]),
    (9, 2, [(0, true), (2, false)]), (1, 2, [(0, true), (2, false)])]

/-- The mirrored diagram of the Conway knot is the closed braid of `conwayTableWord`. -/
theorem isoCarrying_conwayTableWord :
    PD.IsoCarrying Knot.conwayKnotDiagram.mirror (closureDiagram conwayTableWord)
      conwayMirrorOrientation.out (closureOrientation conwayTableWord).out :=
  ⟨by decide +kernel,
    (⟨![2, 0, 3, 1, 10, 6, 4, 8, 5, 9, 7], ![1, 3, 0, 2, 6, 8, 5, 10, 7, 9, 4],
      by decide, by decide⟩ : Fin 11 ≃ Fin 11),
    (![3, 0, 3, 3, 3, 0, 0, 0, 3, 0, 3] : Fin 11 → ZMod 4),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The Conway knot as a closed braid.**  The mirror image of a Conway knot, with one of its
directions, has the closure of `conwayWord` as a diagram. -/
theorem exists_closureDiagram_of_isConwayKnot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsConwayKnot K) :
    ∃ K', (K' = K.sphereMirror ∨ K' = K.sphereMirror.reverse) ∧
      (closureDiagram conwayWord).IsDiagramOfSphere (closureOrientation conwayWord) K' := by
  obtain ⟨L₁, K', t', hK', hiso, ht, hd⟩ := exists_isDiagramOf_mirror h conwayMirrorOrientation
  obtain rfl := orientation_eq (by decide +kernel) ht
  have h₁ := isClosure_of_isoCarrying hd isoCarrying_conwayTableWord
  have h₂ : IsClosure (BraidGroup.mk 4 (FreeGroup.mk conwayWord)) L₁ :=
    isClosure_of_rewrite_rotate (k := 10) h₁ (ms := conwayMoves) (by decide +kernel)
  exact ⟨K', hK', L₁, hiso, isDiagramOf_of_isClosure h₂⟩

/-! ### The Kinoshita–Terasaka knot -/

/-- The directions on the mirrored diagram of the Kinoshita–Terasaka knot for the Vogel step. -/
def kinoshitaTerasakaOut : Fin 11 → Fin 4 → Bool :=
  ![![false, true, true, false], ![false, false, true, true], ![false, true, true, false],
    ![false, false, true, true], ![false, false, true, true], ![false, true, true, false],
    ![false, false, true, true], ![false, true, true, false], ![false, false, true, true],
    ![false, true, true, false], ![false, false, true, true]]

/-- The mirrored diagram of the Kinoshita–Terasaka knot, directed by `kinoshitaTerasakaOut`. -/
def kinoshitaTerasakaMirrorOrientation : Knot.kinoshitaTerasakaDiagram.mirror.Orientation where
  out d := kinoshitaTerasakaOut d.1 d.2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The two arcs of the defect of the directed mirrored diagram. -/
theorem isDefectPair_kinoshitaTerasaka :
    Knot.kinoshitaTerasakaDiagram.mirror.IsDefectPair kinoshitaTerasakaMirrorOrientation
      (((1 : Fin 11), (1 : ZMod 4))) (((5 : Fin 11), (0 : ZMod 4))) := by
  refine ⟨⟨(2 : ℕ), by decide +kernel⟩, by decide +kernel, fun hc => ?_⟩
  let g : Knot.kinoshitaTerasakaDiagram.mirror.Dart → Bool := fun d =>
    decide (((d.1 : ℕ), (d.2 : ZMod 4).val) ∈ [(1, 1), (8, 1), (10, 1)])
  have hg : ∀ d, g (Knot.kinoshitaTerasakaDiagram.mirror.seifertPerm
      kinoshitaTerasakaMirrorOrientation d) = g d := by decide +kernel
  obtain ⟨i, hi⟩ := hc.exists_pow_eq'
  have hp : ∀ (j : ℕ) d, g (((Knot.kinoshitaTerasakaDiagram.mirror.seifertPerm
      kinoshitaTerasakaMirrorOrientation) ^ j) d) = g d := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun d => by rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
  have := congrArg g hi.2
  rw [hp] at this
  revert this
  decide +kernel

/-- The word of the mirrored diagram after the Vogel step. -/
def kinoshitaTerasakaTableWord : List (Fin (4 - 1) × Bool) :=
  [(0, false), (1, false), (2, true), (2, true), (2, true), (1, false), (0, true), (1, true),
    (2, false), (2, false), (1, true), (2, false), (1, true)]

/-- The moves on four strands before the stabilisation. -/
def kinoshitaTerasakaMoves : List (ℕ × ℕ × List (Fin (4 - 1) × Bool)) :=
  [(8, 0, [(0, true), (0, false)]), (13, 3, [(1, true), (0, true), (1, true)]), (14, 2, []),
    (2, 2, [(2, false), (0, false)]), (1, 2, [(2, false), (0, false)]),
    (7, 0, [(0, false), (0, true)]), (13, 3, [(1, false), (0, false), (1, false)]), (14, 2, []),
    (2, 2, [(2, true), (0, true)]), (1, 2, [(2, true), (0, true)]), (1, 2, [(2, true), (0, true)]),
    (8, 2, [(0, false), (2, false)]), (1, 0, [(1, true), (1, false)]),
    (1, 3, [(2, false), (1, false), (2, false)]), (2, 2, []), (11, 0, [(1, true), (1, false)]),
    (1, 3, [(2, false), (1, false), (2, false)]), (2, 2, []), (11, 0, [(1, true), (1, false)]),
    (1, 3, [(2, false), (1, false), (2, false)]), (2, 2, []), (9, 0, [(0, true), (0, false)]),
    (1, 0, [(1, true), (1, false)]), (15, 3, [(0, true), (1, true), (0, true)]), (16, 2, []),
    (2, 0, [(0, true), (0, false)]), (1, 3, [(1, false), (0, false), (1, false)]), (2, 2, []),
    (13, 0, [(0, true), (0, false)]), (1, 3, [(1, false), (0, false), (1, false)]), (2, 2, []),
    (14, 2, [(2, false), (0, false)]), (1, 0, [(1, true), (1, false)]),
    (1, 3, [(0, false), (1, false), (0, false)]), (2, 2, []), (13, 0, [(1, true), (1, false)]),
    (1, 3, [(0, false), (1, false), (0, false)]), (2, 2, []), (14, 2, []),
    (12, 2, [(2, false), (0, false)]), (1, 2, [(2, false), (0, false)]),
    (6, 0, [(1, true), (1, false)]), (13, 3, [(0, true), (1, true), (0, true)]),
    (14, 3, [(0, true), (1, true), (0, true)]), (14, 2, []), (2, 0, [(1, true), (1, false)]),
    (13, 3, [(0, true), (1, true), (0, true)]), (14, 2, [])]

/-- The word on four strands that is stabilised. -/
def kinoshitaTerasakaStabilisedWord : List (Fin (4 - 1) × Bool) :=
  [(2, false), (1, true), (0, true), (1, false), (0, true), (1, false), (0, true), (0, true),
    (1, false), (2, false), (1, true), (1, true), (2, false)]

/-- The moves on five strands. -/
def kinoshitaTerasakaFiveMoves : List (ℕ × ℕ × List (Fin (5 - 1) × Bool)) :=
  [(12, 3, [(3, false), (2, false), (3, false)]), (2, 2, [(1, true), (3, false)]),
    (1, 2, [(0, true), (3, false)]), (1, 2, [(1, false), (3, false)]),
    (1, 2, [(0, true), (3, false)]), (1, 2, [(1, false), (3, false)]),
    (1, 2, [(0, true), (3, false)]), (1, 2, [(0, true), (3, false)]),
    (5, 2, [(3, false), (1, true)]), (13, 2, [(3, false), (1, true)]),
    (11, 2, [(1, false), (3, false)]), (1, 3, [(2, false), (3, false), (2, false)])]

/-- The word on four strands that is left by the destabilisation. -/
def kinoshitaTerasakaDestabilisedWord : List (Fin (4 - 1) × Bool) :=
  [(2, false), (1, true), (1, true), (2, false), (1, true), (0, true), (1, false), (0, true),
    (1, false), (0, true), (0, true), (1, false), (2, false)]

/-- **The Kinoshita–Terasaka knot as a closed braid.**  The mirror image of a Kinoshita–Terasaka
knot, with one of its directions, has the closure of `kinoshitaTerasakaWord` as a diagram. -/
theorem exists_closureDiagram_of_isKinoshitaTerasakaKnot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsKinoshitaTerasakaKnot K) :
    ∃ K', (K' = K.sphereMirror ∨ K' = K.sphereMirror.reverse) ∧
      (closureDiagram kinoshitaTerasakaWord).IsDiagramOfSphere
        (closureOrientation kinoshitaTerasakaWord) K' := by
  obtain ⟨L₁, K', t', hK', hiso, ht, hd⟩ :=
    exists_isDiagramOf_mirror h kinoshitaTerasakaMirrorOrientation
  obtain rfl := orientation_eq (by decide +kernel) ht
  have hv : PD.IsVogelStep ⟨_, kinoshitaTerasakaMirrorOrientation⟩
      ⟨isDefectPair_kinoshitaTerasaka.push false,
        isDefectPair_kinoshitaTerasaka.pushOrientation false⟩ :=
    ⟨_, _, false, isDefectPair_kinoshitaTerasaka, rfl⟩
  obtain ⟨m, M, hM⟩ := (isDefectPair_kinoshitaTerasaka.push false).exists_isDiagramOf
    (isDefectPair_kinoshitaTerasaka.pushOrientation false)
  obtain rfl : m = 1 := by
    rw [← hM.numComponents_eq, ← hv.numComponents_eq, hd.numComponents_eq]
  have hd' := hM.of_isotopic (Knot.Link.equivalent_iff_isotopic_of_one.1 (hv.equivalent hd hM).symm)
  have h₁ : IsClosure (BraidGroup.mk 4 (FreeGroup.mk kinoshitaTerasakaTableWord)) L₁ :=
    isClosure_of_isoCarrying hd' ⟨by decide +kernel,
      (⟨![5, 7, 11, 2, 4, 1, 3, 9, 12, 8, 10, 0, 6], ![11, 5, 3, 6, 4, 0, 12, 1, 9, 7, 10, 2, 8],
        by decide, by decide⟩ : Fin 13 ≃ Fin 13),
      (![2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 0] : Fin 13 → ZMod 4),
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  have h₂ : IsClosure (BraidGroup.mk 4 (FreeGroup.mk kinoshitaTerasakaStabilisedWord)) L₁ :=
    isClosure_of_rewrite_rotate (k := 12) h₁ (ms := kinoshitaTerasakaMoves) (by decide +kernel)
  have h₃ := h₂.stabilise (3 : Fin (4 + 1 - 1)) rfl false
  rw [← BraidGroup.mk_map_liftLetter_append] at h₃
  have h₄ : IsClosure (BraidGroup.mk (4 + 1) (FreeGroup.mk
      (kinoshitaTerasakaDestabilisedWord.map liftLetter ++
        [((3 : Fin (4 + 1 - 1)), false)]))) L₁ :=
    isClosure_of_rewrite_rotate (k := 2) h₃ (ms := kinoshitaTerasakaFiveMoves)
      (by decide +kernel)
  rw [BraidGroup.mk_map_liftLetter_append] at h₄
  have h₅ : IsClosure (BraidGroup.mk 4 (FreeGroup.mk kinoshitaTerasakaWord)) L₁ :=
    isClosure_of_rewrite_rotate (k := 9)
      (IsClosure.destabilise (n := 4) (3 : Fin (4 + 1 - 1)) rfl false h₄)
      (ms := []) (by decide +kernel)
  exact ⟨K', hK', L₁, hiso, isDiagramOf_of_isClosure h₅⟩

end LinkPoly.MortonCromwell
