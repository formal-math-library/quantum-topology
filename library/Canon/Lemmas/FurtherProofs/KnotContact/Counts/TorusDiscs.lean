/-
The discs of a conormal torus are the discs of a link whose chords are pure.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ConormalChain
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CountData
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PunctureFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# Discs of the torus as discs of a link

A disc of a link whose chords go from the knot to the knot has its boundary on the cone over the
conormal torus, since its boundary arcs are connected and begin there.  So it is a disc of the
torus, with the same sign and the same classes.

## Main definitions

* `KnotContact.torusDisc`, `KnotContact.linkDisc`: discs with pure chords as discs of the torus, and
  conversely.
* `KnotContact.torusData`: the choices with which they are counted.

## Main results

* `KnotContact.LinkDisc.mem_conormalCone`: the boundary of discs with pure chords.
* `KnotContact.isGeneric_torusData`: regular data of the torus are generic data of a link.
* `KnotContact.exists_isGeneric_count`: counts of the discs of the torus are counts for a link.
-/

open Filter Function Set Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace ReebChord

theorem range_toLinkChord :
    range (ReebChord.toLinkChord (K := K) p) = {c : LinkChord K p | c.IsPure} :=
  Subset.antisymm (range_subset_iff.2 isPure_toLinkChord) fun c h => ⟨c.toReebChord h, rfl⟩

end ReebChord

namespace LinkDisc

variable (D : LinkDisc K p J)

/-- A boundary point is on an arc. -/
theorem exists_mem_arc {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) : ∃ j, s ∈ D.arc j := by
  by_cases h : ∃ i, s < D.puncture i
  · obtain ⟨i, hi, hm⟩ := wellFounded_lt.has_min {i | s < D.puncture i} h
    refine ⟨i.castSucc, fun l => ⟨fun hl => ?_, fun hl => hi.trans_le
      (D.puncture_strictMono.monotone hl)⟩⟩
    exact (not_lt.1 fun h => hm l h hl).lt_of_ne (hs l).symm
  · push Not at h
    exact ⟨Fin.last _, fun i => ⟨fun _ => (h i).lt_of_ne (hs i).symm,
      fun hi => absurd i.2 (not_lt.2 hi)⟩⟩

/-- **The boundary of a disc with pure chords** is on the cone over the torus. -/
theorem mem_conormalCone (hp : ∀ s, K 0 s ≠ p) (ht : D.top.IsPure) (hc : ∀ i, (D.chord i).IsPure)
    {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) : D.toFun s ∈ conormalCone K := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, R, hR, hp⟩
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  have hu := D.isFramedDisc hF
  obtain ⟨j, hj⟩ := D.exists_mem_arc hs
  have := D.arcEnd_neBot j
  have h := D.tendsto_arcEnd (F := F) (g := fun _ => Prod.fst)
    (f := fun t => unitCovector (D.toFun t)) hu.tendsto_atBot_atTop.2
    (fun i => (hu.tendsto_left_right i).1) j
  refine (D.boundary s hs).resolve_right fun hs => ?_
  have h1 := (D.forall_mem_range_or hp j).resolve_left fun h1 => by
    obtain ⟨t, ht⟩ := h1 s hj
    exact hp t (ht.trans hs.1)
  have h2 := D.fst_mem_of_tendsto (D.arc_mem_arcEnd j) h isClosed_singleton h1
  rw [(hF _).2.1.endAt_fst] at h2
  have h3 (c : LinkChord K p) (hc : c.IsPure) (b : Bool) : (c.endAt b).1 ≠ p := fun h => by
    obtain ⟨t, ht, -⟩ : c.endAt b ∈ unitConormal K := by
      cases b
      exacts [hc.1, hc.2]
    exact hp t (ht.trans h)
  refine h3 _ ?_ _ h2
  rw [arcTarget]
  split
  exacts [hc _, ht]

end LinkDisc

section Disc

variable {W : LinkRule K p J} {cap : ReebChord K → EndOperator} (hp : ∀ s, K 0 s ≠ p)

/-- A disc of the link with pure chords as a disc of the torus. -/
def torusDisc (t : (linkKind W (ReebChord.toLinkChord p) cap).Disc) : ConeDisc K J where
  arity := t.1.arity
  puncture := t.1.puncture
  puncture_strictMono := t.1.puncture_strictMono
  toFun := t.1.toFun
  positive := t.2.1.1
  negative := t.2.1.2
  contDiffOn := t.1.contDiffOn
  fibre_ne_zero := t.1.fibre_ne_zero
  holomorphic := t.1.holomorphic
  boundary _ := t.1.mem_conormalCone hp (t.2.2.1 ▸ ReebChord.isPure_toLinkChord _)
    fun i => (t.2.2.2 i).2 ▸ ReebChord.isPure_toLinkChord _
  asymptotic_positive := isAsymptoticToCylinder_chordCylinder_iff.1 (by
    have h := t.1.asymptotic_top
    rwa [t.2.2.1] at h)
  asymptotic_negative i := isAsymptoticToCylinder_chordCylinder_iff.1 (by
    have h := t.1.asymptotic i
    rwa [(t.2.2.2 i).1, (t.2.2.2 i).2] at h)
  cylindrical := t.1.cylindrical

/-- A disc of the torus as a disc of the link. -/
def linkDisc (D : ConeDisc K J) : (linkKind W (ReebChord.toLinkChord p) cap).Disc :=
  ⟨D.toLinkDisc p, (D.positive, D.negative), rfl, fun _ => ⟨rfl, rfl⟩⟩

variable (t : (linkKind W (ReebChord.toLinkChord p) cap).Disc)

include hp in
/-- The frames of the boundary spaces agree. -/
private theorem coneFrame_eq (s : ℝ) (hs : ∀ i, s ≠ t.1.puncture i) :
    coneFrame K (t.1.toFun s) = linkFrame K p (t.1.toFun s) := by
  obtain ⟨-, r, hr, -⟩ := (torusDisc hp t).boundary s hs
  exact (if_neg fun h => hp r (hr.trans h)).symm

/-- The radial vectors of a pure chord agree. -/
private theorem radial_eq {c : LinkChord K p} {a : ReebChord K} (h : c = a.toLinkChord p) :
    c.radial J = radialVector J a := by
  subst h
  rfl

/-- The two discs are regular together. -/
theorem isRegular_torusDisc : (torusDisc hp t).IsRegular ↔ t.1.IsRegular := by
  rw [LinkDisc.isRegular_iff, radial_eq t.2.2.1]
  exact FramedTarget.isRegular_congr_boundary (T := linkTarget K p J) (coneFrame_eq hp t) _

/-- **The two discs have the same signs.** -/
theorem hasSign_torusDisc {cap : ∀ c : ReebChord K, FramedCapping J c}
    (t : (linkKind W (ReebChord.toLinkChord p) fun c => (cap c).toEndOperator).Disc) (σ : ℤˣ) :
    (torusDisc hp t).HasFramedSign cap σ ↔
      (linkKind W (ReebChord.toLinkChord p) fun c => (cap c).toEndOperator).HasSign t σ := by
  change _ ↔ (linkTarget K p J).HasSign t.1.puncture t.1.toFun (t.1.top.radial J)
    ((linkTarget K p J).symmetryFields t.1.puncture t.1.toFun) (cap t.2.1.1).toEndOperator
      (fun i => (cap (t.2.1.2 i)).toEndOperator) σ
  rw [radial_eq t.2.2.1, ConeDisc.hasFramedSign_iff]
  exact FramedTarget.hasSign_congr_boundary (T := linkTarget K p J) (B := coneFrame K)
    (coneFrame_eq hp t) _ t.1.puncture_strictMono.injective _ _ _ σ

end Disc

variable (S : LinkCoordinates K p) (path : ∀ c : ReebChord K, FramedPath K S.normal c)
  (cap : ∀ c : ReebChord K, FramedCapping J c)

open Classical in
/-- The choices with which the discs of the torus are counted as choices for a link. -/
def torusData : CountData K p (ReebChord K) where
  coordinates := S
  framing c := if h : c.IsPure then (path (c.toReebChord h)).framedChord S else
    (S.exists_isChordFraming (exists_isEndCoordinates S.isSeifertNormal p).choose_spec).choose c
  exponent := AddMonoidHom.id ℤ
  chord := ReebChord.toLinkChord p
  cap c := (cap c).toEndOperator

variable {S path cap}

/-- The framed chords of the torus are those of the framed paths. -/
theorem torusData_framing (c : ReebChord K) :
    (torusData S path cap).framing (c.toLinkChord p) = (path c).framedChord S :=
  dif_pos c.isPure_toLinkChord

/-- **The two discs have the same classes.** -/
theorem hasArcs_torusDisc (t : ((torusData S path cap).kind J).Disc)
    {β : Fin (t.1.arity + 1) → Multiplicative (ℤ × ℤ)} {m : ℤ} :
    (knotKind S.isSeifertNormal cap path).HasArcs (torusDisc S.ne t) β m ↔
      ((torusData S path cap).kind J).HasArcs t β m := by
  set D := torusDisc S.ne t with hD
  have he : (fun i => bif t.1.isPositive i then
      ((torusData S path cap).framing (t.1.chord i)).reverse else
        (torusData S path cap).framing (t.1.chord i)) =
      fun i => (path (D.negative i)).framedChord S := funext fun i => by
    have h := t.2.2.2 i
    rw [h.1, h.2]
    exact torusData_framing _
  have hc : (torusData S path cap).framing t.1.top = (path D.positive).framedChord S :=
    (congrArg (torusData S path cap).framing t.2.2.1).trans (torusData_framing _)
  change _ ↔ ∃ A, S.HasClasses t.1.toFun t.1.puncture _ _ A ∧ _
  rw [he, hc]
  constructor
  · rintro ⟨A', n, hA', hn, hβ, hm⟩
    obtain ⟨A, hA⟩ := (D.isFramedDisc S path).exists_hasClasses D.puncture_strictMono
    obtain ⟨h1, h2⟩ := D.hasFramedWeight_of_hasClasses S path hA
    refine ⟨A, hA, ?_, ?_⟩
    · rw [hβ, hasArcClasses_eq D hA' h1]
      rfl
    · rw [hm, hasFramedWeight_eq D hn h2]
      rfl
  · rintro ⟨A, hA, hβ, hm⟩
    obtain ⟨h1, h2⟩ := D.hasFramedWeight_of_hasClasses S path hA
    exact ⟨_, _, h1, h2, hβ, hm⟩

/-- The two discs are rigid together. -/
theorem isRigid_torusDisc (t : ((torusData S path cap).kind J).Disc) :
    (torusDisc S.ne t).IsRigid ↔ ((torusData S path cap).kind J).IsRigid t := by
  change _ ↔ (t.2.1.1.toLinkChord p).degree = ∑ i, ((t.2.1.2 i).toLinkChord p).degree + 1
  simp only [ReebChord.degree_toLinkChord]
  rfl

/-- The framed chord of a framed path is that of its cylinder. -/
theorem isOver_framedChord {c : ReebChord K} (γ : FramedPath K S.normal c) :
    (γ.framedChord S).IsOver ((c.toLinkChord p).cylinder false) := fun w _ => by
  obtain ⟨-, -, h, -⟩ := c.start_mem
  have h1 : (c.toLinkChord p).cylinder false w = scaleFibre (Real.exp (c.length / Real.pi * w.re))
      (reebFlow (w.im / Real.pi * c.length) c.start) := rfl
  have h2 : ‖(reebFlow (w.im / Real.pi * c.length) c.start).2‖ = 1 := h
  rw [h1, unitCovector_scaleFibre (Real.exp_pos _)]
  exact ⟨smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero)),
    c.unitCovector_curve _⟩

/-- A capping operator of a chord of the torus is one of the chord of the link. -/
theorem isCapping_toEndOperator (hp : ∀ s, K 0 s ≠ p) {c : ReebChord K} (C : FramedCapping J c) :
    IsCapping J (c.toLinkChord p) C.toEndOperator := by
  obtain ⟨R, h1, h2, h3⟩ := C.static
  have h (x : Phase) (hx : x ∈ unitConormal K) : linkCondition K p J x = coneCondition K J x := by
    obtain ⟨s, hs, -⟩ := hx
    exact congrArg _ (if_neg fun h => hp s (hs.trans h))
  refine ⟨congrArg (· + 2) c.degree_toLinkChord.symm, ⟨C.cylindrical, max R 1, by positivity,
    fun s hs => ?_, fun s hs => ?_, fun z hz hR => h3 z hz ((le_max_left _ _).trans hR)⟩,
    C.contDiff_frame, C.totallyReal, C.contDiffOn_potential, C.isFraming⟩
  · exact (h1 s ((le_max_left _ _).trans hs)).trans (h _ c.start_mem).symm
  · exact (h2 s (hs.trans (neg_le_neg (le_max_left _ _)))).trans (h _ c.finish_mem).symm

/-- **Regular data of the torus are generic data of a link.** -/
theorem isGeneric_torusData (hJ : IsStandardRegular K J) (hp : HasMorseLinkChords K p) :
    (torusData S path cap).IsGeneric J where
  injective := ReebChord.toLinkChord_injective
  range_eq := .inl ReebChord.range_toLinkChord
  isAdmissible := hJ.admissible
  hasMorseLinkChords := hp
  framing c := by
    by_cases h : c.IsPure
    · rw [show (torusData S path cap).framing c = _ from dif_pos h]
      exact ⟨(path _).isExact_framedChord S, isOver_framedChord (path (c.toReebChord h))⟩
    · rw [show (torusData S path cap).framing c = _ from dif_neg h]
      have h := (S.exists_isChordFraming
        (exists_isEndCoordinates S.isSeifertNormal p).choose_spec).choose_spec c
      exact ⟨h.1, h.2.1⟩
  isCapping c := isCapping_toEndOperator S.ne (cap c)
  isRegular t := (isRegular_torusDisc S.ne t).1 (hJ.transverse.2 _)

/-- A count of the discs of the torus as one of the discs of the link. -/
def linkCount (C : (knotKind S.isSeifertNormal cap path).Count) :
    ((torusData S path cap).kind J).Count where
  index := C.index
  fintype := C.fintype
  disc i := linkDisc (C.disc i)
  sign := C.sign
  arc := C.arc
  fibre := C.fibre
  top_eq := C.top_eq
  isRigid i := (isRigid_torusDisc (linkDisc (C.disc i))).1 (C.isRigid i)
  hasSign i := (hasSign_torusDisc S.ne (linkDisc (C.disc i)) _).1 (C.hasSign i)
  hasArcs i := (hasArcs_torusDisc (linkDisc (C.disc i))).1 (C.hasArcs i)
  injective := C.injective
  exists_isSame t ht := C.exists_isSame (torusDisc S.ne t) ((isRigid_torusDisc t).2 ht)

/-- A count of the discs of the link with pure chords as one of the discs of the torus. -/
def torusCount (C : ((torusData S path cap).kind J).Count) :
    (knotKind S.isSeifertNormal cap path).Count where
  index := C.index
  fintype := C.fintype
  disc i := torusDisc S.ne (C.disc i)
  sign := C.sign
  arc := C.arc
  fibre := C.fibre
  top_eq := C.top_eq
  isRigid i := (isRigid_torusDisc (C.disc i)).2 (C.isRigid i)
  hasSign i := (hasSign_torusDisc S.ne (C.disc i) _).2 (C.hasSign i)
  hasArcs i := (hasArcs_torusDisc (C.disc i)).2 (C.hasArcs i)
  injective := C.injective
  exists_isSame D hD := C.exists_isSame (linkDisc D) ((isRigid_torusDisc (linkDisc D)).1 hD)

/-- A count of the discs of a conormal torus is one of the discs of a link with pure chords. -/
theorem exists_isGeneric_count (hJ : IsStandardRegular K J) (hp : HasMorseLinkChords K p)
    {N : ℝ → Space} {hN : IsSeifertNormal K N} {cap : ∀ c : ReebChord K, FramedCapping J c}
    {path : ∀ c, FramedPath K N c} (C : (knotKind hN cap path).Count) :
    ∃ (M : CountData K p (ReebChord K)) (C' : (M.kind J).Count), M.IsGeneric J ∧
      M.chord = ReebChord.toLinkChord p ∧ M.exponent = AddMonoidHom.id ℤ ∧
        (M.cap = fun c => (cap c).toEndOperator) ∧ C'.toDiscCount.value = C.toDiscCount.value := by
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  exact ⟨torusData ⟨N, hN, R, hR, hp.notMem⟩ path cap, linkCount C, isGeneric_torusData hJ hp,
    rfl, rfl, rfl, rfl⟩

end KnotContact

end
