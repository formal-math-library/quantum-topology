import Canon.Lemmas.WFoam.SKTG.OpenedUnzipActs

/-!
# The operations of knotted graphs read on foams

The map `a` on diagrams carries the unzip of a knotted graph, at every end and for all directions
of the edges, to the unzip of foams at the same end: the two diagrams are equal up to the order
of the edges and of the closed components.

## Main results

* `FurtherTheory.FoamMapOps.same_toFoam_unzip`: the unzip read on foams.
* `FurtherTheory.FoamMapOps.mk_eq_of_same`: diagrams that are equal on a skeleton are one foam.
-/

namespace FurtherTheory.FoamMapOps

open WFoamB WFoamB.Diagram WFoamB.SKTG
open WFoamB.IsFoamOf (toFoam foamType)

variable {σ : Type} {d : WFoamB.Diagram σ} {v v' : ℕ} {w : List Mark}

/-- Valid diagrams that are the same on a skeleton have one class. -/
theorem mk_eq_of_same {a b : WFoamB.Diagram Bool} (ha : a.Valid) (hb : b.Valid) (h : Same a b) :
    (Quot.mk _ a : FoamClass ORel ofoamAux) = Quot.mk _ b :=
  Quot.sound fun _ _ hM _ _ _ => hM a b ⟨ha, hb, Or.inl h⟩

/-- The disc unzip changes nothing when there are no caps. -/
theorem discUnzip_of_caps_eq_zero {d : WFoamB.Diagram Bool} (hd : d.HasSkeleton) (hc : d.caps = 0)
    (ε : End) : discUnzip ε d = d := by
  have hno : ∀ s ∈ d.strands, ∀ c, s.1 ≠ End.cap c ∧ s.2.2 ≠ End.cap c := by
    intro s hs c
    have key : ∀ η ∈ [s.1, s.2.2], η ≠ End.cap c := fun η hη he => by
      have hmem := hd.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, hη⟩)
      have := lt_of_cap_mem_skeletonEnds (he ▸ hmem)
      omega
    exact ⟨key _ List.mem_cons_self, key _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rcases ε with i | ⟨v, l⟩ | c
  · rfl
  · unfold discUnzip
    by_cases hl : l = 0
    · simp only
      rw [if_pos hl]
      split
      · unfold discUnzipFrom
        split
        · next h => exact absurd rfl ((hno _ (List.mem_of_find?_eq_some h) _).2)
        · rfl
      · next h => exact absurd rfl ((hno _ (List.mem_of_find?_eq_some h) _).1)
      · rfl
    · exact if_neg hl
  · rfl

/-- The unzip of a diagram without caps is the unzip of an edge between two vertices. -/
theorem unzipAt_of_caps_eq_zero {d : WFoamB.Diagram Bool} (hd : d.HasSkeleton) (hc : d.caps = 0)
    (ε : End) : WFoamB.unzipAt ε d = WFoamB.unzip ε d := by
  unfold WFoamB.unzipAt
  split_ifs with h
  · rw [discUnzip_of_caps_eq_zero hd hc ε, h]
  · rfl

/-- An unzip from a vertex that does not apply changes nothing. -/
theorem unzipFrom_eq_self {d : WFoamB.Diagram Bool} {u : ℕ}
    (h : ¬ ∃ v' w, d.strandFrom (End.leg u 0) = some (End.leg u 0, w, End.leg v' 0) ∧
      Unzippable u v' d) : SKTG.unzipFrom u d = d := by
  unfold SKTG.unzipFrom
  split
  · rename_i x w v' l hs
    rw [if_neg]
    rintro ⟨rfl, hu⟩
    obtain rfl : x = End.leg u 0 := of_decide_eq_true
      (List.find?_some (p := fun t : Strand => decide (t.1 = End.leg u 0)) hs)
    exact h ⟨v', w, hs, hu⟩
  · rfl

/-- The foam of a graph has the edge ends of the graph, with the legs exchanged. -/
theorem isSome_toFoam (d : WFoamB.Diagram σ) (ε : End) :
    ((toFoam d).strandFrom (flipEnd (foamType d) ε)).isSome = (d.strandFrom ε).isSome ∧
      (toFoam d).isOut (flipEnd (foamType d) ε) = d.isOut ε :=
  ⟨isSome_strandFrom_relabel _ d _,
    (congrArg Option.isSome (strandInto_mapEnds (flipEnd_injective _) ε d)).trans
      (Option.isSome_map ..)⟩

/-- The edge that starts at the leg `0` of a vertex in the foam of a graph. -/
theorem strandFrom_toFoam (d : WFoamB.Diagram σ) (v : ℕ) :
    (toFoam d).strandFrom (End.leg v 0) = (d.strandFrom (End.leg v 0)).map fun s =>
      (flipEnd (foamType d) s.1, s.2.1, flipEnd (foamType d) s.2.2) := by
  have e := strandFrom_mapEnds (flipEnd_injective (foamType d)) (End.leg v 0) d
  rw [flipEnd_zero] at e
  exact e

/-- The edge that stops at the leg `0` of a vertex in the foam of a graph. -/
theorem strandInto_toFoam (d : WFoamB.Diagram σ) (v : ℕ) :
    (toFoam d).strandInto (End.leg v 0) = (d.strandInto (End.leg v 0)).map fun s =>
      (flipEnd (foamType d) s.1, s.2.1, flipEnd (foamType d) s.2.2) := by
  have e := strandInto_mapEnds (flipEnd_injective (foamType d)) (End.leg v 0) d
  rw [flipEnd_zero] at e
  exact e

/-- An edge without wens whose foam can be unzipped can be unzipped in the graph. -/
theorem unzippable_of_edgeUnzippable (hd : d.HasSkeleton)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (hu : EdgeUnzippable v v' (toFoam d)) : Unzippable v v' d := by
  obtain ⟨hne, i1, i2, f1, f2, w', hw', htype⟩ := hu
  obtain rfl : w = w' :=
    congrArg (fun s : Strand => s.2.1) (Option.some.inj
      ((strandFrom_toFoam_zero hs).symm.trans hw'))
  have key : ∀ u, ∀ P : End → Bool, ∀ Q : End → Bool,
      (∀ ε, Q (flipEnd (foamType d) ε) = P ε) → Q (End.leg u 1) = true →
      Q (End.leg u 2) = true → P (End.leg u 1) = true ∧ P (End.leg u 2) = true := by
    intro u P Q h h1 h2
    have e1 := h (End.leg u 1)
    have e2 := h (End.leg u 2)
    rw [flipEnd_leg] at e1 e2
    cases hT : foamType d u <;> simp [hT] at e1 e2
    · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
    · exact ⟨(show Q (End.leg u 2) = _ from e1) ▸ h2, (show Q (End.leg u 1) = _ from e2) ▸ h1⟩
  obtain ⟨o1, o2⟩ := key v d.isOut (toFoam d).isOut (fun ε => (isSome_toFoam d ε).2) i1 i2
  obtain ⟨g1, g2⟩ := key v' (fun ε => (d.strandFrom ε).isSome)
    (fun ε => ((toFoam d).strandFrom ε).isSome) (fun ε => (isSome_toFoam d ε).1) f1 f2
  refine ⟨hne, ?_, o1, o2, g1, g2⟩
  have hm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_self ..⟩))
  have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
  have hT : foamType d v = d.vertices.getD v true := by
    unfold IsFoamOf.foamType
    rw [isSome_strandFrom_of_isOut hd o1, isSome_strandFrom_of_isOut hd o2]
    simp
  have hT' : foamType d v' = d.vertices.getD v' true := by
    unfold IsFoamOf.foamType
    rw [g1, g2]
    simp
  intro e
  have h0 : (toFoam d).vertices.getD v true = (toFoam d).vertices.getD v' true := by
    show ((List.range d.vertices.length).map (foamType d)).getD v true =
      ((List.range d.vertices.length).map (foamType d)).getD v' true
    simpa [List.getD_eq_getElem?_getD, hv, hv', hT, hT'] using e
  have := htype.1 h0
  rw [show wenCount w = 0 from List.count_eq_zero.2 hw] at this
  omega

/-- **The foam of an unzip with two words** is the unzip of the foam with these words, the outer
copy being the left one at a first vertex of type `true`. -/
theorem same_toFoam_unzipWith (hd : d.HasSkeleton) (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (ww we : List Mark) :
    Same (toFoam (SKTG.unzipWith v v' ww we d))
      (edgeUnzipWith v v' (if foamType d v then we else ww) (if foamType d v then ww else we)
        (toFoam d)) := by
  have hE := edgeUnzippable_toFoam hd hu hs hw
  obtain ⟨hT1, hT2⟩ := foamType_unzippable hd hu
  have hT : foamType d v ≠ foamType d v' := by rw [hT1, hT2]; exact hu.2.1
  have hR := edgeRest_toFoam hs
  set Z := d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) with hZd
  have hZ : EdgeCut v v' (Z.mapEnds (flipEnd (foamType d))) :=
    (EdgeCut.of_edgeUnzippable (hasSkeleton_toFoam hd) hE).congr (by rw [hR]; rfl)
      (by rw [hR]; rfl)
  have hX := same_fused_flip hT hZ ww we
  rw [foldr_fuse_flipEnd] at hX
  rw [toFoam_unzipWith_eq hd hu hs hw,
    edgeUnzipWith_eq_edgeGlue (by rw [strandFrom_toFoam_zero hs]; rfl), hR]
  have hkey : ∀ (a b : List Mark) (A : WFoamB.Diagram σ) (vs : List Bool),
      edgePre v v' a b (A.setVertices vs) = (edgePre v v' a b A).setVertices vs :=
    fun _ _ _ _ => rfl
  unfold edgeGlue
  have hkey' : ∀ (A : WFoamB.Diagram σ) (f : End → End) (a b : List Bool),
      ((A.setVertices a).mapEnds f).setVertices b = (A.mapEnds f).setVertices b :=
    fun _ _ _ _ => rfl
  have hvs : ∀ (A : WFoamB.Diagram σ) (a : List Bool), (A.setVertices a).vertices = a :=
    fun _ _ => rfl
  have hsz : ∀ (l : List Strand), Z.setStrands (l ++ Z.strands) =
      d.setStrands (l ++ d.strands.erase (End.leg v 0, w, End.leg v' 0)) := fun l => by
    rw [hZd]
    rfl
  have hsz2 := hsz [(End.leg v 1, ww, End.leg v' 2), (End.leg v 2, we, End.leg v' 1)]
  simp only [List.cons_append, List.nil_append] at hsz2
  rw [hkey, foldr_fuse_setVertices, hkey', hvs]
  rw [hsz2] at hX
  exact (hX.mapEnds _).setVertices _

/-- **The foam of an unzip from a vertex** is the unzip of the foam from this vertex, whether
it applies or not. -/
theorem same_toFoam_unzipFrom {d : WFoamB.Diagram Bool} (hd : d.HasSkeleton)
    (hwd : Mark.wen ∉ d.marks) (u : ℕ) :
    Same (toFoam (SKTG.unzipFrom u d)) (edgeUnzipFrom u (toFoam d)) := by
  by_cases h : ∃ v' w, d.strandFrom (End.leg u 0) = some (End.leg u 0, w, End.leg v' 0) ∧
      Unzippable u v' d
  swap
  · rw [unzipFrom_eq_self h, edgeUnzipFrom_of_not]
    · exact Same.of_eq rfl
    intro v' hv
    obtain ⟨-, -, -, -, -, w, hw', -⟩ := id hv
    rw [strandFrom_toFoam] at hw'
    cases hsF : d.strandFrom (End.leg u 0) with
    | none => rw [hsF] at hw'; cases hw'
    | some s =>
      rw [hsF] at hw'
      obtain ⟨e1, e2, e3⟩ : flipEnd (foamType d) s.1 = End.leg u 0 ∧ s.2.1 = w ∧
          flipEnd (foamType d) s.2.2 = End.leg v' 0 := by
        simpa [Prod.ext_iff] using hw'
      have hs : s = (End.leg u 0, w, End.leg v' 0) :=
        Prod.ext (flipEnd_injective (foamType d) (e1.trans (flipEnd_zero _ u).symm))
          (Prod.ext e2 (flipEnd_injective (foamType d) (e3.trans (flipEnd_zero _ v').symm)))
      subst hs
      exact h ⟨v', w, hsF, unzippable_of_edgeUnzippable hd hsF (fun hm =>
        hwd (mem_marks_of_mem_strand (List.mem_of_find?_eq_some hsF) hm)) hv⟩
  obtain ⟨v', w, hs, hu⟩ := h
  have hww : Mark.wen ∉ w := fun hm =>
    hwd (mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hm)
  set t := d.vertices.getD u true with ht
  set f := unzipMark d.chords t w with hf
  set cs := d.chords ++ d.chords ++ d.chords ++ d.chords with hcs
  set φ : List Mark → List Mark := fun l => l.flatMap (f false) with hφ
  set near := w.flatMap (f false) with hnear
  set far := w.flatMap (f true) with hfar
  have hd₁ : SameEdges d (d.reword φ cs) :=
    ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [Diagram.reword, Function.comp_def]),
      by simp [Diagram.reword]⟩
  have hs₁ : (d.reword φ cs).strandFrom (End.leg u 0) =
      some (End.leg u 0, φ w, End.leg v' 0) := by
    rw [strandFrom_reword, hs]
    rfl
  have hφw : Mark.wen ∉ φ w := by
    rw [← List.count_eq_zero]
    exact (wenCount_flatMap _ (wenCount_unzipMark _ _ _ _) w).trans
      (List.count_eq_zero.2 hww)
  have hu₁ := unzippable_of_sameEdges hd₁ hu
  have hd₁s := hd₁.hasSkeleton hd
  have hdbl : ∀ far, SKTG.doubleMark d.chords t w far = f far := fun far => funext fun z => by
    have h0 : ∀ q : Mark → Bool, wenCount (w.takeWhile q) = 0 := fun q =>
      List.count_eq_zero.2 fun hm => hww ((List.takeWhile_sublist q).subset hm)
    rcases z with (c | c) | _
    · simp [hf, SKTG.doubleMark, unzipMark, h0, Mark.over, Mark.under]
    · simp [hf, SKTG.doubleMark, unzipMark, h0, Mark.over, Mark.under]
    · rfl
  have hunz : SKTG.unzipFrom u d = compact (SKTG.unzipWith u v' (if t then far else near)
      (if t then near else far) (d.reword φ cs)) := by
    have hde : doubleEdge u w d = (d.reword φ cs, near, far) := by
      unfold doubleEdge
      rw [← ht, hdbl, hdbl, bindMarks_eq_reword]
      rfl
    unfold SKTG.unzipFrom
    rw [hs]
    dsimp only
    rw [if_pos ⟨rfl, hu⟩, hde, ← ht]
  have hS := (same_toFoam_unzipWith hd₁s hu₁ hs₁ hφw (if t then far else near)
    (if t then near else far)).compact
  have hT : foamType (d.reword φ cs) u = t := by
    rw [(foamType_unzippable hd₁s hu₁).1]
    rfl
  have hwi : (if t then (if t then near else far) else if t then far else near) = near := by
    cases t <;> rfl
  have hwo : (if t then (if t then far else near) else if t then near else far) = far := by
    cases t <;> rfl
  rw [hT, hwi, hwo, toFoam_reword] at hS
  rw [hunz, toFoam_compact,
    edgeUnzipFrom_of (strandFrom_toFoam_zero hs) (edgeUnzippable_toFoam hd hu hs hww)]
  unfold doubled
  rw [getD_toFoam hd hu hs, ← ht, show (toFoam d).chords = d.chords from rfl, ← hf]
  dsimp only
  rw [bindMarks_eq_reword]
  exact hS

/-- **The map `a` on diagrams carries the unzip at every end to the unzip of foams** at the
same end, whether it applies or not. -/
theorem same_toFoam_unzip {d : WFoamB.Diagram Bool} (hd : d.HasSkeleton) (hc : d.caps = 0)
    (hwd : Mark.wen ∉ d.marks) (ε : End) :
    Same (toFoam (SKTG.unzip ε d)) (unzipAt (flipEnd (foamType d) ε) (toFoam d)) := by
  rw [unzipAt_of_caps_eq_zero (hasSkeleton_toFoam hd) hc]
  by_cases hε : ∃ v, ε = End.leg v 0
  swap
  · have hid : SKTG.unzip ε d = d := by
      rcases ε with k | ⟨v, l⟩ | k
      · rfl
      · exact if_neg fun h => hε ⟨v, by subst h; rfl⟩
      · rfl
    rw [hid, unzip_of_ne]
    · exact Same.of_eq rfl
    intro v h
    exact hε ⟨v, flipEnd_injective (foamType d) (h.trans (flipEnd_zero _ v).symm)⟩
  obtain ⟨v, rfl⟩ := hε
  have hu : SKTG.unzip (End.leg v 0) d =
      match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
      | some _, _ => SKTG.unzipFrom v d
      | none, some (End.leg v' l', _, _) => if l' = 0 then SKTG.unzipFrom v' d else d
      | _, _ => d := by
    unfold SKTG.unzip
    simp only [End.leg, if_true]
    rfl
  rw [flipEnd_zero, hu, unzip_leg_zero, strandFrom_toFoam, strandInto_toFoam]
  rcases d.strandFrom (End.leg v 0) with _ | s
  · rcases d.strandInto (End.leg v 0) with _ | ⟨x, w, y⟩
    · exact Same.of_eq rfl
    rcases x with j | ⟨v', l'⟩ | j
    · exact Same.of_eq rfl
    · by_cases hl : l' = 0
      · subst hl
        show Same (toFoam (if (0 : Leg) = 0 then SKTG.unzipFrom v' d else d))
          (if (if foamType d v' then -0 else 0 : Leg) = 0 then edgeUnzipFrom v' (toFoam d)
            else toFoam d)
        simpa using same_toFoam_unzipFrom hd hwd v'
      · have hl' : (if foamType d v' then -l' else l') ≠ 0 := by
          cases foamType d v' <;> simp [hl]
        simp only [Option.map_none, Option.map_some]
        show Same (toFoam (if l' = 0 then _ else d))
          (if (if foamType d v' then -l' else l') = 0 then _ else toFoam d)
        rw [if_neg hl, if_neg hl']
        exact Same.of_eq rfl
    · exact Same.of_eq rfl
  · exact same_toFoam_unzipFrom hd hwd v

end FurtherTheory.FoamMapOps
