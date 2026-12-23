/-
The arcs of programs of local walks contracted to the crossings of the walks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkChains

/-!
# Contracted arcs of programs of local walks

Along the plain run after a crossing no pigments part at the points and those on the segments are
the ones of the piece that leaves the crossing.  So the arcs of a pigment history contract to the
inner points of the crossings of the walks and their corners where arcs come in, and there they are
read off the tables.

* `GlFoam.DrawnDiagram.anchorPoint`, `GlFoam.DrawnDiagram.anchorOf`: the contraction.
* `GlFoam.DrawnDiagram.IsPigmentHistory.isContraction`: the arcs contract to those of the tables.
* `GlFoam.SlabFoam.exists_plane_of_contraction`: contracted paths that lead out reach the planes.
-/

namespace GlFoam

open LocalStep ChainStep

namespace SlabFoam

variable {ι : Type*} {A : ℕ → ℝ × ℝ → Prop} {B : ℕ → ℝ × ℝ → ℝ × ℝ → Prop} {L : ℕ}
  {node : ι → ℝ × ℝ} {retr : ℝ × ℝ → Option ι} {A' : ℕ → ι → Prop} {B' : ℕ → ι → ι → Prop}

/-- Contracted paths that lead out reach the planes. -/
theorem exists_plane_of_contraction (hc : IsContraction A B (L + 1) node retr A' B')
    (hexit : LeadsOut A' B' L) {x y : (ℝ × ℝ) × ℝ}
    (h : Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L) x y) :
    ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧ Relation.EqvGen
      (Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L)) x w := by
  obtain ⟨w, hw, hxw⟩ := exists_outside_of_contraction hc hexit h
  refine ⟨w, ?_, hxw⟩
  obtain ⟨k, hk, e⟩ : ∃ k, k ≤ 2 * (L + 1) ∧ w.2 = levelHeight L k := by
    rcases eqvGen_touches hxw with rfl | ⟨-, z, hz | hz⟩
    · obtain ⟨a, b, hab, rfl, -⟩ := h
      exact ⟨a.2, hab.level_le.1, rfl⟩
    · obtain ⟨a, b, hab, rfl, -⟩ := hz
      exact ⟨a.2, hab.level_le.1, rfl⟩
    · obtain ⟨a, b, hab, -, rfl⟩ := hz
      exact ⟨b.2, hab.level_le.2, rfl⟩
  have hm := levelHeight_mem L
  rcases isOutside_levelPoint (p := w.1) hk (by simpa [levelPoint, IsOutside, ← e] using hw) with
    rfl | rfl
  exacts [Or.inl (e.trans hm.1), Or.inr (e.trans hm.2.1)]

end SlabFoam

namespace LocalStep

variable {ι : Type*}

/-- The corner where the arc after an exit of a crossing comes in. -/
def entryAnchor (next : ι × Bool → ι × Bool) (x : ι × Bool) : Anchor ι :=
  ⟨((next x).1, if (next x).2 then 0 else 1), by cases (next x).2 <;> simp⟩

end LocalStep

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {ι : Type*} {c : ι → Fin D.numCrossings}

/-- At the end of a segment two pigments do not part. -/
theorem IsPieceColouring.not_parted_head {r : D.State} {g : D.Piece → ℕ}
    {κ : D.Piece → Finset (Fin N)} (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    (e : Fin D.numEdges) (i j : Fin N) : ¬ Parted (D.piecesAt κ (D.head e)) i j := by
  classical
  rintro ⟨⟨_, ⟨x, hx, rfl⟩, hxi, hxj⟩, _, ⟨y, hy, rfl⟩, hyj, hyi⟩
  have hval : ∀ {z k}, k ∈ κ z → D.IsValidPiece z := fun {z k} hk =>
    D.isValidPiece_of_present (r := r) fun h0 => by simp [hκ.eq_empty (hg.vanish z h0)] at hk
  have hi : D.IsThinning r fun z => if i ∈ κ z then 1 else 0 := by
    refine ⟨fun z hz => ?_, fun p => ?_⟩
    · simp [hκ.eq_empty (hg.vanish z hz)]
    · simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hκ.flow p i
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hyi (piece_eq_of_tail_head (hval hxi) (hval hyj) hx hy ▸ hxi)
  · have := hi.eq_of_passed (hval hyj) (hval hxi) hy hx
    simp [hxi, hyi] at this
  · have := hi.eq_of_passed (hval hxi) (hval hyj) hx hy
    simp [hxi, hyi] at this
  · exact hyi (piece_eq_of_head_head (hval hxi) (hval hyj) hx hy ▸ hxi)

variable (c)

/-- The point of an anchor. -/
noncomputable def anchorPoint (v : Anchor ι) : ℝ × ℝ :=
  D.node (c v.1.1) v.1.2

/-- A point on the arc after an exit of a crossing. -/
noncomputable def runPoint (x : ι × Bool) (k : ℕ) : ℝ × ℝ :=
  D.head (D.succEdge^[k] (D.strand (c x.1, x.2)))

open Classical in
/-- The anchor to which a point is contracted. -/
noncomputable def anchorOf (next : ι × Bool → ι × Bool) (inner : List (ι × Bool)) (p : ℝ × ℝ) :
    Option (Anchor ι) :=
  if h : ∃ v, D.anchorPoint c v = p then some h.choose
  else if h : ∃ x ∈ inner, ∃ k ≤ D.arcLength (c x.1, x.2), D.runPoint c x k = p then
    some (entryAnchor next h.choose)
  else none

variable {c} {next : ι × Bool → ι × Bool} {inner : List (ι × Bool)}

/-- A corner where an arc comes in starts a segment. -/
theorem exists_strand_of_corner {v : Anchor ι} (h : ¬ 4 ≤ v.1.2) :
    ∃ b, (v.1.2 = if b then 0 else 1) ∧ D.anchorPoint c v = D.tail (D.strand (c v.1.1, b)) := by
  obtain ⟨⟨i, n⟩, h₂, h₃⟩ := v
  obtain rfl | rfl : n = 0 ∨ n = 1 := by
    simp only at h h₂ h₃
    revert n
    decide
  · exact ⟨true, rfl, rfl⟩
  · exact ⟨false, rfl, rfl⟩

/-- A segment that starts where another ends is the next one. -/
theorem eq_succEdge_of_tail {e f : Fin D.numEdges} (h : D.tail f = D.head e) : f = D.succEdge e :=
  (D.existsUnique_next e).unique h (D.tail_succEdge e)

/-- Segments with one end are one. -/
theorem eq_of_head_eq {e f : Fin D.numEdges} (h : D.head e = D.head f) : e = f :=
  (D.existsUnique_prev (D.succEdge f)).unique (h.trans (D.tail_succEdge f).symm)
    (D.tail_succEdge f).symm

variable (hF : IsArcFrame c next inner)

include hF

/-- Different anchors are different points. -/
theorem IsArcFrame.anchorPoint_injective : Function.Injective (D.anchorPoint c) := by
  intro v w h
  have inner_case : ∀ v w : Anchor ι, 4 ≤ v.1.2 → D.anchorPoint c v = D.anchorPoint c w → v = w :=
    fun v w hv h => by
      obtain ⟨e₁, e₂⟩ := D.inner_inj hv h
      exact Subtype.ext (Prod.ext (hF.injective e₁) e₂)
  by_cases hv : 4 ≤ v.1.2
  · exact inner_case v w hv h
  by_cases hw : 4 ≤ w.1.2
  · exact (inner_case w v hw h.symm).symm
  obtain ⟨b, hb, eb⟩ := exists_strand_of_corner (D := D) (c := c) hv
  obtain ⟨b', hb', eb'⟩ := exists_strand_of_corner (D := D) (c := c) hw
  rw [eb, eb'] at h
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (D.strand_injective
    ((D.existsUnique_prev (D.strand (c v.1.1, b))).exists.elim fun e he =>
      (eq_succEdge_of_tail he.symm).trans (eq_succEdge_of_tail (h.symm.trans he.symm)).symm))
  exact Subtype.ext (Prod.ext (hF.injective e₁) (by rw [hb, hb']; simp only at e₂; rw [e₂]))

/-- The end of an arc is its anchor. -/
theorem IsArcFrame.runPoint_arcLength {x : ι × Bool} (hx : x ∈ inner) :
    D.runPoint c x (D.arcLength (c x.1, x.2)) = D.anchorPoint c (entryAnchor next x) := by
  have h : D.strand (D.arcEnd (c x.1, x.2)) =
      D.succEdge (D.succEdge^[D.arcLength (c x.1, x.2)] (D.strand (c x.1, x.2))) := by
    rw [D.strand_arcEnd, Function.iterate_succ_apply']
  rw [runPoint, ← D.tail_succEdge, ← h, hF.arcEnd_eq x hx]
  rcases hy : next x with ⟨i, b⟩
  cases b <;> simp [anchorPoint, entryAnchor, hy] <;> rfl

/-- An anchor on an arc is its end. -/
theorem IsArcFrame.anchor_of_runPoint {x : ι × Bool} (hx : x ∈ inner) {k : ℕ}
    (hk : k ≤ D.arcLength (c x.1, x.2)) {v : Anchor ι}
    (h : D.anchorPoint c v = D.runPoint c x k) :
    v = entryAnchor next x ∧ k = D.arcLength (c x.1, x.2) := by
  have hv : ¬ 4 ≤ v.1.2 := fun hv => (D.inner_ne_end (c v.1.1) hv _).2 h
  obtain ⟨b, hb, eb⟩ := exists_strand_of_corner (D := D) (c := c) hv
  have hs : D.strand (c v.1.1, b) = D.succEdge^[k + 1] (D.strand (c x.1, x.2)) := by
    rw [Function.iterate_succ_apply']
    exact eq_succEdge_of_tail (eb.symm.trans h)
  obtain rfl : k = D.arcLength (c x.1, x.2) := by
    by_contra hne
    exact (D.not_isPlain_strand _) (hs ▸
      D.isPlain_iterate (x := (c x.1, x.2)) (k := k) (lt_of_le_of_ne hk hne))
  exact ⟨hF.anchorPoint_injective (h.trans (hF.runPoint_arcLength hx)), rfl⟩

/-- A point of an arc determines it. -/
theorem IsArcFrame.eq_of_runPoint {x y : ι × Bool} {k l : ℕ}
    (hk : k ≤ D.arcLength (c x.1, x.2)) (hl : l ≤ D.arcLength (c y.1, y.2))
    (h : D.runPoint c x k = D.runPoint c y l) : x = y := by
  have e := D.arcSegment_injective (a₁ := ⟨(c x.1, x.2), k, by omega⟩)
    (a₂ := ⟨(c y.1, y.2), l, by omega⟩) (eq_of_head_eq h)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (congrArg Sigma.fst e)
  exact Prod.ext (hF.injective e₁) e₂

/-- An anchor goes to itself. -/
theorem IsArcFrame.anchorOf_anchorPoint (v : Anchor ι) :
    D.anchorOf c next inner (D.anchorPoint c v) = some v := by
  have h : ∃ w, D.anchorPoint c w = D.anchorPoint c v := ⟨v, rfl⟩
  rw [anchorOf, dif_pos h]
  exact congrArg some (hF.anchorPoint_injective h.choose_spec)

/-- A point of an arc goes to its end. -/
theorem IsArcFrame.anchorOf_runPoint {x : ι × Bool} (hx : x ∈ inner) {k : ℕ}
    (hk : k ≤ D.arcLength (c x.1, x.2)) :
    D.anchorOf c next inner (D.runPoint c x k) = some (entryAnchor next x) := by
  classical
  unfold anchorOf
  split_ifs with h h'
  · exact congrArg some (hF.anchor_of_runPoint hx hk h.choose_spec).1
  · obtain ⟨-, l, hl, hp⟩ := h'.choose_spec
    exact congrArg (some <| entryAnchor next ·) (hF.eq_of_runPoint hl hk hp)
  · exact absurd ⟨x, hx, k, hk, rfl⟩ h'

omit hF

/-- A contracted point is an anchor or the end of a segment. -/
theorem exists_head_of_anchorOf {p : ℝ × ℝ} {v : Anchor ι}
    (h : D.anchorOf c next inner p = some v) : p = D.anchorPoint c v ∨ ∃ e, p = D.head e := by
  classical
  unfold anchorOf at h
  split_ifs at h with h₁ h₂
  · exact Or.inl (Option.some_injective _ h ▸ h₁.choose_spec.symm)
  · obtain ⟨-, l, -, hp⟩ := h₂.choose_spec
    exact Or.inr ⟨_, hp.symm⟩

variable [DecidableEq ι] {θ : ι → Fin 8 → ℕ} {r : D.State} {g : D.Piece → ℕ}
  {P : List (ChainStep ι)} {A : List (Fin N)} {κ : ℕ → D.Piece → Finset (Fin N)}

omit [DecidableEq ι] in
/-- A piece in no walk keeps its pigments. -/
theorem IsPigmentHistory.eq_of_notMem :
    ∀ {P : List (ChainStep ι)} {A : List (Fin N)} {g : D.Piece → ℕ}
      {κ : ℕ → D.Piece → Finset (Fin N)}, IsPigmentHistory c g P A κ → ∀ {x : D.Piece},
      (∀ s ∈ P, ∀ u ∈ D.localWalk c s.walk, u.1 ≠ x) →
      ∀ l ≤ P.length, κ l x = κ 0 x
  | [], _, _, _, _, _, _, l, hl => by
    obtain rfl : l = 0 := by simpa using hl
    rfl
  | _ :: _, [], _, _, h, _, _, _, _ => absurd h.length_eq (by simp)
  | _ :: _, _ :: _, _, _, _, _, _, 0, _ => rfl
  | s :: P, a :: A, g, κ, h, x, hx, l + 1, hl => by
    have e₁ := h.tail.eq_of_notMem (fun t ht => hx t (List.mem_cons_of_mem s ht)) l
      (Nat.le_of_succ_le_succ hl)
    refine e₁.trans ((h.change 0 a (by simp)).eq_of_eq ?_)
    exact chainThickness_of_notMem (P := s :: P) hx 1

/-- A program read from a walk on. -/
theorem exit_mem_of_getElem? : ∀ {P : List (ChainStep ι)} {θ : ι → Fin 8 → ℕ} {l : ℕ}
    {s : ChainStep ι}, IsProgram next inner P θ → s ∈ P[l]? →
      ∀ t ∈ s.walk, ∀ b ∈ exitSide t.piece, (t.crossing, b) ∈ inner
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _, 0, _, hP, h => by
    obtain rfl := Option.some_injective _ (by simpa using h)
    exact hP.1.2.2.1
  | _ :: _, _, _ + 1, _, hP, h => exit_mem_of_getElem? hP.2 (by simpa using h)

include hF in
/-- **The ends of the pieces of a step.**  They go to the two anchors of the step and are joined
to them by parted sides where the step parts. -/
theorem IsPigmentHistory.ends_of_mem_localBlock (h : IsPigmentHistory c g P A κ)
    (hP : IsProgram next inner P θ) (hg : D.IsThinning r g)
    (hθ : ∀ i k, g (.inr (c i, k)) = θ i k) {l : ℕ} {s : ChainStep ι} (hs : s ∈ P[l]?)
    {a : Fin N} (ha : a ∈ A[l]?) {t : LocalStep ι} (ht : t ∈ s.walk) {u : D.Piece × Bool}
    (hu : u ∈ D.localBlock c t) (i j : Fin N) :
    (∀ m, l ≤ m → m ≤ l + 1 → κ m u.1 = κ m (.inr (c t.crossing, t.piece))) ∧
    ∃ v w : Anchor ι, (startNode next t = v.1 ∧ startNode next t.flip = w.1 ∨
        startNode next t = w.1 ∧ startNode next t.flip = v.1) ∧
      (PartedList [κ l (.inr (c t.crossing, t.piece)), κ (l + 1) (.inr (c t.crossing, t.piece)),
        {a}] i j → Relation.EqvGen (IsPartedSide c P A κ i j l) (D.anchorPoint c v)
          (D.anchorPoint c w)) ∧
      ∀ p, (p = D.pieceTail u.1 ∨ p = D.pieceHead u.1) →
        ∃ z, (z = v ∨ z = w) ∧ D.anchorOf c next inner p = some z ∧
          (PartedList [κ l (.inr (c t.crossing, t.piece)),
            κ (l + 1) (.inr (c t.crossing, t.piece)), {a}] i j →
              Relation.EqvGen (IsPartedSide c P A κ i j l) p (D.anchorPoint c z)) := by
  have hlt : l < P.length := by
    obtain ⟨h', -⟩ := List.getElem?_eq_some_iff.1 hs
    exact h'
  have hcol : ∀ m, l ≤ m → m ≤ l + 1 → ∀ z ∈ D.localRun c t.crossing t.piece,
      κ m z = κ m (.inr (c t.crossing, t.piece)) := fun m _ hm z hz => by
    obtain ⟨r', hg', -⟩ := hF.exists_isThinning hP hg hθ m
    obtain ⟨b, hb, hz⟩ := of_mem_localRun hz
    rw [(h.colouring m (by omega)).eq_of_mem_plainRun hg' hz, exitPiece_of_exitSide hb]
  have hside : ∀ z : D.Piece, (z = .inr (c t.crossing, t.piece) ∨
      z ∈ D.localRun c t.crossing t.piece) →
      PartedList [κ l (.inr (c t.crossing, t.piece)), κ (l + 1) (.inr (c t.crossing, t.piece)),
        {a}] i j →
      Relation.EqvGen (IsPartedSide c P A κ i j l) (D.pieceTail z) (D.pieceHead z) := by
    intro z hz hp
    refine .rel _ _ ⟨s, hs, a, ha, (z, t.up), List.mem_flatMap.2 ⟨t, ht, mem_localBlock.2
      ⟨rfl, hz⟩⟩, rfl, ?_⟩
    rcases hz with rfl | hz
    · exact hp
    · rwa [hcol l le_rfl (by omega) z hz, hcol (l + 1) (by omega) le_rfl z hz]
  obtain ⟨-, hu⟩ := mem_localBlock.1 hu
  refine ⟨fun m h₁ h₂ => hu.elim (fun e => by rw [e]) (hcol m h₁ h₂ _), ?_⟩
  have hsrc : ladderSource t.piece ≠ 2 ∧ ladderSource t.piece ≠ 3 := by
    generalize t.piece = k
    revert k
    decide
  let v₀ : Anchor ι := ⟨(t.crossing, ladderSource t.piece), hsrc⟩
  rcases he : exitSide t.piece with _ | b
  · have htgt : ladderTarget t.piece ≠ 2 ∧ ladderTarget t.piece ≠ 3 := by
      revert he
      generalize t.piece = k
      fin_cases k <;> simp [exitSide, ladderTarget]
    let w₀ : Anchor ι := ⟨(t.crossing, ladderTarget t.piece), htgt⟩
    have hz : u.1 = .inr (c t.crossing, t.piece) := hu.resolve_right fun hm => by
      simp [localRun, he] at hm
    refine ⟨v₀, w₀, ?_, hside _ (Or.inl rfl), fun p hp => ?_⟩
    · cases hb : t.up <;> simp [startNode, LocalStep.flip, hb, he, v₀, w₀]
    rw [hz] at hp
    rcases hp with rfl | rfl
    exacts [⟨v₀, Or.inl rfl, hF.anchorOf_anchorPoint v₀, fun _ => .refl _⟩,
      ⟨w₀, Or.inr rfl, hF.anchorOf_anchorPoint w₀, fun _ => .refl _⟩]
  have hx : (t.crossing, b) ∈ inner := exit_mem_of_getElem? hP hs t ht b he
  let w₀ : Anchor ι := entryAnchor next (t.crossing, b)
  set L := D.arcLength (c t.crossing, b) with hL
  have hrun : ∀ k < L, (.inl (D.succEdge^[k + 1] (D.strand (c t.crossing, b))) : D.Piece) ∈
      D.localRun c t.crossing t.piece := fun k hk => by
    simp only [localRun, he, plainRun, List.mem_map, List.mem_range]
    exact ⟨k, hk, rfl⟩
  have hends : ∀ k, D.pieceTail (.inl (D.succEdge^[k + 1] (D.strand (c t.crossing, b)))) =
      D.runPoint c (t.crossing, b) k := fun k => by
    rw [Function.iterate_succ_apply']
    exact D.tail_succEdge _
  have hchain : ∀ k ≤ L, PartedList [κ l (.inr (c t.crossing, t.piece)),
      κ (l + 1) (.inr (c t.crossing, t.piece)), {a}] i j →
      Relation.EqvGen (IsPartedSide c P A κ i j l) (D.runPoint c (t.crossing, b) k)
        (D.anchorPoint c w₀) := by
    intro k hk hp
    rw [← hF.runPoint_arcLength hx]
    induction hd : L - k generalizing k with
    | zero =>
      obtain rfl : k = D.arcLength (c t.crossing, b) := by omega
      exact .refl _
    | succ d ih =>
      refine Relation.EqvGen.trans _ _ _ ?_ (ih (k + 1) (by omega) (by omega))
      have := hside _ (Or.inr (hrun k (by omega))) hp
      rwa [hends] at this
  have hhead : D.pieceHead (.inr (c t.crossing, t.piece)) = D.runPoint c (t.crossing, b) 0 := by
    rw [← exitPiece_of_exitSide he]
    exact (entryPiece_ends _).2
  refine ⟨v₀, w₀, ?_, fun hp => ((hside _ (Or.inl rfl) hp).trans _ _ _
    (hhead ▸ hchain 0 (Nat.zero_le _) hp)), fun p hp => ?_⟩
  · cases hb : t.up <;> simp [startNode, LocalStep.flip, hb, he, v₀, w₀, entryAnchor]
  rcases hu with hu | hu
  · rw [hu] at hp
    rcases hp with rfl | rfl
    · exact ⟨v₀, Or.inl rfl, hF.anchorOf_anchorPoint v₀, fun _ => .refl _⟩
    · refine ⟨w₀, Or.inr rfl, ?_, fun hp => hhead ▸ hchain 0 (Nat.zero_le _) hp⟩
      rw [hhead]
      exact hF.anchorOf_runPoint hx (Nat.zero_le _)
  · simp only [localRun, he, plainRun, List.mem_map, List.mem_range] at hu
    obtain ⟨k, hk, e⟩ := hu
    obtain ⟨n, hn, rfl⟩ : ∃ n ≤ L, p = D.runPoint c (t.crossing, b) n := by
      rw [← e] at hp
      rcases hp with rfl | rfl
      exacts [⟨k, hk.le, hends k⟩, ⟨k + 1, hk, rfl⟩]
    exact ⟨w₀, Or.inr rfl, hF.anchorOf_runPoint hx hn, hchain n hn⟩

include hF in
/-- **The arcs of a history contract to those of the tables.** -/
theorem IsPigmentHistory.isContraction (h : IsPigmentHistory c g P A κ)
    (hP : IsProgram next inner P θ) (hg : D.IsThinning r g)
    (hθ : ∀ i k, g (.inr (c i, k)) = θ i k) (i j : Fin N) :
    SlabFoam.IsContraction (IsPartedPoint κ i j) (IsPartedSide c P A κ i j) P.length
      (D.anchorPoint c) (D.anchorOf c next inner)
      (fun l => IsPartedAnchor (colourAt P A (fun i k => κ 0 (.inr (c i, k))) l) i j)
      (fun l v w => ∃ s ∈ P[l]?, ∃ a ∈ A[l]?, IsJoinedAnchors next s.walk a
        (colourAt P A (fun i k => κ 0 (.inr (c i, k))) l)
        (colourAt P A (fun i k => κ 0 (.inr (c i, k))) (l + 1)) i j v w) := by
  classical
  have htab := (h.colourAt_eq hF hP hg hθ).2
  have hend : ∀ (e : Fin D.numEdges) (l), l ≤ P.length →
      ¬ Parted (D.piecesAt (κ l) (D.head e)) i j := fun e l hl => by
    obtain ⟨r', hg', -⟩ := hF.exists_isThinning hP hg hθ l
    exact (h.colouring l hl).not_parted_head hg' e i j
  have corner : ∀ v : Anchor ι, ¬ 4 ≤ v.1.2 → ∃ e, D.anchorPoint c v = D.head e := fun v hv => by
    obtain ⟨b, -, eb⟩ := exists_strand_of_corner (D := D) (c := c) hv
    obtain ⟨e, he⟩ := (D.existsUnique_prev (D.strand (c v.1.1, b))).exists
    exact ⟨e, eb.trans he.symm⟩
  refine ⟨hF.anchorOf_anchorPoint, fun p l hp hl => ?_, fun p v l hp hne hl => ?_,
    fun v l hl => ?_, fun l p q hl hpq => ?_, fun l v w hl hvw => ?_⟩
  · have key : ∀ x, (D.pieceTail x = p ∨ D.pieceHead x = p) → κ l x = κ 0 x := fun x hx => by
      refine h.eq_of_notMem (fun s hs u hu e => ?_) l hl
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hs
      obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
      have ha : A[n]'(h.length_eq ▸ hn) ∈ A[n]? := List.getElem?_eq_getElem _
      obtain ⟨-, v, w, -, -, hz⟩ := h.ends_of_mem_localBlock hF hP hg hθ
        (List.getElem?_eq_getElem hn) ha ht hu i j
      obtain ⟨z, -, hz, -⟩ := hz p (by rw [e]; exact hx.imp Eq.symm Eq.symm)
      rw [hp] at hz
      exact absurd hz.symm (Option.some_ne_none z)
    have e : D.piecesAt (κ l) p = D.piecesAt (κ 0) p := by
      ext S
      exact exists_congr fun x => and_congr_right fun hx => by rw [key x hx]
    show Parted _ i j ↔ Parted _ i j
    rw [e]
  · rcases exists_head_of_anchorOf hp with e | ⟨e, rfl⟩
    exacts [absurd e hne, hend e l hl]
  · show Parted _ i j ↔ _ ∧ _
    by_cases hv : 4 ≤ v.1.2
    · rw [and_iff_right hv, ← htab l hl]
      refine parted_iff_partedList (fun S hS hne => ?_) (fun S hS _ => ?_) i j
      · obtain ⟨x, hx, rfl⟩ := hS
        rcases x with e | ⟨d, k⟩
        · exact absurd hx (not_or.2 ⟨fun h' => (D.inner_ne_end (c v.1.1) hv e).1 h'.symm,
            fun h' => (D.inner_ne_end (c v.1.1) hv e).2 h'.symm⟩)
        obtain ⟨rfl, hk⟩ : c v.1.1 = d ∧ (ladderSource k = v.1.2 ∨ ladderTarget k = v.1.2) := by
          rcases hx with hx | hx <;> obtain ⟨e₁, e₂⟩ := D.inner_inj hv hx.symm
          exacts [⟨e₁, Or.inl e₂.symm⟩, ⟨e₁, Or.inr e₂.symm⟩]
        have := (innerPieces_spec v.1.2 hv 0).2 k hk
        simp only [List.mem_map, List.mem_ofFn]
        rcases this with e | e | e <;> exact ⟨k, ⟨_, e.symm⟩, rfl⟩
      · simp only [List.mem_map, List.mem_ofFn] at hS
        obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hS
        have := (innerPieces_spec v.1.2 hv a).1
        refine ⟨.inr (c v.1.1, innerPieces v.1.2 a), ?_, rfl⟩
        rcases Sym2.eq_iff.1 this with ⟨e, -⟩ | ⟨-, e⟩
        exacts [Or.inl (congrArg (D.node (c v.1.1)) e), Or.inr (congrArg (D.node (c v.1.1)) e)]
    · obtain ⟨e, he⟩ := corner v hv
      simp only [he, hv, false_and, iff_false]
      exact hend e l hl
  · obtain ⟨s, hs, a, ha, u, hu, hends, hpart⟩ := hpq
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨hcol, v₀, w₀, hvw, -, hz⟩ := h.ends_of_mem_localBlock hF hP hg hθ hs ha ht hu i j
    rw [hcol l le_rfl (by omega), hcol (l + 1) (by omega) le_rfl] at hpart
    obtain ⟨hp, hq⟩ : (p = D.pieceTail u.1 ∨ p = D.pieceHead u.1) ∧
        (q = D.pieceTail u.1 ∨ q = D.pieceHead u.1) := by
      rcases Sym2.eq_iff.1 hends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      exacts [⟨Or.inl e₁.symm, Or.inr e₂.symm⟩, ⟨Or.inr e₂.symm, Or.inl e₁.symm⟩]
    obtain ⟨z, hz', ez, hpz⟩ := hz p hp
    obtain ⟨z', hz'', ez', -⟩ := hz q hq
    have hB : ∀ x y : Anchor ι, startNode next t = x.1 → startNode next t.flip = y.1 →
        ∃ s ∈ P[l]?, ∃ a ∈ A[l]?, IsJoinedAnchors next s.walk a
          (colourAt P A (fun i k => κ 0 (.inr (c i, k))) l)
          (colourAt P A (fun i k => κ 0 (.inr (c i, k))) (l + 1)) i j x y := fun x y e e' => by
      refine ⟨s, hs, a, ha, t, ht, ?_, e, e'⟩
      rw [← htab l hl.le, ← htab (l + 1) hl]
      exact hpart
    rcases hvw with ⟨e, e'⟩ | ⟨e, e'⟩
    · have hvw := hB v₀ w₀ e e'
      refine ⟨z, z', ez, ez', hpz hpart, ?_, ?_⟩
      · rcases hz' with rfl | rfl <;> rcases hz'' with rfl | rfl
        exacts [.refl _, .rel _ _ hvw, .symm _ _ (.rel _ _ hvw), .refl _]
      · rcases hz' with rfl | rfl
        exacts [⟨_, Or.inl hvw⟩, ⟨_, Or.inr hvw⟩]
    · have hwv := hB w₀ v₀ e e'
      refine ⟨z, z', ez, ez', hpz hpart, ?_, ?_⟩
      · rcases hz' with rfl | rfl <;> rcases hz'' with rfl | rfl
        exacts [.refl _, .symm _ _ (.rel _ _ hwv), .rel _ _ hwv, .refl _]
      · rcases hz' with rfl | rfl
        exacts [⟨_, Or.inr hwv⟩, ⟨_, Or.inl hwv⟩]
  · obtain ⟨s, hs, a, ha, t, ht, hpart, hv, hw⟩ := hvw
    rw [← htab l hl.le, ← htab (l + 1) hl] at hpart
    obtain ⟨-, v₀, w₀, hvw, hjoin, -⟩ := h.ends_of_mem_localBlock hF hP hg hθ hs ha ht
      (mem_localBlock.2 ⟨rfl, Or.inl rfl⟩ :
        ((.inr (c t.crossing, t.piece) : D.Piece), t.up) ∈ D.localBlock c t) i j
    rcases hvw with ⟨e, e'⟩ | ⟨e, e'⟩
    · obtain rfl := Subtype.ext (e.symm.trans hv)
      obtain rfl := Subtype.ext (e'.symm.trans hw)
      exact hjoin hpart
    · obtain rfl := Subtype.ext (e.symm.trans hv)
      obtain rfl := Subtype.ext (e'.symm.trans hw)
      exact (hjoin hpart).symm _ _

end DrawnDiagram

end GlFoam
