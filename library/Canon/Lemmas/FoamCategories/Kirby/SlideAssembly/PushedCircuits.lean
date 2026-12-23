/-
Curves of a diagram and their lifts to a doubled diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedChains

/-!
# Lifts of curves to a doubled diagram

A segment has one successor, so a closed curve of a component is the whole circuit of it and can
be read from any of its points.  The lift of a curve to a parallel is made of the chains of its
segments, with a bridge wherever the curve crosses the level of the further layers.

## Main definitions

* `FoamCat.laneBridge`: the bridge after a segment.
* `FoamCat.liftBlocks`: the pieces of a lift, segment by segment.

## Main results

* `FoamCat.tail_inj`, `FoamCat.head_inj`: a point begins and ends one segment at most.
* `FoamCat.exists_run_of_isCycle`: a closed curve read from one of its points.
* `FoamCat.FramedTangle.isCircuit_of_isCycle`: a closed curve of a component is its circuit.
* `FoamCat.IsPushedLanes.joins_lift`, `FoamCat.IsPushedLanes.nodup_lift`: lifts.
* `FoamCat.IsPushedLanes.isCycle_lift`: the lift of a closed curve.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {ls ls' : List (TangleLayer r)} {c c₀ : Option (Fin r)}

/-- The strands at the two ends of a segment, in the words of their levels. -/
theorem endStrand_level
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    {s : ℕ × ℕ} {σ : Segment r} (h : segmentAt ls s = some σ) :
    (∃ d, (levelWord u ls σ.tail.1)[σ.tail.2]? = some (σ.strand.1, d) ∧
        σ.tail.1 = (if d then s.1 else s.1 + 1)) ∧
      ∃ d, (levelWord u ls σ.head.1)[σ.head.2]? = some (σ.strand.1, d) ∧
        σ.head.1 = (if d then s.1 + 1 else s.1) := by
  obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 h
  have h1 := (levelWord_eq hp).1 s.1 l hl
  have h2 : levelWord u ls (s.1 + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  obtain ⟨hT, hH⟩ := endStrand hσ
  exact ⟨hT.elim (fun ⟨e, he⟩ => ⟨true, by rw [e, h1]; exact he, e⟩)
      (fun ⟨e, he⟩ => ⟨false, by rw [e, h2]; exact he, e⟩),
    hH.elim (fun ⟨e, he⟩ => ⟨false, by rw [e, h1]; exact he, e⟩)
      (fun ⟨e, he⟩ => ⟨true, by rw [e, h2]; exact he, e⟩)⟩

/-- A point of a layer is an end of one segment at most. -/
theorem eq_of_sharedEnd_layer {s t : ℕ × ℕ} {σ τ : Segment r} (hs : segmentAt ls s = some σ)
    (ht : segmentAt ls t = some τ) (e : s.1 = t.1) {P : ℕ × ℕ}
    (hP : σ.tail = P ∨ σ.head = P) (hP' : τ.tail = P ∨ τ.head = P) : s = t := by
  by_contra hne
  obtain ⟨l, l', -, -, h | h⟩ := exists_slots_of_sharedEnd hne hs ht hP hP' <;> omega

section Path

variable (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
  (u.map fun b => ((none : Option (Fin r)), b)) ls (v.map fun b => (none, b)))
include hp

/-- **A point begins one segment at most.** -/
theorem tail_inj {s t : ℕ × ℕ} {σ τ : Segment r} (hs : segmentAt ls s = some σ)
    (ht : segmentAt ls t = some τ) (e : σ.tail = τ.tail) : s = t := by
  obtain ⟨d, hd, e1⟩ := (endStrand_level hp hs).1
  obtain ⟨d', hd', e2⟩ := (endStrand_level hp ht).1
  rw [e, hd'] at hd
  obtain rfl : d' = d := by simpa using congrArg (Option.map Prod.snd) hd
  rw [e] at e1
  exact eq_of_sharedEnd_layer hs ht (by cases d' <;> simp at e1 e2 <;> omega) (.inl rfl)
    (.inl e.symm)

/-- **A point ends one segment at most.** -/
theorem head_inj {s t : ℕ × ℕ} {σ τ : Segment r} (hs : segmentAt ls s = some σ)
    (ht : segmentAt ls t = some τ) (e : σ.head = τ.head) : s = t := by
  obtain ⟨d, hd, e1⟩ := (endStrand_level hp hs).2
  obtain ⟨d', hd', e2⟩ := (endStrand_level hp ht).2
  rw [e, hd'] at hd
  obtain rfl : d' = d := by simpa using congrArg (Option.map Prod.snd) hd
  rw [e] at e1
  exact eq_of_sharedEnd_layer hs ht (by cases d' <;> simp at e1 e2 <;> omega) (.inr rfl)
    (.inr e.symm)

/-- A segment and the next one are on the two sides of their point, and the strand there runs
the way of the passage. -/
theorem follows_passage {s t : ℕ × ℕ} {σ τ : Segment r} (hs : segmentAt ls s = some σ)
    (ht : segmentAt ls t = some τ) (e : σ.head = τ.tail) :
    ∃ d, (levelWord u ls σ.head.1)[σ.head.2]? = some (σ.strand.1, d) ∧
      τ.strand.1 = σ.strand.1 ∧
      (if d then σ.head.1 = s.1 + 1 ∧ t.1 = σ.head.1
        else σ.head.1 = s.1 ∧ t.1 + 1 = σ.head.1) := by
  obtain ⟨d, hd, e1⟩ := (endStrand_level hp hs).2
  obtain ⟨d', hd', e2⟩ := (endStrand_level hp ht).1
  rw [← e] at hd' e2
  obtain ⟨hc, rfl⟩ : τ.strand.1 = σ.strand.1 ∧ d' = d := by
    rw [hd] at hd'
    simpa [eq_comm] using hd'
  refine ⟨d', hd, hc, ?_⟩
  cases d' <;> simp at e1 e2 ⊢ <;> omega

/-- A segment is followed by one segment at most. -/
theorem follows_inj {s t t' : ℕ × ℕ} (h : Follows ls s t) (h' : Follows ls s t') : t = t' := by
  obtain ⟨σ, τ, hs, ht, e⟩ := h
  obtain ⟨σ', τ', hs', ht', e'⟩ := h'
  obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hs')
  exact tail_inj hp ht ht' (e.symm.trans e')

end Path

namespace IsSegmentRun

variable {p q : List (ℕ × ℕ)} {A B : ℕ × ℕ}

/-- A run cut in two. -/
theorem split (h : IsSegmentRun ls c (p ++ q) A B) (hpn : p ≠ []) (hqn : q ≠ []) :
    ∃ C, IsSegmentRun ls c p A C ∧ IsSegmentRun ls c q C B := by
  induction p generalizing A with
  | nil => exact absurd rfl hpn
  | cons a p ih =>
    rcases p with _ | ⟨b, p⟩
    · obtain ⟨b, q, rfl⟩ := List.exists_cons_of_ne_nil hqn
      simp only [List.cons_append, List.nil_append] at h
      cases h with
      | cons h₁ h₂ h₃ => exact ⟨_, .single h₁ h₂, h₃⟩
    · simp only [List.cons_append] at h
      cases h with
      | cons h₁ h₂ h₃ =>
        obtain ⟨C, g, g'⟩ := ih h₃ (by simp)
        exact ⟨C, .cons h₁ h₂ g, g'⟩

end IsSegmentRun

/-- A chain of segments of one name is a run. -/
theorem exists_run_of_isChain : ∀ {path : List (ℕ × ℕ)}, path ≠ [] →
    (∀ s ∈ path, ∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c) →
    List.IsChain (Follows ls) path → ∃ A B, IsSegmentRun ls c path A B
  | [], h, _, _ => absurd rfl h
  | [s], _, hn, _ => by
    obtain ⟨σ, hs, hc⟩ := hn s (by simp)
    exact ⟨_, _, .single hs hc⟩
  | s :: t :: path, _, hn, hch => by
    obtain ⟨hst, hch'⟩ := List.isChain_cons_cons.1 hch
    obtain ⟨A, B, h⟩ := exists_run_of_isChain (by simp)
      (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hch'
    obtain ⟨σ, hs, hc⟩ := hn s (by simp)
    obtain ⟨t', q, τ, e, ht, rfl⟩ := h.exists_head
    obtain ⟨rfl, rfl⟩ : t = t' ∧ path = q := by simpa using e
    obtain ⟨σ', τ', hs', ht', e'⟩ := hst
    obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hs')
    obtain rfl : τ = τ' := Option.some_injective _ (ht.symm.trans ht')
    exact ⟨_, B, .cons hs hc (e'.symm ▸ h)⟩

/-- A closed curve is a run from the beginning of its first segment back to it. -/
theorem exists_run_path {path : List (ℕ × ℕ)} (h : IsCycle ls c path) :
    ∃ s σ, path.head? = some s ∧ segmentAt ls s = some σ ∧
      IsSegmentRun ls c path σ.tail σ.tail := by
  obtain ⟨hne, -, hname, hch⟩ := h
  obtain ⟨A, B, hrun⟩ := exists_run_of_isChain (c := c) (by simp [hne]) (fun x hx => hname x (by
    rcases List.mem_append.1 hx with hx | hx
    exacts [hx, List.mem_of_mem_take hx])) hch
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.take_succ_cons, List.take_zero] at hrun
  obtain ⟨C, h1, h2⟩ := IsSegmentRun.split hrun (by simp) (by simp)
  obtain ⟨x, w, τ, ew, hτ, eτ⟩ := h2.exists_head
  obtain ⟨x', w', τ', ew', hτ', eτ'⟩ := h1.exists_head
  obtain ⟨rfl, -⟩ : a = x ∧ [] = w := by simpa using ew
  obtain ⟨rfl, -⟩ : a = x' ∧ rest = w' := by simpa using ew'
  obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
  rw [← eτ', ← eτ] at h1
  exact ⟨a, τ, rfl, hτ, h1⟩

/-- **A closed curve read from one of its points.** -/
theorem exists_run_of_isCycle {path : List (ℕ × ℕ)} (h : IsCycle ls c path) {s : ℕ × ℕ}
    {σ : Segment r} (hs : s ∈ path) (hσ : segmentAt ls s = some σ) :
    ∃ q, q.Perm path ∧ (∃ q', q = s :: q') ∧ IsSegmentRun ls c q σ.tail σ.tail := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hs
  obtain ⟨_, τ₀, -, -, hrun⟩ := exists_run_path h
  have hstart : ∀ {B₀ C₀}, IsSegmentRun ls c (s :: q) B₀ C₀ → B₀ = σ.tail := fun h => by
    obtain ⟨x, w, τ, ew, hτ, rfl⟩ := h.exists_head
    obtain ⟨rfl, -⟩ : s = x ∧ q = w := by simpa using ew
    rw [Option.some_injective _ (hσ.symm.trans hτ)]
  rcases eq_or_ne p [] with rfl | hpn
  · refine ⟨s :: q, .refl _, ⟨q, rfl⟩, ?_⟩
    rw [← hstart hrun]
    exact hrun
  · obtain ⟨C₀, g1, g2⟩ := IsSegmentRun.split hrun hpn (by simp)
    obtain rfl := hstart g2
    exact ⟨s :: q ++ p, List.perm_append_comm, ⟨q ++ p, rfl⟩, g2.append g1⟩

/-- The segments that a segment of a closed curve leads to stay on the curve. -/
theorem mem_cycle_of_follows
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    {path : List (ℕ × ℕ)} (h : IsCycle ls c path) {s t : ℕ × ℕ} (hs : s ∈ path)
    (hst : Follows ls s t) : t ∈ path := by
  obtain ⟨σ, hσ, -⟩ := h.2.2.1 s hs
  obtain ⟨q, hperm, ⟨q', rfl⟩, hrun⟩ := exists_run_of_isCycle h hs hσ
  rcases q' with _ | ⟨t', w⟩
  · obtain ⟨x, w, τ, e, hτ, eτ⟩ := hrun.exists_last
    obtain rfl : s = x := by simpa using congrArg List.getLast? e
    obtain rfl : σ = τ := Option.some_injective _ (hσ.symm.trans hτ)
    rw [← follows_inj hp ⟨σ, σ, hσ, hσ, eτ⟩ hst]
    exact hs
  · rw [← follows_inj hp (List.isChain_cons_cons.1 hrun.isChain).1 hst]
    exact hperm.subset (by simp)

/-- **A closed curve of a component is its circuit.** -/
theorem FramedTangle.isCircuit_of_isCycle {T : FramedTangle r u v} {i : Fin r}
    {path : List (ℕ × ℕ)} (h : IsCycle T.layers (some i) path) :
    IsCircuit T.layers i path := by
  obtain ⟨circ, hc, hall⟩ := T.exists_circuit i
  refine ⟨h, fun t τ ht hti => ?_⟩
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h.1
  obtain ⟨σ, hσ, hsi⟩ := h.2.2.1 s hs
  obtain ⟨q, hperm, ⟨q', rfl⟩, hrun⟩ := exists_run_of_isCycle hc (hall s σ hσ hsi) hσ
  have key : ∀ l : List (ℕ × ℕ), ∀ A B, IsSegmentRun T.layers (some i) l A B →
      (∀ x, l.head? = some x → x ∈ path) → ∀ x ∈ l, x ∈ path := by
    intro l A B hl
    induction hl with
    | single _ _ => intro hh x hx; exact hh x (by simp [List.mem_singleton.1 hx])
    | cons h₁ _ h₃ ih =>
      intro hh x hx
      obtain ⟨x', w, τ', e, hτ', e'⟩ := h₃.exists_head
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hh _ rfl
      refine ih (fun y hy => ?_) x hx
      obtain rfl : x' = y := by simpa [e] using hy
      exact mem_cycle_of_follows T.isPath h (hh _ rfl) ⟨_, τ', h₁, hτ', e'.symm⟩
  exact key _ _ _ hrun (fun x hx => by simp at hx; exact hx ▸ hs) t
    (hperm.mem_iff.2 (hall t τ ht hti))

section Lift

variable (ls) in
/-- The bridge after the segment `s`: the list `col` of its last point if that is on the level
`j₀`, read in the direction of the passage. -/
def laneBridge (j₀ : ℕ) (col : ℕ × ℕ → List (ℕ × ℕ)) (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  (segmentAt ls s).elim [] fun σ =>
    if σ.head.1 = j₀ then if s.1 < j₀ then col σ.head else (col σ.head).reverse else []

variable (ls) in
/-- The pieces of the lift of the segments `q` to the parallels `a`: a chain and a bridge for each
segment but the last, and the chain of that one. -/
def liftBlocks (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (a j₀ : ℕ) (col : ℕ × ℕ → List (ℕ × ℕ))
    (q : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  q.dropLast.map (fun s => path s a ++ laneBridge ls j₀ col s) ++
    (q.getLast?).elim [] fun s => [path s a]

variable {D : TangleStrand r → List (TangleStrand r)} {j₀ δ : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}

theorem liftBlocks_cons_cons (a : ℕ) (col : ℕ × ℕ → List (ℕ × ℕ)) (s t : ℕ × ℕ)
    (q : List (ℕ × ℕ)) :
    liftBlocks ls path a j₀ col (s :: t :: q) =
      (path s a ++ laneBridge ls j₀ col s) :: liftBlocks ls path a j₀ col (t :: q) := by
  simp [liftBlocks, List.getLast?_cons_cons]

namespace IsPushedLanes

variable (hP : IsPushedLanes D u ls ls' j₀ δ path)
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
    (u.map fun b => ((none : Option (Fin r)), b)) ls (v.map fun b => (none, b)))
  {a : ℕ} {flip : Bool}
  (hlane : ∀ x : TangleStrand r, x.1 = c₀ → a < (D x).length ∧
    (D x)[laneIndex (D x).length x.2 a]? = some (c, x.2 != flip))
  {col : ℕ × ℕ → List (ℕ × ℕ)}
include hP hp hlane

omit hP hlane in
/-- A bridge joins the two sides of its point, or there is only one side. -/
theorem joins_bridge {s t : ℕ × ℕ} {σ τ : Segment r} (hs : segmentAt ls s = some σ)
    (ht : segmentAt ls t = some τ) (e : σ.head = τ.tail) (hc : σ.strand.1 = c₀)
    (hcol : σ.head.1 = j₀ → ∀ d, (levelWord u ls σ.head.1)[σ.head.2]? = some (c₀, d) →
      Joins ls' c (d != flip) (col σ.head)
        (blockBottom D ls j₀, lanePlace D (levelWord u ls j₀) σ.head.2 a)
        (blockBottom D ls j₀ + δ, lanePlace D (levelWord u ls j₀) σ.head.2 a)) :
    laneBridge ls j₀ col s = [] ∧
        lanePoint D u ls j₀ δ s.1 σ.head a = lanePoint D u ls j₀ δ t.1 τ.tail a ∨
      Joins ls' c (!flip) (laneBridge ls j₀ col s) (lanePoint D u ls j₀ δ s.1 σ.head a)
        (lanePoint D u ls j₀ δ t.1 τ.tail a) := by
  obtain ⟨d, hd, -, hside⟩ := follows_passage hp hs ht e
  rw [hc] at hd
  rw [← e]
  by_cases hj : σ.head.1 = j₀
  · right
    have h := hcol hj d hd
    cases d
    · obtain ⟨h1, h2⟩ : σ.head.1 = s.1 ∧ t.1 + 1 = σ.head.1 := by simpa using hside
      have h' := h.reverse
      simp only [Bool.false_bne] at h'
      simpa [laneBridge, hs, hj, lanePoint, show ¬ s.1 < j₀ by omega,
        show t.1 < j₀ by omega] using h'
    · obtain ⟨h1, h2⟩ : σ.head.1 = s.1 + 1 ∧ t.1 = σ.head.1 := by simpa using hside
      simp only [Bool.true_bne] at h
      simpa [laneBridge, hs, hj, lanePoint, show s.1 < j₀ by omega,
        show ¬ t.1 < j₀ by omega] using h
  · left
    refine ⟨by simp [laneBridge, hs, hj], ?_⟩
    simp only [lanePoint]
    cases d <;> simp at hside <;>
      congr 2 <;> by_cases h : s.1 < j₀ <;> simp [h] <;> omega

omit hp in
/-- A chain in the sense of the lane. -/
theorem joins_path {s : ℕ × ℕ} {σ : Segment r} (hs : segmentAt ls s = some σ)
    (hc : σ.strand.1 = c₀) :
    Joins ls' c (!flip) (path s a) (lanePoint D u ls j₀ δ s.1 σ.tail a)
      (lanePoint D u ls j₀ δ s.1 σ.head a) := by
  obtain ⟨ha, hz⟩ := hlane σ.strand hc
  have h := hP.joins s σ hs a _ ha hz
  have e : ((σ.strand.2 != flip) == σ.strand.2) = !flip := by
    cases σ.strand.2 <;> cases flip <;> rfl
  simpa only [e] using h

/-- **The lift of a run.** -/
theorem joins_lift : ∀ {q : List (ℕ × ℕ)} {A B : ℕ × ℕ}, IsSegmentRun ls c₀ q A B →
    (∀ s ∈ q.dropLast, ∀ σ, segmentAt ls s = some σ → σ.head.1 = j₀ → ∀ d,
      (levelWord u ls σ.head.1)[σ.head.2]? = some (c₀, d) →
      Joins ls' c (d != flip) (col σ.head)
        (blockBottom D ls j₀, lanePlace D (levelWord u ls j₀) σ.head.2 a)
        (blockBottom D ls j₀ + δ, lanePlace D (levelWord u ls j₀) σ.head.2 a)) →
    ∀ s t, q.head? = some s → q.getLast? = some t →
      Joins ls' c (!flip) (liftBlocks ls path a j₀ col q).flatten
        (lanePoint D u ls j₀ δ s.1 A a) (lanePoint D u ls j₀ δ t.1 B a) := by
  intro q A B h
  induction h with
  | single h₁ h₂ =>
    intro _ s t hs ht
    obtain rfl := Option.some_injective _ hs
    obtain rfl := Option.some_injective _ ht
    simpa [liftBlocks] using hP.joins_path hlane h₁ h₂
  | cons h₁ h₂ h₃ ih =>
    rename_i x σ w B
    intro hcol s t hs ht
    obtain rfl := Option.some_injective _ hs
    obtain ⟨y, w', τ, rfl, hy, e⟩ := h₃.exists_head
    rw [List.getLast?_cons_cons] at ht
    have hrest := ih (fun s hs => hcol s (by simp [hs])) y t rfl ht
    rw [liftBlocks_cons_cons, List.flatten_cons]
    rcases joins_bridge hp h₁ hy e.symm h₂ (fun hj => hcol x (by simp) σ h₁ hj) with
      ⟨e1, e2⟩ | hb
    · rw [e1, List.append_nil]
      exact (hP.joins_path hlane h₁ h₂).append (by rw [e2, e]; exact hrest)
    · exact ((hP.joins_path hlane h₁ h₂).append hb).append (by rw [e]; exact hrest)

omit hp in
/-- **A lift repeats no segment.** -/
theorem nodup_lift {q : List (ℕ × ℕ)} (hn : q.Nodup)
    (hq : ∀ s ∈ q, ∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c₀)
    (hlev : ∀ s ∈ q, ∀ t ∈ laneBridge ls j₀ col s,
      blockBottom D ls j₀ ≤ t.1 ∧ t.1 < blockBottom D ls j₀ + δ)
    (hself : ∀ s ∈ q, (laneBridge ls j₀ col s).Nodup)
    (hdisj : ∀ s ∈ q, ∀ s' ∈ q, ∀ t ∈ laneBridge ls j₀ col s,
      t ∈ laneBridge ls j₀ col s' → s = s') :
    (q.flatMap fun s => path s a ++ laneBridge ls j₀ col s).Nodup := by
  have hmid : ∀ s ∈ q, ∀ t ∈ path s a,
      ¬ (blockBottom D ls j₀ ≤ t.1 ∧ t.1 < blockBottom D ls j₀ + δ) := by
    intro s hs t ht ⟨h3, h4⟩
    obtain ⟨σ, hσ, hc⟩ := hq s hs
    obtain ⟨h1, h2⟩ := hP.level s σ a hσ (hlane _ hc).1 t ht
    by_cases h : s.1 < j₀
    · have := blockBottom_mono (D := D) ls (show s.1 + 1 ≤ j₀ by omega)
      simp [h] at h2; omega
    · have := blockBottom_mono (D := D) ls (Nat.le_of_not_lt h)
      simp [h] at h1; omega
  refine List.nodup_flatMap.2 ⟨fun s hs => ?_, List.Pairwise.imp_of_mem ?_ hn⟩
  · obtain ⟨σ, hσ, hc⟩ := hq s hs
    exact List.nodup_append.2 ⟨hP.nodup s σ a hσ (hlane _ hc).1, hself s hs,
      fun x hx y hy e => hmid s hs x hx (e ▸ hlev s hs y hy)⟩
  · intro s s' hs hs' hne x hx hx'
    obtain ⟨σ, hσ, hc⟩ := hq s hs
    obtain ⟨σ', hσ', hc'⟩ := hq s' hs'
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hx' with hx' | hx'
    · exact hne (hP.unique s σ a s' σ' a hσ (hlane _ hc).1 hσ' (hlane _ hc').1 x hx hx').1
    · exact hmid s hs x hx (hlev s' hs' x hx')
    · exact hmid s' hs' x hx' (hlev s hs x hx)
    · exact hne (hdisj s hs s' hs' x hx hx')

/-- **The lift of a closed curve** is a closed curve: the chains of its segments, with a bridge
after each. -/
theorem isCycle_lift {circ : List (ℕ × ℕ)} (h : IsCycle ls c₀ circ)
    (hcol : ∀ s ∈ circ, ∀ σ, segmentAt ls s = some σ → σ.head.1 = j₀ → ∀ d,
      (levelWord u ls σ.head.1)[σ.head.2]? = some (c₀, d) →
      Joins ls' c (d != flip) (col σ.head)
        (blockBottom D ls j₀, lanePlace D (levelWord u ls j₀) σ.head.2 a)
        (blockBottom D ls j₀ + δ, lanePlace D (levelWord u ls j₀) σ.head.2 a))
    (hlev : ∀ s ∈ circ, ∀ t ∈ laneBridge ls j₀ col s,
      blockBottom D ls j₀ ≤ t.1 ∧ t.1 < blockBottom D ls j₀ + δ)
    (hself : ∀ s ∈ circ, (laneBridge ls j₀ col s).Nodup)
    (hdisj : ∀ s ∈ circ, ∀ s' ∈ circ, ∀ t ∈ laneBridge ls j₀ col s,
      t ∈ laneBridge ls j₀ col s' → s = s') :
    IsCycle ls' c
      (if flip then (circ.flatMap fun s => path s a ++ laneBridge ls j₀ col s).reverse
        else circ.flatMap fun s => path s a ++ laneBridge ls j₀ col s) := by
  obtain ⟨s₀, σ₀, hs₀, hσ₀, hrun⟩ := exists_run_path h
  obtain ⟨t, ht⟩ : ∃ t, circ.getLast? = some t := ⟨_, List.getLast?_eq_some_getLast hrun.ne_nil⟩
  have hlift := hP.joins_lift hp hlane hrun
    (fun s hs => hcol s (List.dropLast_subset _ hs)) s₀ t hs₀ ht
  obtain ⟨x, w, τ, ew, hτ, eτ⟩ := hrun.exists_last
  obtain rfl : x = t := by simpa [ew] using ht
  have hx : x ∈ circ := by simp [ew]
  obtain ⟨τ', hτ', hcτ⟩ := hrun.exists_segmentAt hx
  obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
  have hflat : (liftBlocks ls path a j₀ col circ).flatten ++ laneBridge ls j₀ col x =
      circ.flatMap fun s => path s a ++ laneBridge ls j₀ col s := by
    subst ew
    simp [liftBlocks, List.flatMap_def, List.append_assoc]
  have hclosed : ∃ A, Joins ls' c (!flip) (circ.flatMap fun s => path s a ++ laneBridge ls j₀ col s)
      A A := by
    rcases joins_bridge hp hτ hσ₀ eτ hcτ (hcol x hx τ hτ) with ⟨e1, e2⟩ | hb
    · refine ⟨lanePoint D u ls j₀ δ s₀.1 σ₀.tail a, ?_⟩
      rw [← hflat, e1, List.append_nil]
      rw [eτ] at e2
      rw [e2] at hlift
      exact hlift
    · refine ⟨lanePoint D u ls j₀ δ s₀.1 σ₀.tail a, ?_⟩
      rw [← hflat]
      rw [eτ] at hb
      exact hlift.append hb
  obtain ⟨A, hA⟩ := hclosed
  have hn := hP.nodup_lift hlane h.2.1 h.2.2.1 hlev hself hdisj
  cases flip
  · simpa using hA.isCycle hn
  · simpa using hA.isCycle hn

end IsPushedLanes

end Lift

end FoamCat
