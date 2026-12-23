import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Transfer
import Canon.Published2.KauffmanBracket.StackedChords

/-!
# Kauffman values are brackets of stacked chords

The proofs on skein algebras write a diagram in discs as the list of its chords, the uppermost
first, and ask a Kauffman value to respect the relations of the Kauffman bracket.  Officially the
lists consist of unordered chords of one disc, and a function of the diagrams is extended by zero to
the lists that are no diagrams.

A Kauffman value extends in one way to unordered chords.  It is a Kauffman value exactly when chords
in different discs may be exchanged and in every disc, the other chords being fixed, the extension
is an official bracket with the same parameter.

## Main results

* `Published2.Links.ChordCalculus.existsUnique_isExtension`: the extension.
* `Published2.Links.ChordCalculus.isKauffmanValue_iff`: the two notions agree in every disc.
-/

open Published2.KauffmanBracket Published2.NoncrossingChords

namespace Published2.Links.ChordCalculus

open Canon.ChordCalculus

/-- Two chords are noncrossing when the ends of the second do not separate those of the first. -/
theorem isNoncrossing_pair_iff {P : Type*} [CircularOrder P] {a b x y : P} :
    IsNoncrossing ![s(a, b), s(x, y)] ↔
      ¬ (sbtw a x b ∧ sbtw b y a) ∧ ¬ (sbtw a y b ∧ sbtw b x a) := by
  constructor
  · exact fun h => ⟨fun h' => h 0 1 a b x y rfl rfl h'.1 h'.2,
      fun h' => h 0 1 a b y x rfl Sym2.eq_swap h'.1 h'.2⟩
  · rintro ⟨n1, n2⟩ i j p q r t h1 h2 h3 h4
    have hq : sbtw q t p → sbtw p r q → sbtw r q t ∧ sbtw t p r := fun h h' =>
      ⟨(h.trans_right h'.cyclic_right).cyclic_right, (h'.trans_right h.cyclic_right).cyclic_right⟩
    have key : ∀ {z : Sym2 P}, z = s(p, q) → z ≠ s(r, t) := by
      rintro z rfl hz
      rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [sbtw_irrefl_left h3, sbtw_irrefl_right h3]
    fin_cases i <;> fin_cases j
    · exact key h1 h2
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [n1 ⟨h3, h4⟩, n2 ⟨h3, h4⟩, n2 ⟨h4, h3⟩, n1 ⟨h4, h3⟩]
    · obtain ⟨h5, h6⟩ := hq h4 h3
      rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [n2 ⟨h5, h6⟩, n1 ⟨h6, h5⟩, n1 ⟨h5, h6⟩, n2 ⟨h6, h5⟩]
    · exact key h1 h2

variable {β : Type*} {pos disc : β × Bool → ℕ}

/-- The circular order of the ports of the disc `k`, counterclockwise: the places of the proofs are
numbered clockwise. -/
noncomputable abbrev discOrder (hpos : Function.Injective pos) (disc : β × Bool → ℕ) (k : ℕ) :
    CircularOrder {p : Port β // disc (side p) = k} :=
  let _ : LinearOrder {p : Port β // disc (side p) = k} :=
    LinearOrder.lift' (fun p => OrderDual.toDual (key pos p.1)) fun _ _ h =>
      Subtype.ext (key_injective hpos h)
  LinearOrder.toCircularOrder _

/-- Three ports are in counterclockwise order when their places decrease cyclically. -/
theorem discOrder_sbtw (hpos : Function.Injective pos) {k : ℕ}
    {a b c : {p : Port β // disc (side p) = k}} :
    (discOrder hpos disc k).sbtw a b c ↔ key pos b.1 < key pos a ∧ key pos c.1 < key pos b ∨
      key pos c.1 < key pos b ∧ key pos a.1 < key pos c ∨
        key pos a.1 < key pos c ∧ key pos b.1 < key pos a :=
  Iff.rfl

/-- Two chords of one disc with distinct ends cross in the proofs exactly when they cross
officially. -/
theorem isNoncrossing_iff (hpos : Function.Injective pos) {k : ℕ}
    {a b x y : {p : Port β // disc (side p) = k}} (h : [a.1, b.1, x.1, y.1].Nodup) :
    @IsNoncrossing _ _ (discOrder hpos disc k) ![s(a, b), s(x, y)] ↔
      ¬ Cross pos (a.1, b.1) (x.1, y.1) := by
  let _ := discOrder hpos disc k
  have h' := h.map (key_injective hpos)
  rw [isNoncrossing_pair_iff]
  simp only [discOrder_sbtw, Cross, Crosses, Between, Prod.map_apply]
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at h'
  generalize key pos a.1 = a' at *
  generalize key pos b.1 = b' at *
  generalize key pos x.1 = x' at *
  generalize key pos y.1 = y' at *
  grind

variable {R K : Type*} [CommRing R] [AddCommGroup K] [Module R K]

/-- The function `w` of lists of unordered chords extends the function `v` of the diagrams of the
proofs, by zero on the lists that are no diagrams. -/
structure IsExtension (disc : β × Bool → ℕ) (v : List (Port β × Port β) → K)
    (w : List (Sym2 (Port β)) → K) : Prop where
  /-- On diagrams the functions agree. -/
  apply_eq (l : List (Port β × Port β)) (h : IsState disc l) :
    w (l.map fun c => s(c.1, c.2)) = v l
  /-- The other lists have the value zero. -/
  eq_zero (l : List (Port β × Port β)) (h : ¬ IsState disc l) : w (l.map fun c => s(c.1, c.2)) = 0

/-- Every list of unordered chords comes from a list of directed ones. -/
theorem exists_map_eq {α : Type*} (l : List (Sym2 α)) :
    ∃ m : List (α × α), (m.map fun c => s(c.1, c.2)) = l :=
  List.map_surjective_iff.2 (fun z => z.inductionOn fun a b => ⟨(a, b), rfl⟩) l

variable {A : Rˣ} {v : List (Port β × Port β) → K} {w : List (Sym2 (Port β)) → K}

/-- The value of a diagram does not depend on the directions of its chords. -/
theorem apply_eq_of_map_eq (hv : IsKauffmanValue pos disc A v) {l m : List (Port β × Port β)}
    (h : (l.map fun c => s(c.1, c.2)) = m.map fun c => s(c.1, c.2)) (pre : List (Port β × Port β))
    (hs : IsState disc (pre ++ l)) : IsState disc (pre ++ m) ∧ v (pre ++ m) = v (pre ++ l) := by
  induction l generalizing m pre with
  | nil => rw [List.map_eq_nil_iff.1 h.symm]; exact ⟨hs, rfl⟩
  | cons x l ih =>
    obtain ⟨y, m, rfl, hy, hm⟩ := List.map_eq_cons_iff.1 h.symm
    obtain ⟨a, b⟩ := x
    obtain rfl | rfl : y = (a, b) ∨ y = (b, a) :=
      (Sym2.eq_iff.1 hy).imp (fun h => Prod.ext h.1 h.2) fun h => Prod.ext h.1 h.2
    · have := ih hm.symm (pre ++ [(a, b)]) (by simpa using hs)
      simpa using this
    · have hs' : IsState disc (pre ++ (b, a) :: l) := hs.of_ends_perm
        (by simpa using List.Perm.append_left (ends pre) (List.Perm.swap b a (ends l)))
        (disc_eq_turn hs)
      have := ih hm.symm (pre ++ [(b, a)]) (by simpa using hs')
      rw [← hv.flip pre a b l hs]
      simpa using this

/-- Every Kauffman value extends, in one way, to the lists of unordered chords, by zero on the lists
that are no diagrams. -/
theorem existsUnique_isExtension (hv : IsKauffmanValue pos disc A v) :
    ∃! w, IsExtension disc v w := by
  classical
  refine ⟨fun l => if IsState disc (exists_map_eq l).choose then v (exists_map_eq l).choose else 0,
    ⟨fun l h => ?_, fun l h => if_neg fun h' => h ?_⟩, fun w hw => funext fun l => ?_⟩
  · have := apply_eq_of_map_eq hv (exists_map_eq (l.map fun c => s(c.1, c.2))).choose_spec.symm [] h
    exact (if_pos this.1).trans this.2
  · exact (apply_eq_of_map_eq hv (exists_map_eq (l.map fun c => s(c.1, c.2))).choose_spec [] h').1
  · obtain ⟨m, hm⟩ : ∃ m, m = (exists_map_eq l).choose := ⟨_, rfl⟩
    have hl := (exists_map_eq l).choose_spec
    rw [← hm] at hl ⊢
    split_ifs with hs
    · rw [← hw.apply_eq m hs, hl]
    · rw [← hw.eq_zero m hs, hl]

/-- Neighbouring chords that do not cross may be exchanged. -/
theorem exchange_of_isKauffmanValue (hv : IsKauffmanValue pos disc A v) (hw : IsExtension disc v w)
    (l l' : List (Sym2 (Port β))) {a b x y : Port β}
    (h : disc (side a) = disc (side b) → disc (side x) = disc (side y) → [a, b, x, y].Nodup →
      ¬ Cross pos (a, b) (x, y)) :
    w (l ++ s(a, b) :: s(x, y) :: l') = w (l ++ s(x, y) :: s(a, b) :: l') := by
  obtain ⟨m, rfl⟩ := exists_map_eq l
  obtain ⟨m', rfl⟩ := exists_map_eq l'
  have e1 := hw.apply_eq (m ++ (a, b) :: (x, y) :: m')
  have e2 := hw.apply_eq (m ++ (x, y) :: (a, b) :: m')
  have e3 := hw.eq_zero (m ++ (a, b) :: (x, y) :: m')
  have e4 := hw.eq_zero (m ++ (x, y) :: (a, b) :: m')
  simp only [List.map_append, List.map_cons] at e1 e2 e3 e4
  have hp : (m ++ (a, b) :: (x, y) :: m').Perm (m ++ (x, y) :: (a, b) :: m') :=
    List.Perm.append_left m (List.Perm.swap _ _ _)
  by_cases hs : IsState disc (m ++ (a, b) :: (x, y) :: m')
  · rw [e1 hs, e2 (hs.perm hp)]
    refine (hv.swap m _ _ m' hs (h (hs.disc_eq (a, b) (by simp)) (hs.disc_eq (x, y) (by simp))
      ?_)).symm
    have := hs.nodup
    simp only [ends_append, ends_cons] at this
    exact (List.nodup_append.1 this).2.1.sublist (by simp)
  · rw [e3 hs, e4 fun h' => hs (h'.perm hp.symm)]

/-- Two neighbouring chords of a diagram may be replaced by two other chords inside discs between
the same ends. -/
theorem isState_of_perm {m m' : List (Port β × Port β)} {x y x' y' : Port β × Port β}
    (h : IsState disc (m ++ x :: y :: m'))
    (hp : [x.1, x.2, y.1, y.2].Perm [x'.1, x'.2, y'.1, y'.2])
    (hx : disc (side x'.1) = disc (side x'.2)) (hy : disc (side y'.1) = disc (side y'.2)) :
    IsState disc (m ++ x' :: y' :: m') :=
  h.of_ends_perm (ends_middle_perm hp) fun c hc => by
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h1 | rfl | rfl | h1
    exacts [h.disc_eq c (by simp [h1]), hx, hy, h.disc_eq c (by simp [h1])]

/-- The resolution of a crossing of two chords in one disc. -/
theorem resolve_of_isKauffmanValue (hv : IsKauffmanValue pos disc A v) (hw : IsExtension disc v w)
    (l l' : List (Sym2 (Port β))) {a b c d : Port β} (hab : disc (side a) = disc (side b))
    (hbc : disc (side b) = disc (side c)) (hcd : disc (side c) = disc (side d))
    (h1 : key pos a < key pos b) (h2 : key pos b < key pos c) (h3 : key pos c < key pos d) :
    w (l ++ s(a, c) :: s(b, d) :: l') =
        A • w (l ++ s(a, b) :: s(c, d) :: l') + A⁻¹ • w (l ++ s(a, d) :: s(b, c) :: l') ∧
      w (l ++ s(b, d) :: s(a, c) :: l') =
        A⁻¹ • w (l ++ s(a, b) :: s(c, d) :: l') + A • w (l ++ s(a, d) :: s(b, c) :: l') := by
  obtain ⟨m, rfl⟩ := exists_map_eq l
  obtain ⟨m', rfl⟩ := exists_map_eq l'
  have e : ∀ p q r t : Port β, [a, b, c, d].Perm [p, q, r, t] → disc (side p) = disc (side q) →
      disc (side r) = disc (side t) → (IsState disc (m ++ (a, b) :: (c, d) :: m') →
        w ((m.map fun c => s(c.1, c.2)) ++ s(p, q) :: s(r, t) :: m'.map fun c => s(c.1, c.2)) =
          v (m ++ (p, q) :: (r, t) :: m')) ∧ (¬ IsState disc (m ++ (a, b) :: (c, d) :: m') →
        w ((m.map fun c => s(c.1, c.2)) ++ s(p, q) :: s(r, t) :: m'.map fun c => s(c.1, c.2)) =
          0) := fun p q r t hp hpq hrt => by
    have h1 := hw.apply_eq (m ++ (p, q) :: (r, t) :: m')
    have h2 := hw.eq_zero (m ++ (p, q) :: (r, t) :: m')
    simp only [List.map_append, List.map_cons] at h1 h2
    exact ⟨fun h => h1 (isState_of_perm h hp hpq hrt), fun h => h2 fun h' =>
      h (isState_of_perm h' hp.symm hab hcd)⟩
  have p1 : [a, b, c, d].Perm [a, c, b, d] := ((List.Perm.swap c b [d]).cons a)
  have p2 : [a, b, c, d].Perm [b, d, a, c] := p1.trans (List.perm_append_comm (l₁ := [a, c]))
  have p3 : [a, b, c, d].Perm [a, d, b, c] := (List.perm_append_comm (l₁ := [b, c])).cons a
  have e1 := e a c b d p1 (hab.trans hbc) (hbc.trans hcd)
  have e2 := e b d a c p2 (hbc.trans hcd) (hab.trans hbc)
  have e3 := e a b c d (List.Perm.refl _) hab hcd
  have e4 := e a d b c p3 (hab.trans (hbc.trans hcd)) hbc
  by_cases hs : IsState disc (m ++ (a, b) :: (c, d) :: m')
  · rw [e1.1 hs, e2.1 hs, e3.1 hs, e4.1 hs]
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    exact ⟨hv.upper_first m a b c d m' (isState_of_perm hs p1 hac hbd) h1 h2 h3,
      hv.lower_first m a b c d m' (isState_of_perm hs p2 hbd hac) h1 h2 h3⟩
  · rw [e1.2 hs, e2.2 hs, e3.2 hs, e4.2 hs]
    simp

/-- The resolution of a crossing of two chords in one disc whose ends are in counterclockwise
order. -/
theorem resolve_of_cyclic (hv : IsKauffmanValue pos disc A v) (hw : IsExtension disc v w)
    (l l' : List (Sym2 (Port β))) {a b c d : Port β} (hab : disc (side a) = disc (side b))
    (hbc : disc (side b) = disc (side c)) (hcd : disc (side c) = disc (side d))
    (h : key pos d < key pos c ∧ key pos c < key pos b ∧ key pos b < key pos a ∨
      key pos a < key pos d ∧ key pos d < key pos c ∧ key pos c < key pos b ∨
      key pos b < key pos a ∧ key pos a < key pos d ∧ key pos d < key pos c ∨
      key pos c < key pos b ∧ key pos b < key pos a ∧ key pos a < key pos d) :
    w (l ++ s(a, c) :: s(b, d) :: l') =
      A • w (l ++ s(b, c) :: s(d, a) :: l') + A⁻¹ • w (l ++ s(a, b) :: s(c, d) :: l') := by
  have ex : ∀ {p q r t : Port β}, key pos p < key pos q → key pos q < key pos r →
      key pos r < key pos t → w (l ++ s(p, q) :: s(r, t) :: l') =
        w (l ++ s(r, t) :: s(p, q) :: l') ∧ w (l ++ s(p, t) :: s(q, r) :: l') =
          w (l ++ s(q, r) :: s(p, t) :: l') := fun h1 h2 h3 =>
    ⟨exchange_of_isKauffmanValue hv hw l l' fun _ _ _ => by
      simp only [Cross, Crosses, Between, Prod.map_apply]; grind,
    exchange_of_isKauffmanValue hv hw l l' fun _ _ _ => by
      simp only [Cross, Crosses, Between, Prod.map_apply]; grind⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := (resolve_of_isKauffmanValue hv hw l l' hcd.symm hbc.symm hab.symm h1 h2 h3).2
    rw [(ex h1 h2 h3).1, (ex h1 h2 h3).2, add_comm] at this
    simpa only [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := d) (b := b),
      Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a),
      Sym2.eq_swap (a := d) (b := c)] using this
  · have := (resolve_of_isKauffmanValue hv hw l l' (hab.trans (hbc.trans hcd)) hcd.symm hbc.symm
      h1 h2 h3).1
    rw [(ex h1 h2 h3).1] at this
    simpa only [Sym2.eq_swap (a := d) (b := b), Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := a) (b := d), Sym2.eq_swap (a := d) (b := c)] using this
  · have := (resolve_of_isKauffmanValue hv hw l l' hab.symm (hab.trans (hbc.trans hcd)) hcd.symm
      h1 h2 h3).2
    rw [add_comm] at this
    simpa only [Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := c),
      Sym2.eq_swap (a := a) (b := d)] using this
  · have := (resolve_of_isKauffmanValue hv hw l l' hbc.symm hab.symm (hab.trans (hbc.trans hcd))
      h1 h2 h3).1
    rw [(ex h1 h2 h3).2] at this
    simpa only [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := a) (b := d), Sym2.eq_swap (a := b) (b := a)] using this

/-- **Kauffman values are brackets of stacked chords.**  A function of the diagrams of chords in
several discs is a Kauffman value in the proofs exactly when neighbouring chords in different discs
may be exchanged and, for any given other chords, the function of the chords in one disc is an
official bracket. -/
theorem isKauffmanValue_iff (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hw : IsExtension disc v w) :
    IsKauffmanValue pos disc A v ↔
      (∀ l l' (a b x y : Port β), disc (side a) = disc (side b) → disc (side x) = disc (side y) →
        disc (side a) ≠ disc (side x) →
          w (l ++ s(a, b) :: s(x, y) :: l') = w (l ++ s(x, y) :: s(a, b) :: l')) ∧
      ∀ k l₀ l₁, @IsChordBracket _ _ _ (discOrder hpos disc k) _ _ _ A
        fun l => w (l₀ ++ l.map (Sym2.map Subtype.val) ++ l₁) := by
  constructor
  · intro hv
    refine ⟨fun l l' a b x y hab hxy hne => exchange_of_isKauffmanValue hv hw l l' fun _ _ _ h =>
      hne (disc_eq_of_cross hmono hab hxy h), fun k l₀ l₁ => ?_⟩
    let _ := discOrder hpos disc k
    constructor
    · intro l l' c d h
      induction c with | _ a b
      induction d with | _ x y
      have := exchange_of_isKauffmanValue hv hw (l₀ ++ l.map (Sym2.map Subtype.val))
        (l'.map (Sym2.map Subtype.val) ++ l₁) (a := a) (b := b) (x := x) (y := y) fun _ _ hn =>
          (isNoncrossing_iff hpos hn).1 h
      simpa using this
    · intro l l' a b c d h h'
      have := resolve_of_cyclic hv hw (l₀ ++ l.map (Sym2.map Subtype.val))
        (l'.map (Sym2.map Subtype.val) ++ l₁) (a := a) (b := b) (c := c) (d := d)
        (a.2.trans b.2.symm) (b.2.trans c.2.symm) (c.2.trans d.2.symm) (by
          rw [discOrder_sbtw] at h h'
          grind)
      simpa using this
  · rintro ⟨hex, hbr⟩
    have ex : ∀ l l' {a b x y : Port β}, disc (side a) = disc (side b) →
        disc (side x) = disc (side y) → [a, b, x, y].Nodup → ¬ Cross pos (a, b) (x, y) →
          w (l ++ s(a, b) :: s(x, y) :: l') = w (l ++ s(x, y) :: s(a, b) :: l') :=
      fun l l' a b x y hab hxy hn hc => by
        by_cases hax : disc (side a) = disc (side x)
        · let _ := discOrder hpos disc (disc (side a))
          have := (hbr (disc (side a)) l l').exchange [] [] s(⟨a, rfl⟩, ⟨b, hab.symm⟩)
            s(⟨x, hax.symm⟩, ⟨y, (hax.trans hxy).symm⟩) ((isNoncrossing_iff hpos hn).2 hc)
          simpa using this
        · exact hex l l' a b x y hab hxy hax
    have hn : ∀ {m m' : List (Port β × Port β)} {x y : Port β × Port β},
        IsState disc (m ++ x :: y :: m') → [x.1, x.2, y.1, y.2].Nodup := fun h => by
      have := h.nodup
      simp only [ends_append, ends_cons] at this
      exact (List.nodup_append.1 this).2.1.sublist (by simp)
    have hv : ∀ {l}, IsState disc l → v l = w (l.map fun c => s(c.1, c.2)) :=
      fun h => (hw.apply_eq _ h).symm
    have res : ∀ pre {a b c d : Port β} post, IsState disc (pre ++ (a, c) :: (b, d) :: post) →
        key pos a < key pos b → key pos b < key pos c → key pos c < key pos d →
          v (pre ++ (a, c) :: (b, d) :: post) = A • v (pre ++ (a, b) :: (c, d) :: post) +
              A⁻¹ • v (pre ++ (a, d) :: (b, c) :: post) ∧
            v (pre ++ (b, d) :: (a, c) :: post) = A⁻¹ • v (pre ++ (a, b) :: (c, d) :: post) +
              A • v (pre ++ (a, d) :: (b, c) :: post) := by
      intro pre a b c d post hs h1 h2 h3
      have hac : disc (side a) = disc (side c) := hs.disc_eq (a, c) (by simp)
      have hbd : disc (side b) = disc (side d) := hs.disc_eq (b, d) (by simp)
      have hab : disc (side a) = disc (side b) := disc_eq_of_cross hmono hac hbd (by
        simp only [Cross, Crosses, Between, Prod.map_apply]
        grind)
      have hcd := hac.symm.trans (hab.trans hbd)
      have hs' : IsState disc (pre ++ (b, d) :: (a, c) :: post) :=
        hs.perm (List.Perm.append_left pre (List.Perm.swap _ _ _))
      have hs1 : IsState disc (pre ++ (a, b) :: (c, d) :: post) :=
        isState_of_perm hs ((List.Perm.swap b c [d]).cons a) hab hcd
      have hs2 : IsState disc (pre ++ (a, d) :: (b, c) :: post) :=
        isState_of_perm hs1 ((List.perm_append_comm (l₁ := [b, c])).cons a) (hab.trans hbd)
          (hab.symm.trans hac)
      have e := ex (pre.map fun c => s(c.1, c.2)) (post.map fun c => s(c.1, c.2)) hab hcd (hn hs1)
        (by simp only [Cross, Crosses, Between, Prod.map_apply]; grind)
      let _ := discOrder hpos disc (disc (side a))
      have r := hbr (disc (side a)) (pre.map fun c => s(c.1, c.2)) (post.map fun c => s(c.1, c.2))
      have r1 := r.resolve [] [] ⟨a, rfl⟩ ⟨d, (hab.trans hbd).symm⟩ ⟨c, hac.symm⟩ ⟨b, hab.symm⟩
        (.inr (.inl ⟨h3, h1.trans h2⟩)) (.inl ⟨h2, h1⟩)
      have r2 := r.resolve [] [] ⟨b, hab.symm⟩ ⟨a, rfl⟩ ⟨d, (hab.trans hbd).symm⟩ ⟨c, hac.symm⟩
        (.inr (.inr ⟨h2.trans h3, h1⟩)) (.inl ⟨h3, h2⟩)
      have e1 : s(d, b) = s(b, d) := Sym2.eq_swap
      have e2 : s(d, c) = s(c, d) := Sym2.eq_swap
      have e3 : s(b, a) = s(a, b) := Sym2.eq_swap
      have e4 : s(c, b) = s(b, c) := Sym2.eq_swap
      simp only [List.nil_append, List.map_cons, List.map_nil, Sym2.map_mk, List.append_assoc,
        List.cons_append, e1, e2, e3, e4] at r1 r2
      rw [hv hs, hv hs', hv hs1, hv hs2]
      simp only [List.map_append, List.map_cons]
      exact ⟨by rw [e, r1], by rw [r2, add_comm]⟩
    constructor
    · intro pre a b post hs
      have hs' : IsState disc (pre ++ (b, a) :: post) := hs.of_ends_perm
        (by simpa using List.Perm.append_left (ends pre) (List.Perm.swap b a (ends post)))
        (disc_eq_turn hs)
      rw [hv hs, hv hs']
      simp only [List.map_append, List.map_cons, Sym2.eq_swap (a := b) (b := a)]
    · intro pre x y post hs hc
      have hs' : IsState disc (pre ++ y :: x :: post) :=
        hs.perm (List.Perm.append_left pre (List.Perm.swap _ _ _))
      rw [hv hs, hv hs']
      simp only [List.map_append, List.map_cons]
      exact (ex _ _ (hs.disc_eq x (by simp)) (hs.disc_eq y (by simp)) (hn hs) hc).symm
    · exact fun pre a b c d post hs h1 h2 h3 => (res pre post hs h1 h2 h3).1
    · exact fun pre a b c d post hs h1 h2 h3 => (res pre post
        (hs.perm (List.Perm.append_left pre (List.Perm.swap _ _ _))) h1 h2 h3).2

end Published2.Links.ChordCalculus
