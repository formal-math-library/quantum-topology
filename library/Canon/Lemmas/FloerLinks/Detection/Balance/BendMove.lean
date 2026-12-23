/-
Lemmas only: a bend of the curve as a move in a window.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.BendSpot
import Canon.Lemmas.FloerLinks.Detection.Balance.EvenMoves

/-!
# A bend as a move in a window

When the curve is bent across the squares `t` and `t'`, piece steps change only at their sides.
If the squares at the three vertices that come onto the curve are linked to `a` and those at the
vertex that leaves it to `b`, both without `t` and `t'`, the pieces seen from the other squares
stay, and the parity of the owned vertices changes in the pieces of `a` and of `b`.

## Main results

* `FloerLinks.Detection.IsSampledChain.bendMove`
-/

open scoped Manifold
open Grid.Cubical Relation PolyLink

namespace FloerLinks.Detection

variable {X : Finset Square} {c c' : TongueState Square} {T : Finset Square} {r r' a : Square}

/-- A piece step between two squares off `T`. -/
def StepsAway (X : Finset Square) (c : TongueState Square) (T : Finset Square) (r r' : Square) :
    Prop :=
  r ∉ T ∧ r' ∉ T ∧ ∃ (h : r ∈ X) (h' : r' ∈ X), IsPieceStep c.S c.next (Subtype.val : X → Square)
    (fun s => c.τ s.1) ⟨r, h⟩ ⟨r', h'⟩

/-- Paths off `T` go both ways. -/
theorem reflTransGen_stepsAway_symm (h : ReflTransGen (StepsAway X c T) r r') :
    ReflTransGen (StepsAway X c T) r' r :=
  ReflTransGen.mono (fun _ _ ⟨h₁, h₂, k₁, k₂, e⟩ => ⟨h₂, h₁, k₂, k₁, e.symm⟩) _ _ h.swap

/-- The ends of a path off `T` are in one piece. -/
theorem samePiece_of_stepsAway (hr : r ∈ X) (h : ReflTransGen (StepsAway X c T) r r') :
    SamePiece X c r r' := by
  induction h with
  | refl => exact ⟨hr, hr, .refl⟩
  | tail _ hst ih =>
    obtain ⟨-, -, h₁, h₂, e⟩ := hst
    exact ih.trans ⟨h₁, h₂, .single e⟩

/-- If the steps out of `T` all lead to one class, pieces off `T` are joined off `T`. -/
theorem samePiece_iff_stepsAway
    (hT : ∀ s n : X, s.1 ∈ T → n.1 ∉ T →
      IsPieceStep c.S c.next (Subtype.val : X → Square) (fun x => c.τ x.1) s n →
        ReflTransGen (StepsAway X c T) n.1 a)
    (hr : r ∈ X) (hrT : r ∉ T) (hr'T : r' ∉ T) :
    SamePiece X c r r' ↔ ReflTransGen (StepsAway X c T) r r' := by
  classical
  refine ⟨fun ⟨h, h', hp⟩ => ?_, samePiece_of_stepsAway hr⟩
  let φ : X → Square := fun s => if s.1 ∈ T then a else s.1
  have hφ : ∀ s, ReflTransGen
      (IsPieceStep c.S c.next (Subtype.val : X → Square) fun x => c.τ x.1) ⟨r, h⟩ s →
        ReflTransGen (StepsAway X c T) r (φ s) := fun s hs => by
    induction hs with
    | refl => simp only [φ, if_neg hrT]; exact .refl
    | @tail x y _ hxy ih =>
      by_cases hx : x.1 ∈ T <;> by_cases hy : y.1 ∈ T
      · simpa [φ, hx, hy] using ih
      · simp only [φ, if_pos hx, if_neg hy] at ih ⊢
        exact ih.trans (reflTransGen_stepsAway_symm (hT x y hx hy hxy))
      · simp only [φ, if_neg hx, if_pos hy] at ih ⊢
        exact ih.trans (hT y x hy hx hxy.symm)
      · simp only [φ, if_neg hx, if_neg hy] at ih ⊢
        exact ih.tail ⟨hx, hy, x.2, y.2, hxy⟩
  simpa [φ, hr'T] using hφ ⟨r', h'⟩ hp

/-- Ends of one edge. -/
theorem sym2_eq_of_edgeChain_ne_zero {a b x y : Vertex} (h : edgeChain a b x y ≠ 0) :
    s(x, y) = s(a, b) := by
  by_contra hne
  simp only [Sym2.eq_iff, not_or] at hne
  exact h (by simp [edgeChain, hne.1, hne.2])

open Classical in
/-- **A bend is a move in a window.**  Its six vertices are in `W`, `a` and `b` are not `t`, `t'`,
and the other squares at the new vertices `p`, `q`, `d` are linked to `a`, those at the vertex
`next u` to `b`; then the owners can be changed so that just the parities of the pieces of `a` and
`b` change. -/
theorem IsSampledChain.bendMove {lo hi : Vertex}
    (h : IsSampledChain lo hi c.S c.next (Subtype.val : X → Square) (fun s => c.τ s.1)
      fun s => c.lev s.1)
    {t t' : X} (ht : c.lev t.1 = 0) (ht' : c.lev t'.1 = 0) {u p q d : Vertex} (hu : u ∈ c.S)
    (hp : p ∉ c.S) (hq : q ∉ c.S) (hd : d ∉ c.S) (hpq : p ≠ q) (hdp : d ≠ p) (hdq : d ≠ q)
    (hcircle : ∀ x y, edgeSign Subtype.val (fun s => c.τ s.1) t x y =
      edgeChain u (c.next u) x y + edgeChain (c.next u) q x y + edgeChain q p x y +
        edgeChain p u x y)
    (hcircle' : ∀ x y, edgeSign Subtype.val (fun s => c.τ s.1) t' x y =
      edgeChain q (c.next u) x y + edgeChain (c.next u) (c.next (c.next u)) x y +
        edgeChain (c.next (c.next u)) d x y + edgeChain d q x y)
    (hcut : ∀ x, x = u ∨ x = c.next u ∨ x = c.next (c.next u) ∨ x = p ∨ x = q ∨ x = d →
      ∃ col, IsSmoothColouring col ∧ IsCutAt X (sheetSign c.τ c.lev) x col)
    (honly : ∀ r : X, c.lev r.1 = 0 → c.next u ∈ squareVertices r.1 → r = t ∨ r = t')
    (hexact : ∀ T : Finset Square, T = {t.1} ∨ T = {t.1, t'.1} → ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ r : X, neg r.1 = r.1.negSide (ε * retagSign T c.τ r.1)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ f : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range (Subtype.val : X → Square)) neg A f fun s =>
            s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range (Subtype.val : X → Square)) neg A G fun _ => True)
    {W : Finset Vertex}
    (hW : ∀ x, x = u ∨ x = c.next u ∨ x = c.next (c.next u) ∨ x = p ∨ x = q ∨ x = d → x ∈ W)
    {own : Vertex → Option Square} (hown : IsOwning X c own) {a b : Square}
    (ha : a ∉ ({t.1, t'.1} : Finset Square)) (hb : b ∉ ({t.1, t'.1} : Finset Square))
    (hA : ∀ r ∈ X, r ∉ ({t.1, t'.1} : Finset Square) →
      p ∈ squareVertices r ∨ q ∈ squareVertices r ∨ d ∈ squareVertices r →
        ReflTransGen (StepsAway X c {t.1, t'.1}) r a)
    (hB : ∀ r ∈ X, r ∉ ({t.1, t'.1} : Finset Square) → c.next u ∈ squareVertices r →
      ReflTransGen (StepsAway X c {t.1, t'.1}) r b)
    (hanchor : ∀ s ∈ X, s ∉ ({t.1, t'.1} : Finset Square) →
      ∃ r ∈ X, IsOutside W r ∧ SamePiece X c s r) :
    ∃ (c' : TongueState Square) (own' : Vertex → Option Square),
      (c'.S = insert d ((insert p (insert q c.S)).erase (c.next u)) ∧
        c'.τ = retagSign {t.1, t'.1} c.τ ∧ c'.lev = retagLevel {t.1, t'.1} c.lev) ∧
      IsSampledChain lo hi c'.S c'.next (Subtype.val : X → Square) (fun s => c'.τ s.1)
        (fun s => c'.lev s.1) ∧
      firstLevelCount c'.S (Subtype.val : X → Square) (fun s => c'.lev s.1) =
        firstLevelCount c.S (Subtype.val : X → Square) (fun s => c.lev s.1) ∧
      (∀ {l : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 l}, HasCurveClass c.S c.next L →
        HasCurveClass c'.S c'.next L) ∧
      IsOwning X c' own' ∧ IsWindowMove W [a, b] X c own X c' own' := by
  classical
  obtain ⟨next', ⟨n₁, n₂, n₃, n₄, n₅⟩, h', hcount, hclass⟩ :=
    h.bend ht ht' hu hp hq hd hpq hdp hdq hcircle hcircle' hcut honly hexact
  set v := c.next u with hvdef
  set w := c.next v with hwdef
  set T : Finset Square := {t.1, t'.1} with hTdef
  set S' := insert d ((insert p (insert q c.S)).erase v) with hS'
  set c₁ : TongueState Square := ⟨S', next', retagSign T c.τ, retagLevel T c.lev⟩ with hc₁
  have hvS : v ∈ c.S := (h.curve.mem u).1 hu
  have hwS : w ∈ c.S := (h.curve.mem _).1 hvS
  have huv : u ≠ v := fun e => h.curve.not_back u hu (by
    change c.next v = u
    rw [← e]
    exact e.symm)
  have hvw : v ≠ w := fun e => huv (c.next.injective e)
  have hpv : p ≠ v := fun e => hp (e ▸ hvS)
  have hqv : q ≠ v := fun e => hq (e ▸ hvS)
  have hdv : d ≠ v := fun e => hd (e ▸ hvS)
  have hlevT : ∀ s ∈ T, c.lev s = 0 := fun s hs => by
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    exacts [ht, ht']
  -- the sides of the two squares
  have hcorner : ∀ s ∈ T, ∀ x ∈ squareVertices s,
      x = u ∨ x = v ∨ x = w ∨ x = p ∨ x = q ∨ x = d := fun s hs x hx => by
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rcases mem_of_mem_squareVertices hcircle hx with e | e | e | e <;> simp [e]
    · rcases mem_of_mem_squareVertices hcircle' hx with e | e | e | e <;> simp [e]
  have hedge : ∀ s : X, s.1 ∈ T → ∀ x y,
      edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) s x y ≠ 0 →
        s(x, y) = s(u, v) ∨ s(x, y) = s(v, w) ∨ s(x, y) = s(u, p) ∨ s(x, y) = s(p, q) ∨
          s(x, y) = s(q, v) ∨ s(x, y) = s(q, d) ∨ s(x, y) = s(d, w) := fun s hs x y hne => by
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs | hs <;> rw [Subtype.ext hs] at hne
    · rw [hcircle] at hne
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨k₁, -, k₃, k₄, k₅, -, -⟩ := hcon
      have z : ∀ {a b}, s(x, y) ≠ s(a, b) → edgeChain a b x y = 0 := fun hab =>
        of_not_not fun hh => hab (sym2_eq_of_edgeChain_ne_zero hh)
      rw [Sym2.eq_swap (a := u) (b := p)] at k₃
      rw [Sym2.eq_swap (a := p) (b := q)] at k₄
      rw [Sym2.eq_swap (a := q) (b := v)] at k₅
      exact hne (by rw [z k₁, z k₅, z k₄, z k₃]; rfl)
    · rw [hcircle'] at hne
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨-, k₂, -, -, k₅, k₆, k₇⟩ := hcon
      have z : ∀ {a b}, s(x, y) ≠ s(a, b) → edgeChain a b x y = 0 := fun hab =>
        of_not_not fun hh => hab (sym2_eq_of_edgeChain_ne_zero hh)
      rw [Sym2.eq_swap (a := q) (b := d)] at k₆
      rw [Sym2.eq_swap (a := d) (b := w)] at k₇
      exact hne (by rw [z k₅, z k₂, z k₇, z k₆]; rfl)
  -- the new curve
  have hmemS' : u ∈ S' ∧ p ∈ S' ∧ q ∈ S' ∧ d ∈ S' ∧ w ∈ S' := by
    simp [hS', hu, hwS, huv, hvw.symm, hpv, hqv]
  obtain ⟨huS', hpS', hqS', hdS', hwS'⟩ := hmemS'
  have hon : ∀ {x y}, x ∈ S' → next' x = y → curveChain S' next' x y ≠ 0 ∧
      curveChain S' next' y x ≠ 0 := fun {x y} hx e => by
    subst e
    constructor <;> simp [curveChain, hx, h'.curve.not_back x hx]
  have hold : curveChain c.S c.next u v ≠ 0 ∧ curveChain c.S c.next v u ≠ 0 ∧
      curveChain c.S c.next v w ≠ 0 ∧ curveChain c.S c.next w v ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [curveChain, hu, hvS, ← hvdef, ← hwdef,
      show c.next w ≠ v from fun e => h.curve.not_back v hvS e,
      show w ≠ u from h.curve.not_back u hu]
  have hchain : ∀ x y,
      (∀ s : X, s.1 ∈ T → edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) s x y = 0) →
        curveChain S' next' x y = curveChain c.S c.next x y := fun x y hzero => by
    rw [← h'.boundary, ← h.boundary, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.1 ∈ T
    · have h0 := hzero s hs
      simp only [edgeSign] at h0 ⊢
      simp only [retagLevel, retagSign, if_pos hs, Units.val_neg, neg_mul, h0]
      simp
    · simp [edgeSign, retagLevel, retagSign, hs]
  -- steps off `T` are the same
  have hstep : ∀ r r', StepsAway X c₁ T r r' ↔ StepsAway X c T r r' := fun r r' => by
    refine and_congr_right fun hr => and_congr_right fun hr' => exists_congr fun hX =>
      exists_congr fun hX' => ?_
    have key : ∀ x y, edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) ⟨r, hX⟩ x y ≠ 0 →
        (∀ e : X, edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) e x y ≠ 0 →
          e = ⟨r, hX⟩ ∨ e = ⟨r', hX'⟩) →
        curveChain S' next' x y = curveChain c.S c.next x y := fun x y _ hall =>
      hchain x y fun s hs => by
        by_contra hne
        rcases hall s hne with e | e
        · exact hr (by rw [e] at hs; exact hs)
        · exact hr' (by rw [e] at hs; exact hs)
    have hτ : ∀ (e : X) x y,
        edgeSign (Subtype.val : X → Square) (fun z => retagSign T c.τ z.1) e x y ≠ 0 ↔
          edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) e x y ≠ 0 := fun e x y => by
      simp [edgeSign]
    simp only [IsPieceStep, hc₁, hτ]
    exact exists_congr fun x => exists_congr fun y =>
      ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨(key x y h1 h3).symm.trans h0, h1, h2, h3⟩,
        fun ⟨h0, h1, h2, h3⟩ => ⟨(key x y h1 h3).trans h0, h1, h2, h3⟩⟩
  have hpath : ∀ r r', ReflTransGen (StepsAway X c₁ T) r r' ↔
      ReflTransGen (StepsAway X c T) r r' :=
    fun r r' => ⟨ReflTransGen.mono (fun x y => (hstep x y).1) r r',
      ReflTransGen.mono (fun x y => (hstep x y).2) r r'⟩
  -- both vertices of an edge are vertices of a square at it
  have hends : ∀ (τ : X → ℤˣ) (s : X) (x y : Vertex),
      edgeSign (Subtype.val : X → Square) τ s x y ≠ 0 →
        x ∈ squareVertices s.1 ∧ y ∈ squareVertices s.1 := fun τ s x y hne =>
    ⟨mem_squareVertices_of_boundary_ne_zero (right_ne_zero_of_mul hne),
      mem_squareVertices_of_boundary_ne_zero (v := x) (right_ne_zero_of_mul (a := (τ s : ℤ))
        (by rw [← edgeSign, edgeSign_swap, neg_ne_zero]; exact hne))⟩
  have hout : ∀ s n : X, s.1 ∈ T → n.1 ∉ T →
      IsPieceStep c.S c.next (Subtype.val : X → Square) (fun z => c.τ z.1) s n →
        ReflTransGen (StepsAway X c T) n.1 a := by
    rintro s n hs hn ⟨x, y, hc0, hxs, hxn, -⟩
    obtain ⟨mx, my⟩ := hends _ n x y hxn
    refine hA n.1 n.2 hn ?_
    rcases hedge s hs x y hxs with e | e | e | e | e | e | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd hc0 hold.1, absurd hc0 hold.2.1, absurd hc0 hold.2.2.1, absurd hc0 hold.2.2.2,
      .inl my, .inl mx, .inl mx, .inl my, .inr (.inl mx), .inr (.inl my), .inr (.inl mx),
      .inr (.inl my), .inr (.inr mx), .inr (.inr my)]
  have hout' : ∀ s n : X, s.1 ∈ T → n.1 ∉ T →
      IsPieceStep c₁.S c₁.next (Subtype.val : X → Square) (fun z => c₁.τ z.1) s n →
        ReflTransGen (StepsAway X c₁ T) n.1 b := by
    rintro s n hs hn ⟨x, y, hc0, hxs, hxn, -⟩
    obtain ⟨mx, my⟩ := hends _ n x y hxn
    refine (hpath _ _).2 (hB n.1 n.2 hn ?_)
    have hxs' : edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) s x y ≠ 0 := by
      simpa [edgeSign] using hxs
    rcases hedge s hs x y hxs' with e | e | e | e | e | e | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [my, mx, mx, my, absurd hc0 (hon huS' n₁).1, absurd hc0 (hon huS' n₁).2,
      absurd hc0 (hon hpS' n₂).1, absurd hc0 (hon hpS' n₂).2, my, mx,
      absurd hc0 (hon hqS' n₃).1, absurd hc0 (hon hqS' n₃).2, absurd hc0 (hon hdS' n₄).1,
      absurd hc0 (hon hdS' n₄).2]
  have hsame : ∀ r r', r ∈ X → r ∉ T → r' ∉ T →
      (SamePiece X c r r' ↔ ReflTransGen (StepsAway X c T) r r') ∧
      (SamePiece X c₁ r r' ↔ SamePiece X c r r') := fun r r' hr hrT hr'T =>
    ⟨samePiece_iff_stepsAway hout hr hrT hr'T,
      (samePiece_iff_stepsAway hout' hr hrT hr'T).trans
        ((hpath _ _).trans (samePiece_iff_stepsAway hout hr hrT hr'T).symm)⟩
  -- the squares `t`, `t'` are in the piece of `a` before and of `b` after
  have hsides : edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) t u v ≠ 0 ∧
      edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) t' v w ≠ 0 ∧
      edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) t p u ≠ 0 ∧
      edgeSign (Subtype.val : X → Square) (fun z => c.τ z.1) t' w d ≠ 0 ∧
      curveChain c.S c.next p u = 0 ∧ curveChain c.S c.next w d = 0 := by
    have hup : u ≠ p := fun e => hp (e ▸ hu)
    have huq : u ≠ q := fun e => hq (e ▸ hu)
    have hwq : w ≠ q := fun e => hq (e ▸ hwS)
    have hwd : w ≠ d := fun e => hd (e ▸ hwS)
    simp [hcircle, hcircle', edgeChain, huv, huv.symm, hup, hup.symm, huq, hpv, hpv.symm,
      hqv.symm, hdv, hdv.symm, hpq, hvw, hvw.symm, hwq, hwd, hwd.symm, hdq,
      curveChain_eq_zero_of_notMem h.curve (Or.inl hp),
      curveChain_eq_zero_of_notMem h.curve (Or.inr hd)]
  obtain ⟨st, st', sp, sd, hcp, hcd⟩ := hsides
  have hnotT : ∀ s : X, s.1 ∈ T → s = t ∨ s = t' := fun s hs => by
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hs
    exact hs.imp Subtype.ext Subtype.ext
  have hTa : ∀ s : X, s.1 ∈ T → SamePiece X c s.1 a := by
    intro s hs
    obtain ⟨x, y, z, hz, hsz, hcz, hTz⟩ : ∃ x y z, (z = p ∨ z = d) ∧
        edgeSign (Subtype.val : X → Square) (fun o => c.τ o.1) s x y ≠ 0 ∧
        curveChain c.S c.next x y = 0 ∧ ((x = z ∨ y = z) ∧
          ∀ e : X, e.1 ∈ T → z ∈ squareVertices e.1 → e = s) := by
      rcases hnotT s hs with rfl | rfl
      · refine ⟨p, u, p, .inl rfl, sp, hcp, .inl rfl, fun e he hpe => ?_⟩
        refine (hnotT e he).resolve_right fun e' => ?_
        rw [e'] at hpe
        rcases mem_of_mem_squareVertices hcircle' hpe with k | k | k | k
        exacts [hpq k, hpv k, hp (k.symm ▸ hwS), hdp k.symm]
      · refine ⟨w, d, d, .inr rfl, sd, hcd, .inr rfl, fun e he hde => ?_⟩
        refine (hnotT e he).resolve_left fun e' => ?_
        rw [e'] at hde
        rcases mem_of_mem_squareVertices hcircle hde with k | k | k | k
        exacts [hd (k.symm ▸ hu), hdv k, hdq k, hdp k]
    obtain ⟨r, r', hl, hr, hr', -⟩ := h.edges x y s hcz hsz
    have hr'0 : edgeSign (Subtype.val : X → Square) (fun o => c.τ o.1) r' x y ≠ 0 := by
      rw [hr']; exact neg_ne_zero.2 hr
    have hrr : r ≠ r' := fun e => hr (by rw [← e] at hr'; omega)
    obtain ⟨o, ho, hoz⟩ : ∃ o : X, o ≠ s ∧
        edgeSign (Subtype.val : X → Square) (fun o => c.τ o.1) o x y ≠ 0 := by
      by_cases hrs : r = s
      exacts [⟨r', fun e => hrr (hrs.trans e.symm), hr'0⟩, ⟨r, hrs, hr⟩]
    obtain ⟨col, hcol, hc⟩ := hcut x (hcorner s.1 hs x (hends _ s x y hsz).1)
    have hzo : z ∈ squareVertices o.1 := by
      rcases hTz.1 with e | e
      exacts [e ▸ (hends _ o x y hoz).1, e ▸ (hends _ o x y hoz).2]
    have hoT : o.1 ∉ T := fun hoT => ho (hTz.2 o hoT hzo)
    have hpieceStep : IsPieceStep c.S c.next (Subtype.val : X → Square) (fun o => c.τ o.1) s o :=
      ⟨x, y, hcz, hsz, hoz, fun e he => or_iff_not_imp_left.2 fun hes =>
        hc.eq_of_edgeSign_ne_zero hcol hsz he hoz hes ho⟩
    exact (SamePiece.trans ⟨s.2, o.2, .single hpieceStep⟩
      (samePiece_of_stepsAway o.2 (hout s o hs hoT hpieceStep)))
  have hTb : ∀ s : X, s.1 ∈ T → ∃ o : X, o.1 ∉ T ∧ SamePiece X c₁ s.1 o.1 := by
    intro s hs
    obtain ⟨x, y, hsz, hcz, hx⟩ : ∃ x y,
        edgeSign (Subtype.val : X → Square) (fun o => c.τ o.1) s x y ≠ 0 ∧
        curveChain c.S c.next x y ≠ 0 ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = w)) := by
      rcases hnotT s hs with rfl | rfl
      · exact ⟨u, v, st, hold.1, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, w, st', hold.2.2.1, .inr ⟨rfl, rfl⟩⟩
    obtain ⟨t₀, t₁, h₀, h₁, e₀, e₁, hall⟩ := h.knot x y hcz
    have ht₁T : t₁.1 ∉ T := fun hT => by have := hlevT _ hT; omega
    have hs₀ : s = t₀ := (hall s hsz).resolve_right fun e => ht₁T (e ▸ hs)
    refine ⟨t₁, ht₁T, s.2, t₁.2, .single ⟨x, y, ?_, ?_, ?_, fun e he => ?_⟩⟩
    · change curveChain S' next' x y = 0
      have hdiff : ∀ s' : X, edgeSign (Subtype.val : X → Square) (fun o => c.τ o.1) s' x y ≠ 0 →
          s' = s ∨ s' = t₁ := fun s' hne => hs₀ ▸ hall s' hne
      rw [← h'.boundary]
      refine Finset.sum_eq_zero fun e he => ?_
      by_contra hne
      rcases hdiff e (by simpa [edgeSign] using hne) with rfl | rfl
      · exact absurd (Finset.mem_filter.1 he).2 (by simp [retagLevel, hs])
      · exact absurd (Finset.mem_filter.1 he).2 (by simp [retagLevel, ht₁T, h₁])
    · simpa [edgeSign] using hsz
    · simp only [edgeSign, ne_eq, mul_eq_zero, Units.ne_zero, false_or]
      have := e₁ ▸ hcz
      simpa [edgeSign] using this
    · exact hs₀ ▸ hall e (by simpa [edgeSign] using he)
  -- the new owners
  obtain ⟨t₀, s₀, -, hs₀lev, -, hs₀, -⟩ := h.knot u v hold.1
  have hs₀T : s₀.1 ∉ T := fun hT => by have := hlevT _ hT; omega
  have hs₀v : v ∈ squareVertices s₀.1 := (hends _ s₀ u v (by rw [hs₀]; exact hold.1)).2
  let own' : Vertex → Option Square := fun x =>
    if x = v then some s₀.1 else if x = p ∨ x = q ∨ x = d then none else own x
  have hkeep : ∀ {x}, x ∉ S' → x ≠ v → x ∉ c.S ∧ ∀ s : X, x ∈ squareVertices s.1 → s.1 ∉ T := by
    intro x hx hxv
    refine ⟨fun hxS => hx (by simp [hS', hxS, hxv]), fun s hxs hs => ?_⟩
    rcases hcorner s.1 hs x hxs with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hx huS', hxv rfl, hx hwS', hx hpS', hx hqS', hx hdS']
  have hown' : IsOwning X c₁ own' := by
    refine ⟨fun x r hr => ?_, fun s hs x hx hxS => ?_⟩
    · by_cases hxv : x = v
      · subst hxv
        obtain rfl : s₀.1 = r := by simpa [own'] using hr
        refine ⟨by simp [hc₁, hS', hdv.symm], s₀.2, ?_⟩
        obtain ⟨col, hcol, hc⟩ := hcut v (.inr (.inl rfl))
        rw [← sheetSign_retag (T := T) (τ := c.τ) hlevT] at hc
        refine (hc.of_sheetSign fun z hz hvz => ?_).isSoleFreeAt hcol.not s₀ hs₀v
        by_cases hzT : z ∈ T
        · simp [retagLevel, hzT]
        · simp only [retagLevel, hzT, if_false]
          exact fun h0 => hzT (by
            rcases honly ⟨z, hz⟩ h0 hvz with e | e <;> simp [hTdef, ← congrArg Subtype.val e])
      · simp only [own', if_neg hxv] at hr
        split_ifs at hr with hpqd
        obtain ⟨hxS, hX, hfree⟩ := hown.1 x r hr
        have hx' : x ∉ S' := by
          simp only [not_or] at hpqd
          simp [hS', hpqd, hxS]
        refine ⟨hx', hX, hfree.congr fun s hs => ?_⟩
        simp [hc₁, retagSign, (hkeep hx' hxv).2 s hs]
    · by_cases hxv : x = v
      · simp [own', hxv]
      · have : ¬ (x = p ∨ x = q ∨ x = d) := by
          rintro (rfl | rfl | rfl)
          exacts [hxS hpS', hxS hqS', hxS hdS']
        simp only [own', if_neg hxv, if_neg this]
        exact hown.2 s hs x hx (hkeep hxS hxv).1
  have hnotout : ∀ {r}, IsOutside W r → r ∉ T := fun ⟨x, hx, hxW⟩ hr =>
    hxW (hW x (hcorner _ hr x hx))
  refine ⟨c₁, own', ⟨rfl, rfl, rfl⟩, h', hcount, hclass, hown', fun x hx => ?_,
    fun r hr r' _ hro hro' => (hsame r r' hr (hnotout hro) (hnotout hro')).2,
    fun s hs => ?_, fun r hr hro => ?_⟩
  · have hx6 : x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ x ≠ p ∧ x ≠ q ∧ x ≠ d := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact hx (hW _ (by simp))
    refine ⟨fun s _ => Iff.rfl, fun s _ hxs => ?_, ?_, fun hxS => n₅ x hxS hx6.1 hx6.2.1⟩
    · have : s ∉ T := fun hs => hx (hW x (hcorner s hs x hxs))
      simp [hc₁, retagSign, retagLevel, this]
    · simp [hc₁, hS', hx6]
  · by_cases hsT : s ∈ T
    · obtain ⟨o, hoT, hso⟩ := hTb ⟨s, hs⟩ hsT
      obtain ⟨r, hr, hro, hor⟩ := hanchor o.1 o.2 hoT
      exact ⟨r, hr, hro, hso.trans ((hsame o.1 r o.2 hoT (hnotout hro)).2.2 hor)⟩
    · obtain ⟨r, hr, hro, hor⟩ := hanchor s hs hsT
      exact ⟨r, hr, hro, (hsame s r hs hsT (hnotout hro)).2.2 hor⟩
  -- the parities
  have hrT := hnotout hro
  let f₀ : Vertex → ZMod 2 := fun x =>
    if x ∉ c.S ∧ ∃ z, own x = some z ∧ SamePiece X c r z then 1 else 0
  let f₁ : Vertex → ZMod 2 := fun x =>
    if x ∉ S' ∧ ∃ z, own' x = some z ∧ SamePiece X c₁ r z then 1 else 0
  let ind : Square → ZMod 2 := fun z => if SamePiece X c r z then 1 else 0
  have hV : ∀ {e : X} {x}, x ∈ squareVertices e.1 → x ∈ X.biUnion squareVertices :=
    fun {e x} hx => Finset.mem_biUnion.2 ⟨e.1, e.2, hx⟩
  have hsquare : v ∈ squareVertices t.1 ∧ p ∈ squareVertices t.1 ∧ q ∈ squareVertices t'.1 ∧
      d ∈ squareVertices t'.1 := by
    refine ⟨(hends _ t u v st).2, (hends _ t p u sp).1, ?_, (hends _ t' w d sd).2⟩
    refine (hends (fun z : X => c.τ z.1) t' q v ?_).1
    rw [hcircle']
    simp [edgeChain, hqv, hqv.symm, hdq.symm, hdv.symm, hvw,
      show q ≠ w from fun e => hq (e ▸ hwS)]
  have hnew : ∀ x, x = p ∨ x = q ∨ x = d → x ∈ X.biUnion squareVertices →
      f₀ x = ind a ∧ f₁ x = 0 := by
    intro x hx hxV
    have hxS : x ∉ c.S := by rcases hx with rfl | rfl | rfl <;> assumption
    have hxS' : x ∈ S' := by rcases hx with rfl | rfl | rfl <;> assumption
    refine ⟨?_, if_neg fun hh => hh.1 hxS'⟩
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hxV
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hown.2 s hs x hxs hxS)
    obtain ⟨-, hzX, o, π, ho, -⟩ := hown.1 x z hz
    have hxz : x ∈ squareVertices z := by
      rw [show z = _ from ho]; exact squareVertices_octantFace x o π
    have hza : SamePiece X c z a := by
      by_cases hzT : z ∈ T
      · exact hTa ⟨z, hzX⟩ hzT
      · exact samePiece_of_stepsAway hzX (hA z hzX hzT (by
          rcases hx with rfl | rfl | rfl
          exacts [.inl hxz, .inr (.inl hxz), .inr (.inr hxz)]))
    refine if_congr ⟨fun ⟨_, z', hz', hp'⟩ => ?_, fun hp' => ⟨hxS, z, hz, hp'.trans hza.symm⟩⟩
      rfl rfl
    rw [hz, Option.some.injEq] at hz'
    subst hz'
    exact hp'.trans hza
  have hf₁v : f₁ v = ind b := by
    have hvS' : v ∉ S' := by simp [hS', hdv.symm]
    have hs₀b : SamePiece X c s₀.1 b :=
      samePiece_of_stepsAway s₀.2 (hB s₀.1 s₀.2 hs₀T hs₀v)
    refine if_congr ⟨?_, fun hp' => ⟨hvS', s₀.1, by simp [own'],
      (hsame r s₀.1 hr hrT hs₀T).2.2 (hp'.trans hs₀b.symm)⟩⟩ rfl rfl
    rintro ⟨-, z, hz, hp'⟩
    obtain rfl : s₀.1 = z := by simpa [own'] using hz
    exact ((hsame r s₀.1 hr hrT hs₀T).2.1 hp').trans hs₀b
  have hrest : ∀ x, x ≠ v → x ≠ p → x ≠ q → x ≠ d → f₁ x = f₀ x := by
    intro x hxv hxp hxq hxd
    have hSS : x ∈ S' ↔ x ∈ c.S := by simp [hS', hxv, hxp, hxq, hxd]
    by_cases hxS : x ∈ c.S
    · simp [f₀, f₁, hxS, hSS]
    refine if_congr ?_ rfl rfl
    simp only [hSS, own', if_neg hxv, if_neg (show ¬(x = p ∨ x = q ∨ x = d) by tauto)]
    refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun hz => ?_
    obtain ⟨-, hzX, o, π, ho, -⟩ := hown.1 x z hz
    have hzT : z ∉ T := (hkeep (hSS.not.2 hxS) hxv).2 ⟨z, hzX⟩ (by
      rw [show ((⟨z, hzX⟩ : X) : Square) = _ from ho]; exact squareVertices_octantFace x o π)
    exact (hsame r z hr hrT hzT).2
  have hcard : ∀ (S : Finset Vertex) (P : Vertex → Prop) [DecidablePred P],
      (((X.biUnion squareVertices \ S).filter P).card : ZMod 2) =
        ∑ x ∈ X.biUnion squareVertices, if x ∉ S ∧ P x then 1 else 0 := fun S P _ => by
    rw [← Finset.natCast_card_filter]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, and_assoc]
  have hsum : ∑ x ∈ X.biUnion squareVertices, (f₁ x - f₀ x) = ind b - (ind a + ind a + ind a) := by
    rw [← Finset.sum_subset (s₁ := ({v, p, q, d} : Finset Vertex))
      (by simp [Finset.insert_subset_iff, hV hsquare.1, hV hsquare.2.1, hV hsquare.2.2.1,
        hV hsquare.2.2.2])
      (fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hrest x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2, sub_self]),
      Finset.sum_insert (by simp [hpv.symm, hqv.symm, hdv.symm]),
      Finset.sum_insert (by simp [hpq, hdp.symm]), Finset.sum_pair hdq.symm,
      hf₁v, show f₀ v = 0 from if_neg fun hh => hh.1 hvS,
      (hnew p (.inl rfl) (hV hsquare.2.1)).1, (hnew p (.inl rfl) (hV hsquare.2.1)).2,
      (hnew q (.inr (.inl rfl)) (hV hsquare.2.2.1)).1,
      (hnew q (.inr (.inl rfl)) (hV hsquare.2.2.1)).2,
      (hnew d (.inr (.inr rfl)) (hV hsquare.2.2.2)).1,
      (hnew d (.inr (.inr rfl)) (hV hsquare.2.2.2)).2]
    ring
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add'] at hsum
  have hpar : pieceParity X c [a, b] r = ind a + ind b := by
    simp only [pieceParity, ind]
    by_cases h1 : SamePiece X c r a <;> by_cases h2 : SamePiece X c r b <;>
      simp [h1, h2] <;> decide
  unfold ownedParity
  rw [hcard, hcard, show (∑ x ∈ X.biUnion squareVertices, _) = _ from hsum, hpar]
  generalize ind a = i
  generalize ind b = j
  congr 1
  revert i j
  decide

end FloerLinks.Detection
