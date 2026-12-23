/-
Lemmas only: a chain with even owners, refined nine times and bumped, has a pairing.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddlePartition
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddleTransfer

/-!
# The paired middle chain

A sampled chain with even owners is refined nine times and bumped as a middle choice says.  Each
piece of the choice is paired by sole free squares of the bumped chain
(`FloerLinks.Detection.MiddleChoice.hasMates_edgePiece` and
`FloerLinks.Detection.MiddleChoice.hasMates_singlePiece`) and every vertex off the curve lies
in a piece (`FloerLinks.Detection.MiddleChoice.exists_mem_piece`).  So the bumped refinement
has a pairing (`FloerLinks.Detection.MiddleChoice.nonempty_pairing`).
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {sq : ι → Square} {a : TongueState ι} {L : List (Square × Bool)}
  {X' : Finset Square} {τ' : Square → ℤˣ} {lev' : Square → ℕ} {S : Finset Vertex}
  {v w : Vertex}

open Classical in
/-- New neighbours at a block can be mates. -/
theorem IsBumped.canBeMates_block {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ}
    (hb : IsBumped X τ lev L X' τ' lev') {q : Square × Bool} (hq : q ∈ L)
    (hv : v ∈ blockCorners q) (hw : w ∈ blockCorners q) (hvS : v ∉ S) (hwS : w ∉ S)
    (hne : ∀ q ∈ L, v ≠ bumpPoint q.1 q.2 1 1 false)
    (hne' : ∀ q ∈ L, w ≠ bumpPoint q.1 q.2 1 1 false) (hadj : Adjacent v w) :
    CanBeMates S (Subtype.val : X' → Square) (fun t => τ' t.1) v w := by
  obtain ⟨t, ht⟩ := hb.neighbours q hq v hv w hw (hne q hq) (hne' q hq) hadj
  exact ⟨hvS, hwS, t, ht,
    hb.soleFree t v (mem_squareVertices_of_boundary_ne_zero ht) ⟨q, hq, hv⟩,
    hb.soleFree t w (mem_squareVertices_of_boundary_ne_zero (u := w) (v := v)
      (by rw [boundary_swap]; exact neg_ne_zero.2 ht)) ⟨q, hq, hw⟩⟩

open Classical in
/-- **Mates stay mates after bumps** unless one is the middle of a spot. -/
theorem IsBumped.canBeMates (hsq : Function.Injective sq)
    (hb : IsBumped (univ.image sq) (squareState sq a).τ (squareState sq a).lev L X' τ' lev')
    (h : CanBeMates S sq a.τ v w) (hne : ∀ q ∈ L, v ≠ bumpPoint q.1 q.2 1 1 false)
    (hne' : ∀ q ∈ L, w ≠ bumpPoint q.1 q.2 1 1 false) :
    CanBeMates S (Subtype.val : X' → Square) (fun t => τ' t.1) v w := by
  obtain ⟨hvS, hwS, t, ht, hfv, hfw⟩ := h
  by_cases hblock : ∃ q ∈ L, v ∈ blockCorners q ∧ w ∈ blockCorners q
  · obtain ⟨q, hq, hv, hw⟩ := hblock
    exact hb.canBeMates_block hq hv hw hvS hwS hne hne' (adjacent_of_boundary_ne_zero ht)
  have hvt := mem_squareVertices_of_boundary_ne_zero ht
  have hwt : w ∈ squareVertices (sq t) :=
    mem_squareVertices_of_boundary_ne_zero (u := w) (v := v)
      (by rw [boundary_swap]; exact neg_ne_zero.2 ht)
  have hX : sq t ∈ univ.image sq := mem_image_of_mem sq (mem_univ t)
  have hX' : sq t ∈ X' := (hb.same (sq t) fun q hq hsub =>
    hblock ⟨q, hq, hsub hvt, hsub hwt⟩).1.2 hX
  have key : ∀ x, x ∈ squareVertices (sq t) → IsSoleFreeAt sq a.τ t x →
      IsSoleFreeAt (Subtype.val : X' → Square) (fun t => τ' t.1) ⟨sq t, hX'⟩ x := fun x hx hf => by
    by_cases hin : ∃ q ∈ L, x ∈ blockCorners q
    · exact hb.soleFree ⟨sq t, hX'⟩ x hx hin
    · push Not at hin
      refine IsSoleFreeAt.of_same (t := (⟨sq t, hX⟩ : ↥(univ.image sq))) (fun o p => ?_) rfl
        ((isSoleFreeAt_squareState hsq a hX).2 hf)
      obtain ⟨h₁, h₂⟩ := hb.same_at hin (squareVertices_octantFace x o p)
      exact ⟨h₁, fun hs => (h₂ hs).1⟩
  exact ⟨hvS, hwS, ⟨sq t, hX'⟩, ht, key v hvt hfv, key w hwt hfw⟩

/-- Points one step apart in a subdivided square, or above such, are neighbours. -/
theorem adjacent_spotPoint (k : ℕ) (s : Square) {p q : ℕ × ℕ} (h : IsGridStep p q) (off : Bool) :
    Adjacent (spotPoint k s p off) (spotPoint k s q off) := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [IsGridStep] at h
  cases P <;> cases off <;>
    simp [Adjacent, spotPoint, subdivisionPoint, axisStep, Square.corner, Plane.normal, dirSign,
      scaled] <;>
    omega

/-- A point and the one above it are neighbours. -/
theorem adjacent_spotPoint_upright (k : ℕ) (s : Square) (p : ℕ × ℕ) {off off' : Bool}
    (h : off ≠ off') : Adjacent (spotPoint k s p off) (spotPoint k s p off') := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases off <;> cases off' <;>
    simp [Adjacent, spotPoint, subdivisionPoint, axisStep, Square.corner, Plane.normal, dirSign]
      at h ⊢

/-- Different points of an edge are different. -/
theorem edgePoint_injective {k m m' : ℕ} {u w : Vertex} (h : Adjacent u w)
    (e : edgePoint k u w m = edgePoint k u w m') : m = m' := by
  simp only [edgePoint, Vertex.mk.injEq, add_right_inj, mul_eq_mul_right_iff, Nat.cast_inj] at e
  unfold Adjacent at h
  omega

namespace MiddleChoice

variable {lo hi : Vertex} {C : MiddleChoice a.S a.next sq a.τ}

/-- A point of the square off the middles of its spots is no middle. -/
theorem ne_middle (hsq : Function.Injective sq)
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b) {r : ι}
    {x : (ℕ × ℕ) × Bool} (hx : IsSquarePoint x)
    (hne : ∀ b ∈ C.bumps r, x ≠ ((b.1 + 1, b.2 + 1), false)) :
    ∀ q ∈ L, squarePointVertex sq r x ≠ bumpPoint q.1 q.2 1 1 false := fun q hq e => by
  obtain ⟨r', b, hbB, rfl⟩ := (hL q).1 hq
  have hmid : IsSquarePoint ((b.1 + 1, b.2 + 1), false) :=
    C.isSquarePoint_spot hbB (by simp [spotPoints]) false
  obtain ⟨rfl, rfl⟩ := eq_of_squarePointVertex_eq hsq hx hmid
    (e.trans (bumpPoint_refinedSpot 9 (sq r') b 1 1 false))
  exact hne b hbB rfl

/-- A point of a share is no middle. -/
theorem ne_middle_of_share (hsq : Function.Injective sq)
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b) {r : ι}
    {x : (ℕ × ℕ) × Bool} (hx : x ∈ C.share r) :
    ∀ q ∈ L, squarePointVertex sq r x ≠ bumpPoint q.1 q.2 1 1 false :=
  ne_middle hsq hL (C.isSquarePoint_share hx) fun b hbB e => by
    rcases hx with ⟨e', -⟩ | ⟨-, -, -, hc⟩
    · rw [e] at e'
      exact Bool.noConfusion e'
    · exact hc b hbB (by rw [e])

/-- A point of an edge is no middle. -/
theorem edgePoint_ne_middle
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b) {u w : Vertex}
    (hab : Adjacent u w) {m : ℕ} (hm : m ≤ 9) :
    ∀ q ∈ L, edgePoint 9 u w m ≠ bumpPoint q.1 q.2 1 1 false := fun q hq e => by
  obtain ⟨r, b, hbB, rfl⟩ := (hL q).1 hq
  exact squarePointVertex_ne_edgePoint (C.isSquarePoint_spot hbB (p := (b.1 + 1, b.2 + 1))
    (by simp [spotPoints]) false) hab hm
      (e.trans (bumpPoint_refinedSpot 9 (sq r) b 1 1 false)).symm

omit [Fintype ι] in
/-- A point of a spot or above it is a corner of its block. -/
theorem mem_blockCorners_spot {r : ι} {b p : ℕ × ℕ} (hp : p ∈ spotPoints b) (off : Bool) :
    squarePointVertex sq r (p, off) ∈ blockCorners (refinedSpot 9 (sq r) b) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨b₁, b₂⟩ := b
  simp only [spotPoints, Finset.mem_product, Finset.mem_Icc] at hp
  have h := bumpPoint_refinedSpot 9 (sq r) (b₁, b₂) (p₁ - b₁) (p₂ - b₂) off
  rw [show b₁ + (p₁ - b₁) = p₁ by omega, show b₂ + (p₂ - b₂) = p₂ by omega] at h
  show spotPoint 9 (sq r) (p₁, p₂) off ∈ _
  rw [← h]
  exact bumpPoint_mem (by omega) (by omega) off

open Classical in
/-- **The edge pieces are paired.** -/
theorem hasMates_edgePiece (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b)
    (hb : IsBumped (univ.image (refinedSquare 9 sq))
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).τ
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).lev L X' τ' lev')
    (uw : Vertex × Vertex) :
    HasMates (CanBeMates (refinedCurve 9 a.S a.next) (Subtype.val : X' → Square) fun t => τ' t.1)
      (C.piece (.inl uw)) := by
  by_cases hE : C.IsOpenEdge uw
  swap
  · exact ⟨id, fun p hp => absurd hp.1 hE⟩
  obtain ⟨u, w⟩ := uw
  obtain ⟨⟨r₀, e₀, he₀⟩, hc⟩ := hE
  have hab : Adjacent u w := by
    have := adjacent_sideEnds (sq r₀) e₀
    rwa [he₀] at this
  have hs : edgeSign sq a.τ r₀ u w ≠ 0 := by
    have := boundary_sideEnds_ne_zero (sq r₀) e₀
    rw [he₀] at this
    exact mul_ne_zero (Units.ne_zero _) this
  have hstep : ∀ m, m < 9 → (m = 0 → claimBit C.own sq u w = true) →
      (m + 1 = 9 → claimBit C.own sq w u = true) →
      CanBeMates (refinedCurve 9 a.S a.next) (Subtype.val : X' → Square) (fun t => τ' t.1)
        (edgePoint 9 u w m) (edgePoint 9 u w (m + 1)) := by
    intro m hm h0 h9
    refine hb.canBeMates (refinedSquare_injective (by omega) h.injective) ?_
      (edgePoint_ne_middle hL hab hm.le) (edgePoint_ne_middle hL hab hm)
    by_cases hm0 : m = 0
    · obtain ⟨r, hr⟩ : ∃ r, Claims C.own sq r u w := by simpa [claimBit] using h0 hm0
      obtain ⟨hu, -, halone⟩ := hr.isAloneAt h C.own_spec
      exact canBeMates_edgePoint h halone hc hm (fun _ => ⟨hu, (C.own_spec u r hr.1).2⟩)
        fun e => by omega
    by_cases hm9 : m + 1 = 9
    · obtain ⟨r, hr⟩ : ∃ r, Claims C.own sq r w u := by simpa [claimBit] using h9 hm9
      obtain ⟨hwS, -, halone⟩ := hr.isAloneAt h C.own_spec
      exact canBeMates_edgePoint h (IsAloneAt.comm.1 halone) hc hm (fun e => absurd e hm0)
        fun _ => ⟨hwS, (C.own_spec w r hr.1).2⟩
    obtain ⟨x, x', -, hx, hx', hall⟩ := h.edges u w r₀ hc hs
    obtain ⟨r, hr, hothers⟩ := exists_alone hx hx' hs fun e h₁ h₂ h₃ => (hall e h₁ h₂ h₃).2
    refine canBeMates_edgePoint h ⟨hr, fun y hy => by_contra fun hyr => ?_⟩ hc hm
      (fun e => absurd e hm0) fun e => absurd e hm9
    have := hothers y hyr (hy.trans_ne hr)
    omega
  refine Eq.subst (motive := HasMates _) (Set.ext fun v => ?_)
    ((C.edge_mates u w).imageOn (f := edgePoint 9 u w)
      (fun m _ m' _ e => edgePoint_injective hab e) ?_)
  · constructor
    · rintro ⟨m, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
      exact ⟨⟨⟨r₀, e₀, he₀⟩, hc⟩, m, h₁, h₂, h₃, h₄, rfl⟩
    · rintro ⟨-, m, h₁, h₂, h₃, h₄, rfl⟩
      exact ⟨m, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
  · rintro m ⟨hm, h0, h9, -⟩ m' ⟨hm', h0', h9', -⟩ (rfl | rfl)
    · exact hstep m (by omega) h0 h9'
    · exact (hstep m' (by omega) h0' h9).symm

open Classical in
/-- **The single pieces are paired.** -/
theorem hasMates_singlePiece (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b)
    (hb : IsBumped (univ.image (refinedSquare 9 sq))
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).τ
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).lev L X' τ' lev')
    (ri : ι × Fin 4) :
    HasMates (CanBeMates (refinedCurve 9 a.S a.next) (Subtype.val : X' → Square) fun t => τ' t.1)
      (C.piece (.inr (.inl ri))) := by
  obtain ⟨r, i⟩ := ri
  by_cases hr : C.HasSingle r i
  swap
  · exact ⟨id, fun p hp => absurd hp.1 hr⟩
  obtain ⟨hm, hm'⟩ := C.singleAt_mem hr
  obtain ⟨hin, hc₁, hc₂, hlt₁, hlt₂, hstep⟩ := inwardPoint_spec i (C.singleAt r i) (by omega) hm
  obtain ⟨hc, halone⟩ := isAloneAt_of_wantedBit h C.own_spec (b := C.bit) (r := r)
    (u := (sideEnds (sq r) (roundSide i)).1) (w := (sideEnds (sq r) (roundSide i)).2) (by
      rw [(Finset.mem_filter.1 hr).2]
      exact one_ne_zero)
  have e := subdivisionPoint_borderPoint 9 (sq r) (roundSide i) (C.singleAt r i)
  have key : CanBeMates (refinedCurve 9 a.S a.next) (Subtype.val : X' → Square)
      (fun t => τ' t.1)
      (edgePoint 9 (sideEnds (sq r) (roundSide i)).1 (sideEnds (sq r) (roundSide i)).2
        (C.singleAt r i))
      (squarePointVertex sq r (inwardPoint i (C.singleAt r i), false)) := by
    refine hb.canBeMates (refinedSquare_injective (by omega) h.injective) ?_
      (edgePoint_ne_middle hL (adjacent_sideEnds (sq r) (roundSide i)) (by omega))
      (ne_middle h.injective hL (C.inward_spec hr).1
        fun b hbB e => (C.inward_spec hr).2 b hbB (congrArg Prod.fst e))
    rw [← e]
    exact canBeMates_cell h hlt₁ hlt₂ hc₂ hc₁ (adjacent_spotPoint 9 (sq r) hstep false)
      fun x hx => hx.elim (fun hx => hx ▸ .inr ⟨_, _, _, by omega, by omega, hc, halone, e⟩)
        fun hx => hx ▸ .inl hin
  refine Eq.subst (motive := HasMates _) (Set.ext fun v => ?_) (hasMates_pair (fun e' =>
    squarePointVertex_ne_edgePoint (C.inward_spec hr).1 (adjacent_sideEnds (sq r) (roundSide i))
      (by omega) e'.symm) key key.symm)
  exact ⟨fun hv => ⟨hr, hv⟩, fun hv => hv.2⟩

open Classical in
/-- **The square pieces are paired.** -/
theorem hasMates_sharePiece (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b)
    (hb : IsBumped (univ.image (refinedSquare 9 sq))
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).τ
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).lev L X' τ' lev')
    (r : ι) :
    HasMates (CanBeMates (refinedCurve 9 a.S a.next) (Subtype.val : X' → Square) fun t => τ' t.1)
      (C.piece (.inr (.inr r))) := by
  have hoff : ∀ {x}, x ∈ C.share r → squarePointVertex sq r x ∉ refinedCurve 9 a.S a.next := by
    intro x hx
    obtain ⟨hin, hdeep⟩ := C.isSquarePoint_share hx
    obtain ⟨p, off⟩ := x
    cases off
    · exact (refinedPatch sq h.injective (by omega) a h.curve r).notMem p hin
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hdeep rfl
      exact spotPoint_notMem_refinedCurve h.curve h₁ (by omega) h₃ (by omega) true
  refine (C.share_mates r).imageOn (fun x hx y hy e =>
    (eq_of_squarePointVertex_eq h.injective (C.isSquarePoint_share hx) (C.isSquarePoint_share hy)
      e).2) ?_
  rintro ⟨⟨p₁, p₂⟩, off⟩ hx ⟨⟨q₁, q₂⟩, off'⟩ hy (⟨e, hstep, hspots⟩ | ⟨hne', e, b, hbB, hp⟩)
  · obtain rfl : off = off' := e
    cases off
    · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := C.isSquarePoint_share hx
      obtain ⟨⟨g₁, g₂, g₃, g₄⟩, -⟩ := C.isSquarePoint_share hy
      refine hb.canBeMates (refinedSquare_injective (by omega) h.injective) ?_
        (ne_middle_of_share h.injective hL hx) (ne_middle_of_share h.injective hL hy)
      have hcell := hstep
      simp only [IsGridStep] at hcell
      dsimp only at h₁ h₂ h₃ h₄ g₁ g₂ g₃ g₄
      refine canBeMates_cell h (c := (min p₁ q₁, min p₂ q₂)) (by dsimp only; omega)
        (by dsimp only; omega) ?_ ?_ (adjacent_spotPoint 9 (sq r) hstep false) fun z hz => .inl ?_
      · simp only [IsCellCorner]
        omega
      · simp only [IsCellCorner]
        omega
      · rcases hz with rfl | rfl
        exacts [⟨h₁, h₂, h₃, h₄⟩, ⟨g₁, g₂, g₃, g₄⟩]
    · obtain ⟨b, hbB, hp, hq⟩ := hspots rfl
      exact hb.canBeMates_block ((hL _).2 ⟨r, b, hbB, rfl⟩) (mem_blockCorners_spot hp true)
        (mem_blockCorners_spot hq true) (hoff hx) (hoff hy)
        (ne_middle_of_share h.injective hL hx) (ne_middle_of_share h.injective hL hy)
        (adjacent_spotPoint 9 (sq r) hstep true)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hb.canBeMates_block ((hL _).2 ⟨r, b, hbB, rfl⟩) (mem_blockCorners_spot hp off)
      (mem_blockCorners_spot hp off') (hoff hx) (hoff hy)
      (ne_middle_of_share h.injective hL hx) (ne_middle_of_share h.injective hL hy)
      (adjacent_spotPoint_upright 9 (sq r) _ hne')

/-- A point inside a side off the curve is in a piece. -/
theorem exists_mem_piece_of_side (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (C : MiddleChoice a.S a.next sq a.τ) {r : ι} {e : CellSide} {m : ℕ} (hm : 0 < m ∧ m < 9)
    (hc : curveChain a.S a.next (sideEnds (sq r) e).1 (sideEnds (sq r) e).2 = 0) :
    ∃ j, edgePoint 9 (sideEnds (sq r) e).1 (sideEnds (sq r) e).2 m ∈ C.piece j := by
  classical
  by_cases hs : ∃ r' ∈ C.wants (sideEnds (sq r) e).1 (sideEnds (sq r) e).2,
      m = C.place (sideEnds (sq r) e).1 (sideEnds (sq r) e).2 r'
  · obtain ⟨r', hr', rfl⟩ := hs
    have halone := (isAloneAt_of_wantedBit h C.own_spec (b := C.bit)
      (by rw [(Finset.mem_filter.1 hr').2]; exact one_ne_zero)).2
    obtain ⟨e', he'⟩ := exists_sideEnds_eq (right_ne_zero_of_mul halone.1)
    obtain ⟨i, rfl⟩ := exists_roundSide e'
    rcases he' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine ⟨.inr (.inl (r', i)), ?_, .inl ?_⟩
      · show r' ∈ C.wants (sideEnds (sq r') (roundSide i)).1 (sideEnds (sq r') (roundSide i)).2
        rw [← e₁, ← e₂]
        exact hr'
      · simp only [singleAt, ← e₁, ← e₂]
    · exact absurd (Prod.ext e₁ e₂) (sideEnds_ne_swap (sq r) (sq r') e (roundSide i))
  · push Not at hs
    exact ⟨.inl (_, _), ⟨⟨r, e, rfl⟩, hc⟩, m, hm.2.le, fun h' => by omega, fun h' => by omega,
      hs, rfl⟩

/-- A vertex of a square off the curve is in a piece. -/
theorem exists_mem_piece_of_vertex (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (C : MiddleChoice a.S a.next sq a.τ) {r : ι} {x : Vertex} (hx : x ∈ squareVertices (sq r))
    (hxS : x ∉ a.S) : ∃ j, scaled 9 x ∈ C.piece j := by
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (C.own_isSome r x hx hxS)
  have hclaim : Claims C.own sq r' x (followingCorner (sq r') x) := ⟨hr', rfl⟩
  obtain ⟨-, hb', -⟩ := hclaim.isAloneAt h C.own_spec
  have hc := curveChain_eq_zero_of_notMem h.curve (v := followingCorner (sq r') x) (.inl hxS)
  have hcl : claimBit C.own sq x (followingCorner (sq r') x) = true := by
    simp only [claimBit, decide_eq_true_eq]
    exact ⟨r', hclaim⟩
  obtain ⟨e', ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := exists_sideEnds_eq hb'
  · exact ⟨.inl (x, followingCorner (sq r') x), ⟨⟨r', e', Prod.ext e₁.symm e₂.symm⟩, hc⟩, 0,
      by omega, fun _ => hcl, fun h' => by omega,
      fun r'' hr'' e'' => by have := C.place_mem _ _ r'' hr''; omega, (edgePoint_zero ..).symm⟩
  · exact ⟨.inl (followingCorner (sq r') x, x), ⟨⟨r', e', Prod.ext e₂.symm e₁.symm⟩,
      by rw [curveChain_swap, hc, neg_zero]⟩, 9, le_rfl, fun h' => by omega, fun _ => hcl,
      fun r'' hr'' e'' => by have := C.place_mem _ _ r'' hr''; omega, (edgePoint_self ..).symm⟩

open Classical in
/-- **Every vertex off the curve is in a piece.** -/
theorem exists_mem_piece (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b)
    (hb : IsBumped (univ.image (refinedSquare 9 sq))
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).τ
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).lev L X' τ' lev')
    {t : X'} (hv : v ∈ squareVertices t.1) (hvS : v ∉ refinedCurve 9 a.S a.next) :
    ∃ j, v ∈ C.piece j := by
  obtain ⟨hor, hmid⟩ := (hb.vertices v).1 (Finset.mem_biUnion.2 ⟨t.1, t.2, hv⟩)
  have hcases : (∃ r b p, b ∈ C.bumps r ∧ p ∈ spotPoints b ∧
      v = squarePointVertex sq r (p, true)) ∨
      ∃ r p, p.1 ≤ 9 ∧ p.2 ≤ 9 ∧ v = subdivisionPoint 9 (sq r) p := by
    rcases hor with hX | ⟨q, hq, hvq⟩
    · obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hX
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨p, h₁, h₂, rfl⟩ := exists_subdivisionPoint_of_mem hvs
      exact .inr ⟨y.1, p, h₁, h₂, rfl⟩
    · obtain ⟨r, b, hbB, rfl⟩ := (hL q).1 hq
      obtain ⟨i, j, off, hi, hj, rfl, -⟩ :=
        exists_spotPoint_of_mem_blockCorners (C.bumps_inner r b hbB) hvq
      cases off
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := C.bumps_inner r b hbB
        exact .inr ⟨r, (b.1 + i, b.2 + j), by dsimp only; omega, by dsimp only; omega, rfl⟩
      · exact .inl ⟨r, b, (b.1 + i, b.2 + j), hbB, by simp [spotPoints]; omega, rfl⟩
  rcases hcases with ⟨r, b, p, hbB, hp, rfl⟩ | ⟨r, p, h₁, h₂, rfl⟩
  · exact ⟨.inr (.inr r), (p, true), .inl ⟨rfl, b, hbB, hp⟩, rfl⟩
  rcases inner_or_exists_borderPoint h₁ h₂ with hin | ⟨e, m, hm, rfl⟩
  · by_cases hs : p ∈ singlePoints (middleSingles C.wants sq C.place r)
    · obtain ⟨i, hr, rfl⟩ := C.mem_singles.1 hs
      exact ⟨.inr (.inl (r, i)), hr, .inr rfl⟩
    · refine ⟨.inr (.inr r), (p, false), .inr ⟨rfl, ?_, hs, fun b hbB e => ?_⟩, rfl⟩
      · simp only [IsInnerPoint] at hin
        simp only [boardPoints, Set.mem_ofPred_eq]
        omega
      · change p = (b.1 + 1, b.2 + 1) at e
        subst e
        exact hmid _ ((hL _).2 ⟨r, b, hbB, rfl⟩)
          (bumpPoint_refinedSpot 9 (sq r) b 1 1 false).symm
  rw [subdivisionPoint_borderPoint] at hvS ⊢
  by_cases hmid' : 0 < m ∧ m < 9
  · exact exists_mem_piece_of_side h C hmid' (by_contra fun hc =>
      hvS (edgePoint_mem_refinedCurve h.curve hc (by omega) hm))
  -- a coarse vertex
  have hnot : ∀ x, scaled 9 x ∉ refinedCurve 9 a.S a.next → x ∉ a.S := fun x hx hxS => hx (by
    have := edgePoint_mem (k := 9) h.curve hxS (by omega) (Nat.zero_le 9)
    rwa [edgePoint_zero] at this)
  have hb' := boundary_sideEnds_ne_zero (sq r) e
  rcases (show m = 0 ∨ m = 9 by omega) with rfl | rfl
  · rw [edgePoint_zero] at hvS ⊢
    exact exists_mem_piece_of_vertex h C (mem_squareVertices_of_boundary_ne_zero hb') (hnot _ hvS)
  · rw [edgePoint_self] at hvS ⊢
    exact exists_mem_piece_of_vertex h C (r := r) (mem_squareVertices_of_boundary_ne_zero
      (u := (sideEnds (sq r) e).2) (v := (sideEnds (sq r) e).1)
      (by rw [boundary_swap]; exact neg_ne_zero.2 hb')) (hnot _ hvS)

open Classical in
/-- **The bumped refinement has a pairing.** -/
theorem nonempty_pairing (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) [Nonempty X']
    (hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ C.bumps r, q = refinedSpot 9 (sq r) b)
    (hb : IsBumped (univ.image (refinedSquare 9 sq))
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).τ
      (squareState (refinedSquare 9 sq) (refinedState 9 a h.curve)).lev L X' τ' lev') :
    Nonempty (VertexPairing (refinedCurve 9 a.S a.next) (Subtype.val : X' → Square)
      fun t => τ' t.1) :=
  nonempty_vertexPairing (V := ⋃ j, C.piece j)
    (fun _ _ hv hvS => Set.mem_iUnion.2 (exists_mem_piece h hL hb hv hvS))
    (hasMates_iUnion (fun j => match j with
      | .inl uw => hasMates_edgePiece h hL hb uw
      | .inr (.inl ri) => hasMates_singlePiece h hL hb ri
      | .inr (.inr r) => hasMates_sharePiece h hL hb r) (C.eq_of_mem_piece h.injective))

end MiddleChoice

end FloerLinks.Detection
