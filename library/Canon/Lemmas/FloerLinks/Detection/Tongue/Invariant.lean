/-
Lemmas only: what pushes of tongues keep.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary
import Canon.Lemmas.FloerLinks.Detection.LayerBlocks
import Canon.Lemmas.FloerLinks.Detection.Tongue.Push

/-!
# Invariants of pushes

A state is *ready* (`FloerLinks.Detection.TongueState.IsReady`) if its first level is bounded
by the curve, its levels are balanced and all squares on the curve run along it.  A push keeps
this and the count of the first level (`FloerLinks.Detection.IsPush.isReady`,
`FloerLinks.Detection.IsPush.firstLevelCount_eq`).  Along a tongue path no square is pushed
twice and exactly the pushed squares change their sign
(`FloerLinks.Detection.IsTonguePath.sign_eq`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {sq : ι → Square} {a b c : TongueState ι} {t : ι} {u p q : Vertex}

/-- A signed square vanishes on an edge exactly when its boundary does. -/
theorem edgeSign_ne_zero_iff (τ : ι → ℤˣ) (t : ι) (u v : Vertex) :
    edgeSign sq τ t u v ≠ 0 ↔ (sq t).boundary u v ≠ 0 := by
  simp [edgeSign]

/-- A curve vanishes on an edge with an end off it. -/
theorem curveChain_eq_zero_of_notMem {S : Finset Vertex} {next : Equiv.Perm Vertex}
    (h : IsCurve S next) {u v : Vertex} (hn : u ∉ S ∨ v ∉ S) : curveChain S next u v = 0 := by
  unfold curveChain
  rw [if_neg, if_neg, sub_zero] <;> rintro ⟨h₁, h₂⟩ <;> have h₃ := (h.mem _).1 h₁ <;>
    rw [h₂] at h₃ <;> rcases hn with h' | h' <;> exact h' (by assumption)

/-- Every vertex of a square starts a side of it. -/
theorem exists_boundary_ne_zero {s : Square} {w : Vertex} (h : w ∈ squareVertices s) :
    ∃ x, s.boundary w x ≠ 0 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases mem_squareVertices.1 h with rfl | rfl | rfl | rfl
  · refine ⟨Square.middle₁ ⟨⟨x, y, z⟩, p⟩, ?_⟩
    cases p <;> simp [Square.boundary, edgeChain, Square.top, Square.middle₁, Square.middle₂]
  · refine ⟨Square.middle₁ ⟨⟨x, y, z⟩, p⟩, ?_⟩
    cases p <;> simp [Square.boundary, edgeChain, Square.top, Square.middle₁, Square.middle₂]
  · refine ⟨Square.base ⟨⟨x, y, z⟩, p⟩, ?_⟩
    cases p <;> simp [Square.boundary, edgeChain, Square.top, Square.middle₁, Square.middle₂]
  · refine ⟨Square.base ⟨⟨x, y, z⟩, p⟩, ?_⟩
    cases p <;> simp [Square.boundary, edgeChain, Square.top, Square.middle₁, Square.middle₂]

variable (sq) in
open Classical in
/-- The first level is bounded by the curve, the levels are balanced, and the squares on the curve
run along it. -/
structure TongueState.IsReady [Fintype ι] (a : TongueState ι) : Prop where
  /-- The curve is a curve. -/
  curve : IsCurve a.S a.next
  /-- It bounds the first level. -/
  boundary : ∀ x y, ∑ r ∈ Finset.univ.filter (fun r => a.lev r = 0), edgeSign sq a.τ r x y =
    curveChain a.S a.next x y
  /-- The levels are balanced. -/
  balanced : ∀ j x y, curveChain a.S a.next x y = 0 →
    (∀ r, a.lev r < j → (sq r).boundary x y = 0) →
      ∑ r ∈ Finset.univ.filter (fun r => a.lev r = j), edgeSign sq a.τ r x y = 0
  /-- The squares on the curve run along it. -/
  runsAlong : RunsAlong sq a

namespace IsPush

variable (h : IsPush sq a t u p q b) (hc : IsCurve a.S a.next)
include h hc

/-- The successor of the first vertex is on the curve and differs from it. -/
theorem next_mem : a.next u ∈ a.S ∧ a.next u ≠ u :=
  ⟨(hc.mem u).1 h.mem, fun e => hc.not_back u h.mem (by rw [e, e])⟩

/-- The four vertices are different. -/
theorem distinct : u ≠ p ∧ u ≠ q ∧ a.next u ≠ p ∧ a.next u ≠ q ∧ p ≠ q :=
  ⟨fun e => h.notMem_fst (e ▸ h.mem), fun e => h.notMem_snd (e ▸ h.mem),
    fun e => h.notMem_fst (e ▸ (h.next_mem hc).1), fun e => h.notMem_snd (e ▸ (h.next_mem hc).1),
    h.ne⟩

/-- The pushed square on its four sides. -/
theorem edgeSign_sides : edgeSign sq a.τ t u (a.next u) = 1 ∧ edgeSign sq a.τ t (a.next u) q = 1 ∧
    edgeSign sq a.τ t q p = 1 ∧ edgeSign sq a.τ t p u = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.distinct hc
  have h₀ := (h.next_mem hc).2
  simp [h.circle, edgeChain, h₀, h₀.symm, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm, h₄, h₄.symm,
    h₅, h₅.symm]

omit hc in
/-- The pushed square is on the old edge or on a new one. -/
theorem edge_cases {x y : Vertex} (hne : edgeSign sq a.τ t x y ≠ 0) :
    ((x = u ∧ y = a.next u) ∨ (x = a.next u ∧ y = u)) ∨
      ((x = u ∧ y = p) ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = a.next u)) ∨
      ((y = u ∧ x = p) ∨ (y = p ∧ x = q) ∨ (y = q ∧ x = a.next u)) := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨⟨n₁, n₂⟩, ⟨n₃, n₄, n₅⟩, n₆, n₇, n₈⟩ := hn
  exact hne (by simp [h.circle, edgeChain, n₁, n₂, n₃, n₄, n₅, and_comm (a := x = p) (b := y = u),
    and_comm (a := x = q) (b := y = p), and_comm (a := x = a.next u) (b := y = q), n₆, n₇, n₈])

omit hc in
/-- The vertices of the pushed square. -/
theorem mem_four {w : Vertex} (hw : w ∈ squareVertices (sq t)) :
    w = u ∨ w = a.next u ∨ w = p ∨ w = q := by
  obtain ⟨x, hx⟩ := exists_boundary_ne_zero hw
  rcases h.edge_cases ((edgeSign_ne_zero_iff _ _ _ _).2 hx) with
    (h' | h') | (h' | h' | h') | (h' | h' | h') <;> simp [h'.1, h'.2]

/-- The new curve is a curve and differs from the old by the square. -/
theorem curve : IsCurve b.S b.next ∧ ∀ x y,
    curveChain b.S b.next x y = curveChain a.S a.next x y - edgeSign sq a.τ t x y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.edgeSign_sides hc
  obtain ⟨hS, hn, hnext⟩ := h.curve_eq
  rw [hS, hnext]
  have hadj : ∀ x y, edgeSign sq a.τ t x y = 1 → Adjacent x y := fun x y e =>
    adjacent_of_boundary_ne_zero ((edgeSign_ne_zero_iff a.τ t x y).1 (by rw [e]; norm_num))
  refine ⟨IsCurve.flip hn h.mem h.notMem_fst h.notMem_snd h.ne hc (hadj _ _ h₄).symm
    (hadj _ _ h₃).symm (hadj _ _ h₂).symm, fun x y => ?_⟩
  rw [curveChain_flip hn h.mem h.notMem_fst h.notMem_snd h.ne, h.circle]

/-- The three new edges are on the new curve, where the pushed square has the opposite value. -/
theorem new_edge {x y : Vertex}
    (hxy : (x = u ∧ y = p) ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = a.next u)) :
    curveChain a.S a.next x y = 0 ∧ edgeSign sq a.τ t x y = -1 ∧
      curveChain b.S b.next x y = 1 := by
  obtain ⟨-, h₂, h₃, h₄⟩ := h.edgeSign_sides hc
  have key : curveChain a.S a.next x y = 0 ∧ edgeSign sq a.τ t x y = -1 := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨curveChain_eq_zero_of_notMem hc (.inr h.notMem_fst), by rw [edgeSign_swap, h₄]⟩
    · exact ⟨curveChain_eq_zero_of_notMem hc (.inl h.notMem_fst), by rw [edgeSign_swap, h₃]⟩
    · exact ⟨curveChain_eq_zero_of_notMem hc (.inl h.notMem_snd), by rw [edgeSign_swap, h₂]⟩
  refine ⟨key.1, key.2, ?_⟩
  rw [(h.curve hc).2, key.1, key.2]
  norm_num

/-- The old edge is off the new curve. -/
theorem old_edge : curveChain a.S a.next u (a.next u) = 1 ∧
    curveChain b.S b.next u (a.next u) = 0 := by
  have e : curveChain a.S a.next u (a.next u) = 1 := by
    simp [curveChain, h.mem, hc.not_back u h.mem]
  exact ⟨e, by rw [(h.curve hc).2, e, (h.edgeSign_sides hc).1, sub_self]⟩

/-- Where the new curve vanishes the pushed square is on the old edge or nowhere. -/
theorem of_curve_eq_zero {x y : Vertex} (hz : curveChain b.S b.next x y = 0) :
    edgeSign sq a.τ t x y = 0 ∨ (x = u ∧ y = a.next u) ∨ (x = a.next u ∧ y = u) := by
  by_cases ht : edgeSign sq a.τ t x y = 0
  · exact .inl ht
  rcases h.edge_cases ht with h' | h' | h'
  · exact .inr h'
  · rw [(h.new_edge hc h').2.2] at hz
    exact absurd hz one_ne_zero
  · rw [curveChain_swap b.S b.next y x, (h.new_edge hc h').2.2] at hz
    exact absurd hz (by norm_num)

variable [Fintype ι]

open Classical in
/-- **A push keeps readiness.** -/
theorem isReady (ha : a.IsReady sq) : b.IsReady sq := by
  obtain ⟨hbc, hchain⟩ := h.curve hc
  obtain ⟨hsign, hsign'⟩ := h.sign_eq
  obtain ⟨hlev, hlev'⟩ := h.lev_eq
  have hne : ∀ r x y, r ≠ t → edgeSign sq b.τ r x y = edgeSign sq a.τ r x y := fun r x y hr => by
    rw [edgeSign, edgeSign, hsign' r hr]
  have hnew : ∀ x y, edgeSign sq b.τ t x y = -edgeSign sq a.τ t x y := fun x y => by
    rw [edgeSign, edgeSign, hsign, Units.val_neg, neg_mul]
  -- level sums
  have hsum : ∀ j x y, ∑ r ∈ Finset.univ.filter (fun r => b.lev r = j), edgeSign sq b.τ r x y =
      ∑ r ∈ Finset.univ.filter (fun r => a.lev r = j), edgeSign sq a.τ r x y +
        ((if b.lev t = j then -edgeSign sq a.τ t x y else 0) -
          if a.lev t = j then edgeSign sq a.τ t x y else 0) := by
    intro j x y
    rw [← sub_eq_iff_eq_add', Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem t (Finset.mem_univ t) fun r _ hr => by
        rw [hlev' r hr, hne r x y hr, sub_self], hnew]
  have hboundary : ∀ x y,
      ∑ r ∈ Finset.univ.filter (fun r => b.lev r = 0), edgeSign sq b.τ r x y =
        curveChain b.S b.next x y := fun x y => by
    rw [hsum, ha.boundary, hchain, hlev]
    by_cases h0 : a.lev t = 0 <;> simp [h0] <;> ring
  refine ⟨hbc, hboundary, fun j x y hz hlow => ?_, fun r x y hn hr => ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [hboundary, hz]
    rcases h.of_curve_eq_zero hc hz with h0 | hedge
    · have hbd : (sq t).boundary x y = 0 :=
        by_contra fun e => (edgeSign_ne_zero_iff a.τ t x y).2 e h0
      rw [hchain, h0, sub_zero] at hz
      rw [hsum, h0, neg_zero, ite_self, ite_self, sub_zero, add_zero]
      refine ha.balanced j x y hz fun r hr => ?_
      rcases eq_or_ne r t with rfl | hrt
      · exact hbd
      · exact hlow r (by rwa [hlev' r hrt])
    · have hside : edgeSign sq a.τ t x y ≠ 0 := by
        rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [(h.edgeSign_sides hc).1]; norm_num
        · rw [edgeSign_swap, (h.edgeSign_sides hc).1]; norm_num
      have hbd : (sq t).boundary x y ≠ 0 := (edgeSign_ne_zero_iff _ _ _ _).1 hside
      have h0 : a.lev t = 0 := by
        by_contra h0
        exact hbd (hlow t (by rw [hlev, if_neg h0]; omega))
      rw [if_pos h0] at hlev
      obtain rfl : j = 1 := by
        by_contra h1
        exact hbd (hlow t (by rw [hlev]; omega))
      have hold : edgeSign sq a.τ t x y = curveChain a.S a.next x y := by
        have := hchain x y
        rw [hz] at this
        linarith
      obtain ⟨r, ⟨hr1, hre⟩, huniq⟩ := h.slit h0
      have hxy : ∀ s, edgeSign sq a.τ s x y ≠ 0 ↔ edgeSign sq a.τ s u (a.next u) ≠ 0 := fun s => by
        rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Iff.rfl
        · rw [edgeSign_swap]; exact neg_ne_zero
      rw [hsum, Finset.sum_eq_single r (fun s hs hsr => by_contra fun e =>
          hsr (huniq s ⟨(Finset.mem_filter.1 hs).2, (hxy s).1 e⟩))
        (fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr1⟩) hn), hlev, if_pos rfl,
        h0, if_neg (by omega), sub_zero,
        ha.runsAlong r x y (hold ▸ hside) ((hxy r).2 hre), hold, add_neg_cancel]
  · rw [hchain] at hn ⊢
    by_cases h0 : edgeSign sq a.τ t x y = 0
    · rw [h0, sub_zero] at hn ⊢
      rcases eq_or_ne r t with rfl | hrt
      · exact absurd (by rw [hnew, h0, neg_zero]) hr
      · rw [hne r x y hrt] at hr ⊢
        exact ha.runsAlong r x y hn hr
    · have key : curveChain a.S a.next x y = 0 ∧
          (r ≠ t → edgeSign sq a.τ r x y = -edgeSign sq a.τ t x y) := by
        rcases h.edge_cases h0 with h' | h' | h'
        · exfalso
          rcases h' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
          · exact hn (by rw [e₁, e₂, (h.old_edge hc).1, (h.edgeSign_sides hc).1, sub_self])
          · exact hn (by rw [e₁, e₂, curveChain_swap a.S a.next u (a.next u), edgeSign_swap,
              (h.old_edge hc).1, (h.edgeSign_sides hc).1, sub_self])
        · exact ⟨(h.new_edge hc h').1, fun hrt =>
            h.against r x y hrt (by rwa [hne r x y hrt] at hr) h'⟩
        · refine ⟨by rw [curveChain_swap a.S a.next y x, (h.new_edge hc h').1, neg_zero],
            fun hrt => ?_⟩
          rw [hne r x y hrt, edgeSign_swap r y x] at hr
          have := h.against r y x hrt (fun e => hr (by rw [e, neg_zero])) h'
          rw [edgeSign_swap r y x, edgeSign_swap t y x, this]
      rw [key.1, zero_sub]
      rcases eq_or_ne r t with rfl | hrt
      · exact hnew x y
      · rw [hne r x y hrt]
        exact key.2 hrt

open Classical in
/-- **A push keeps the count of the first level.** -/
theorem firstLevelCount_eq (ha : a.IsReady sq) :
    firstLevelCount b.S sq b.lev = firstLevelCount a.S sq a.lev := by
  obtain ⟨hlev, hlev'⟩ := h.lev_eq
  have hS : b.S.card = a.S.card + 2 := by
    rw [h.curve_eq.1, card_insert_insert h.notMem_fst h.notMem_snd h.ne]
  have hother : ∀ x y, edgeSign sq a.τ t x y ≠ 0 → curveChain a.S a.next x y = 0 →
      a.lev t = 0 → ∃ r, r ≠ t ∧ a.lev r = 0 ∧
        x ∈ squareVertices (sq r) ∧ y ∈ squareVertices (sq r) := by
    intro x y hne hz h0
    by_contra hcon
    have hs := ha.boundary x y
    rw [hz, Finset.sum_eq_single_of_mem t (Finset.mem_filter.2 ⟨Finset.mem_univ t, h0⟩)] at hs
    · exact hne hs
    · intro r hr hrt
      by_contra e
      have e₁ := (edgeSign_ne_zero_iff a.τ r x y).1 e
      exact hcon ⟨r, hrt, (Finset.mem_filter.1 hr).2, mem_squareVertices_of_boundary_ne_zero e₁,
        mem_squareVertices_of_boundary_ne_zero (u := y) (v := x) (by
          rw [boundary_swap]; exact neg_ne_zero.2 e₁)⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.edgeSign_sides hc
  set V := fun l : ι → ℕ =>
    (Finset.univ.filter fun r => l r = 0).biUnion fun r => squareVertices (sq r) with hV
  have hmem : ∀ w (l : ι → ℕ), w ∈ V l ↔ ∃ r, l r = 0 ∧ w ∈ squareVertices (sq r) := fun w l => by
    simp [hV]
  have hp : p ∈ squareVertices (sq t) ∧ q ∈ squareVertices (sq t) := by
    constructor
    · exact mem_squareVertices_of_boundary_ne_zero
        ((edgeSign_ne_zero_iff a.τ t p u).1 (by rw [h₄]; norm_num))
    · exact mem_squareVertices_of_boundary_ne_zero
        ((edgeSign_ne_zero_iff a.τ t q p).1 (by rw [h₃]; norm_num))
  by_cases h0 : a.lev t = 0
  · rw [if_pos h0] at hlev
    have hF : (Finset.univ.filter fun r => a.lev r = 0).card =
        (Finset.univ.filter fun r => b.lev r = 0).card + 1 := by
      rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter fun r => b.lev r = 0) (a := t)
        (by simp [hlev])]
      congr 1
      ext r
      rcases eq_or_ne r t with rfl | hr
      · simp [h0]
      · simp [hr, hlev' r hr]
    have hVeq : V b.lev = V a.lev := by
      ext w
      rw [hmem, hmem]
      refine ⟨fun ⟨r, hr, hw⟩ => ?_, fun ⟨r, hr, hw⟩ => ?_⟩
      · have hrt : r ≠ t := fun e => by rw [e, hlev] at hr; omega
        exact ⟨r, by rwa [← hlev' r hrt], hw⟩
      rcases eq_or_ne r t with rfl | hrt
      swap
      · exact ⟨r, by rwa [hlev' r hrt], hw⟩
      obtain ⟨r₁, hr₁, hl₁, hu, hp'⟩ := hother u p (by rw [edgeSign_swap, h₄]; norm_num)
        (curveChain_eq_zero_of_notMem hc (.inr h.notMem_fst)) h0
      obtain ⟨r₂, hr₂, hl₂, hq, hn⟩ := hother q (a.next u) (by rw [edgeSign_swap, h₂]; norm_num)
        (curveChain_eq_zero_of_notMem hc (.inl h.notMem_snd)) h0
      rcases h.mem_four hw with rfl | rfl | rfl | rfl
      exacts [⟨r₁, by rwa [hlev' r₁ hr₁], hu⟩, ⟨r₂, by rwa [hlev' r₂ hr₂], hn⟩,
        ⟨r₁, by rwa [hlev' r₁ hr₁], hp'⟩, ⟨r₂, by rwa [hlev' r₂ hr₂], hq⟩]
    simp only [firstLevelCount]
    rw [show (Finset.univ.filter fun r => b.lev r = 0).biUnion
      (fun r => squareVertices (sq r)) = V a.lev from hVeq, hS]
    push_cast [hF]
    ring
  · rw [if_neg h0] at hlev
    have hF : (Finset.univ.filter fun r => b.lev r = 0).card =
        (Finset.univ.filter fun r => a.lev r = 0).card + 1 := by
      rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter fun r => a.lev r = 0) (a := t)
        (by simp [h0])]
      congr 1
      ext r
      rcases eq_or_ne r t with rfl | hr
      · simp [hlev]
      · simp [hr, hlev' r hr]
    have hpV : p ∉ V a.lev ∧ q ∉ V a.lev :=
      ⟨fun e => by obtain ⟨r, hr, hw⟩ := (hmem _ _).1 e; exact (h.fresh h0 r hr).1 hw,
        fun e => by obtain ⟨r, hr, hw⟩ := (hmem _ _).1 e; exact (h.fresh h0 r hr).2 hw⟩
    have hu : u ∈ V a.lev ∧ a.next u ∈ V a.lev := by
      have hs : curveChain a.S a.next u (a.next u) ≠ 0 := by rw [(h.old_edge hc).1]; norm_num
      rw [← ha.boundary] at hs
      obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      have e₁ := (edgeSign_ne_zero_iff _ _ _ _).1 hne
      exact ⟨(hmem _ _).2
          ⟨r, (Finset.mem_filter.1 hr).2, mem_squareVertices_of_boundary_ne_zero e₁⟩,
        (hmem _ _).2 ⟨r, (Finset.mem_filter.1 hr).2, mem_squareVertices_of_boundary_ne_zero
          (v := u) (by rw [boundary_swap]; exact neg_ne_zero.2 e₁)⟩⟩
    have hVeq : V b.lev = insert p (insert q (V a.lev)) := by
      ext w
      rw [Finset.mem_insert, Finset.mem_insert, hmem, hmem]
      refine ⟨fun ⟨r, hr, hw⟩ => ?_, ?_⟩
      · rcases eq_or_ne r t with rfl | hrt
        · rcases h.mem_four hw with rfl | rfl | rfl | rfl
          exacts [.inr (.inr ((hmem _ _).1 hu.1)), .inr (.inr ((hmem _ _).1 hu.2)), .inl rfl,
            .inr (.inl rfl)]
        · exact .inr (.inr ⟨r, by rwa [← hlev' r hrt], hw⟩)
      · rintro (rfl | rfl | ⟨r, hr, hw⟩)
        · exact ⟨t, hlev, hp.1⟩
        · exact ⟨t, hlev, hp.2⟩
        · have hrt : r ≠ t := fun e => h0 (e ▸ hr)
          exact ⟨r, by rwa [hlev' r hrt], hw⟩
    have hVcard : (V b.lev).card = (V a.lev).card + 2 := by
      rw [hVeq, card_insert_insert hpV.1 hpV.2 h.ne]
    simp only [firstLevelCount]
    rw [show ((Finset.univ.filter fun r => b.lev r = 0).biUnion
      (fun r => squareVertices (sq r))).card = (V a.lev).card + 2 from hVcard, hS, hF]
    push_cast
    ring

end IsPush

/-- **A tongue path** keeps readiness and the count, the curve grows, no square is pushed twice and
just the pushed squares change their sign, with all vertices on the new curve. -/
theorem IsTonguePath.sign_eq [Fintype ι] {l : List ι} (h : IsTonguePath sq a l b)
    (ha : a.IsReady sq) :
    b.IsReady sq ∧ firstLevelCount b.S sq b.lev = firstLevelCount a.S sq a.lev ∧ a.S ⊆ b.S ∧
      l.Nodup ∧ (∀ r ∈ l, b.τ r = -a.τ r ∧ squareVertices (sq r) ⊆ b.S ∧
        ¬ squareVertices (sq r) ⊆ a.S) ∧ ∀ r, r ∉ l → b.τ r = a.τ r ∧ b.lev r = a.lev r := by
  induction h with
  | nil => exact ⟨ha, rfl, Finset.Subset.refl _, List.nodup_nil, by simp, fun _ _ => ⟨rfl, rfl⟩⟩
  | @cons a b c t u p q l hp _ ih =>
    have hb := hp.isReady ha.curve ha
    obtain ⟨hcr, hcount, hsub, hnd, hin, hout⟩ := ih hb
    have hab : a.S ⊆ b.S := fun v hv => by
      rw [hp.curve_eq.1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
    have hpq : squareVertices (sq t) ⊆ b.S := fun w hw => by
      rw [hp.curve_eq.1]
      rcases hp.mem_four hw with rfl | rfl | rfl | rfl <;>
        simp [hp.mem, (hp.next_mem ha.curve).1]
    have htl : t ∉ l := fun e => (hin t e).2.2 hpq
    obtain ⟨-, -, h₃, -⟩ := hp.edgeSign_sides ha.curve
    have htp : ¬ squareVertices (sq t) ⊆ a.S := fun e => hp.notMem_snd (e
      (mem_squareVertices_of_boundary_ne_zero
        ((edgeSign_ne_zero_iff a.τ t q p).1 (by rw [h₃]; norm_num))))
    refine ⟨hcr, hcount.trans (hp.firstLevelCount_eq ha.curve ha), hab.trans hsub,
      List.nodup_cons.2 ⟨htl, hnd⟩, fun r hr => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨(hout r htl).1.trans hp.sign_eq.1, hpq.trans hsub, htp⟩
      · have hrt : r ≠ t := ne_of_mem_of_not_mem hr htl
        obtain ⟨h₁, h₂, h₄⟩ := hin r hr
        exact ⟨by rw [h₁, hp.sign_eq.2 r hrt], h₂, fun e => h₄ (e.trans hab)⟩
    · simp only [List.mem_cons, not_or] at hr
      obtain ⟨h₁, h₂⟩ := hout r hr.2
      exact ⟨h₁.trans (hp.sign_eq.2 r hr.1), h₂.trans (hp.lev_eq.2 r hr.1)⟩

end FloerLinks.Detection
