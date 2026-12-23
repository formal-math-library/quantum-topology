/-
Lemmas only: the detour round a vertex through a fan of squares keeps the class of a lattice link.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.CornerMove
import Canon.Lemmas.FloerLinks.Detection.Tongue.RefineClass

/-!
# The detour round a vertex

In the lattice refined three times the points one step from a vertex `v` on the edges to its
neighbours `a`, `b` and the fourth vertex of the small square between them lie in the box round
`v`, and boxes of different vertices are disjoint.  For a fan of neighbours the *detour* runs from
small square to small square round `v`, and a lattice link that passes `v` straight from the first
to the last edge keeps its class when it takes the detour.

## Main results

* `FloerLinks.GrigsbyNi.exists_detour`: the detour keeps the class.
-/

open scoped Manifold
open Grid.Cubical PolyLink

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection (edgePoint scaled edgePoint_swap)

/-- The fourth vertex of the small square at `v` between the edges to `a` and `b`. -/
def cornerPoint (v a b : Vertex) : Vertex := ⟨v.x + a.x + b.x, v.y + a.y + b.y, v.z + a.z + b.z⟩

/-- The point of the refined lattice is in the box round `v`. -/
def IsInBox (v x : Vertex) : Prop :=
  (x.x - 3 * v.x).natAbs ≤ 1 ∧ (x.y - 3 * v.y).natAbs ≤ 1 ∧ (x.z - 3 * v.z).natAbs ≤ 1

variable {u v a b a' b' x : Vertex}

/-- Boxes round different vertices are disjoint. -/
theorem IsInBox.unique (h : IsInBox v x) (h' : IsInBox u x) : v = u := by
  unfold IsInBox at h h'
  ext <;> omega

/-- A vertex is in its box. -/
theorem isInBox_scaled (v : Vertex) : IsInBox v (scaled 3 v) := by
  simp [IsInBox, scaled]

/-- The first point of an edge is in the box. -/
theorem isInBox_edgePoint (h : Adjacent v a) : IsInBox v (edgePoint 3 v a 1) := by
  unfold Adjacent at h
  simp only [IsInBox, edgePoint, Nat.cast_one, Nat.cast_ofNat, one_mul]
  omega

/-- The second point of an edge is the first from the other end. -/
theorem edgePoint_three_two (v a : Vertex) : edgePoint 3 v a 2 = edgePoint 3 a v 1 :=
  (edgePoint_swap (k := 3) (m := 1) (by omega) v a).symm

/-- The first point of an edge determines the edge. -/
theorem edgePoint_one_inj : edgePoint 3 v a 1 = edgePoint 3 v b 1 ↔ a = b := by
  simp only [edgePoint, Nat.cast_one, Nat.cast_ofNat, Vertex.ext_iff]
  omega

/-- The first point of an edge is no vertex. -/
theorem edgePoint_one_ne (h : Adjacent v a) : edgePoint 3 v a 1 ≠ scaled 3 v := by
  unfold Adjacent at h
  simp only [edgePoint, scaled, Nat.cast_one, Nat.cast_ofNat, ne_eq, Vertex.mk.injEq]
  omega

/-- The two neighbours of `v` are on orthogonal edges. -/
def IsCornerAt (v a b : Vertex) : Prop :=
  Adjacent v a ∧ Adjacent v b ∧ a ≠ b ∧
    ¬(a.x + b.x = 2 * v.x ∧ a.y + b.y = 2 * v.y ∧ a.z + b.z = 2 * v.z)

/-- The small square of a corner. -/
theorem IsCornerAt.isSquareCycle (h : IsCornerAt v a b) :
    IsSquareCycle (scaled 3 v) (edgePoint 3 v a 1) (edgePoint 3 v b 1) (cornerPoint v a b) := by
  obtain ⟨ha, hb, hne, hop⟩ := h
  rw [ne_eq, Vertex.ext_iff] at hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Adjacent, edgePoint, scaled, cornerPoint, Nat.cast_one, Nat.cast_ofNat, ne_eq,
      Vertex.mk.injEq] at *
  · clear hb hne hop; omega
  · clear ha hne hop; omega
  · clear hb hne hop; omega
  · clear ha hne hop; omega
  · clear ha hb hne; omega
  · clear ha hb hop; omega

/-- The fourth vertex of a small square is in the box. -/
theorem IsCornerAt.isInBox (h : IsCornerAt v a b) : IsInBox v (cornerPoint v a b) := by
  obtain ⟨ha, hb, hne, hop⟩ := h
  rcases ha.along_axis with h₁ | h₁ | h₁ <;> rcases hb.along_axis with h₂ | h₂ | h₂ <;>
    obtain ⟨e₁, e₂, e₃⟩ := h₁ <;> obtain ⟨f₁, f₂, f₃⟩ := h₂ <;>
    rw [ne_eq, Vertex.ext_iff] at hne <;> simp only [IsInBox, cornerPoint] <;> omega

/-- The fourth vertex of a small square is on no edge at `v`. -/
theorem IsCornerAt.ne_edgePoint (h : IsCornerAt v a b) (hu : Adjacent v u) :
    cornerPoint v a b ≠ edgePoint 3 v u 1 := by
  obtain ⟨ha, hb, -, -⟩ := h
  unfold Adjacent at ha hb hu
  simp only [edgePoint, cornerPoint, Nat.cast_one, Nat.cast_ofNat, ne_eq, Vertex.mk.injEq]
  omega

/-- The fourth vertex of a small square is not `v`. -/
theorem IsCornerAt.ne_scaled (h : IsCornerAt v a b) : cornerPoint v a b ≠ scaled 3 v :=
  h.isSquareCycle.ad.symm

/-- A small square determines its two edges. -/
theorem IsCornerAt.cornerPoint_inj (h : IsCornerAt v a b) (h' : IsCornerAt v a' b')
    (e : cornerPoint v a b = cornerPoint v a' b') : a = a' ∧ b = b' ∨ a = b' ∧ b = a' := by
  obtain ⟨ha, hb, hne, hop⟩ := h
  obtain ⟨ha', hb', -, -⟩ := h'
  simp only [cornerPoint, Vertex.mk.injEq] at e
  have key := unitSteps_square
  simp only [List.all_eq_true, decide_eq_true_eq] at key
  have hk := key _ ha.mem_unitSteps _ ha'.mem_unitSteps _ hb.mem_unitSteps _ hb'.mem_unitSteps
    (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
  by_cases haa : a = a'
  · subst haa
    exact .inl ⟨rfl, Vertex.ext (by omega) (by omega) (by omega)⟩
  have hk' := hk fun h => haa (by
    simp only [Prod.mk.injEq] at h
    exact Vertex.ext (by omega) (by omega) (by omega))
  simp only [Prod.mk_add_mk, Prod.mk.injEq, Prod.mk_eq_zero] at hk'
  rcases hk' with h | ⟨h, -⟩
  · exact absurd ⟨by omega, by omega, by omega⟩ hop
  · exact .inr ⟨Vertex.ext (by omega) (by omega) (by omega),
      Vertex.ext (by omega) (by omega) (by omega)⟩

/-- The neighbours are a fan at `v`: different ones, each at right angles to the next. -/
structure IsFanAt (v : Vertex) (N : List Vertex) : Prop where
  /-- There are at least two. -/
  two_le : 2 ≤ N.length
  /-- They are different. -/
  nodup : N.Nodup
  /-- Successive ones span a square at `v`. -/
  corner : N.IsChain (IsCornerAt v)

/-- The detour round `v` through the small squares of the fan. -/
def fanDetour (v : Vertex) : List Vertex → List Vertex
  | [] => []
  | [_] => []
  | [a, b] => [cornerPoint v a b]
  | a :: b :: c :: l => cornerPoint v a b :: edgePoint 3 v b 1 :: fanDetour v (b :: c :: l)

/-- The members of a fan are neighbours. -/
theorem IsFanAt.adjacent {N : List Vertex} (h : IsFanAt v N) {y : Vertex} (hy : y ∈ N) :
    Adjacent v y := by
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hy
  have h2 := h.two_le
  by_cases hl : r + 1 < N.length
  · exact (List.isChain_iff_getElem.1 h.corner r hl).1
  · have := (List.isChain_iff_getElem.1 h.corner (r - 1) (by omega)).2.1
    simpa only [show r - 1 + 1 = r by omega] using this

/-- A point of the detour is on an inner edge of the fan or in a corner of it. -/
theorem mem_fanDetour : ∀ {N : List Vertex}, IsFanAt v N → ∀ {y : Vertex}, y ∈ fanDetour v N →
    (∃ c ∈ N.tail.dropLast, y = edgePoint 3 v c 1) ∨
      ∃ c ∈ N, ∃ d ∈ N.tail, IsCornerAt v c d ∧ y = cornerPoint v c d := by
  intro N h
  induction N using fanDetour.induct with
  | case1 => simp [fanDetour]
  | case2 => simp [fanDetour]
  | case3 a b =>
    intro y hy
    simp only [fanDetour, List.mem_singleton] at hy
    exact .inr ⟨a, by simp, b, by simp, by simpa using h.corner, hy⟩
  | case4 a b c l ih =>
    intro y hy
    have hch := List.isChain_cons_cons.1 h.corner
    simp only [fanDetour, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact .inr ⟨a, by simp, b, by simp, hch.1, rfl⟩
    · exact .inl ⟨b, by simp, rfl⟩
    rcases ih ⟨by simp, (List.nodup_cons.1 h.nodup).2, hch.2⟩ hy with
      ⟨d, hd, rfl⟩ | ⟨d, hd, e, he, hde, rfl⟩
    · exact .inl ⟨d, by simp only [List.tail_cons] at hd ⊢; simp [hd], rfl⟩
    · refine .inr ⟨d, List.mem_cons_of_mem _ hd, e, ?_, hde, rfl⟩
      simp only [List.tail_cons] at he ⊢
      exact List.mem_cons_of_mem _ he

/-- The detour stays in the box. -/
theorem IsFanAt.isInBox {N : List Vertex} (h : IsFanAt v N) {y : Vertex}
    (hy : y ∈ fanDetour v N) : IsInBox v y := by
  rcases mem_fanDetour h hy with ⟨c, hc, rfl⟩ | ⟨c, -, d, -, hcd, rfl⟩
  exacts [isInBox_edgePoint (h.adjacent (List.mem_of_mem_tail (List.mem_of_mem_dropLast hc))),
    hcd.isInBox]

/-- The detour avoids the vertex and the points on the first and the last edge. -/
theorem IsFanAt.notMem_ends {a b : Vertex} {l : List Vertex} (h : IsFanAt v (a :: b :: l))
    {y : Vertex} (hy : y ∈ fanDetour v (a :: b :: l)) :
    y ≠ scaled 3 v ∧ y ≠ edgePoint 3 v a 1 ∧
      y ≠ edgePoint 3 v ((b :: l).getLast (by simp)) 1 := by
  have hnd := List.nodup_cons.1 h.nodup
  have hz : (b :: l).getLast (by simp) ∈ a :: b :: l :=
    List.mem_cons_of_mem _ (List.getLast_mem _)
  rcases mem_fanDetour h hy with ⟨c, hc, rfl⟩ | ⟨c, -, d, -, hcd, rfl⟩
  · simp only [List.tail_cons] at hc
    refine ⟨edgePoint_one_ne (h.adjacent (by simp [List.mem_of_mem_dropLast hc])),
      fun e => hnd.1 (edgePoint_one_inj.1 e ▸ List.mem_of_mem_dropLast hc), fun e => ?_⟩
    have hnd' := hnd.2
    rw [← List.dropLast_append_getLast (l := b :: l) (by simp), List.nodup_append] at hnd'
    exact hnd'.2.2 c hc _ (by simp) (edgePoint_one_inj.1 e)
  · exact ⟨hcd.ne_scaled, hcd.ne_edgePoint (h.adjacent (by simp)),
      hcd.ne_edgePoint (h.adjacent hz)⟩

/-- A rotated lattice link is one. -/
theorem isLatticeLink_of_isRotated {n : ℕ} {P P' : Fin n → List Vertex} (h : IsLatticeLink P)
    (hrot : ∀ i, P i ~r P' i) : IsLatticeLink P' where
  three_le i := (hrot i).perm.length_eq ▸ h.three_le i
  nodup i := (hrot i).nodup_iff.1 (h.nodup i)
  disjoint i j hij v hv hv' := h.disjoint i j hij v ((hrot i).mem_iff.2 hv) ((hrot j).mem_iff.2 hv')
  adjacent i e he := h.adjacent i e ((mem_zip_rotate_of_isRotated (hrot i)).2 he)

/-- **The detour keeps the class.** -/
theorem exists_detour {n : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 n} (i : Fin n) :
    ∀ (l : List Vertex) (a b : Vertex), IsFanAt v (a :: b :: l) →
    ∀ (P : Fin n → List Vertex), IsLatticeLink P → Knot.IsRoundedBy (latticeLink P) L →
    ∀ rest : List Vertex, P i ~r edgePoint 3 v a 1 :: scaled 3 v ::
        edgePoint 3 v ((b :: l).getLast (by simp)) 1 :: rest →
    (∀ y ∈ fanDetour v (a :: b :: l), ∀ j, y ∉ P j) →
    ∃ P', IsLatticeLink P' ∧ Knot.IsRoundedBy (latticeLink P') L ∧ (∀ j, j ≠ i → P' j = P j) ∧
      P' i ~r edgePoint 3 v a 1 :: (fanDetour v (a :: b :: l) ++
        edgePoint 3 v ((b :: l).getLast (by simp)) 1 :: rest) := by
  intro l
  induction l with
  | nil =>
    intro a b h P hP hL rest hrot hoff
    have hc : IsCornerAt v a b := by simpa using h.corner
    simp only [List.getLast_singleton] at hrot
    have hflip : IsCornerFlip P (Function.update P i
        (edgePoint 3 v a 1 :: cornerPoint v a b :: edgePoint 3 v b 1 :: rest)) :=
      ⟨i, _, _, _, _, rest, hrot, hc.isSquareCycle, hoff _ (by simp [fanDetour]), rfl⟩
    exact ⟨_, hflip.isLatticeLink hP, hflip.isRoundedBy hP hL,
      fun j hj => Function.update_of_ne hj _ _, by simp [fanDetour]; rfl⟩
  | cons c l ih =>
    intro a b h P hP hL rest hrot hoff
    set A := edgePoint 3 v a 1
    set B := edgePoint 3 v b 1
    set O := scaled 3 v
    set C := cornerPoint v a b
    set Z := edgePoint 3 v ((b :: c :: l).getLast (by simp)) 1
    have hch := List.isChain_cons_cons.1 h.corner
    have hs : IsSquareCycle O A B C := hch.1.isSquareCycle
    have hB : B ∈ fanDetour v (a :: b :: c :: l) := by simp [fanDetour, B]
    have hC : C ∈ fanDetour v (a :: b :: c :: l) := by simp [fanDetour, C]
    have hpush : IsSquarePush P (Function.update P i (A :: C :: B :: O :: Z :: rest)) :=
      ⟨i, A, O, C, B, Z :: rest, hrot,
        ⟨hs.ab.symm, hs.db.symm, hs.cd.symm, hs.ac.symm, hs.cb.symm, hs.ad.symm⟩,
        fun j => ⟨hoff C hC j, hoff B hB j⟩, rfl⟩
    set P₁ := Function.update P i (A :: C :: B :: O :: Z :: rest) with hP₁
    have h' : IsFanAt v (b :: c :: l) := ⟨by simp, (List.nodup_cons.1 h.nodup).2, hch.2⟩
    have hP₁i : P₁ i ~r B :: O :: Z :: (rest ++ [A, C]) := by
      rw [hP₁, Function.update_self]
      exact List.isRotated_append (l := [A, C]) (l' := B :: O :: Z :: rest)
    have hnd := List.nodup_cons.1 h.nodup
    have hZ' : edgePoint 3 v ((c :: l).getLast (by simp)) 1 = Z := by simp [Z]
    obtain ⟨P', hP', hL', hne, hi⟩ := ih b c h' P₁ (hpush.isLatticeLink hP)
      (hpush.isRoundedBy hP hL) (rest ++ [A, C]) (by rw [hZ']; exact hP₁i) fun y hy j => by
        have hy' : y ∈ fanDetour v (a :: b :: c :: l) := by simp [fanDetour, hy]
        obtain ⟨hyO, hyA, hyZ⟩ := h.notMem_ends hy'
        obtain ⟨-, hyB, -⟩ := h'.notMem_ends hy
        have hyC : y ≠ C := by
          rintro rfl
          rcases mem_fanDetour h' hy with ⟨d, hd, e⟩ | ⟨d, hd, d', hd', hdd, e⟩
          · simp only [List.tail_cons] at hd
            exact hch.1.ne_edgePoint
              (h'.adjacent (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hd))) e
          · have hd'' : d' ∈ b :: c :: l := List.mem_cons_of_mem _ hd'
            rcases hch.1.cornerPoint_inj hdd e with ⟨e', -⟩ | ⟨e', -⟩
            exacts [hnd.1 (e' ▸ hd), hnd.1 (e' ▸ hd'')]
        rcases eq_or_ne j i with rfl | hj
        · intro hyj
          rw [hP₁, Function.update_self] at hyj
          simp only [List.mem_cons] at hyj
          rcases hyj with e | e | e | e | e | e
          exacts [hyA e, hyC e, hyB e, hyO e, hyZ e,
            hoff y hy' j (hrot.mem_iff.2 (by simp [e]))]
        · rw [hP₁, Function.update_of_ne hj]
          exact hoff y hy' j
    refine ⟨P', hP', hL', fun j hj => (hne j hj).trans (Function.update_of_ne hj _ _),
      hi.trans ?_⟩
    rw [hZ']
    simp only [fanDetour]
    have e : B :: (fanDetour v (b :: c :: l) ++ Z :: (rest ++ [A, C])) =
        (B :: (fanDetour v (b :: c :: l) ++ Z :: rest)) ++ [A, C] := by simp
    rw [e]
    exact List.isRotated_append

end FloerLinks.GrigsbyNi
