import Canon.Published3.PolyhedralGluing.NormalSurface
import Canon.Published3.PolyhedralGluing.Weight

/-!
# The types of the discs of a normal surface

If squares of at most one type occur in each tetrahedron of a triangulation, then the normal surface
with the coordinates `x` meets the tetrahedron `t` in `x (t, k)` discs of the type `k`.

* `Published3.PolyhedralGluing.card_disc_normalSurface`: the number of discs of each type.
* `Published3.PolyhedralGluing.eq_of_disc_eq_normalSurface`: a disc meets an edge at most once.
-/

namespace Published3.PolyhedralGluing

open CombinatorialMap NormalSurfaces

namespace DiscTypes

/-- The type of the triangles at a corner. -/
private abbrev tri (a : Fin 4) : Fin 7 := a.castLE (by norm_num)

/-- A side of a face and the next side at its start, seen from the other face there. -/
private def turn (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  tetrahedron.flip (tetrahedron.dual.rot.symm d)

private theorem turn_fst : ∀ d, (turn d).fst = d.fst := by decide +kernel

private theorem turn_snd_ne : ∀ d, (turn d).snd ≠ d.snd := by decide +kernel

/-- A triangle cuts off one corner. -/
private theorem mem_discSide_iff : ∀ k : Fin 7, ¬ 4 ≤ k.val → ∀ a, a ∈ discSide k ↔ k = tri a := by
  decide

/-- A square separates the corners two by two. -/
private theorem mem_discSide_turn : ∀ k : Fin 7, 4 ≤ k.val → ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
    ((turn d).snd ∈ discSide k ↔
      (d.fst ∈ discSide k ↔ (d.snd ∈ discSide k ↔ tetrahedron.face d ∈ discSide k))) ∧
    ¬ (d.fst ∈ discSide k ∧ d.snd ∈ discSide k ∧ tetrahedron.face d ∈ discSide k) ∧
    (d.fst ∈ discSide k ∨ d.snd ∈ discSide k ∨ tetrahedron.face d ∈ discSide k) := by
  decide +kernel

variable (X : Fin 7 → ℕ)

/-- The crossing `i` on an edge from `a` to `b` with `m` crossings lies on the disc `j` of the type
`k`. The discs of a type are numbered from the side of the corners in `discSide k`. -/
private def IsAt (m : ℕ) (a b : Fin 4) (i : ℕ) (k : Fin 7) (j : ℕ) : Prop :=
  (a ∈ discSide k ∧ b ∉ discSide k ∧ i = (if 4 ≤ k.val then X (tri a) else 0) + j) ∨
  (b ∈ discSide k ∧ a ∉ discSide k ∧ i + 1 + (if 4 ≤ k.val then X (tri b) else 0) + j = m)

/-- The number of crossings with an edge, if the squares have the type `s`. -/
private def edgeCount (s : Fin 7) (a b : Fin 4) : ℕ :=
  X (tri a) + X (tri b) + if a ∈ discSide s ↔ b ∈ discSide s then 0 else X s

/-- The number of arcs at the start of a side, if the squares have the type `s`. -/
private def arcCount (s : Fin 7) (d : (⊤ : SimpleGraph (Fin 4)).Dart) : ℕ :=
  X (tri d.fst) + if tetrahedron.face d ∈ discSide s ↔ d.fst ∈ discSide s then X s else 0

variable {X} {s : Fin 7} (hs : 4 ≤ s.val)

/-- The crossings with an edge, counted from its other end. -/
private theorem isAt_swap_iff {m : ℕ} {a b : Fin 4} {i : ℕ} (hi : i < m) {k : Fin 7} {j : ℕ} :
    IsAt X m b a (m - (i + 1)) k j ↔ IsAt X m a b i k j := by
  simp only [IsAt]
  rw [or_comm]
  refine or_congr (and_congr_right fun _ => and_congr_right fun _ => ?_)
    (and_congr_right fun _ => and_congr_right fun _ => ?_) <;> omega

include hs in
/-- Every crossing lies on a disc. -/
private theorem exists_isAt {a b : Fin 4} (hab : a ≠ b) {i : ℕ} (hi : i < edgeCount X s a b) :
    ∃ k j, j < X k ∧ IsAt X (edgeCount X s a b) a b i k j := by
  have h1 : ∀ a : Fin 4, ¬ 4 ≤ (tri a).val := by decide
  have h2 : ∀ a b : Fin 4, b ∈ discSide (tri a) ↔ b = a := by decide
  by_cases h3 : i < X (tri a)
  · exact ⟨tri a, i, h3, Or.inl ⟨(h2 _ _).2 rfl, fun h => hab ((h2 _ _).1 h).symm, by simp⟩⟩
  by_cases h4 : edgeCount X s a b - 1 - i < X (tri b)
  · refine ⟨tri b, _, h4, Or.inr ⟨(h2 _ _).2 rfl, fun h => hab ((h2 _ _).1 h), ?_⟩⟩
    rw [if_neg (h1 b)]
    omega
  have h5 : edgeCount X s a b = X (tri a) + X (tri b) + _ := rfl
  split_ifs at h5 with h6
  · omega
  · by_cases ha : a ∈ discSide s
    · refine ⟨s, i - X (tri a), by omega, Or.inl ⟨ha, fun h7 => h6 (iff_of_true ha h7), ?_⟩⟩
      rw [if_pos hs]
      omega
    · refine ⟨s, edgeCount X s a b - 1 - i - X (tri b), by omega, Or.inr ⟨by tauto, ha, ?_⟩⟩
      rw [if_pos hs]
      omega

include hs in
/-- An arc stays on one disc. -/
private theorem isAt_turn_iff (hX : ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → X k = 0)
    {d : (⊤ : SimpleGraph (Fin 4)).Dart} {i : ℕ} (hi : i < arcCount X s d) {k : Fin 7} {j : ℕ}
    (hj : j < X k) : IsAt X (edgeCount X s d.fst d.snd) d.fst d.snd i k j ↔
      IsAt X (edgeCount X s d.fst (turn d).snd) d.fst (turn d).snd i k j := by
  obtain ⟨f1, f2, f3⟩ := mem_discSide_turn s hs d
  by_cases hk : 4 ≤ k.val
  · obtain rfl : k = s := by
      by_contra h
      rw [hX k hk h] at hj
      omega
    simp only [IsAt, edgeCount, arcCount, if_pos hk] at hi ⊢
    by_cases c1 : d.fst ∈ discSide k <;> by_cases c2 : d.snd ∈ discSide k <;>
      by_cases c3 : tetrahedron.face d ∈ discSide k <;> simp_all <;> omega
  · have h2 : ∀ a b : Fin 4, tri a = tri b ↔ a = b := by decide
    have n1 : d.fst ≠ d.snd := d.fst_ne_snd
    have n2 : d.fst ≠ (turn d).snd := turn_fst d ▸ (turn d).fst_ne_snd
    have n3 := turn_snd_ne d
    simp only [IsAt, edgeCount, arcCount, if_neg hk, mem_discSide_iff k hk] at hi ⊢
    by_cases c1 : k = tri d.fst
    · simp [c1, h2, n1, n2]
    by_cases c2 : k = tri d.snd
    · by_cases c1 : d.fst ∈ discSide s <;> by_cases c2 : d.snd ∈ discSide s <;>
        by_cases c3 : tetrahedron.face d ∈ discSide s <;> simp_all <;> omega
    by_cases c3 : k = tri (turn d).snd
    · by_cases c1 : d.fst ∈ discSide s <;> by_cases c2 : d.snd ∈ discSide s <;>
        by_cases c3 : tetrahedron.face d ∈ discSide s <;> simp_all <;> omega
    · simp [c1, c2, c3]

variable {n : ℕ} {T : PartialGluing n} (hT : IsOrientedGluing T) {x : Fin n × Fin 7 → ℕ} {t : Fin n}

include hs in
private theorem arcsAt_eq (hX : ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → x (t, k) = 0) (a b : Fin 4) :
    arcsAt x t a b = x (t, tri b) + if a ∈ discSide s ↔ b ∈ discSide s then x (t, s) else 0 := by
  rw [arcsAt, Finset.sum_filter, Finset.sum_eq_single s]
  · simp [hs]
  · intro k _ hk
    split_ifs with h
    · exact hX k h.1 hk
    · rfl
  · simp

include hs in
private theorem cornerNumber_eq (hX : ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → x (t, k) = 0)
    (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    cornerNumber x (t, d) = arcCount (fun k => x (t, k)) s d :=
  arcsAt_eq hs hX _ _

include hs in
private theorem sideCount_eq (hX : ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → x (t, k) = 0)
    (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (ofTriangulation hT).sideCount (cornerNumber x) (t, d) =
      edgeCount (fun k => x (t, k)) s d.fst d.snd := by
  obtain ⟨-, f2, f3⟩ := mem_discSide_turn s hs d
  rw [sideCount_cornerNumber, arcsAt_eq hs hX, arcsAt_eq hs hX, edgeCount]
  by_cases c1 : d.fst ∈ discSide s <;> by_cases c2 : d.snd ∈ discSide s <;>
    by_cases c3 : tetrahedron.face d ∈ discSide s <;> simp_all <;> omega

variable (hx : SatisfiesMatching T x)

/-- The crossing `p` lies on the disc `j` of the type `k` of its tetrahedron. -/
private def LiesOn (p : Crossing (normalSurface hT hx).count) (k : Fin 7) (j : ℕ) : Prop :=
  IsAt (fun k => x (p.1.1, k)) ((normalSurface hT hx).count p.1) p.1.2.fst p.1.2.snd p.2 k j

/-- The two views of a crossing from the faces at its edge. -/
private theorem liesOn_reverse_iff (p : Crossing (normalSurface hT hx).count) (k : Fin 7) (j : ℕ) :
    LiesOn hT hx (p.reverse (ofTriangulation hT).flip (normalSurface hT hx).count_flip) k j ↔
      LiesOn hT hx p k j := by
  change IsAt _ ((normalSurface hT hx).count ((ofTriangulation hT).flip p.1)) p.1.2.snd p.1.2.fst
    ((normalSurface hT hx).count p.1 - (p.2.1 + 1)) k j ↔ _
  rw [(normalSurface hT hx).count_flip p.1]
  exact isAt_swap_iff p.2.2

include hs in
/-- The two ends of an arc at the start of a side. -/
private theorem liesOn_arc_iff_of_lt (p : Crossing (normalSurface hT hx).count)
    (hX : ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → x (p.1.1, k) = 0) (hp : p.2.1 < cornerNumber x p.1)
    {k : Fin 7} {j : ℕ} (hj : j < x (p.1.1, k)) :
    LiesOn hT hx ((normalSurface hT hx).arc p) k j ↔ LiesOn hT hx p k j := by
  obtain ⟨h1, h2⟩ := (ofTriangulation hT).cornerArc_of_lt hp
  rw [← liesOn_reverse_iff]
  obtain ⟨⟨t, d⟩, i, hi⟩ := p
  generalize hq : ((normalSurface hT hx).arc ⟨(t, d), i, hi⟩).reverse (ofTriangulation hT).flip
    (normalSurface hT hx).count_flip = q
  have hq1 : q.1 = (t, turn d) := by
    rw [← hq]
    exact congrArg (ofTriangulation hT).flip h1
  have hq2 : q.2.1 = i := by
    rw [← hq]
    change (ofTriangulation hT).sideCount (cornerNumber x) ((ofTriangulation hT).cornerArc _ _).1 -
      (((ofTriangulation hT).cornerArc _ _).2.1 + 1) = i
    rw [h2, h1, sideCount, Equiv.apply_symm_apply]
    dsimp only at hp ⊢
    omega
  rw [LiesOn, hq2, hq1]
  change IsAt _ ((ofTriangulation hT).sideCount (cornerNumber x) (t, turn d)) (turn d).fst _ i k j ↔
    IsAt _ ((ofTriangulation hT).sideCount (cornerNumber x) (t, d)) _ _ i k j
  rw [sideCount_eq hs hT hX, sideCount_eq hs hT hX, turn_fst]
  rw [cornerNumber_eq hs hX] at hp
  exact (isAt_turn_iff hs hX hp hj).symm

include hs in
/-- The two ends of an arc. -/
private theorem liesOn_arc_iff (p : Crossing (normalSurface hT hx).count)
    (hX : ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → x (p.1.1, k) = 0) {k : Fin 7} {j : ℕ}
    (hj : j < x (p.1.1, k)) :
    LiesOn hT hx ((normalSurface hT hx).arc p) k j ↔ LiesOn hT hx p k j := by
  obtain h | h := lt_or_ge p.2.1 (cornerNumber x p.1)
  · exact liesOn_arc_iff_of_lt hs hT hx p hX h hj
  · obtain ⟨h1, h2⟩ := (ofTriangulation hT).cornerArc_of_le h
    have h3 : ((normalSurface hT hx).arc p).1 = (ofTriangulation hT).next p.1 := h1
    have h4 : ((normalSurface hT hx).arc p).1.1 = p.1.1 := (congrArg Prod.fst h3 :)
    have h5 := liesOn_arc_iff_of_lt hs hT hx ((normalSurface hT hx).arc p) (h4 ▸ hX) (by
      have := p.2.2
      change _ < cornerNumber x p.1 + cornerNumber x _ at this
      change ((ofTriangulation hT).cornerArc _ p).2.1 < _
      rw [h2, h3]
      omega) (h4 ▸ hj)
    rw [(normalSurface hT hx).arc_arc] at h5
    exact h5.symm

/-- There is a type such that all squares in the tetrahedron `t` are of this type. -/
private theorem exists_type (h : HasOneSquareType x) (t : Fin n) :
    ∃ s : Fin 7, 4 ≤ s.val ∧ ∀ k : Fin 7, 4 ≤ k.val → k ≠ s → x (t, k) = 0 := by
  by_cases hs : ∃ s : Fin 7, 4 ≤ s.val ∧ x (t, s) ≠ 0
  · obtain ⟨s, hs, h1⟩ := hs
    exact ⟨s, hs, fun k hk hks => by_contra fun h2 => hks (h t k s hk hs h2 h1)⟩
  · push Not at hs
    exact ⟨4, by decide, fun k hk _ => hs k hk⟩

/-- Crossings on one disc. -/
private theorem liesOn_iff_of_disc_eq (h : HasOneSquareType x)
    {p q : Crossing (normalSurface hT hx).count}
    (hpq : (normalSurface hT hx).disc p = (normalSurface hT hx).disc q) :
    p.1.1 = q.1.1 ∧ ∀ k j, j < x (p.1.1, k) → (LiesOn hT hx p k j ↔ LiesOn hT hx q k j) := by
  have h1 := Quot.eqvGen_exact hpq
  clear hpq
  induction h1 with
  | rel p q hpq =>
    obtain rfl | rfl := hpq
    · obtain ⟨s, hs, hX⟩ := exists_type h p.1.1
      refine ⟨?_, fun k j hj => (liesOn_arc_iff hs hT hx p hX hj).symm⟩
      obtain h2 | h2 := lt_or_ge p.2.1 (cornerNumber x p.1)
      · exact (congrArg Prod.fst ((ofTriangulation hT).cornerArc_of_lt h2).1 :).symm
      · exact (congrArg Prod.fst ((ofTriangulation hT).cornerArc_of_le h2).1 :).symm
    · exact ⟨rfl, fun k j _ => (liesOn_reverse_iff hT hx p k j).symm⟩
  | refl p => exact ⟨rfl, fun _ _ _ => Iff.rfl⟩
  | symm p q _ ih => exact ⟨ih.1.symm, fun k j hj => (ih.2 k j (ih.1 ▸ hj)).symm⟩
  | trans p q r _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun k j hj => (ih.2 k j hj).trans (ih'.2 k j (ih.1 ▸ hj))⟩

/-- Every crossing lies on a disc. -/
private theorem exists_liesOn (h : HasOneSquareType x) (p : Crossing (normalSurface hT hx).count) :
    ∃ k j, j < x (p.1.1, k) ∧ LiesOn hT hx p k j := by
  obtain ⟨s, hs, hX⟩ := exists_type h p.1.1
  have h1 := p.2.2
  change _ < (ofTriangulation hT).sideCount (cornerNumber x) (p.1.1, p.1.2) at h1
  rw [sideCount_eq hs hT hX] at h1
  obtain ⟨k, j, hj, h2⟩ := exists_isAt hs p.1.2.fst_ne_snd h1
  rw [← sideCount_eq hs hT hX] at h2
  exact ⟨k, j, hj, h2⟩

/-- The corners `discSide k` are on one side of a disc of the type `k`. -/
private def Separates (k : Fin 7) (d : (⊤ : SimpleGraph (Fin 4)).Dart) : Prop :=
  ¬ (d.fst ∈ discSide k ↔ d.snd ∈ discSide k)

private instance (k : Fin 7) : DecidablePred (Separates k) := fun _ =>
  inferInstanceAs (Decidable (¬ _))

/-- The next edge that the boundary curve of a disc of the type `k` meets. -/
private def nextEdge (k : Fin 7) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (⊤ : SimpleGraph (Fin 4)).Dart :=
  tetrahedron.flip (if Separates k (tetrahedron.dual.rot d) then tetrahedron.dual.rot d else
    tetrahedron.dual.rot.symm d)

private theorem exists_iterate_nextEdge : ∀ k d d', Separates k d → Separates k d' →
    ∃ r : Fin 4, (nextEdge k)^[r] d = d' ∨ (nextEdge k)^[r] d = tetrahedron.flip d' := by
  decide +kernel

private theorem not_separates : ∀ k d, Separates k d → Separates k (tetrahedron.dual.rot.symm d) →
    ¬ Separates k (tetrahedron.dual.rot d) := by
  decide +kernel

private theorem eq_of_separates_iff : ∀ k k', (∀ d, Separates k d ↔ Separates k' d) → k = k' := by
  decide +kernel

private theorem LiesOn.separates {hT : IsOrientedGluing T} {hx : SatisfiesMatching T x}
    {p : Crossing (normalSurface hT hx).count} {k : Fin 7} {j : ℕ}
    (h : LiesOn hT hx p k j) : Separates k p.1.2 := by
  obtain ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ := h
  · exact fun h3 => h2 (h3.1 h1)
  · exact fun h3 => h2 (h3.2 h1)

/-- The next crossing on the boundary curve of a disc. -/
private theorem exists_nextEdge (h : HasOneSquareType x) (p : Crossing (normalSurface hT hx).count)
    {k : Fin 7} {j : ℕ} (hj : j < x (p.1.1, k)) (hp : LiesOn hT hx p k j) :
    ∃ q : Crossing (normalSurface hT hx).count, q.1 = (p.1.1, nextEdge k p.1.2) ∧
      (normalSurface hT hx).disc q = (normalSurface hT hx).disc p ∧ LiesOn hT hx q k j := by
  have h1 : (normalSurface hT hx).disc p =
      (normalSurface hT hx).disc ((normalSurface hT hx).arc p) := Quot.sound (Or.inl rfl)
  have h2 := ((liesOn_iff_of_disc_eq hT hx h h1).2 k j hj).1 hp
  refine ⟨_, ?_, (h1.trans (Quot.sound (Or.inr rfl))).symm, (liesOn_reverse_iff hT hx _ k j).2 h2⟩
  have h3 := hp.separates
  have h4 := h2.separates
  change (ofTriangulation hT).flip ((normalSurface hT hx).arc p).1 = _
  obtain h5 | h5 := lt_or_ge p.2.1 (cornerNumber x p.1)
  · have h6 : ((normalSurface hT hx).arc p).1 = (p.1.1, tetrahedron.dual.rot.symm p.1.2) :=
      ((ofTriangulation hT).cornerArc_of_lt h5).1
    rw [h6] at h4 ⊢
    rw [nextEdge, if_neg (not_separates k _ h3 h4)]
    rfl
  · have h6 : ((normalSurface hT hx).arc p).1 = (p.1.1, tetrahedron.dual.rot p.1.2) :=
      ((ofTriangulation hT).cornerArc_of_le h5).1
    rw [h6] at h4 ⊢
    rw [nextEdge, if_pos h4]
    rfl

/-- The edges that a disc meets. -/
private theorem exists_disc_eq_iff (h : HasOneSquareType x)
    (p : Crossing (normalSurface hT hx).count) {k : Fin 7} {j : ℕ} (hj : j < x (p.1.1, k))
    (hp : LiesOn hT hx p k j) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (∃ q : Crossing (normalSurface hT hx).count, q.1 = (p.1.1, d) ∧
      (normalSurface hT hx).disc q = (normalSurface hT hx).disc p) ↔ Separates k d := by
  constructor
  · rintro ⟨q, h1, h2⟩
    have h3 := (((liesOn_iff_of_disc_eq hT hx h h2.symm).2 k j hj).1 hp).separates
    rwa [h1] at h3
  · intro hd
    have key (r : ℕ) : ∃ q : Crossing (normalSurface hT hx).count,
        q.1 = (p.1.1, (nextEdge k)^[r] p.1.2) ∧
          (normalSurface hT hx).disc q = (normalSurface hT hx).disc p ∧ LiesOn hT hx q k j := by
      induction r with
      | zero => exact ⟨p, rfl, rfl, hp⟩
      | succ r ih =>
        obtain ⟨q, h1, h2, h3⟩ := ih
        obtain ⟨q', h4, h5, h6⟩ := exists_nextEdge hT hx h q (h1 ▸ hj) h3
        refine ⟨q', ?_, h5.trans h2, h6⟩
        rw [h4, h1, Function.iterate_succ_apply']
    obtain ⟨r, hr⟩ := exists_iterate_nextEdge k p.1.2 d hp.separates hd
    obtain ⟨q, h1, h2, -⟩ := key r
    obtain hr | hr := hr
    · exact ⟨q, by rw [h1, hr], h2⟩
    · have h3 : (normalSurface hT hx).disc q = (normalSurface hT hx).disc
          (q.reverse (ofTriangulation hT).flip (normalSurface hT hx).count_flip) :=
        Quot.sound (Or.inr rfl)
      refine ⟨_, ?_, h3.symm.trans h2⟩
      change (ofTriangulation hT).flip q.1 = _
      rw [h1, hr]
      exact Prod.ext rfl (tetrahedron.flip_flip d)

end DiscTypes

open DiscTypes

variable {n : ℕ} {T : PartialGluing n} (hT : IsOrientedGluing T) {x : Fin n × Fin 7 → ℕ}
  (hx : SatisfiesMatching T x) (h : HasOneSquareType x)

include h

/-- A disc of a normal surface meets an edge of a tetrahedron at most once. -/
theorem eq_of_disc_eq_normalSurface {p q : Crossing (normalSurface hT hx).count} (hpq : p.1 = q.1)
    (hd : (normalSurface hT hx).disc p = (normalSurface hT hx).disc q) : p = q := by
  obtain ⟨k, j, hj, hp⟩ := exists_liesOn hT hx h p
  have hq := ((liesOn_iff_of_disc_eq hT hx h hd).2 k j hj).1 hp
  obtain ⟨s, a⟩ := p
  obtain ⟨s', b⟩ := q
  obtain rfl : s = s' := hpq
  refine Crossing.ext_val rfl ?_
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := hp <;> obtain ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ := hq
  · exact h3.trans h6.symm
  · exact absurd h1 h5
  · exact absurd h4 h2
  · dsimp only at h3 h6 ⊢
    omega

/-- **The discs of a normal surface**: `x (t, k)` of them meet exactly the edges of the tetrahedron
`t` between the corners in `discSide k` and the other corners. -/
theorem card_disc_normalSurface (t : Fin n) (k : Fin 7) :
    Nat.card {δ : (normalSurface hT hx).Disc // ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
      (∃ p : Crossing (normalSurface hT hx).count,
        p.1 = (t, d) ∧ (normalSurface hT hx).disc p = δ) ↔
          ¬ (d.fst ∈ discSide k ↔ d.snd ∈ discSide k)} = x (t, k) := by
  obtain ⟨d, hd⟩ : ∃ d : (⊤ : SimpleGraph (Fin 4)).Dart,
      d.fst ∈ discSide k ∧ d.snd ∉ discSide k := by
    revert k
    decide +kernel
  obtain ⟨s, hs, hX⟩ := exists_type h t
  -- the crossing of the disc `j` with the edge `d`
  have hlt (j : Fin (x (t, k))) : (if 4 ≤ k.val then x (t, tri d.fst) else 0) + j.1 <
      (normalSurface hT hx).count (t, d) := by
    change _ < (ofTriangulation hT).sideCount (cornerNumber x) (t, d)
    rw [sideCount_eq hs hT hX, edgeCount]
    have hj := j.2
    have hk : 4 ≤ k.val → k = s := fun h1 => by_contra fun h2 =>
      Nat.not_lt_zero _ (hj.trans_eq (hX k h1 h2))
    split_ifs with h1 h2 h2
    · obtain rfl := hk h1
      exact absurd (h2.1 hd.1) hd.2
    · obtain rfl := hk h1
      omega
    all_goals
      obtain rfl := (mem_discSide_iff k h1 _).1 hd.1
      omega
  let p (j : Fin (x (t, k))) : Crossing (normalSurface hT hx).count := ⟨(t, d), _, hlt j⟩
  have hp (j) : LiesOn hT hx (p j) k j := Or.inl ⟨hd.1, hd.2, rfl⟩
  refine (Nat.card_eq_of_bijective (fun j => ⟨(normalSurface hT hx).disc (p j),
    exists_disc_eq_iff hT hx h (p j) j.2 (hp j)⟩) ⟨fun j j' hj => ?_, fun δ => ?_⟩).symm.trans
      (Nat.card_fin _)
  · have h1 := eq_of_disc_eq_normalSurface hT hx h (p := p j) (q := p j') rfl
      (congrArg Subtype.val hj)
    exact Fin.ext (Nat.add_left_cancel
      (congrArg (fun q : Crossing (normalSurface hT hx).count => q.2.1) h1))
  · obtain ⟨δ, hδ⟩ := δ
    obtain ⟨⟨_, i⟩, rfl, rfl⟩ := (hδ d).2 fun h1 => hd.2 (h1.1 hd.1)
    obtain ⟨k', j, hj, h1⟩ := exists_liesOn hT hx h ⟨(t, d), i⟩
    obtain rfl : k = k' := eq_of_separates_iff _ _ fun d' =>
      (hδ d').symm.trans (exists_disc_eq_iff hT hx h _ hj h1 d')
    obtain ⟨-, -, h2⟩ | ⟨h2, -, -⟩ := h1
    · exact ⟨⟨j, hj⟩, Subtype.ext
        (congrArg (normalSurface hT hx).disc (Crossing.ext_val rfl h2.symm))⟩
    · exact absurd h2 hd.2

end Published3.PolyhedralGluing
