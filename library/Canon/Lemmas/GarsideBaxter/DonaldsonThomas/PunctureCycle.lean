import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InnerVertices
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CycleMutation
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso

/-!
# The cycle of one level round a puncture

Let the corners at a puncture form a fan, each face having one of them. The inner vertices with
the weight `i` at the puncture then form an oriented cycle in the matrix on all vertices of the
`m`-triangulation, inner or on the boundary, running through each face from its first side at the
puncture to its last one. Each arrow of this cycle is a side of two small triangles of one face.
Away from the cycle, the potential of a vertex at a point of the cycle is the number of times that
it is the apex of one of them on the arrow before that point.

* `GarsideBaxter.DonaldsonThomas.IsPunctureFan`: the fan.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.levelVertex`: the cycle.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.apexCount`: the count of apexes.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.exchange_levelVertex`: the arrows at the cycle.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.isMutationCycle`: it is a mutation cycle.
* `GarsideBaxter.DonaldsonThomas.IsPunctureFan.isCycleWeight`: the potentials.
-/

open Cluster Finset Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {S F E : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E} {m : ℕ}

/-- The corners `corner 0, …, corner (N - 1)` follow each other round a vertex, each across the
side at which the last one ends, and they are in different faces. -/
structure IsPunctureFan (T : IdealTriangulation S F E) (corner : ℕ → F × Fin 3) (N : ℕ) :
    Prop where
  /-- There are at least two corners. -/
  two_le : 2 ≤ N
  /-- The corners repeat after `N` steps. -/
  periodic : Function.Periodic corner N
  /-- The side at which a corner ends is glued to the side at which the next one starts. -/
  mate : ∀ s, T.IsMate ((corner s).1, (corner s).2 + 2) (corner (s + 1))
  /-- Each face has one corner only. -/
  injOn : Set.InjOn (fun s => (corner s).1) (Set.Iio N)

/-- The point `x` is the vertex of the face of the corner `q` with weight `a` at this corner and
`b`, `c` at the two that follow it. -/
def IsAtCorner (x : Quot (VertexGlued T.side m)) (q : F × Fin 3) (a b c : ℕ) : Prop :=
  ∃ r : TriangleVertex m, faceWeight r q.2 = a ∧ faceWeight r (q.2 + 1) = b ∧
    faceWeight r (q.2 + 2) = c ∧ Quot.mk _ (q.1, r) = x

/-- The weights of a vertex at a corner and the two that follow it. -/
def cornerWeight (k : Fin 3) (a b c : ℕ) : Fin 3 → ℕ :=
  fun j => if j = k then a else if j = k + 1 then b else c

/-- The three weights of a point seen from a corner. -/
theorem cornerWeight_apply (k : Fin 3) (a b c : ℕ) :
    cornerWeight k a b c k = a ∧ cornerWeight k a b c (k + 1) = b ∧
      cornerWeight k a b c (k + 2) = c := by
  fin_cases k <;> simp [cornerWeight]

/-- A vertex is determined by its weights at a corner and the next. -/
theorem ext_cornerWeight {p r : TriangleVertex m} (k : Fin 3)
    (h₀ : faceWeight p k = faceWeight r k) (h₁ : faceWeight p (k + 1) = faceWeight r (k + 1))
    (h₂ : faceWeight p (k + 2) = faceWeight r (k + 2)) : p = r :=
  ext_faceWeight fun j => by
    rcases (by fin_cases j <;> fin_cases k <;> simp : j = k ∨ j = k + 1 ∨ j = k + 2) with
      rfl | rfl | rfl <;> assumption

/-- Three terms, one for each corner. -/
theorem sum_fin_three_rotate {M : Type*} [AddCommMonoid M] (h : Fin 3 → M) (k : Fin 3) :
    ∑ j, h j = h k + h (k + 1) + h (k + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp <;> abel

/-- A vertex glued to two is glued to one. -/
theorem eq_of_vertexGlued {a b c : F × TriangleVertex m} (hb : VertexGlued T.side m a b)
    (hc : VertexGlued T.side m a c) : b = c := by
  obtain ⟨k, l, hne, hs, hk, hl, h1, -⟩ := hb
  obtain ⟨k', l', hne', hs', hk', hl', h1', -⟩ := hc
  obtain rfl := add_right_cancel (eq_of_faceWeight_eq_zero hk hk')
  obtain ⟨bf, bp⟩ := b
  obtain ⟨cf, cp⟩ := c
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
    (IdealTriangulation.IsMate.unique (q := (a.1, k)) (q' := (bf, l)) (q'' := (cf, l'))
      ⟨hne, hs⟩ ⟨hne', hs'⟩)
  exact Prod.ext rfl (eq_of_mem_side hl hl' (h1.trans h1'.symm))

open Classical in
/-- A sum over the vertices of a face with given weights and a given class. -/
theorem sum_ite_isAtCorner (x : Quot (VertexGlued T.side m)) (q : F × Fin 3) (a b c : ℕ) :
    ∑ r : TriangleVertex m, (if Quot.mk _ (q.1, r) = x ∧ faceWeight r q.2 = a ∧
        faceWeight r (q.2 + 1) = b ∧ faceWeight r (q.2 + 2) = c then (1 : ℤ) else 0) =
      if IsAtCorner x q a b c then 1 else 0 := by
  by_cases h : IsAtCorner x q a b c
  · obtain ⟨r, ha, hb, hc, hx⟩ := h
    rw [if_pos ⟨r, ha, hb, hc, hx⟩, sum_eq_single r
      (fun p _ hp => if_neg fun ⟨_, ha', hb', hc'⟩ => hp (ext_cornerWeight q.2 (ha'.trans ha.symm)
        (hb'.trans hb.symm) (hc'.trans hc.symm))) (by simp), if_pos ⟨hx, ha, hb, hc⟩]
  · rw [if_neg h]
    exact sum_eq_zero fun r _ => if_neg fun ⟨hx, ha, hb, hc⟩ => h ⟨r, ha, hb, hc, hx⟩

open Classical in
/-- The arrows between one vertex of a face and the points at a class, in six directions. -/
theorem sum_triangleExchange (x : Quot (VertexGlued T.side m)) (q : F × Fin 3)
    {p : TriangleVertex m} {a b c : ℕ} (ha : faceWeight p q.2 = a)
    (hb : faceWeight p (q.2 + 1) = b) (hc : faceWeight p (q.2 + 2) = c) :
    ∑ r : TriangleVertex m, (if Quot.mk _ (q.1, r) = x then
        Surface.triangleExchange p.toSmallVertex r.toSmallVertex else 0) =
      (if c ≠ 0 ∧ a ≠ 0 ∧ IsAtCorner x q (a - 1) (b + 1) c then 1 else 0) -
      (if c ≠ 0 ∧ b ≠ 0 ∧ IsAtCorner x q (a + 1) (b - 1) c then 1 else 0) +
      ((if a ≠ 0 ∧ b ≠ 0 ∧ IsAtCorner x q a (b - 1) (c + 1) then 1 else 0) -
        if a ≠ 0 ∧ c ≠ 0 ∧ IsAtCorner x q a (b + 1) (c - 1) then 1 else 0) +
      ((if b ≠ 0 ∧ c ≠ 0 ∧ IsAtCorner x q (a + 1) b (c - 1) then 1 else 0) -
        if b ≠ 0 ∧ a ≠ 0 ∧ IsAtCorner x q (a - 1) b (c + 1) then 1 else 0) := by
  obtain ⟨f, k⟩ := q
  simp only at ha hb hc ⊢
  have hw : ∀ (r : TriangleVertex m) (j : Fin 3), (r.toSmallVertex.1 j : ℕ) = faceWeight r j :=
    fun r j => by fin_cases j <;> rfl
  have e : k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by
    fin_cases k <;> simp
  have hdir : ∀ (P P' : Prop) [Decidable P] [Decidable P'] (a' b' c' : ℕ)
      (G : TriangleVertex m → Prop) [DecidablePred G], (∀ r, G r ↔ P ∧ P' ∧ faceWeight r k = a' ∧
        faceWeight r (k + 1) = b' ∧ faceWeight r (k + 2) = c') →
      ∑ r : TriangleVertex m, (if Quot.mk _ (f, r) = x ∧ G r then (1 : ℤ) else 0) =
        if P ∧ P' ∧ IsAtCorner x (f, k) a' b' c' then 1 else 0 := by
    intro P P' _ _ a' b' c' G _ hG
    by_cases hP : P ∧ P'
    · rw [show (if P ∧ P' ∧ IsAtCorner x (f, k) a' b' c' then (1 : ℤ) else 0) =
        if IsAtCorner x (f, k) a' b' c' then 1 else 0 from if_congr (by simp [hP]) rfl rfl,
        ← sum_ite_isAtCorner]
      exact sum_congr rfl fun r _ => if_congr (by simp [hG r, hP]) rfl rfl
    · rw [if_neg fun h => hP ⟨h.1, h.2.1⟩]
      exact sum_eq_zero fun r _ => if_neg fun h =>
        hP ⟨((hG r).1 h.2).1, ((hG r).1 h.2).2.1⟩
  have hsum : ∀ r : TriangleVertex m, faceWeight r k + faceWeight r (k + 1) +
      faceWeight r (k + 2) = m := fun r => sum_faceWeight r k
  simp only [Surface.triangleExchange, SmallVertex.IsArrow, hw, sum_fin_three_rotate _ k,
    e.1, e.2.1, e.2.2.1, e.2.2.2, ha, hb, hc]
  have split : ∀ (Q A B C D A' B' : Prop) [Decidable Q] [Decidable A] [Decidable B] [Decidable C]
      [Decidable D] [Decidable A'] [Decidable B'],
      (if Q then (((if A then (1 : ℤ) else 0) - if B then 1 else 0) +
        ((if C then 1 else 0) - if D then 1 else 0) +
        ((if A' then 1 else 0) - if B' then 1 else 0)) else 0) =
      (((if Q ∧ A then 1 else 0) - if Q ∧ B then 1 else 0) +
        ((if Q ∧ C then 1 else 0) - if Q ∧ D then 1 else 0) +
        ((if Q ∧ A' then 1 else 0) - if Q ∧ B' then 1 else 0)) := by
    intro Q A B C D A' B' _ _ _ _ _ _ _
    by_cases hQ : Q <;> simp [hQ]
  simp only [split, sum_add_distrib, sum_sub_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_)
    (congrArg₂ (· - ·) ?_ ?_)) (congrArg₂ (· - ·) ?_ ?_) <;>
  exact hdir _ _ _ _ _ _ fun r => by omega

/-- The vertex of a face with given weights at a corner and the two that follow it. -/
def cornerVertex (k : Fin 3) {a b c : ℕ} (h : a + b + c = m ∧ a < m ∧ b < m ∧ c < m) :
    TriangleVertex m :=
  weightVertex (cornerWeight k a b c) (by fin_cases k <;> simp [cornerWeight] <;> omega)
    fun j => by fin_cases j <;> fin_cases k <;> simp [cornerWeight, h.2.1, h.2.2.1, h.2.2.2]

/-- The weights of a vertex seen from a corner. -/
theorem faceWeight_cornerVertex (k : Fin 3) {a b c : ℕ}
    (h : a + b + c = m ∧ a < m ∧ b < m ∧ c < m) :
    faceWeight (cornerVertex k h) k = a ∧ faceWeight (cornerVertex k h) (k + 1) = b ∧
      faceWeight (cornerVertex k h) (k + 2) = c := by
  rw [cornerVertex, faceWeight_weightVertex]
  exact cornerWeight_apply k a b c

/-- Being at a corner with valid weights is being that point. -/
theorem isAtCorner_iff {x : Quot (VertexGlued T.side m)} (q : F × Fin 3) {a b c : ℕ}
    (h : a + b + c = m ∧ a < m ∧ b < m ∧ c < m) :
    IsAtCorner x q a b c ↔ x = Quot.mk _ (q.1, cornerVertex q.2 h) := by
  obtain ⟨ha, hb, hc⟩ := faceWeight_cornerVertex q.2 h
  refine ⟨?_, fun e => ⟨_, ha, hb, hc, e.symm⟩⟩
  rintro ⟨r, ra, rb, rc, rfl⟩
  rw [ext_cornerWeight q.2 (ra.trans ha.symm) (rb.trans hb.symm) (rc.trans hc.symm)]

/-- The point before the `u`-th, modulo `L`. -/
theorem mod_pred_eq_iff {L u w : ℕ} (hu : u < L) (_ : w < L) :
    (u + L - 1) % L = w ↔ u = cycleNext L w := by
  unfold cycleNext
  rcases Nat.eq_zero_or_pos u with rfl | h
  · rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> constructor <;> intro h' <;> first | omega | contradiction
  · rw [show u + L - 1 = u - 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

namespace IsPunctureFan

variable {corner : ℕ → F × Fin 3} {N i : ℕ} (hfan : IsPunctureFan T corner N)
include hfan

/-- The corners have the period of the cycle. -/
theorem corner_mod (s : ℕ) : corner (s % N) = corner s :=
  hfan.periodic.map_mod_nat s

/-- Two corners of one face are one corner. -/
theorem mod_eq_of_face_eq {s t : ℕ} (h : (corner s).1 = (corner t).1) : s % N = t % N := by
  have hN : 0 < N := lt_of_lt_of_le two_pos hfan.two_le
  refine hfan.injOn (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) ?_
  simp only [hfan.corner_mod, h]

/-- Corners of the cycle in one face are equal. -/
theorem corner_eq_of_face_eq {s t : ℕ} (h : (corner s).1 = (corner t).1) :
    corner s = corner t := by
  rw [← hfan.corner_mod s, hfan.mod_eq_of_face_eq h, hfan.corner_mod]

/-- The side at which a corner starts is glued to the side at which the one before it ends. -/
theorem mate_pred (s : ℕ) :
    T.IsMate (corner s) ((corner (s + N - 1)).1, (corner (s + N - 1)).2 + 2) := by
  have h := (hfan.mate (s + N - 1)).symm
  rwa [Nat.sub_add_cancel (by have := hfan.two_le; omega), hfan.periodic s] at h

/-- Two faces that follow each other are different. -/
theorem face_succ_ne (s : ℕ) : (corner (s + 1)).1 ≠ (corner s).1 := fun h => by
  have hN := hfan.two_le
  have := hfan.mod_eq_of_face_eq h
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega)] at this
  have hs := Nat.mod_lt s (show 0 < N by omega)
  rcases Nat.lt_or_ge (s % N + 1) N with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at this
    omega
  · rw [show s % N + 1 = N by omega, Nat.mod_self] at this
    omega

/-- The points of the side between two corners. -/
theorem isAtCorner_succ_iff (x : Quot (VertexGlued T.side m)) (s a b : ℕ) :
    IsAtCorner x (corner (s + 1)) a b 0 ↔ IsAtCorner x (corner s) a 0 b := by
  have hm := hfan.mate s
  have e : (corner s).2 + 2 + 2 = (corner s).2 + 1 ∧ (corner s).2 + 2 + 1 = (corner s).2 := by
    generalize (corner s).2 = k
    fin_cases k <;> simp
  have glue : ∀ r r' : TriangleVertex m, faceWeight r (corner (s + 1)).2 = a →
      faceWeight r ((corner (s + 1)).2 + 1) = b → faceWeight r ((corner (s + 1)).2 + 2) = 0 →
      faceWeight r' (corner s).2 = a → faceWeight r' ((corner s).2 + 1) = 0 →
      faceWeight r' ((corner s).2 + 2) = b →
      Quot.mk (VertexGlued T.side m) ((corner (s + 1)).1, r) = Quot.mk _ ((corner s).1, r') :=
    fun r r' r₀ r₁ r₂ r₀' r₁' r₂' => Quot.sound ⟨(corner (s + 1)).2, (corner s).2 + 2, hm.1.symm,
      hm.2.symm, r₂, by rw [e.1]; exact r₁', r₂'.trans r₁.symm, by
        rw [e.2]
        exact r₀'.trans r₀.symm⟩
  have valid : ∀ (r : TriangleVertex m) (k : Fin 3) (c d : ℕ), faceWeight r k = a →
      faceWeight r (k + 1) = c → faceWeight r (k + 2) = d → a + c + d = m ∧ a < m ∧ c < m ∧ d < m :=
    fun r k c d ha hc hd => by
      refine ⟨?_, ha ▸ faceWeight_lt r k, hc ▸ faceWeight_lt r _, hd ▸ faceWeight_lt r _⟩
      rw [← ha, ← hc, ← hd]
      exact sum_faceWeight r k
  constructor
  · rintro ⟨r, r₀, r₁, r₂, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := valid r _ b 0 r₀ r₁ r₂
    have hv : a + 0 + b = m ∧ a < m ∧ 0 < m ∧ b < m := ⟨by omega, h₂, h₄, h₃⟩
    obtain ⟨w₀, w₁, w₂⟩ := faceWeight_cornerVertex (corner s).2 hv
    exact ⟨_, w₀, w₁, w₂, (glue r _ r₀ r₁ r₂ w₀ w₁ w₂).symm⟩
  · rintro ⟨r, r₀, r₁, r₂, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := valid r _ 0 b r₀ r₁ r₂
    have hv : a + b + 0 = m ∧ a < m ∧ b < m ∧ 0 < m := ⟨by omega, h₂, h₄, h₃⟩
    obtain ⟨w₀, w₁, w₂⟩ := faceWeight_cornerVertex (corner (s + 1)).2 hv
    exact ⟨_, w₀, w₁, w₂, glue _ r w₀ w₁ w₂ r₀ r₁ r₂⟩

/-- **The points seen from two corners.** Their weights at the puncture are equal, and they are
the same corner with the same weights, or they are on a side of both corners. -/
theorem eq_of_isAtCorner {x : Quot (VertexGlued T.side m)} {s t a b c a' b' c' : ℕ}
    (h : IsAtCorner x (corner s) a b c) (h' : IsAtCorner x (corner t) a' b' c') :
    a = a' ∧ ((corner s = corner t ∧ b = b' ∧ c = c') ∨ (c = 0 ∧ b' = 0) ∨ (b = 0 ∧ c' = 0) ∨
      (a = 0 ∧ T.IsMate ((corner s).1, (corner s).2 + 1) ((corner t).1, (corner t).2 + 1))) := by
  obtain ⟨r, r₀, r₁, r₂, hr⟩ := h
  obtain ⟨r', r₀', r₁', r₂', hr'⟩ := h'
  rcases (mk_eq_mk_iff T).1 (hr.trans hr'.symm) with e | hg
  · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
    have hc := hfan.corner_eq_of_face_eq e₁
    rw [hc] at r₀ r₁ r₂
    exact ⟨r₀.symm.trans r₀', Or.inl ⟨hc, r₁.symm.trans r₁', r₂.symm.trans r₂'⟩⟩
  obtain ⟨k', l, hne, hs, hk, hl, e₁, e₂⟩ := hg
  simp only at hne hs hk hl e₁ e₂
  have hmate : T.IsMate ((corner s).1, k') ((corner t).1, l) := ⟨hne, hs⟩
  -- a side at the puncture is glued to one at the puncture
  have spoke : ∀ (u v : ℕ) (l : Fin 3), (corner u).2 + 1 ≠ (corner u).2 ∧
      (T.IsMate (corner v) ((corner u).1, l) → l = (corner u).2 + 2) ∧
      (T.IsMate ((corner v).1, (corner v).2 + 2) ((corner u).1, l) → l = (corner u).2) := by
    intro u v l
    refine ⟨by generalize (corner u).2 = k; fin_cases k <;> simp, fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((hfan.mate_pred v).unique hm)
      rw [hfan.corner_eq_of_face_eq e₁] at e₂
      exact e₂.symm
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((hfan.mate v).unique hm)
      rw [hfan.corner_eq_of_face_eq e₁] at e₂
      exact e₂.symm
  generalize hks : (corner s).2 = k at r₀ r₁ r₂
  generalize hkt : (corner t).2 = k₁ at r₀' r₁' r₂'
  have f : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 :=
    fun j => by fin_cases j <;> simp
  rcases (by fin_cases k' <;> fin_cases k <;> simp : k' = k ∨ k' = k + 1 ∨ k' = k + 2) with
    rfl | rfl | rfl
  · have hcs : corner s = ((corner s).1, k') := Prod.ext rfl hks
    obtain rfl : l = k₁ + 2 := hkt ▸ (spoke t s l).2.1 (by rwa [hcs])
    rw [(f k₁).2.2.2] at hl
    rw [(f k₁).2.2.1] at e₂
    exact ⟨(r₀.symm.trans e₂.symm).trans r₀', Or.inr (Or.inl ⟨r₂.symm.trans hk,
      r₁'.symm.trans hl⟩)⟩
  · obtain rfl : l = k₁ + 1 := by
      rcases (by fin_cases l <;> fin_cases k₁ <;> simp : l = k₁ ∨ l = k₁ + 1 ∨ l = k₁ + 2) with
        rfl | h | rfl
      · have hct : corner t = ((corner t).1, l) := Prod.ext rfl hkt
        have := hks ▸ (spoke s t (k + 1)).2.1 (by rw [hct]; exact hmate.symm)
        exact absurd this (by fin_cases k <;> simp)
      · exact h
      · have := hks ▸ (spoke s t (k + 1)).2.2 (by rw [hkt]; exact hmate.symm)
        exact absurd this (by fin_cases k <;> simp)
    rw [(f k).2.1] at hk
    rw [(f k₁).2.1] at hl
    refine ⟨(r₀.symm.trans hk).trans (hl.symm.trans r₀'), Or.inr (Or.inr (Or.inr
      ⟨r₀.symm.trans hk, ?_⟩))⟩
    exact hmate
  · obtain rfl : l = k₁ := hkt ▸ (spoke t s l).2.2 (by rwa [hks])
    rw [(f k).2.2.2] at hk
    rw [(f k).2.2.1] at e₁
    exact ⟨(r₀.symm.trans e₁.symm).trans r₀', Or.inr (Or.inr (Or.inl ⟨r₁.symm.trans hk,
      r₂'.symm.trans hl⟩))⟩

variable (hi : 0 < i) (him : i < m)

/-- The `u`-th vertex of the cycle of level `i`: `m - i` of them in each face. -/
def levelVertex (u : ℕ) : InnerVertex T.side m :=
  have h : i + (m - i - u % (m - i)) + u % (m - i) = m ∧ i < m ∧ m - i - u % (m - i) < m ∧
      u % (m - i) < m := by
    have := Nat.mod_lt u (show 0 < m - i by omega)
    omega
  ⟨Quot.mk _ ((corner (u / (m - i))).1, cornerVertex (corner (u / (m - i))).2 h),
    fun a ha k hk => by
    rcases (mk_eq_mk_iff T).1 ha.symm with rfl | ⟨k', l, hne, hs, hk', hl, -, -⟩
    · obtain ⟨w₀, w₁, -⟩ := faceWeight_cornerVertex (corner (u / (m - i))).2 h
      have hmod := Nat.mod_lt u (show 0 < m - i by omega)
      have key : k = (corner (u / (m - i))).2 := by
        simp only at hk
        generalize (corner (u / (m - i))).2 = k₀ at w₀ w₁ hk
        rcases (by fin_cases k <;> fin_cases k₀ <;> simp :
          k = k₀ ∨ k = k₀ + 1 ∨ k = k₀ + 2) with h | rfl | rfl
        · exact h
        · rw [show k₀ + 1 + 2 = k₀ by fin_cases k₀ <;> simp] at hk
          omega
        · rw [show k₀ + 2 + 2 = k₀ + 1 by fin_cases k₀ <;> simp] at hk
          omega
      have hm := hfan.mate_pred (u / (m - i))
      exact ⟨_, fun h => hm.1 (by rw [h, key]), hm.2.symm.trans (by rw [key])⟩
    · obtain rfl : k = l := add_right_cancel (eq_of_faceWeight_eq_zero hk hl)
      exact ⟨(_, k'), hne, hs⟩⟩

/-- The cycle in its faces. -/
theorem isAtCorner_iff_eq_levelVertex (x : Quot (VertexGlued T.side m)) (u : ℕ) :
    IsAtCorner x (corner (u / (m - i))) i (m - i - u % (m - i)) (u % (m - i)) ↔
      x = (hfan.levelVertex hi him u).1 :=
  isAtCorner_iff _ _

/-- The cycle in its faces, by the next vertex. -/
theorem isAtCorner_iff_eq_levelVertex_succ (x : Quot (VertexGlued T.side m)) (u : ℕ) :
    IsAtCorner x (corner (u / (m - i))) i (m - i - (u % (m - i) + 1)) (u % (m - i) + 1) ↔
      x = (hfan.levelVertex hi him (u + 1)).1 := by
  rw [← hfan.isAtCorner_iff_eq_levelVertex hi him]
  have hn : 0 < m - i := by omega
  have hmod := Nat.mod_lt u hn
  have hdiv := Nat.div_add_mod u (m - i)
  rcases (show u % (m - i) + 1 < m - i ∨ u % (m - i) + 1 = m - i by omega) with h | h
  · rw [((Nat.div_mod_unique hn).2 ⟨show u % (m - i) + 1 + (m - i) * (u / (m - i)) = u + 1 by
      omega, h⟩).1, ((Nat.div_mod_unique hn).2 ⟨show u % (m - i) + 1 + (m - i) * (u / (m - i)) =
      u + 1 by omega, h⟩).2]
  · have e := (Nat.div_mod_unique hn).2 ⟨show 0 + (m - i) * (u / (m - i) + 1) = u + 1 by
      rw [Nat.mul_add]; omega, hn⟩
    rw [e.1, e.2, Nat.sub_zero, h, Nat.sub_self, hfan.isAtCorner_succ_iff]

/-- The cycle repeats after a turn round the puncture. -/
theorem periodic_levelVertex : Function.Periodic (hfan.levelVertex hi him) (N * (m - i)) :=
  fun u => by
    refine Subtype.ext ((hfan.isAtCorner_iff_eq_levelVertex hi him _ u).1 ?_)
    have h := (hfan.isAtCorner_iff_eq_levelVertex hi him _ (u + N * (m - i))).2 rfl
    rwa [Nat.add_mul_div_right _ _ (show 0 < m - i by omega), Nat.add_mul_mod_self_right,
      hfan.periodic] at h

open Classical in
omit hfan in
/-- The number of the two small triangles on the arrow from the `u`-th vertex of the cycle of
level `i` to the next one whose apex is `x`. -/
def apexCount (corner : ℕ → F × Fin 3) (i : ℕ) (x : Quot (VertexGlued T.side m))
    (u : ℕ) : ℤ :=
  (if IsAtCorner x (corner (u / (m - i))) (i + 1) (m - i - 1 - u % (m - i)) (u % (m - i))
    then 1 else 0) +
  if IsAtCorner x (corner (u / (m - i))) (i - 1) (m - i - u % (m - i)) (u % (m - i) + 1)
    then 1 else 0

omit hfan in
/-- The counts are nonnegative. -/
theorem apexCount_nonneg (x : Quot (VertexGlued T.side m)) (u : ℕ) :
    0 ≤ apexCount corner i x u := by
  unfold apexCount
  split_ifs <;> simp

/-- The counts have the period of the run. -/
theorem periodic_apexCount (x : Quot (VertexGlued T.side m)) (him : i < m) :
    Function.Periodic (apexCount corner i x) (N * (m - i)) := fun u => by
  rw [apexCount, apexCount, Nat.add_mul_div_right _ _ (show 0 < m - i by omega),
    Nat.add_mul_mod_self_right, hfan.periodic (u / (m - i))]

open Classical in
/-- **The arrows at the cycle**: one to the next vertex, one from the last, and those of the
small triangles on the arrows of the cycle. -/
theorem exchange_levelVertex [Fintype F] (x : Quot (VertexGlued T.side m)) (u : ℕ) :
    vertexExchange T.side m (hfan.levelVertex hi him (u + 1)).1 x =
      (if x = (hfan.levelVertex hi him (u + 2)).1 then 1 else 0) -
        (if x = (hfan.levelVertex hi him u).1 then 1 else 0) +
        (apexCount corner i x u - apexCount corner i x (u + 1)) := by
  have hn : 0 < m - i := by omega
  set s := u / (m - i) with hs
  have hmod := Nat.mod_lt u hn
  have hdiv := Nat.div_add_mod u (m - i)
  rw [← hs] at hdiv
  set Φ : F × TriangleVertex m → ℤ := fun a => ∑ r : TriangleVertex m,
    if Quot.mk _ (a.1, r) = x then
      Surface.triangleExchange a.2.toSmallVertex r.toSmallVertex else 0
  have hrow : vertexExchange T.side m (hfan.levelVertex hi him (u + 1)).1 x =
      ∑ a, if Quot.mk _ a = (hfan.levelVertex hi him (u + 1)).1 then Φ a else 0 := by
    rw [vertexExchange_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => sum_congr rfl fun p _ => ?_
    by_cases h : Quot.mk _ (f, p) = (hfan.levelVertex hi him (u + 1)).1 <;>
      simp [h, Φ, innerArrows]
  rw [hrow]
  rcases (show u % (m - i) + 1 < (m - i) ∨ u % (m - i) + 1 = (m - i) by omega) with h | h
  · have e := (Nat.div_mod_unique hn).2 ⟨show u % (m - i) + 1 + (m - i) * s = u + 1 by omega, h⟩
    obtain ⟨p, p₀, p₁, p₂, hp⟩ :=
      (hfan.isAtCorner_iff_eq_levelVertex_succ hi him _ u).2 rfl
    rw [sum_eq_single ((corner s).1, p) (fun a _ ha => if_neg fun he => ?_) (by simp), if_pos hp]
    swap
    · rcases (mk_eq_mk_iff T).1 (hp.trans he.symm) with rfl | ⟨k, l, -, -, hk, -, -, -⟩
      · exact ha rfl
      · have hk : faceWeight p (k + 2) = 0 := hk
        generalize (corner s).2 = k₀ at p₀ p₁ p₂
        rcases (by fin_cases k <;> fin_cases k₀ <;> simp :
          k + 2 = k₀ ∨ k + 2 = k₀ + 1 ∨ k + 2 = k₀ + 2) with e | e | e <;> rw [e] at hk <;> omega
    simp only [Φ, sum_triangleExchange x (corner s) p₀ p₁ p₂]
    have k₁ := (hfan.isAtCorner_iff_eq_levelVertex_succ hi him x (u + 1)).symm
    have k₀ := (hfan.isAtCorner_iff_eq_levelVertex hi him x u).symm
    rw [e.1, e.2] at k₁
    rw [← hs] at k₀
    rw [if_congr k₀ rfl rfl, show u + 2 = u + 1 + 1 from rfl, if_congr k₁ rfl rfl]
    simp only [apexCount, e.1, e.2, ← hs, ne_eq, Nat.add_sub_cancel,
      show m - i - (u % (m - i) + 1 + 1) = m - i - (u % (m - i) + 1) - 1 by omega,
      show m - i - 1 - (u % (m - i) + 1) = m - i - (u % (m - i) + 1) - 1 by omega,
      show m - i - 1 - u % (m - i) = m - i - (u % (m - i) + 1) by omega,
      show m - i - (u % (m - i) + 1) + 1 = m - i - u % (m - i) by omega,
      show ¬u % (m - i) + 1 = 0 by omega, show ¬m - i - (u % (m - i) + 1) = 0 by omega,
      show ¬i = 0 by omega, not_false_eq_true, true_and]
    ring
  · have e := (Nat.div_mod_unique hn).2 ⟨show 0 + (m - i) * (s + 1) = u + 1 by
      rw [Nat.mul_add]; omega, hn⟩
    obtain ⟨p, p₀, p₁, p₂, hp⟩ := (hfan.isAtCorner_iff_eq_levelVertex hi him _ (u + 1)).2 rfl
    obtain ⟨p', p₀', p₁', p₂', hp'⟩ :=
      (hfan.isAtCorner_iff_eq_levelVertex_succ hi him _ u).2 rfl
    rw [e.1] at p₀ p₁ p₂ hp
    rw [e.2, Nat.sub_zero] at p₁
    rw [e.2] at p₂
    rw [h, Nat.sub_self] at p₁'
    rw [h] at p₂'
    rw [← hs] at p₀' p₁' p₂' hp'
    have hne : ((corner (s + 1)).1, p) ≠ ((corner s).1, p') := fun he =>
      hfan.face_succ_ne s (Prod.ext_iff.1 he).1
    rw [Fintype.sum_eq_add _ _ hne fun a ha => if_neg fun he => ?_, if_pos hp, if_pos hp']
    swap
    · rcases (mk_eq_mk_iff T).1 (hp.trans he.symm) with rfl | hg
      · exact ha.1 rfl
      · rcases (mk_eq_mk_iff T).1 (hp.trans hp'.symm) with h' | hg'
        exacts [hne h', ha.2 (eq_of_vertexGlued hg hg')]
    have k₁ := (hfan.isAtCorner_iff_eq_levelVertex_succ hi him x (u + 1)).symm
    have k₀ := (hfan.isAtCorner_iff_eq_levelVertex hi him x u).symm
    have k₂ := hfan.isAtCorner_succ_iff x s (i + 1) (m - i - 1)
    rw [e.1, e.2] at k₁
    rw [← hs] at k₀
    rw [if_congr k₀ rfl rfl, show u + 2 = u + 1 + 1 from rfl, if_congr k₁ rfl rfl]
    simp only [Φ, sum_triangleExchange x (corner (s + 1)) p₀ p₁ p₂,
      sum_triangleExchange x (corner s) p₀' p₁' p₂']
    simp only [apexCount, e.1, e.2, ← hs, k₂, ne_eq, Nat.sub_self, Nat.sub_zero,
      zero_add, show u % (m - i) = m - i - 1 by omega,
      show m - i - (m - i - 1) = 1 by omega, show m - i - 1 + 1 = m - i by omega,
      show ¬m - i = 0 by omega, show ¬i = 0 by omega, not_false_eq_true, not_true_eq_false,
      true_and, false_and, and_false, if_false]
    ring

/-- The cycle as a function on one turn is injective. -/
theorem injOn_levelVertex :
    Set.InjOn (hfan.levelVertex hi him) (Set.Iio (N * (m - i))) := by
  intro u hu w hw h
  have hn : 0 < m - i := by omega
  have h₁ := (hfan.isAtCorner_iff_eq_levelVertex hi him _ u).2 rfl
  have h₂ := (hfan.isAtCorner_iff_eq_levelVertex hi him _ w).2 (congrArg Subtype.val h)
  have := Nat.mod_lt u hn
  have := Nat.mod_lt w hn
  obtain ⟨-, ⟨e, -, ec⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩⟩ := hfan.eq_of_isAtCorner h₁ h₂ <;>
    try omega
  have hlt : ∀ z, z < N * (m - i) → z / (m - i) < N := fun z hz => by
    rw [Nat.div_lt_iff_lt_mul hn]
    exact hz
  have := hfan.mod_eq_of_face_eq (congrArg Prod.fst e)
  rw [Nat.mod_eq_of_lt (hlt u hu), Nat.mod_eq_of_lt (hlt w hw)] at this
  rw [← Nat.div_add_mod u (m - i), ← Nat.div_add_mod w (m - i), this, ec]

/-- The vertices of the cycle are apexes of no triangle on its arrows. -/
theorem apexCount_levelVertex (u w : ℕ) :
    apexCount corner i (hfan.levelVertex hi him u).1 w = 0 := by
  have h₁ := (hfan.isAtCorner_iff_eq_levelVertex hi him _ u).2 rfl
  rw [apexCount, if_neg fun h₂ => ?_, if_neg fun h₂ => ?_, add_zero]
  · have := (hfan.eq_of_isAtCorner h₁ h₂).1
    omega
  · have := (hfan.eq_of_isAtCorner h₁ h₂).1
    omega

/-- The cycle, read modulo a turn. -/
theorem levelVertex_mod (u : ℕ) :
    hfan.levelVertex hi him (u % (N * (m - i))) = hfan.levelVertex hi him u :=
  (hfan.periodic_levelVertex hi him).map_mod_nat u

open Classical in
/-- The arrows at a vertex of the cycle, counted over one turn. -/
theorem exchange_levelVertex' [Fintype F] (x : Quot (VertexGlued T.side m)) (u : ℕ) :
    vertexExchange T.side m (hfan.levelVertex hi him u).1 x =
      (if x = (hfan.levelVertex hi him (u + 1)).1 then 1 else 0) -
        (if x = (hfan.levelVertex hi him (u + N * (m - i) - 1)).1 then 1 else 0) +
        (apexCount corner i x (u + N * (m - i) - 1) - apexCount corner i x u) := by
  have hpos : 0 < N * (m - i) := Nat.mul_pos (by have := hfan.two_le; omega) (by omega)
  have h := hfan.exchange_levelVertex hi him x (u + N * (m - i) - 1)
  rwa [show u + N * (m - i) - 1 + 1 = u + N * (m - i) by omega,
    show u + N * (m - i) - 1 + 2 = u + 1 + N * (m - i) by omega,
    hfan.periodic_levelVertex hi him u, hfan.periodic_levelVertex hi him (u + 1),
    hfan.periodic_apexCount x him u] at h

open Classical in
/-- The arrows between two vertices of the cycle. -/
theorem exchange_levelVertex_levelVertex [Fintype F] {u w : ℕ} (hu : u < N * (m - i))
    (hw : w < N * (m - i)) :
    vertexExchange T.side m (hfan.levelVertex hi him u).1 (hfan.levelVertex hi him w).1 =
      cycleArrows (N * (m - i)) u w := by
  have hinj := hfan.injOn_levelVertex hi him
  have hval : ∀ a b : InnerVertex T.side m, a.1 = b.1 ↔ a = b := fun _ _ => Subtype.ext_iff.symm
  rw [hfan.exchange_levelVertex' hi him, apexCount_levelVertex, apexCount_levelVertex, sub_zero,
    add_zero, cycleArrows]
  congr 1
  · refine if_congr ((hval _ _).trans ?_) rfl rfl
    rw [← hfan.levelVertex_mod hi him (u + 1),
      hinj.eq_iff hw (Nat.mod_lt _ (by omega : 0 < N * (m - i)))]
    unfold cycleNext
    split_ifs with h
    · rw [h, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  · refine if_congr ((hval _ _).trans ?_) rfl rfl
    rw [← hfan.levelVertex_mod hi him (u + N * (m - i) - 1),
      hinj.eq_iff hw (Nat.mod_lt _ (by omega : 0 < N * (m - i))), eq_comm,
      mod_pred_eq_iff hu hw]

/-- **The level is a mutation cycle** in the matrix on all vertices. -/
theorem isMutationCycle [Fintype F] :
    IsMutationCycle (vertexExchange T.side m) (fun u => (hfan.levelVertex hi him u).1)
      (N * (m - i)) := by
  refine ⟨fun a b => ?_, Subtype.val_injective.comp_injOn (hfan.injOn_levelVertex hi him),
    fun u hu w hw => hfan.exchange_levelVertex_levelVertex hi him hu hw, fun x hx => ?_⟩
  · classical
    rw [vertexExchange_apply, vertexExchange_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [apply_ite Neg.neg, neg_zero]
    refine if_congr and_comm ?_ rfl
    simp [innerArrows, Surface.triangleExchange]
  · classical
    have hoff : ∀ u, x ≠ (hfan.levelVertex hi him u).1 := fun u => by
      rw [← hfan.levelVertex_mod hi him u]
      exact hx _ (Nat.mod_lt _ (Nat.mul_pos (by have := hfan.two_le; omega) (by omega)))
    simp only [hfan.exchange_levelVertex' hi him, if_neg (hoff _), sub_self, zero_add]
    refine (sum_congr rfl fun u _ => ?_).trans
      ((sum_range_sub' (fun u => apexCount corner i x (u + N * (m - i) - 1)) _).trans ?_)
    · have hpos : 0 < N * (m - i) := Nat.mul_pos (by have := hfan.two_le; omega) (by omega)
      rw [show u + 1 + N * (m - i) - 1 = u + N * (m - i) by omega, hfan.periodic_apexCount x him u]
    · have hpos : 0 < N * (m - i) := Nat.mul_pos (by have := hfan.two_le; omega) (by omega)
      have hper := hfan.periodic_apexCount x him (0 + N * (m - i) - 1)
      rw [show 0 + N * (m - i) - 1 + N * (m - i) = N * (m - i) + N * (m - i) - 1 by omega] at hper
      rw [hper, sub_self]

/-- The potential of a vertex of the cycle. -/
theorem isCycleWeight_levelVertex [Fintype F] {k : ℕ} (hk : k < N * (m - i)) :
    IsCycleWeight (mTriangulationExchange T m) (hfan.levelVertex hi him) (N * (m - i))
      (hfan.levelVertex hi him k) (cycleWeight (N * (m - i)) k) := by
  refine ⟨fun u hu => ?_, Or.inl ⟨k, hk, rfl, fun _ _ => rfl⟩⟩
  rw [mTriangulationExchange_eq_submatrix, Matrix.submatrix_apply,
    hfan.exchange_levelVertex_levelVertex hi him hu hk]
  generalize N * (m - i) = L at hu hk
  simp only [cycleArrows, cycleWeight, cycleNext]
  by_cases h₁ : u + 1 = L <;> by_cases h₂ : k + 1 = L <;>
    simp only [h₁, h₂, if_true, if_false] <;> split_ifs <;> first | omega | contradiction

include hi him in
/-- Away from the exception, no vertex is an apex at every arrow. -/
theorem exists_apexCount_eq_zero (x : Quot (VertexGlued T.side m))
    (hexc : ¬(m = 2 ∧ N = 2 ∧
      T.IsMate ((corner 0).1, (corner 0).2 + 1) ((corner 1).1, (corner 1).2 + 1))) :
    ∃ u < N * (m - i), apexCount corner i x u = 0 := by
  by_contra! hall
  have hn : 0 < m - i := by omega
  have hN := hfan.two_le
  have hlt : ∀ {u}, u < N * (m - i) → u / (m - i) < N := fun {u} hu =>
    (Nat.div_lt_iff_lt_mul hn).2 hu
  have key : ∀ u < N * (m - i), ∃ r : TriangleVertex m,
      Quot.mk _ ((corner (u / (m - i))).1, r) = x ∧
      ((faceWeight r (corner (u / (m - i))).2 = i + 1 ∧
          faceWeight r ((corner (u / (m - i))).2 + 2) = u % (m - i)) ∨
        (faceWeight r (corner (u / (m - i))).2 = i - 1 ∧
          faceWeight r ((corner (u / (m - i))).2 + 2) = u % (m - i) + 1)) := by
    intro u hu
    by_cases h₁ : IsAtCorner x (corner (u / (m - i))) (i + 1) (m - i - 1 - u % (m - i))
        (u % (m - i))
    · obtain ⟨r, r₀, -, r₂, hr⟩ := h₁
      exact ⟨r, hr, Or.inl ⟨r₀, r₂⟩⟩
    by_cases h₂ : IsAtCorner x (corner (u / (m - i))) (i - 1) (m - i - u % (m - i))
        (u % (m - i) + 1)
    · obtain ⟨r, r₀, -, r₂, hr⟩ := h₂
      exact ⟨r, hr, Or.inr ⟨r₀, r₂⟩⟩
    exact absurd (by rw [apexCount, if_neg h₁, if_neg h₂, add_zero]) (hall u hu)
  choose r hr hrw using key
  have hne : ∀ u (hu : u < N * (m - i)) w (hw : w < N * (m - i)), u ≠ w →
      ((corner (u / (m - i))).1, r u hu) ≠ ((corner (w / (m - i))).1, r w hw) := by
    intro u hu w hw huw he
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 he
    have hsw := hfan.mod_eq_of_face_eq e₁
    rw [Nat.mod_eq_of_lt (hlt hu), Nat.mod_eq_of_lt (hlt hw)] at hsw
    refine huw ?_
    rw [← Nat.div_add_mod u (m - i), ← Nat.div_add_mod w (m - i), hsw]
    have hu' := hrw u hu
    have hw' := hrw w hw
    rw [hsw, show r u hu = r w hw from e₂] at hu'
    omega
  rcases (Nat.lt_or_ge 2 (N * (m - i))) with h3 | h2
  · have l0 : 0 < N * (m - i) := lt_trans (by decide) h3
    have l1 : 1 < N * (m - i) := lt_trans (by decide) h3
    have g : ∀ u (hu : u < N * (m - i)), u ≠ 0 →
        VertexGlued T.side m ((corner (0 / (m - i))).1, r 0 l0)
          ((corner (u / (m - i))).1, r u hu) := fun u hu h0 =>
      ((mk_eq_mk_iff T).1 ((hr 0 l0).trans (hr u hu).symm)).resolve_left
        (hne 0 l0 u hu h0.symm)
    exact hne 1 l1 2 h3 (by decide)
      (eq_of_vertexGlued (g 1 l1 one_ne_zero) (g 2 h3 two_ne_zero))
  · obtain ⟨rfl, hmi⟩ : N = 2 ∧ m - i = 1 := by
      constructor <;> nlinarith
    have h0 := hrw 0 (by omega)
    have h1 := hrw 1 (by omega)
    have s0 := sum_faceWeight (r 0 (by omega)) (corner (0 / (m - i))).2
    have s1 := sum_faceWeight (r 1 (by omega)) (corner (1 / (m - i))).2
    have f0 := faceWeight_lt (r 0 (by omega)) (corner (0 / (m - i))).2
    have f1 := faceWeight_lt (r 1 (by omega)) (corner (1 / (m - i))).2
    simp only [hmi, Nat.div_one, Nat.mod_one] at h0 h1 s0 s1 f0 f1
    have a0 : IsAtCorner x (corner 0) (i - 1) 1 1 := by
      refine ⟨r 0 (by omega), by omega, by omega, by omega, ?_⟩
      have := hr 0 (by omega)
      simpa only [hmi, Nat.div_one] using this
    have a1 : IsAtCorner x (corner 1) (i - 1) 1 1 := by
      refine ⟨r 1 (by omega), by omega, by omega, by omega, ?_⟩
      have := hr 1 (by omega)
      simpa only [hmi, Nat.div_one] using this
    obtain ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, hmate⟩⟩ := hfan.eq_of_isAtCorner a0 a1 <;>
      try omega
    · exact absurd (hfan.mod_eq_of_face_eq (congrArg Prod.fst e)) (by simp)
    · exact hexc ⟨by omega, rfl, hmate⟩

/-- **The potential of a vertex off the cycle** at a point of it: the number of times it is an
apex on the arrow before that point. -/
theorem isCycleWeight [Fintype F] {x : InnerVertex T.side m}
    (hx : ∀ u, x ≠ hfan.levelVertex hi him u)
    (hexc : ¬(m = 2 ∧ N = 2 ∧
      T.IsMate ((corner 0).1, (corner 0).2 + 1) ((corner 1).1, (corner 1).2 + 1))) :
    IsCycleWeight (mTriangulationExchange T m) (hfan.levelVertex hi him) (N * (m - i)) x
      fun u => apexCount corner i x.1 (u + N * (m - i) - 1) := by
  classical
  have hper := hfan.periodic_apexCount (i := i) x.1 him
  refine ⟨fun u hu => ?_, Or.inr ⟨fun u _ => hx u, fun _ _ => apexCount_nonneg x.1 _, ?_⟩⟩
  · rw [mTriangulationExchange_eq_submatrix, Matrix.submatrix_apply,
      hfan.exchange_levelVertex' hi him, if_neg (mt Subtype.ext (hx _)),
      if_neg (mt Subtype.ext (hx _)), sub_self, zero_add]
    congr 1
    dsimp only
    unfold cycleNext
    split_ifs with h
    · rw [← hper.map_mod_nat u, ← hper.map_mod_nat (0 + _ - 1), Nat.mod_eq_of_lt hu,
        Nat.mod_eq_of_lt (by omega), show 0 + N * (m - i) - 1 = u by omega]
    · rw [show u + 1 + N * (m - i) - 1 = u + N * (m - i) by omega, hper u]
  · obtain ⟨u, hu, h0⟩ := hfan.exists_apexCount_eq_zero hi him x.1 hexc
    refine ⟨(u + 1) % (N * (m - i)), Nat.mod_lt _ (by omega), ?_⟩
    show apexCount corner i x.1 ((u + 1) % (N * (m - i)) + N * (m - i) - 1) = 0
    rcases (show u + 1 < N * (m - i) ∨ u + 1 = N * (m - i) by omega) with h | h
    · rw [Nat.mod_eq_of_lt h, show u + 1 + N * (m - i) - 1 = u + N * (m - i) by omega, hper u, h0]
    · rw [h, Nat.mod_self, show 0 + N * (m - i) - 1 = u by omega, h0]

end IsPunctureFan

end GarsideBaxter.DonaldsonThomas
