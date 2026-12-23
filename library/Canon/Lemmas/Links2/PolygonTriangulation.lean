/-
Triangulations of a polygon: the third vertices of an edge and the quadrilateral around a diagonal.
-/
import Canon.Skein.Cluster.FockGoncharov.Polygon

/-!
# The quadrilateral around a diagonal of a triangulated polygon

The vertices of the polygon are `0, …, n + 2`. Two vertices `a < b` are *joined* in a triangulation
when they are the ends of a side or of one of its diagonals. Every joined pair with a vertex between
`a` and `b` is a side of a triangle with its third vertex there, and every diagonal is a side of a
second triangle on the other side. So every diagonal is one of the two diagonals of a quadrilateral
whose sides are joined pairs, and it can be exchanged for the other one.
-/

namespace Published2.PolygonFlip

variable {n : ℕ} {T : PolygonTriangulation n}

/-- `a < b` are the ends of a side of the polygon or of a diagonal of `T`. -/
def Joined (T : PolygonTriangulation n) (a b : ℕ) : Prop :=
  a < b ∧ b < n + 3 ∧
    (b = a + 1 ∨ a = 0 ∧ b = n + 2 ∨ ∃ e ∈ T.diagonals, e.1.1.val = a ∧ e.1.2.val = b)

theorem crosses_iff (d e : PolygonDiagonal n) : d.Crosses e ↔
    d.1.1.val < e.1.1.val ∧ e.1.1.val < d.1.2.val ∧ d.1.2.val < e.1.2.val ∨
      e.1.1.val < d.1.1.val ∧ d.1.1.val < e.1.2.val ∧ e.1.2.val < d.1.2.val :=
  Iff.rfl

theorem diag_ext {d e : PolygonDiagonal n} (h₁ : d.1.1.val = e.1.1.val)
    (h₂ : d.1.2.val = e.1.2.val) : d = e :=
  Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

/-- A diagonal that crosses no diagonal of `T` but perhaps `d` crosses no edge but perhaps `d`. -/
theorem Joined.not_crosses {d e : PolygonDiagonal n}
    (he : ∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f) {a b : ℕ} (h : Joined T a b)
    (hd : a ≠ d.1.1.val ∨ b ≠ d.1.2.val) :
    ¬(e.1.1.val < a ∧ a < e.1.2.val ∧ e.1.2.val < b) ∧
      ¬(a < e.1.1.val ∧ e.1.1.val < b ∧ b < e.1.2.val) := by
  obtain ⟨hab, hb, h | h | ⟨f, hf, rfl, rfl⟩⟩ := h
  · omega
  · have := e.1.2.isLt
    omega
  · have hfd : f ≠ d := by rintro rfl; omega
    have := he f hf hfd
    rw [crosses_iff] at this
    omega

theorem Joined.noncrossing {a b c d : ℕ} (hac : Joined T a c) (hbd : Joined T b d) (hab : a < b)
    (hbc : b < c) (hcd : c < d) : False := by
  obtain ⟨h₁, h₂, h | h | ⟨e, he, rfl, rfl⟩⟩ := hac
  · omega
  · have := hbd.2.1; omega
  · obtain ⟨h₁, h₂, h | h | ⟨f, hf, rfl, rfl⟩⟩ := hbd
    · omega
    · omega
    · exact T.noncrossing e he f hf (.inl ⟨hab, hbc, hcd⟩)

/-- Two vertices joined by no diagonal of `T` and by no side are separated by one of `T`. -/
theorem exists_crosses {a b : ℕ} (hab : a + 1 < b) (hb : b < n + 3) (h0 : a = 0 → b < n + 2)
    (h : ¬Joined T a b) : ∃ x y, Joined T x y ∧ (a < x ∧ x < b ∧ b < y ∨ x < a ∧ a < y ∧ y < b) := by
  by_contra! H
  refine h ⟨by omega, hb, .inr (.inr ⟨⟨(⟨a, by omega⟩, ⟨b, hb⟩), hab, h0⟩, ?_, rfl, rfl⟩)⟩
  refine T.maximal _ fun e he hce => ?_
  have := H e.1.1.val e.1.2.val ⟨by have := e.2.1; omega, e.1.2.isLt, .inr (.inr ⟨e, he, rfl, rfl⟩)⟩
  rw [crosses_iff] at hce
  dsimp only at hce
  omega

/-- The third vertex of the triangle on the edge `ac` between `a` and `c`. -/
theorem Joined.exists_between {a c : ℕ} (h : Joined T a c) (hac : a + 1 < c) :
    ∃ b, a < b ∧ b < c ∧ Joined T a b ∧ Joined T b c := by
  classical
  obtain ⟨b, hb, hmax⟩ := ((Finset.Ioo a c).filter fun k => Joined T a k).exists_max_image id
    ⟨a + 1, by
      have := h.2.1
      exact Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, hac⟩, by omega, by omega, .inl rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo, id] at hb hmax
  obtain ⟨⟨hab, hbc⟩, hj⟩ := hb
  refine ⟨b, hab, hbc, hj, ?_⟩
  by_contra hn
  have hc := h.2.1
  obtain rfl | hlt := (Nat.succ_le_of_lt hbc).eq_or_lt
  · exact hn ⟨by omega, by omega, .inl rfl⟩
  obtain ⟨x, y, hxy, h' | h'⟩ := exists_crosses hlt hc (by omega) hn
  · exact h.noncrossing hxy (by omega) (by omega) (by omega)
  · obtain hxa | rfl | hxa := lt_trichotomy x a
    · exact hxy.noncrossing h hxa (by omega) (by omega)
    · have := hmax y ⟨⟨by omega, by omega⟩, hxy⟩
      omega
    · exact hj.noncrossing hxy hxa (by omega) (by omega)

/-- The third vertex of the triangle on the edge `ac` outside the interval from `a` to `c`. -/
theorem Joined.exists_outside {a c : ℕ} (h : Joined T a c) (hac : 0 < a ∨ c < n + 2) :
    ∃ b, b < a ∧ Joined T b a ∧ Joined T b c ∨ c < b ∧ Joined T a b ∧ Joined T c b := by
  classical
  have hlt := h.1
  have hc := h.2.1
  obtain ⟨⟨x, y⟩, hb, hmin⟩ := (((Finset.range (n + 3)) ×ˢ (Finset.range (n + 3))).filter fun p =>
      Joined T p.1 p.2 ∧ p.1 ≤ a ∧ c ≤ p.2 ∧ (p.1 < a ∨ c < p.2)).exists_min_image
      (fun p => p.2 - p.1)
    ⟨(0, n + 2), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, ⟨by omega, by omega, .inr (.inl ⟨rfl, rfl⟩)⟩, by omega⟩⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.forall] at hb hmin
  obtain ⟨hr, hxy, hxa, hcy, hne⟩ := hb
  obtain ⟨b, hxb, hby, h₁, h₂⟩ := hxy.exists_between (by omega)
  obtain hba | hab := le_or_gt b a
  · have := hmin b y
    obtain rfl | hba := hba.eq_or_lt
    · obtain rfl | hcy := hcy.eq_or_lt
      · exact ⟨x, .inl ⟨hxb, h₁, hxy⟩⟩
      · have := this ⟨by omega, h₂, by omega⟩
        omega
    · have := this ⟨by omega, h₂, by omega⟩
      omega
  · obtain hcb | hbc := le_or_gt c b
    · have := hmin x b
      obtain rfl | hba := hcb.eq_or_lt
      · obtain rfl | hcy := hxa.eq_or_lt
        · exact ⟨y, .inr ⟨hby, hxy, h₂⟩⟩
        · have := this ⟨by omega, h₁, by omega⟩
          omega
      · have := this ⟨by omega, h₁, by omega⟩
        omega
    · exfalso
      obtain rfl | hxa := hxa.eq_or_lt
      · exact h.noncrossing h₂ hab hbc (by omega)
      · exact h₁.noncrossing h hxa hab hbc

/-- The chord `xy` crosses the chord `uv`. -/
abbrev Cross (x y u v : ℕ) : Prop := x < u ∧ u < y ∧ y < v ∨ u < x ∧ x < v ∧ v < y

/-- The four sides of a quadrilateral of vertices `p < q < r < s` are edges of `T`. -/
structure IsQuadrilateral (T : PolygonTriangulation n) (p q r s : ℕ) : Prop where
  pq : Joined T p q
  qr : Joined T q r
  rs : Joined T r s
  ps : Joined T p s

/-- Every diagonal of `T` is a diagonal of a quadrilateral with sides in `T`. -/
theorem exists_isQuadrilateral {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    ∃ p q r s, IsQuadrilateral T p q r s ∧
      (d.1.1.val = p ∧ d.1.2.val = r ∨ d.1.1.val = q ∧ d.1.2.val = s) := by
  have h₁ := d.2.1
  have h₂ := d.2.2
  have hd : Joined T d.1.1.val d.1.2.val := ⟨by omega, d.1.2.isLt, .inr (.inr ⟨d, hd, rfl, rfl⟩)⟩
  obtain ⟨b, hab, hbc, h₃, h₄⟩ := hd.exists_between h₁
  obtain ⟨q, ⟨hq, h₅, h₆⟩ | ⟨hq, h₅, h₆⟩⟩ := hd.exists_outside (by
    by_contra! h
    have := h₂ (by omega)
    omega)
  · exact ⟨q, _, b, _, ⟨h₅, h₃, h₄, h₆⟩, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨_, b, _, q, ⟨h₃, h₄, h₆, h₅⟩, .inl ⟨rfl, rfl⟩⟩

/-- A chord that crosses no side of a quadrilateral is one of its diagonals if it crosses the other
one. -/
theorem eq_of_cross {p q r s x y : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s) (hxy : x < y)
    (h₁ : ¬Cross x y p q) (h₂ : ¬Cross x y q r) (h₃ : ¬Cross x y r s) (h₄ : ¬Cross x y p s) :
    (Cross x y p r → x = q ∧ y = s) ∧ (Cross x y q s → x = p ∧ y = r) := by
  omega

theorem joined_of_mem {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    Joined T d.1.1.val d.1.2.val :=
  ⟨by have := d.2.1; omega, d.1.2.isLt, .inr (.inr ⟨d, hd, rfl, rfl⟩)⟩

theorem Joined.not_cross {a b c d : ℕ} (h : Joined T a b) (h' : Joined T c d) : ¬Cross a b c d := by
  rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
  exacts [h.noncrossing h' h₁ h₂ h₃, h'.noncrossing h h₁ h₂ h₃]

/-- The other diagonal `o` of the quadrilateral around a diagonal `d` of `T`: the only diagonal
outside `T` that crosses no diagonal of `T` but `d`. -/
theorem exists_other {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) : ∃ o : PolygonDiagonal n,
    o.Crosses d ∧ (∀ f ∈ T.diagonals, f ≠ d → ¬o.Crosses f) ∧
      ∀ e ∉ T.diagonals, (∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f) → e = o := by
  obtain ⟨p, q, r, s, ⟨hpq, hqr, hrs, hps⟩, h⟩ := exists_isQuadrilateral hd
  have h₁ := hpq.1
  have h₂ := hqr.1
  have h₃ := hrs.1
  have h₄ := hps.2.1
  have hf (f) (hf : f ∈ T.diagonals) := eq_of_cross h₁ h₂ h₃ (joined_of_mem hf).1
    ((joined_of_mem hf).not_cross hpq) ((joined_of_mem hf).not_cross hqr)
    ((joined_of_mem hf).not_cross hrs) ((joined_of_mem hf).not_cross hps)
  have he (e) (he : e ∉ T.diagonals) (he' : ∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f) :
      e.Crosses d ∧ (Cross e.1.1 e.1.2 p r → e.1.1.val = q ∧ e.1.2.val = s) ∧
        (Cross e.1.1 e.1.2 q s → e.1.1.val = p ∧ e.1.2.val = r) := by
    refine ⟨?_, ?_⟩
    · by_contra hed
      exact he (T.maximal e fun f hf => if h : f = d then h ▸ hed else he' f hf h)
    · have k₁ := hpq.not_crosses he' (by omega)
      have k₂ := hqr.not_crosses he' (by omega)
      have k₃ := hrs.not_crosses he' (by omega)
      have k₄ := hps.not_crosses he' (by omega)
      exact eq_of_cross h₁ h₂ h₃ (by have := e.2.1; omega) (by omega) (by omega) (by omega)
        (by omega)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · refine ⟨⟨(⟨q, by omega⟩, ⟨s, h₄⟩), by dsimp only; omega, by dsimp only; omega⟩, .inr ⟨h₁, h₂, h₃⟩, ?_, ?_⟩
    · intro f hf' hfd hc
      obtain ⟨k₁, k₂⟩ := (hf f hf').2 (by rw [crosses_iff] at hc; dsimp only at hc; omega)
      exact hfd (diag_ext k₁ k₂)
    · intro e h h'
      obtain ⟨k₁, k₂⟩ := (he e h h').2.1 (he e h h').1
      exact diag_ext k₁ k₂
  · refine ⟨⟨(⟨p, by omega⟩, ⟨r, by omega⟩), by dsimp only; omega, by dsimp only; omega⟩, .inl ⟨h₁, h₂, h₃⟩, ?_, ?_⟩
    · intro f hf' hfd hc
      obtain ⟨k₁, k₂⟩ := (hf f hf').1 (by rw [crosses_iff] at hc; dsimp only at hc; omega)
      exact hfd (diag_ext k₁ k₂)
    · intro e h h'
      obtain ⟨k₁, k₂⟩ := (he e h h').2.2 (he e h h').1
      exact diag_ext k₁ k₂

theorem val_add_one (a : Fin (n + 3)) :
    (a + 1).val = if a.val = n + 2 then 0 else a.val + 1 := by
  have h1 : (1 : Fin (n + 3)).val = 1 := Fin.val_one' (n + 3) ▸ Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add_eq_ite, h1]
  split_ifs <;> omega

theorem isEdge_iff {a b : Fin (n + 3)} (h : a < b) : T.IsEdge a b ↔ Joined T a.val b.val := by
  have hb := b.isLt
  simp only [PolygonTriangulation.IsEdge, Joined, Fin.ext_iff, val_add_one]
  rw [Fin.lt_def] at h
  constructor
  · rintro (h' | h' | ⟨e, he, h' | h'⟩)
    · split_ifs at h' <;> exact ⟨h, hb, by omega⟩
    · split_ifs at h' <;> exact ⟨h, hb, by omega⟩
    · exact ⟨h, hb, .inr (.inr ⟨e, he, by rw [h'], by rw [h']⟩)⟩
    · have := e.2.1
      rw [h'] at this
      dsimp only at this
      omega
  · rintro ⟨-, -, h' | h' | ⟨e, he, h₁, h₂⟩⟩
    · exact .inr (.inl (by rw [if_neg (by omega), h']))
    · exact .inl (by rw [if_pos h'.2, h'.1])
    · exact .inr (.inr ⟨e, he, .inl (Prod.ext (Fin.ext h₁) (Fin.ext h₂))⟩)

theorem crosses_comm {d e : PolygonDiagonal n} : d.Crosses e ↔ e.Crosses d := by
  rw [crosses_iff, crosses_iff]
  omega

theorem not_crosses_self (d : PolygonDiagonal n) : ¬d.Crosses d := by
  rw [crosses_iff]
  omega

/-- A triangulation contained in another one is equal to it. -/
theorem eq_of_subset {T' : PolygonTriangulation n} (h : T.diagonals ⊆ T'.diagonals) : T = T' := by
  have : T.diagonals = T'.diagonals := h.antisymm fun d hd =>
    T.maximal d fun e he => T'.noncrossing d hd e (h he)
  cases T
  cases T'
  congr

/-- The diagonals of the triangulation obtained by flipping `d`. -/
def flipDiagonals (T : PolygonTriangulation n) (d : PolygonDiagonal n) :
    Finset (PolygonDiagonal n) :=
  {e | e ≠ d ∧ ∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f}

theorem mem_flipDiagonals {d e : PolygonDiagonal n} : e ∈ flipDiagonals T d ↔
    e ≠ d ∧ ∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f := by
  simp [flipDiagonals]

theorem flipDiagonals_of_notMem {d : PolygonDiagonal n} (hd : d ∉ T.diagonals) :
    flipDiagonals T d = T.diagonals := by
  ext e
  rw [mem_flipDiagonals]
  refine ⟨fun h => T.maximal e fun f hf => h.2 f hf fun h => hd (h ▸ hf), fun h => ?_⟩
  exact ⟨fun h' => hd (h' ▸ h), fun f hf _ => T.noncrossing e h f hf⟩

theorem exists_flipDiagonals {d : PolygonDiagonal n} (hd : d ∈ T.diagonals) :
    ∃ o : PolygonDiagonal n, o.Crosses d ∧
      flipDiagonals T d = insert o (T.diagonals.erase d) := by
  obtain ⟨o, hod, ho, ho'⟩ := exists_other hd
  refine ⟨o, hod, Finset.ext fun e => ?_⟩
  rw [mem_flipDiagonals, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h, h'⟩
    by_cases he : e ∈ T.diagonals
    exacts [.inr ⟨h, he⟩, .inl (ho' e he h')]
  · rintro (rfl | ⟨h, he⟩)
    · exact ⟨fun h => not_crosses_self e (by nth_rw 2 [h]; exact hod), ho⟩
    · exact ⟨h, fun f hf _ => T.noncrossing e he f hf⟩

theorem flipDiagonals_noncrossing (d : PolygonDiagonal n) :
    ∀ e ∈ flipDiagonals T d, ∀ f ∈ flipDiagonals T d, ¬e.Crosses f := by
  by_cases hd : d ∈ T.diagonals
  · intro e he f hf
    have he' := mem_flipDiagonals.1 he
    have hf' := mem_flipDiagonals.1 hf
    obtain ⟨o, -, ho⟩ := exists_flipDiagonals hd
    rw [ho, Finset.mem_insert, Finset.mem_erase] at he hf
    obtain rfl | he := he
    · obtain rfl | hf := hf
      exacts [not_crosses_self _, he'.2 f hf.2 hf.1]
    · exact fun h => hf'.2 e he.2 he.1 (crosses_comm.1 h)
  · rw [flipDiagonals_of_notMem hd]
    exact T.noncrossing

theorem flipDiagonals_maximal (d e : PolygonDiagonal n)
    (he : ∀ f ∈ flipDiagonals T d, ¬e.Crosses f) : e ∈ flipDiagonals T d := by
  by_cases hd : d ∈ T.diagonals
  · refine mem_flipDiagonals.2 ⟨?_, fun f hf hfd => he f (mem_flipDiagonals.2
      ⟨hfd, fun g hg _ => T.noncrossing f hf g hg⟩)⟩
    rintro rfl
    obtain ⟨o, hoe, ho⟩ := exists_flipDiagonals hd
    exact he o (ho ▸ Finset.mem_insert_self _ _) (crosses_comm.1 hoe)
  · rw [flipDiagonals_of_notMem hd] at he ⊢
    exact T.maximal e he

theorem isEdge_comm {a b : Fin (n + 3)} : T.IsEdge a b ↔ T.IsEdge b a := by
  simp only [PolygonTriangulation.IsEdge]
  refine ⟨?_, ?_⟩ <;> rintro (h | h | ⟨e, he, h⟩)
  exacts [.inr (.inl h), .inl h, .inr (.inr ⟨e, he, h.symm⟩), .inr (.inl h), .inl h, .inr (.inr ⟨e, he, h.symm⟩)]

/-- An edge of `T` lies on one side of the quadrilateral with diagonal `pr` in `T`, or is `pr`. -/
theorem IsQuadrilateral.region {p q r s x y : ℕ} (hQ : IsQuadrilateral T p q r s) (h : Joined T p r)
    (k : Joined T x y) :
    (p ≤ x ∧ y ≤ q) ∨ (q ≤ x ∧ y ≤ r) ∨ (r ≤ x ∧ y ≤ s) ∨ y ≤ p ∨ s ≤ x ∨ (x ≤ p ∧ s ≤ y) ∨
      (x = p ∧ y = r) := by
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  have h₄ := k.1
  have k₁ := k.not_cross hQ.pq
  have k₂ := k.not_cross hQ.qr
  have k₃ := k.not_cross hQ.rs
  have k₄ := k.not_cross hQ.ps
  have k₅ := k.not_cross h
  omega

/-- The triangles of `T` on the diagonal `pr` of the quadrilateral are `pqr` and `prs`, the others
do not lie in it. -/
theorem IsQuadrilateral.triangle {p q r s a b c : ℕ} (hQ : IsQuadrilateral T p q r s)
    (h : Joined T p r) (k₁ : Joined T a b) (k₂ : Joined T b c) (k₃ : Joined T a c) :
    (a = p ∧ b = q ∧ c = r) ∨ (a = p ∧ b = r ∧ c = s) ∨
      (¬(a = p ∧ b = r) ∧ ¬(b = p ∧ c = r) ∧ ¬(a = p ∧ c = r) ∧ ¬(a = p ∧ b = q ∧ c = s) ∧
        ¬(a = q ∧ b = r ∧ c = s)) := by
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  have k₁' := k₁.1
  have k₂' := k₂.1
  have k₁ := hQ.region h k₁
  have k₂ := hQ.region h k₂
  have k₃ := hQ.region h k₃
  omega

/-- Triangles after the diagonal `pr` of a quadrilateral has been exchanged for `qs`. -/
theorem IsQuadrilateral.triangle_iff {p q r s a b c : ℕ} (hQ : IsQuadrilateral T p q r s)
    (h : Joined T p r) (hab : a < b) (hbc : b < c) {J : ℕ → ℕ → Prop}
    (hJ : ∀ x y, J x y ↔ Joined T x y ∧ ¬(x = p ∧ y = r) ∨ x = q ∧ y = s) :
    J a b ∧ J b c ∧ J a c ↔ (Joined T a b ∧ Joined T b c ∧ Joined T a c) ∧
        ¬(a = p ∧ b = q ∧ c = r) ∧ ¬(a = p ∧ b = r ∧ c = s) ∨
      (a = p ∧ b = q ∧ c = s) ∨ (a = q ∧ b = r ∧ c = s) := by
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  simp only [hJ]
  constructor
  · rintro ⟨⟨k₁, k₁'⟩ | k₁, ⟨k₂, k₂'⟩ | k₂, ⟨k₃, k₃'⟩ | k₃⟩
    · exact .inl ⟨⟨k₁, k₂, k₃⟩, by omega, by omega⟩
    · have k₁ := hQ.region h k₁
      have k₂ := hQ.region h k₂
      omega
    · have k₁ := hQ.region h k₁
      have k₃ := hQ.region h k₃
      omega
    · omega
    · have k₂ := hQ.region h k₂
      have k₃ := hQ.region h k₃
      omega
    all_goals omega
  · rintro (⟨⟨k₁, k₂, k₃⟩, h, h'⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · have := hQ.triangle ‹_› k₁ k₂ k₃
      exact ⟨.inl ⟨k₁, by omega⟩, .inl ⟨k₂, by omega⟩, .inl ⟨k₃, by omega⟩⟩
    · exact ⟨.inl ⟨hQ.pq, by omega⟩, .inr ⟨rfl, rfl⟩, .inl ⟨hQ.ps, by omega⟩⟩
    · exact ⟨.inl ⟨hQ.qr, by omega⟩, .inl ⟨hQ.rs, by omega⟩, .inr ⟨rfl, rfl⟩⟩

end Published2.PolygonFlip
