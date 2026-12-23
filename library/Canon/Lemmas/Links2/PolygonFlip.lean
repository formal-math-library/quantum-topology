/-
First properties of diagonal flips of a triangulated polygon.
-/
import Canon.Published2.PolygonFlip.Basic
import Mathlib.Order.SymmDiff

/-!
# Properties of diagonal flips

A flip exchanges one diagonal for another one that crosses it, and it is undone by the flip at the
new diagonal. In terms of triangles, the two triangles on the old diagonal are replaced by the other
two triangles with vertices in the quadrilateral.
-/

namespace Published2.PolygonFlip

variable {n : ℕ} {T T' : PolygonTriangulation n} {d e : PolygonDiagonal n}

theorem mem_flip : e ∈ (flip T d).diagonals ↔ e ≠ d ∧ ∀ f ∈ T.diagonals, f ≠ d → ¬e.Crosses f :=
  mem_flipDiagonals

theorem ext_diagonals (h : T.diagonals = T'.diagonals) : T = T' :=
  eq_of_subset h.subset

theorem flip_of_notMem (hd : d ∉ T.diagonals) : flip T d = T :=
  ext_diagonals (flipDiagonals_of_notMem hd)

/-- A flip exchanges `d` for a diagonal that crosses it. -/
theorem exists_flip_diagonals (hd : d ∈ T.diagonals) :
    ∃ o : PolygonDiagonal n, o.Crosses d ∧ (flip T d).diagonals = insert o (T.diagonals.erase d) :=
  exists_flipDiagonals hd

/-- A triangulation that differs from `T` in the diagonal `d` only is the flip of `T` at `d`. -/
theorem eq_flip (h : T.diagonals.erase d ⊆ T'.diagonals) (hd : d ∉ T'.diagonals) :
    T' = flip T d :=
  eq_of_subset fun e he => mem_flip.2 ⟨fun h => hd (h ▸ he),
    fun f hf hfd => T'.noncrossing e he f (h (Finset.mem_erase.2 ⟨hfd, hf⟩))⟩

theorem isFlip_iff : IsFlip T T' ↔
    ∃ d ∈ T.diagonals, ∃ e ∉ T.diagonals, T'.diagonals = insert e (T.diagonals.erase d) := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨o, ho, h⟩ := exists_flip_diagonals hd
    exact ⟨d, hd, o, fun h' => T.noncrossing o h' d hd ho, h⟩
  · rintro ⟨d, hd, e, he, h⟩
    refine ⟨d, hd, (eq_flip (h ▸ Finset.subset_insert _ _) ?_).symm⟩
    rw [h, Finset.mem_insert, Finset.mem_erase]
    rintro (rfl | h')
    exacts [he hd, h'.1 rfl]

theorem IsFlip.symm (h : IsFlip T T') : IsFlip T' T := by
  obtain ⟨d, hd, e, he, h⟩ := isFlip_iff.1 h
  have hde : d ≠ e := fun h => he (h ▸ hd)
  refine isFlip_iff.2 ⟨e, h ▸ Finset.mem_insert_self _ _, d, ?_, ?_⟩
  · rw [h, Finset.mem_insert, Finset.mem_erase]
    exact fun h => h.elim hde fun h => h.1 rfl
  · rw [h, Finset.erase_insert fun h => he (Finset.mem_of_mem_erase h), Finset.insert_erase hd]

theorem not_isFlip_self (T : PolygonTriangulation n) : ¬IsFlip T T := by
  intro h
  obtain ⟨d, hd, e, he, h⟩ := isFlip_iff.1 h
  exact he (h.symm ▸ Finset.mem_insert_self _ _)

theorem mem_triangles {a b c : Fin (n + 3)} (hab : a < b) (hbc : b < c) :
    {a, b, c} ∈ triangles T ↔ Joined T a b ∧ Joined T b c ∧ Joined T a c := by
  have hac := hab.trans hbc
  rw [triangles, Finset.mem_filter, ← isEdge_iff hab, ← isEdge_iff hbc, ← isEdge_iff hac]
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨h a (by simp) b (by simp) hab.ne, h b (by simp) c (by simp) hbc.ne,
      h a (by simp) c (by simp) hac.ne⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨Finset.mem_univ _, Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    obtain rfl | rfl | rfl := hx <;> obtain rfl | rfl | rfl := hy
    exacts [(hxy rfl).elim, h₁, h₃, isEdge_comm.1 h₁, (hxy rfl).elim, h₂, isEdge_comm.1 h₃,
      isEdge_comm.1 h₂, (hxy rfl).elim]

theorem exists_lt_lt {t : Finset (Fin (n + 3))} (h : t.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ t = {a, b, c} := by
  let f := t.orderEmbOfFin h
  refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_⟩
  ext x
  have := Set.ext_iff.1 (t.range_orderEmbOfFin h) x
  rw [Finset.mem_coe, Set.mem_range] at this
  rw [← this, Fin.exists_fin_succ, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  exact or_congr eq_comm (or_congr eq_comm eq_comm)

/-- The edges after the flip of `d`, where `o` is the new diagonal. -/
theorem joined_flip {o : PolygonDiagonal n}
    (h : (flip T d).diagonals = insert o (T.diagonals.erase d)) {x y : ℕ} :
    Joined (flip T d) x y ↔
      Joined T x y ∧ ¬(x = d.1.1 ∧ y = d.1.2) ∨ x = o.1.1.val ∧ y = o.1.2.val := by
  have hd := d.2
  simp only [Joined, h, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h₁, h₂, h₃ | h₃ | ⟨e, rfl | ⟨hed, he⟩, rfl, rfl⟩⟩
    · exact .inl ⟨⟨h₁, h₂, .inl h₃⟩, by omega⟩
    · exact .inl ⟨⟨h₁, h₂, .inr (.inl h₃)⟩, by omega⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨⟨h₁, h₂, .inr (.inr ⟨e, he, rfl, rfl⟩)⟩, fun h => hed (diag_ext h.1 h.2)⟩
  · rintro (⟨⟨h₁, h₂, h₃ | h₃ | ⟨e, he, rfl, rfl⟩⟩, hne⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h₁, h₂, .inl h₃⟩
    · exact ⟨h₁, h₂, .inr (.inl h₃)⟩
    · exact ⟨h₁, h₂, .inr (.inr ⟨e, .inr ⟨fun h => hne (h ▸ ⟨rfl, rfl⟩), he⟩, rfl, rfl⟩)⟩
    · exact ⟨by have := o.2.1; omega, o.1.2.isLt, .inr (.inr ⟨o, .inl rfl, rfl, rfl⟩)⟩

/-- The new diagonal is the other diagonal of the quadrilateral. -/
theorem IsQuadrilateral.eq_of_crosses {p q r s : ℕ} (hQ : IsQuadrilateral T p q r s)
    {o : PolygonDiagonal n} (ho : o ∈ (flip T d).diagonals) (hod : o.Crosses d) :
    (d.1.1.val = p → d.1.2.val = r → o.1.1.val = q ∧ o.1.2.val = s) ∧
      (d.1.1.val = q → d.1.2.val = s → o.1.1.val = p ∧ o.1.2.val = r) := by
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  have ho := (mem_flip.1 ho).2
  have key (h : d.1.1.val = p ∧ d.1.2.val = r ∨ d.1.1.val = q ∧ d.1.2.val = s) := by
    have k₁ := hQ.pq.not_crosses ho (by omega)
    have k₂ := hQ.qr.not_crosses ho (by omega)
    have k₃ := hQ.rs.not_crosses ho (by omega)
    have k₄ := hQ.ps.not_crosses ho (by omega)
    exact eq_of_cross h₁ h₂ h₃ (show o.1.1.val < o.1.2.val by have := o.2.1; omega) (by omega)
      (by omega) (by omega) (by omega)
  rw [crosses_iff] at hod
  exact ⟨fun h h' => (key (.inl ⟨h, h'⟩)).1 (by omega), fun h h' => (key (.inr ⟨h, h'⟩)).2 (by omega)⟩

theorem subset_iff {p q r s a b c : Fin (n + 3)} (hpq : p.val < q) (hqr : q.val < r)
    (hrs : r.val < s) (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset _) ⊆ {p, q, r, s} ↔
      (a.val = p ∧ b.val = q ∧ c.val = r) ∨ (a.val = p ∧ b.val = r ∧ c.val = s) ∨
        (a.val = p ∧ b.val = q ∧ c.val = s) ∨ (a.val = q ∧ b.val = r ∧ c.val = s) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  rw [Fin.lt_def] at hab hbc
  omega

theorem triangles_flip_aux {p q r s : Fin (n + 3)} (hQ : IsQuadrilateral T p q r s)
    (hd : d ∈ T.diagonals) (h : d.1 = (p, r)) :
    triangles (flip T d) = symmDiff (triangles T) (({p, q, r, s} : Finset _).powersetCard 3) := by
  obtain ⟨o, hod, ho⟩ := exists_flip_diagonals hd
  obtain ⟨h₁, h₂⟩ := (hQ.eq_of_crosses (ho ▸ Finset.mem_insert_self o _) hod).1 (by rw [h])
    (by rw [h])
  have hJ (x y) := joined_flip ho (x := x) (y := y)
  rw [h₁, h₂, h] at hJ
  have hpr : Joined T p r := by
    have := joined_of_mem hd
    rwa [h] at this
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  ext t
  by_cases ht : t.card = 3
  · obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_lt_lt ht
    rw [mem_triangles hab hbc, hQ.triangle_iff hpr hab hbc hJ, Finset.mem_symmDiff,
      mem_triangles hab hbc, Finset.mem_powersetCard, subset_iff h₁ h₂ h₃ hab hbc]
    by_cases hJ' : Joined T a b ∧ Joined T b c ∧ Joined T a c
    · have := hQ.triangle hpr hJ'.1 hJ'.2.1 hJ'.2.2
      have k₁ : ¬(a.val = p ∧ b.val = q ∧ c.val = s) := by omega
      have k₂ : ¬(a.val = q ∧ b.val = r ∧ c.val = s) := by omega
      simp only [hJ', k₁, k₂, ht, true_and, and_true, not_true, and_false, or_false, and_self,
        not_or]
    · have k₁ : ¬(a.val = p ∧ b.val = q ∧ c.val = r) := fun ⟨h₁, h₂, h₃⟩ =>
        hJ' (h₁ ▸ h₂ ▸ h₃ ▸ ⟨hQ.pq, hQ.qr, hpr⟩)
      have k₂ : ¬(a.val = p ∧ b.val = r ∧ c.val = s) := fun ⟨h₁, h₂, h₃⟩ =>
        hJ' (h₁ ▸ h₂ ▸ h₃ ▸ ⟨hpr, hQ.rs, hQ.ps⟩)
      simp only [hJ', k₁, k₂, ht, false_and, and_true, not_false_eq_true, false_or]
  · simp [triangles, Finset.mem_symmDiff, Finset.mem_powersetCard, ht]

/-- The vertices of the quadrilateral around a diagonal, in the order of the library. -/
theorem quadrilateral_eq {b l : Fin (n + 3)} (h₁ : d.1.1 < b) (h₂ : b < d.1.2)
    (h₃ : Joined T d.1.1 b) (h₄ : Joined T b d.1.2)
    (h : l < d.1.1 ∧ Joined T l d.1.1 ∧ Joined T l d.1.2 ∨
      d.1.2 < l ∧ Joined T d.1.1 l ∧ Joined T d.1.2 l) :
    T.quadrilateral d = ![d.1.1, b, d.1.2, l] := by
  have hb : (Finset.univ.filter fun k => d.1.1 < k ∧ k < d.1.2 ∧ T.IsEdge d.1.1 k ∧
      T.IsEdge k d.1.2) = {b} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun k hk => ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂, (isEdge_iff h₁).2 h₃, (isEdge_iff h₂).2 h₄⟩
    · obtain ⟨-, k₁, k₂, k₃, k₄⟩ := Finset.mem_filter.1 hk
      rw [isEdge_iff k₁] at k₃
      rw [isEdge_iff k₂] at k₄
      by_contra hne
      obtain hlt | hlt := lt_or_gt_of_ne hne
      exacts [h₃.noncrossing k₄ k₁ hlt h₂, k₃.noncrossing h₄ h₁ hlt k₂]
  have hl : (Finset.univ.filter fun k => (k < d.1.1 ∨ d.1.2 < k) ∧ T.IsEdge d.1.2 k ∧
      T.IsEdge k d.1.1) = {l} := by
    have hd : d.1.1 < d.1.2 := h₁.trans h₂
    have key (k : Fin (n + 3)) : ((k < d.1.1 ∨ d.1.2 < k) ∧ T.IsEdge d.1.2 k ∧ T.IsEdge k d.1.1) ↔
        (k < d.1.1 ∧ Joined T k d.1.1 ∧ Joined T k d.1.2 ∨
          d.1.2 < k ∧ Joined T d.1.1 k ∧ Joined T d.1.2 k) := by
      constructor
      · rintro ⟨hk | hk, k₁, k₂⟩
        · exact .inl ⟨hk, (isEdge_iff hk).1 k₂, (isEdge_iff (hk.trans hd)).1 (isEdge_comm.1 k₁)⟩
        · exact .inr ⟨hk, (isEdge_iff (hd.trans hk)).1 (isEdge_comm.1 k₂), (isEdge_iff hk).1 k₁⟩
      · rintro (⟨hk, k₁, k₂⟩ | ⟨hk, k₁, k₂⟩)
        · exact ⟨.inl hk, isEdge_comm.1 ((isEdge_iff (hk.trans hd)).2 k₂), (isEdge_iff hk).2 k₁⟩
        · exact ⟨.inr hk, (isEdge_iff hk).2 k₂, isEdge_comm.1 ((isEdge_iff (hd.trans hk)).2 k₁)⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun k hk => ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (key l).2 h⟩
    · have hk := (key k).1 (Finset.mem_filter.1 hk).2
      by_contra hne
      obtain ⟨l₁, l₂, l₃⟩ | ⟨l₁, l₂, l₃⟩ := h <;> obtain ⟨k₁, k₂, k₃⟩ | ⟨k₁, k₂, k₃⟩ := hk
      · obtain hlt | hlt := lt_or_gt_of_ne hne
        exacts [k₂.noncrossing l₃ hlt l₁ hd, l₂.noncrossing k₃ hlt k₁ hd]
      · exact l₃.noncrossing k₂ l₁ hd k₁
      · exact k₃.noncrossing l₂ k₁ hd l₁
      · obtain hlt | hlt := lt_or_gt_of_ne hne
        exacts [k₂.noncrossing l₃ hd k₁ hlt, l₂.noncrossing k₃ hd l₁ hlt]
  rw [PolygonTriangulation.quadrilateral]
  congr
  · rw [hb, Finset.sup_singleton, id]
  · rw [hl, Finset.sup_singleton, id]

/-- A flip is undone by the flip at the new diagonal. -/
theorem flip_flip {o : PolygonDiagonal n} (hd : d ∈ T.diagonals) (hod : o.Crosses d)
    (h : (flip T d).diagonals = insert o (T.diagonals.erase d)) : flip (flip T d) o = T := by
  refine (eq_flip ?_ fun h => T.noncrossing o h d hd hod).symm
  rw [h]
  exact (Finset.erase_insert_subset _ _).trans (Finset.erase_subset _ _)

theorem image_vec_four {α : Type*} [DecidableEq α] (a b c d : α) :
    Finset.univ.image ![a, b, c, d] = {a, b, c, d} := by
  ext
  simp [Fin.exists_fin_succ, eq_comm]

/-- The quadrilateral around a diagonal, and the ends of the new diagonal after its flip. -/
theorem exists_quadrilateral_eq (hd : d ∈ T.diagonals) : ∃ p q r s : Fin (n + 3),
    IsQuadrilateral T p q r s ∧ ∃ o : PolygonDiagonal n,
      (flip T d).diagonals = insert o (T.diagonals.erase d) ∧ o.Crosses d ∧
        (d.1 = (p, r) ∧ o.1 = (q, s) ∧ T.quadrilateral d = ![p, q, r, s] ∨
          d.1 = (q, s) ∧ o.1 = (p, r) ∧ T.quadrilateral d = ![q, r, s, p]) := by
  obtain ⟨p, q, r, s, hQ, h⟩ := exists_isQuadrilateral hd
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  have h₄ := hQ.ps.2.1
  obtain ⟨p, rfl⟩ : ∃ v : Fin (n + 3), v.val = p := ⟨⟨p, by omega⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ v : Fin (n + 3), v.val = q := ⟨⟨q, by omega⟩, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ v : Fin (n + 3), v.val = r := ⟨⟨r, by omega⟩, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ v : Fin (n + 3), v.val = s := ⟨⟨s, by omega⟩, rfl⟩
  obtain ⟨o, hod, ho⟩ := exists_flip_diagonals hd
  refine ⟨p, q, r, s, hQ, o, ho, hod, ?_⟩
  have key := hQ.eq_of_crosses (ho ▸ Finset.mem_insert_self o _) hod
  obtain h | h := h
  · have h' : d.1 = (p, r) := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have := quadrilateral_eq (T := T) (d := d) (b := q) (l := s)
    rw [h'] at this
    exact .inl ⟨h', Prod.ext (Fin.ext (key.1 h.1 h.2).1) (Fin.ext (key.1 h.1 h.2).2),
      this h₁ h₂ hQ.pq hQ.qr (.inr ⟨h₃, hQ.ps, hQ.rs⟩)⟩
  · have h' : d.1 = (q, s) := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have := quadrilateral_eq (T := T) (d := d) (b := r) (l := p)
    rw [h'] at this
    exact .inr ⟨h', Prod.ext (Fin.ext (key.2 h.1 h.2).1) (Fin.ext (key.2 h.1 h.2).2),
      this h₂ h₃ hQ.qr hQ.rs (.inl ⟨h₁, hQ.pq, hQ.ps⟩)⟩

/-- A flip replaces the two triangles of the quadrilateral around the diagonal by the other two
triangles with vertices in it. -/
theorem triangles_flip (hd : d ∈ T.diagonals) : triangles (flip T d) =
    symmDiff (triangles T) ((Finset.univ.image (T.quadrilateral d)).powersetCard 3) := by
  obtain ⟨p, q, r, s, hQ, o, ho, hod, ⟨h, -, hq⟩ | ⟨h, h', hq⟩⟩ := exists_quadrilateral_eq hd
  · rw [triangles_flip_aux hQ hd h, hq, image_vec_four]
  · have h₁ := hQ.pq.1
    have h₂ := hQ.qr.1
    have h₃ := hQ.rs.1
    have hQ' : IsQuadrilateral (flip T d) p q r s := by
      constructor <;> rw [joined_flip ho, h] <;> dsimp only
      exacts [.inl ⟨hQ.pq, by omega⟩, .inl ⟨hQ.qr, by omega⟩, .inl ⟨hQ.rs, by omega⟩,
        .inl ⟨hQ.ps, by omega⟩]
    have key := triangles_flip_aux hQ' (ho ▸ Finset.mem_insert_self o _) h'
    rw [flip_flip hd hod ho] at key
    rw [key, hq, image_vec_four, Finset.pair_comm s p, Finset.insert_comm r p,
      Finset.insert_comm q p, symmDiff_symmDiff_cancel_right]

/-- A diagonal that is a side of a triangle of `T` belongs to `T`. -/
theorem mem_of_mem_triangles {t : Finset (Fin (n + 3))} (ht : t ∈ triangles T) (h₁ : d.1.1 ∈ t)
    (h₂ : d.1.2 ∈ t) : d ∈ T.diagonals := by
  have hd := d.2
  have hlt : d.1.1 < d.1.2 := by rw [Fin.lt_def]; omega
  obtain ⟨-, -, h | h | ⟨e, he, h₃, h₄⟩⟩ :=
    (isEdge_iff hlt).1 ((Finset.mem_filter.1 ht).2.2 _ h₁ _ h₂ hlt.ne)
  · omega
  · omega
  · exact diag_ext h₃ h₄ ▸ he

/-- Every diagonal of `T` is a side of two triangles. -/
theorem exists_triangles (hd : d ∈ T.diagonals) : ∃ b l : Fin (n + 3), b ≠ l ∧
    b ≠ d.1.1 ∧ b ≠ d.1.2 ∧ l ≠ d.1.1 ∧ l ≠ d.1.2 ∧
    {d.1.1, b, d.1.2} ∈ triangles T ∧ {d.1.1, l, d.1.2} ∈ triangles T := by
  have h₁ := d.2.1
  have h₂ := d.2.2
  have hd := joined_of_mem hd
  have hlt : d.1.1 < d.1.2 := by rw [Fin.lt_def]; omega
  obtain ⟨b, hab, hbc, h₃, h₄⟩ := hd.exists_between h₁
  obtain ⟨l, hl⟩ := hd.exists_outside (by
    by_contra! h
    have := h₂ (by omega)
    omega)
  have hb := hbc.trans d.1.2.isLt
  obtain ⟨b, rfl⟩ : ∃ v : Fin (n + 3), v.val = b := ⟨⟨b, hb⟩, rfl⟩
  have hl' : l < n + 3 := by
    obtain ⟨h, -, -⟩ | ⟨-, h, -⟩ := hl
    exacts [h.trans d.1.1.isLt, h.2.1]
  obtain ⟨l, rfl⟩ : ∃ v : Fin (n + 3), v.val = l := ⟨⟨l, hl'⟩, rfl⟩
  refine ⟨b, l, ?_, ?_, ?_, ?_, ?_, (mem_triangles hab hbc).2 ⟨h₃, h₄, hd⟩, ?_⟩
  any_goals rintro rfl; omega
  obtain ⟨h, h₅, h₆⟩ | ⟨h, h₅, h₆⟩ := hl
  · rw [Finset.insert_comm]
    exact (mem_triangles h hlt).2 ⟨h₅, hd, h₆⟩
  · rw [Finset.pair_comm]
    exact (mem_triangles hlt h).2 ⟨hd, h₆, h₅⟩

/-- A triangulation is determined by its triangles. -/
theorem triangles_injective : Function.Injective (triangles (n := n)) := fun T T' h =>
  eq_of_subset fun d hd => by
    obtain ⟨b, -, -, -, -, -, -, hb, -⟩ := exists_triangles hd
    exact mem_of_mem_triangles (h ▸ hb) (by simp) (by simp)

/-- No four vertices are joined pairwise in a triangulation. -/
theorem card_le_three {s : Finset (Fin (n + 3))} (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → T.IsEdge a b) :
    s.card ≤ 3 := by
  by_contra! hs
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hs)
  let f := t.orderEmbOfFin ht
  have hf (i) : f i ∈ s := hts (t.orderEmbOfFin_mem ht i)
  have key {i j : Fin 4} (hij : i < j) : Joined T (f i) (f j) :=
    (isEdge_iff (f.strictMono hij)).1 (h _ (hf i) _ (hf j) (f.strictMono hij).ne)
  exact (key (i := 0) (j := 2) (by decide)).noncrossing (key (i := 1) (j := 3) (by decide))
    (f.strictMono (by decide)) (f.strictMono (by decide)) (f.strictMono (by decide))

/-- Two triangulations with all triangles but two in common differ by a flip. -/
theorem isFlip_of_sdiff_subset {t t' : Finset (Fin (n + 3))}
    (h : triangles T \ {t, t'} ⊆ triangles T') (hne : T ≠ T') : IsFlip T T' := by
  have key (e) (he : e ∈ T.diagonals) (he' : e ∉ T'.diagonals) : e.1.1 ∈ t ∩ t' ∧ e.1.2 ∈ t ∩ t' ∧
      ∀ x ∈ t ∩ t', x = e.1.1 ∨ x = e.1.2 := by
    obtain ⟨b, l, hbl, hb₁, hb₂, hl₁, hl₂, hb, hl⟩ := exists_triangles he
    have k (s) (hs : s ∈ triangles T) (h₁ : e.1.1 ∈ s) (h₂ : e.1.2 ∈ s) : s = t ∨ s = t' := by
      by_contra hst
      exact he' (mem_of_mem_triangles (h (Finset.mem_sdiff.2 ⟨hs, by simpa using hst⟩)) h₁ h₂)
    have hb := k _ hb (by simp) (by simp)
    have hl := k _ hl (by simp) (by simp)
    have hne : ({e.1.1, b, e.1.2} : Finset _) ≠ {e.1.1, l, e.1.2} := fun h => by
      have := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {e.1.2})
      simp [hbl, hb₁, hb₂] at this
    have : t ∩ t' = {e.1.1, b, e.1.2} ∩ {e.1.1, l, e.1.2} := by
      obtain hb | hb := hb <;> obtain hl | hl := hl
      exacts [(hne (hb.trans hl.symm)).elim, hb ▸ hl ▸ rfl, hb ▸ hl ▸ Finset.inter_comm _ _,
        (hne (hb.trans hl.symm)).elim]
    rw [this]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_true,
      true_and]
    rintro x ⟨rfl | rfl | rfl, hx⟩
    exacts [.inl rfl, by tauto, .inr rfl]
  obtain ⟨d, hd, hd'⟩ : ∃ d ∈ T.diagonals, d ∉ T'.diagonals := by
    by_contra! H
    exact hne (eq_of_subset H)
  refine ⟨d, hd, (eq_flip (fun e he => ?_) hd').symm⟩
  rw [Finset.mem_erase] at he
  by_contra he'
  obtain ⟨h₁, h₂, -⟩ := key e he.2 he'
  obtain ⟨-, -, h₃⟩ := key d hd hd'
  have hd := d.2
  have he' := e.2
  have h₁ := h₃ _ h₁
  have h₂ := h₃ _ h₂
  refine he.1 (Subtype.ext (Prod.ext ?_ ?_))
  · obtain h₁ | h₁ := h₁
    · exact h₁
    · obtain h₂ | h₂ := h₂ <;> rw [h₁, h₂] at he' <;> omega
  · obtain h₂ | h₂ := h₂
    · obtain h₁ | h₁ := h₁ <;> rw [h₁, h₂] at he' <;> omega
    · exact h₂

/-- The sides of the quadrilateral around `e` lie in a common triangle with `e`. -/
theorem exists_isQuadrilateral_triangles (he : e ∈ T.diagonals) : ∃ p q r s : Fin (n + 3),
    IsQuadrilateral T p q r s ∧ (e.1 = (p, r) ∨ e.1 = (q, s)) ∧
      ∀ x ∈ [(p, q), (q, r), (r, s), (p, s)],
        ∃ t ∈ triangles T, {x.1, x.2, e.1.1, e.1.2} ⊆ t := by
  have hj := joined_of_mem he
  obtain ⟨p, q, r, s, hQ, h⟩ := exists_isQuadrilateral he
  have h₁ := hQ.pq.1
  have h₂ := hQ.qr.1
  have h₃ := hQ.rs.1
  have h₄ := hQ.ps.2.1
  obtain ⟨p, rfl⟩ : ∃ v : Fin (n + 3), v.val = p := ⟨⟨p, by omega⟩, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ v : Fin (n + 3), v.val = q := ⟨⟨q, by omega⟩, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ v : Fin (n + 3), v.val = r := ⟨⟨r, by omega⟩, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ v : Fin (n + 3), v.val = s := ⟨⟨s, by omega⟩, rfl⟩
  refine ⟨p, q, r, s, hQ, ?_⟩
  obtain h | h := h
  · have h : e.1 = (p, r) := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    rw [h] at hj ⊢
    have k₁ := (mem_triangles h₁ h₂).2 ⟨hQ.pq, hQ.qr, hj⟩
    have k₂ := (mem_triangles (h₁.trans h₂) h₃).2 ⟨hj, hQ.rs, hQ.ps⟩
    refine ⟨.inl rfl, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨_, k₁, ?_⟩, ⟨_, k₁, ?_⟩, ⟨_, k₂, ?_⟩, ⟨_, k₂, ?_⟩⟩ <;> simp [Finset.insert_subset_iff]
  · have h : e.1 = (q, s) := Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    rw [h] at hj ⊢
    have k₁ := (mem_triangles h₁ (h₂.trans h₃)).2 ⟨hQ.pq, hj, hQ.ps⟩
    have k₂ := (mem_triangles h₂ h₃).2 ⟨hQ.qr, hQ.rs, hj⟩
    refine ⟨.inr rfl, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨⟨_, k₁, ?_⟩, ⟨_, k₂, ?_⟩, ⟨_, k₂, ?_⟩, ⟨_, k₁, ?_⟩⟩ <;> simp [Finset.insert_subset_iff]

/-- Flips in quadrilaterals without a common interior point can be made in either order. -/
theorem flip_comm (hd : d ∈ T.diagonals) (he : e ∈ T.diagonals)
    (h : ∀ t ∈ triangles T, ¬{d.1.1, d.1.2, e.1.1, e.1.2} ⊆ t) :
    flip (flip T d) e = flip (flip T e) d := by
  obtain ⟨d', hd', hdd'⟩ := exists_flip_diagonals hd
  obtain ⟨e', he', hee'⟩ := exists_flip_diagonals he
  have hd'T : d' ∉ T.diagonals := fun h => T.noncrossing d' h d hd hd'
  have he'T : e' ∉ T.diagonals := fun h => T.noncrossing e' h e he he'
  have hne : e' ≠ d := fun h => he'T (h ▸ hd)
  have kd := (mem_flip.1 (hdd' ▸ Finset.mem_insert_self d' _ : d' ∈ (flip T d).diagonals)).2
  have ke := (mem_flip.1 (hee' ▸ Finset.mem_insert_self e' _ : e' ∈ (flip T e).diagonals)).2
  have key : ¬d'.Crosses e' := by
    obtain ⟨p, q, r, s, hQ, h', ht⟩ := exists_isQuadrilateral_triangles he
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at ht
    have hside {x y : Fin (n + 3)} (hx : ∃ t ∈ triangles T, {x, y, e.1.1, e.1.2} ⊆ t) :
        x.val ≠ d.1.1.val ∨ y.val ≠ d.1.2.val := by
      by_contra! hxy
      obtain ⟨t, ht, hx⟩ := hx
      rw [Fin.ext hxy.1, Fin.ext hxy.2] at hx
      exact h t ht hx
    have k₁ := hQ.pq.not_crosses kd (hside ht.1)
    have k₂ := hQ.qr.not_crosses kd (hside ht.2.1)
    have k₃ := hQ.rs.not_crosses kd (hside ht.2.2.1)
    have k₄ := hQ.ps.not_crosses kd (hside ht.2.2.2)
    have h₁ := hQ.pq.1
    have h₂ := hQ.qr.1
    have h₃ := hQ.rs.1
    have := eq_of_cross h₁ h₂ h₃ (show d'.1.1.val < d'.1.2.val by have := d'.2.1; omega) (by omega)
      (by omega) (by omega) (by omega)
    have ho := hQ.eq_of_crosses (hee' ▸ Finset.mem_insert_self e' _) he'
    intro hc
    obtain h' | h' := h'
    · obtain ⟨k, k'⟩ := ho.1 (by rw [h']) (by rw [h'])
      rw [crosses_iff, k, k'] at hc
      obtain ⟨k, k'⟩ := this.2 hc
      exact hd'T (by rwa [show d' = e from Subtype.ext (h' ▸ Prod.ext (Fin.ext k) (Fin.ext k'))])
    · obtain ⟨k, k'⟩ := ho.2 (by rw [h']) (by rw [h'])
      rw [crosses_iff, k, k'] at hc
      obtain ⟨k, k'⟩ := this.1 hc
      exact hd'T (by rwa [show d' = e from Subtype.ext (h' ▸ Prod.ext (Fin.ext k) (Fin.ext k'))])
  refine (eq_flip (fun x hx => ?_) fun h => (mem_flip.1 h).2 e' (hee' ▸ Finset.mem_insert_self e' _)
    hne (crosses_comm.1 he')).symm
  rw [Finset.mem_erase, hdd', Finset.mem_insert, Finset.mem_erase] at hx
  refine mem_flip.2 ?_
  rw [hee']
  simp only [Finset.mem_insert, Finset.mem_erase]
  obtain ⟨hxe, rfl | ⟨hxd, hx⟩⟩ := hx
  · refine ⟨fun h => hd'T (h ▸ hd), ?_⟩
    rintro f (rfl | ⟨-, hf⟩) hfd
    exacts [key, kd f hf hfd]
  · refine ⟨hxd, ?_⟩
    rintro f (rfl | ⟨-, hf⟩) hfd
    exacts [fun h => ke x hx hxe (crosses_comm.1 h), T.noncrossing x hx f hf]

end Published2.PolygonFlip
