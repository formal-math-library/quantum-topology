import Canon.Lemmas.InfinityCat.Descent.Toggle
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intervals in a simplex and its edgewise subdivision

A simplex of the edgewise subdivision of `Δ[k]` is a chain of intervals `(a, b)`, `a ≤ b`, of
`⦋k⦌` that grow by inclusion.  The chains that leave out an index of `⦋k⦌` make the subdivided
boundary; those whose left ends leave out an index make a larger subcomplex, whose complement is
the column of the intervals `(a, k)` met in full.  The subdivided boundary is left anodyne in the
larger one.

## Main definitions and results

* `SSet.Intervals.low`, `SSet.Intervals.high`: the ends of the intervals of a chain.
* `SSet.Intervals.code`: the positions of the intervals in a simplex, monotone for inclusion.
* `SSet.Intervals.subdividedBoundary`, `SSet.Intervals.lowBoundary`.
* `SSet.Intervals.leftAnodyne_lowBoundary`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.Intervals

open SimplexCategory (leftCopy rightCopy edgewise)

variable {k : ℕ}

/-- The left end of the interval in position `i` of a simplex of the subdivided `Δ[k]`. -/
def low {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌) (i : Fin (d + 1)) :
    Fin (k + 1) :=
  stdSimplex.asOrderHom (show (Δ[k] : SSet.{u}).obj (op (edgewise.obj ⦋d⦌)) from z)
    (leftCopy (m := ⦋d⦌) i)

/-- The right end of the interval in position `i` of a simplex of the subdivided `Δ[k]`. -/
def high {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌) (i : Fin (d + 1)) :
    Fin (k + 1) :=
  stdSimplex.asOrderHom (show (Δ[k] : SSet.{u}).obj (op (edgewise.obj ⦋d⦌)) from z)
    (rightCopy (m := ⦋d⦌) i)

theorem low_le_high {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌)
    (i j : Fin (d + 1)) : low z i ≤ high z j :=
  (stdSimplex.asOrderHom _).monotone (SimplexCategory.leftCopy_lt_rightCopy _ _).le

theorem low_antitone {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌) :
    Antitone (low z) := fun i j hij => by
  rcases hij.eq_or_lt with rfl | h
  · rfl
  · exact (stdSimplex.asOrderHom _).monotone (SimplexCategory.leftCopy_lt_leftCopy.2 h).le

theorem high_monotone {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌) :
    Monotone (high z) := fun i j hij => by
  rcases hij.eq_or_lt with rfl | h
  · rfl
  · exact (stdSimplex.asOrderHom _).monotone (SimplexCategory.rightCopy_lt_rightCopy.2 h).le

theorem low_map {d e : SimplexCategory} (θ : e ⟶ d)
    (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).obj (op d)) (i : Fin (e.len + 1)) :
    low ((edgewiseSubdivision.obj (Δ[k] : SSet.{u})).map θ.op z) i =
      low z (θ.toOrderHom i) :=
  congrArg (stdSimplex.asOrderHom _) (SimplexCategory.edgewise_map_leftCopy θ i)

theorem high_map {d e : SimplexCategory} (θ : e ⟶ d)
    (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).obj (op d)) (i : Fin (e.len + 1)) :
    high ((edgewiseSubdivision.obj (Δ[k] : SSet.{u})).map θ.op z) i =
      high z (θ.toOrderHom i) :=
  congrArg (stdSimplex.asOrderHom _) (SimplexCategory.edgewise_map_rightCopy θ i)

/-! ### The positions of the intervals -/

/-- The top position. -/
abbrev top (k : ℕ) : ℕ := k * (k + 2)

/-- Positions are pairs of indices. -/
def position (k : ℕ) : Fin (k + 1) × Fin (k + 1) ≃ Fin (top k + 1) :=
  (Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by unfold top; ring)))

/-- The position of an interval. -/
def code (a b : Fin (k + 1)) : Fin (top k + 1) := position k (a, b)

/-- The left end of a position. -/
def lo (p : Fin (top k + 1)) : Fin (k + 1) := ((position k).symm p).1

/-- The right end of a position. -/
def hi (p : Fin (top k + 1)) : Fin (k + 1) := ((position k).symm p).2

@[simp]
theorem lo_code (a b : Fin (k + 1)) : lo (code a b) = a := by
  simp [lo, code]

@[simp]
theorem hi_code (a b : Fin (k + 1)) : hi (code a b) = b := by
  simp [hi, code]

@[simp]
theorem code_lo_hi (p : Fin (top k + 1)) : code (lo p) (hi p) = p := by
  simp [lo, hi, code]

theorem code_le_code {a b a' b' : Fin (k + 1)} (ha : a' ≤ a) (hb : b ≤ b') :
    code a b ≤ code a' b' := by
  have h₁ : (a.rev : ℕ) ≤ a'.rev := Fin.rev_le_rev.2 ha
  have h₂ : (b : ℕ) ≤ b' := hb
  simp only [code, position, Fin.le_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Fin.revPerm_apply, Equiv.refl_apply]
  exact add_le_add h₂ (Nat.mul_le_mul_left _ h₁)

/-- A set of positions is a chain of intervals. -/
def IsChainOfIntervals (s : Finset (Fin (top k + 1))) : Prop :=
  (∀ p ∈ s, lo p ≤ hi p) ∧
    ∀ p ∈ s, ∀ q ∈ s, (lo q ≤ lo p ∧ hi p ≤ hi q) ∨ (lo p ≤ lo q ∧ hi q ≤ hi p)

/-- The comparison of the subdivided simplex with the simplex of positions. -/
def toPositions (k : ℕ) : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⟶ Δ[top k] where
  app d := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => code (low (d := d.unop.len) z i) (high (d := d.unop.len) z i),
      fun _ _ h => code_le_code (low_antitone z h) (high_monotone z h)⟩)
  naturality {d e} θ := by
    ext z
    refine stdSimplex.ext _ _ fun i => ?_
    exact congrArg₂ code (low_map θ.unop z i) (high_map θ.unop z i)

theorem toPositions_apply {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌)
    (i : Fin (d + 1)) : (toPositions k).app _ z i = code (low z i) (high z i) :=
  rfl

theorem ext {d : ℕ} {z z' : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌}
    (h₁ : ∀ i, low z i = low z' i) (h₂ : ∀ i, high z i = high z' i) : z = z' := by
  refine (stdSimplex.objEquiv (n := ⦋k⦌) (m := op (edgewise.obj ⦋d⦌))).injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_)))
  rcases SimplexCategory.exists_copy (m := ⦋d⦌) p with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact h₁ a
  · exact h₂ a

instance mono_toPositions (k : ℕ) : Mono (toPositions.{u} k) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun z z' h => ?_
  obtain ⟨⟨d⟩⟩ := d
  refine ext (fun i => ?_) fun i => ?_
  · simpa [toPositions_apply] using congrArg (fun w : (Δ[top k] : SSet.{u}) _⦋d⦌ => lo (w i)) h
  · simpa [toPositions_apply] using congrArg (fun w : (Δ[top k] : SSet.{u}) _⦋d⦌ => hi (w i)) h

theorem isChainOfIntervals_image {d : ℕ} (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌) :
    IsChainOfIntervals (imageVertexSet (toPositions k) z) := by
  constructor
  · intro p hp
    obtain ⟨i, rfl⟩ := stdSimplex.mem_vertexSet.1 hp
    simpa [toPositions_apply] using low_le_high z i i
  · intro p hp q hq
    obtain ⟨i, rfl⟩ := stdSimplex.mem_vertexSet.1 hp
    obtain ⟨j, rfl⟩ := stdSimplex.mem_vertexSet.1 hq
    simp only [toPositions_apply, lo_code, hi_code]
    rcases le_total i j with h | h
    · exact Or.inl ⟨low_antitone z h, high_monotone z h⟩
    · exact Or.inr ⟨low_antitone z h, high_monotone z h⟩

/-- Every chain of intervals is the vertex set of a nondegenerate simplex. -/
theorem exists_simplex {s : Finset (Fin (top k + 1))} (hs : IsChainOfIntervals s) {d : ℕ}
    (hd : s.card = d + 1) :
    ∃ z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌,
      z ∈ (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).nonDegenerate d ∧
        imageVertexSet (toPositions k) z = s := by
  classical
  let e := s.orderEmbOfFin hd
  have he : ∀ i, e i ∈ s := fun i => Finset.orderEmbOfFin_mem _ hd i
  have hle : ∀ {i j}, i ≤ j → lo (e j) ≤ lo (e i) ∧ hi (e i) ≤ hi (e j) := fun {i j} hij => by
    rcases hs.2 _ (he i) _ (he j) with h | h
    · exact h
    · have hqp : e j ≤ e i := by
        rw [← code_lo_hi (e j), ← code_lo_hi (e i)]
        exact code_le_code h.1 h.2
      rw [e.injective (le_antisymm (e.monotone hij) hqp)]
      exact ⟨le_rfl, le_rfl⟩
  have hlh : ∀ i j, lo (e i) ≤ hi (e j) := fun i j => by
    rcases le_total i j with h | h
    · exact (hs.1 _ (he i)).trans (hle h).2
    · exact (hle h).1.trans (hs.1 _ (he j))
  have hD : ∀ p : Fin ((edgewise.obj ⦋d⦌).len + 1), (p : ℕ) < d + d + 1 + 1 := fun p => p.isLt
  let f : Fin ((edgewise.obj ⦋d⦌).len + 1) → Fin (k + 1) := fun p =>
    if (p : ℕ) ≤ d then lo (e ⟨d - p, by omega⟩)
    else hi (e ⟨(p : ℕ) - (d + 1), by have := hD p; omega⟩)
  have hf : Monotone f := fun p q hpq => by
    have hpq' : (p : ℕ) ≤ q := hpq
    have := hD q
    simp only [f]
    split_ifs with h₁ h₂ h₂
    · exact (hle (Fin.le_def.2 (by dsimp; omega))).1
    · exact hlh _ _
    · omega
    · exact (hle (Fin.le_def.2 (by dsimp; omega))).2
  let z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})) _⦋d⦌ :=
    (stdSimplex.objEquiv (n := ⦋k⦌) (m := op (edgewise.obj ⦋d⦌))).symm
      (SimplexCategory.Hom.mk ⟨f, hf⟩)
  have hz : ∀ i, (toPositions k).app _ z i = e i := fun i => by
    have h₁ : low z i = lo (e i) := by
      change f (leftCopy (m := ⦋d⦌) i) = _
      have := SimplexCategory.leftCopy_val (m := ⦋d⦌) i
      simp only [SimplexCategory.len_mk] at this
      simp only [f]
      rw [if_pos (by omega)]
      exact congrArg (fun j => lo (e j)) (Fin.ext (by simp only [this]; omega))
    have h₂ : high z i = hi (e i) := by
      change f (rightCopy (m := ⦋d⦌) i) = _
      have := SimplexCategory.rightCopy_val (m := ⦋d⦌) i
      simp only [SimplexCategory.len_mk] at this
      simp only [f]
      rw [if_neg (by omega)]
      exact congrArg (fun j => hi (e j)) (Fin.ext (by simp only [this]; omega))
    rw [toPositions_apply, h₁, h₂, code_lo_hi]
  refine ⟨z, (nonDegenerate_iff_of_mono (toPositions k) z).1
    ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2 fun i j h => ?_), ?_⟩
  · rw [hz, hz]
    exact e.strictMono h
  · ext p
    rw [imageVertexSet, stdSimplex.mem_vertexSet]
    simp only [hz]
    exact Set.ext_iff.1 (s.range_orderEmbOfFin hd) p

/-! ### The subcomplexes -/

/-- The subdivided boundary: the chains that leave out an index. -/
def subdividedBoundary (k : ℕ) : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).Subcomplex where
  obj d := {z | ∃ j, ∀ i, low (d := d.unop.len) z i ≠ j ∧ high (d := d.unop.len) z i ≠ j}
  map θ z := fun ⟨j, hj⟩ => ⟨j, fun i =>
    ⟨(low_map θ.unop z i).symm ▸ (hj _).1, (high_map θ.unop z i).symm ▸ (hj _).2⟩⟩

/-- The chains whose left ends leave out an index. -/
def lowBoundary (k : ℕ) : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).Subcomplex where
  obj d := {z | ∃ j, ∀ i, low (d := d.unop.len) z i ≠ j}
  map θ z := fun ⟨j, hj⟩ => ⟨j, fun i => (low_map θ.unop z i).symm ▸ hj _⟩

theorem subdividedBoundary_le_lowBoundary (k : ℕ) :
    subdividedBoundary.{u} k ≤ lowBoundary k :=
  fun _ _ ⟨j, hj⟩ => ⟨j, fun i => (hj i).1⟩

/-- The largest left end in a set of positions. -/
def bottom (s : Finset (Fin (top k + 1))) : Fin (k + 1) := s.sup lo

/-- The largest left end of a position whose right end exceeds the largest left end. -/
def corner (s : Finset (Fin (top k + 1))) : Fin (k + 1) :=
  (s.filter fun p => bottom s < hi p).sup lo

/-- In a chain whose left ends leave out an index but whose ends leave out none, some right end
exceeds the largest left end, and the corner is attained there. -/
theorem exists_corner {s : Finset (Fin (top k + 1))} (hs : IsChainOfIntervals s)
    (hcov : ∀ j, ∃ p ∈ s, lo p = j ∨ hi p = j) (hmiss : ∃ j, ∀ p ∈ s, lo p ≠ j) :
    (∃ p ∈ s, lo p = bottom s) ∧ ∃ q ∈ s, bottom s < hi q ∧ lo q = corner s := by
  obtain ⟨j, hj⟩ := hmiss
  have hne : s.Nonempty := let ⟨p, hp, _⟩ := hcov 0; ⟨p, hp⟩
  obtain ⟨p₀, hp₀, e₀⟩ := Finset.exists_mem_eq_sup s hne lo
  obtain ⟨q, hq, h | h⟩ := hcov j
  · exact absurd h (hj q hq)
  have hbj : bottom s < hi q := by
    have h₁ : lo p₀ ≤ hi q := by
      rcases hs.2 _ hp₀ _ hq with h' | h'
      · exact (hs.1 _ hp₀).trans h'.2
      · exact h'.1.trans (hs.1 _ hq)
    rw [bottom, e₀, h]
    exact lt_of_le_of_ne (h ▸ h₁) (hj p₀ hp₀)
  obtain ⟨r, hr, e⟩ := Finset.exists_mem_eq_sup (s.filter fun p => bottom s < hi p)
    ⟨q, Finset.mem_filter.2 ⟨hq, hbj⟩⟩ lo
  exact ⟨⟨p₀, hp₀, e₀.symm⟩,
    r, (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2, e.symm⟩

/-- The sets of positions outside the subdivided boundary and inside the low boundary. -/
def IsMissingLow (s : Finset (Fin (top k + 1))) : Prop :=
  IsChainOfIntervals s ∧ (∀ j, ∃ p ∈ s, lo p = j ∨ hi p = j) ∧ ∃ j, ∀ p ∈ s, lo p ≠ j

/-- The toggled position. -/
def lowPivot (s : Finset (Fin (top k + 1))) : Fin (top k + 1) := code (corner s) (bottom s)

theorem lowPivot_spec {s : Finset (Fin (top k + 1))} (hs : IsMissingLow s) :
    corner s ≤ bottom s ∧
      ∀ p ∈ s, (lo p ≤ corner s ∧ bottom s ≤ hi p) ∨ (corner s ≤ lo p ∧ hi p ≤ bottom s) := by
  obtain ⟨⟨p₀, hp₀, e₀⟩, q, hq, hbq, eq⟩ := exists_corner hs.1 hs.2.1 hs.2.2
  refine ⟨eq ▸ Finset.le_sup hq, fun p hp => ?_⟩
  by_cases hb : bottom s < hi p
  · exact Or.inl ⟨Finset.le_sup (Finset.mem_filter.2 ⟨hp, hb⟩), hb.le⟩
  · rcases hs.1.2 _ hp _ hq with h | h
    · exact Or.inr ⟨eq ▸ h.1, not_lt.1 hb⟩
    · exact absurd (hbq.trans_le h.2) hb

/-- Toggling the pivot changes neither the largest left end nor the corner. -/
theorem bottom_corner_eq {s t : Finset (Fin (top k + 1))} {x : Fin (top k + 1)}
    (hst : ∀ p, p ≠ x → (p ∈ t ↔ p ∈ s)) (hhi : hi x ≤ bottom s) (hlo : lo x ≤ bottom s)
    (hatt : ∃ p ∈ t, bottom s ≤ lo p) :
    bottom t = bottom s ∧ corner t = corner s := by
  obtain ⟨w, hw, hw'⟩ := hatt
  have hb : bottom t = bottom s := by
    refine le_antisymm (Finset.sup_le fun p hp => ?_) (hw'.trans (Finset.le_sup hw))
    by_cases hpx : p = x
    · exact hpx ▸ hlo
    · exact Finset.le_sup ((hst p hpx).1 hp)
  refine ⟨hb, ?_⟩
  have hfil : (t.filter fun p => bottom t < hi p) = s.filter fun p => bottom s < hi p := by
    ext p
    simp only [Finset.mem_filter, hb]
    by_cases hpx : p = x
    · subst hpx
      simp [not_lt.2 hhi]
    · rw [hst p hpx]
  rw [corner, hfil, corner]

theorem isMissingLow_insert {s : Finset (Fin (top k + 1))} (hs : IsMissingLow s) :
    IsMissingLow (insert (lowPivot s) s) ∧
      lowPivot (insert (lowPivot s) s) = lowPivot s := by
  obtain ⟨⟨p₀, hp₀, e₀⟩, q, hq, -, eq⟩ := exists_corner hs.1 hs.2.1 hs.2.2
  obtain ⟨hle, hcomp⟩ := lowPivot_spec hs
  refine ⟨⟨⟨fun p hp => ?_, fun p hp r hr => ?_⟩, fun j => ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simpa [lowPivot] using hle
    · exact hs.1.1 p hp
  · rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hr with rfl | hr
    · exact Or.inl ⟨le_rfl, le_rfl⟩
    · simpa [lowPivot] using hcomp r hr
    · simpa [lowPivot, or_comm] using hcomp p hp
    · exact hs.1.2 p hp r hr
  · obtain ⟨p, hp, h⟩ := hs.2.1 j
    exact ⟨p, Finset.mem_insert_of_mem hp, h⟩
  · obtain ⟨j, hj⟩ := hs.2.2
    refine ⟨j, fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simpa [lowPivot, ← eq] using hj q hq
    · exact hj p hp
  · obtain ⟨h₁, h₂⟩ := bottom_corner_eq (s := s) (t := insert (lowPivot s) s) (x := lowPivot s)
      (fun p hp => ⟨fun h => (Finset.mem_insert.1 h).resolve_left hp, Finset.mem_insert_of_mem⟩)
      (by simp [lowPivot]) (by simpa [lowPivot] using hle)
      ⟨p₀, Finset.mem_insert_of_mem hp₀, e₀.ge⟩
    rw [lowPivot, h₁, h₂, lowPivot]

theorem isMissingLow_erase {s : Finset (Fin (top k + 1))} (hs : IsMissingLow s) :
    IsMissingLow (s.erase (lowPivot s)) ∧ lowPivot (s.erase (lowPivot s)) = lowPivot s := by
  obtain ⟨⟨p₀, hp₀, e₀⟩, q, hq, hbq, eq⟩ := exists_corner hs.1 hs.2.1 hs.2.2
  obtain ⟨hle, -⟩ := lowPivot_spec hs
  have hqne : q ≠ lowPivot s := fun h => by simp [h, lowPivot] at hbq
  obtain ⟨w, hw, hwne, hwlo⟩ : ∃ w ∈ s, w ≠ lowPivot s ∧ lo w = bottom s := by
    by_cases h : p₀ = lowPivot s
    · exact ⟨q, hq, hqne, by simpa [h, lowPivot, eq] using e₀⟩
    · exact ⟨p₀, hp₀, h, e₀⟩
  refine ⟨⟨⟨fun p hp => hs.1.1 p (Finset.mem_of_mem_erase hp), fun p hp r hr =>
    hs.1.2 p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr)⟩, fun j => ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, h⟩ := hs.2.1 j
    by_cases hpx : p = lowPivot s
    · subst hpx
      rcases h with h | h
      · exact ⟨q, Finset.mem_erase.2 ⟨hqne, hq⟩, Or.inl (by simpa [lowPivot, eq] using h)⟩
      · exact ⟨w, Finset.mem_erase.2 ⟨hwne, hw⟩, Or.inl (by simpa [lowPivot, hwlo] using h)⟩
    · exact ⟨p, Finset.mem_erase.2 ⟨hpx, hp⟩, h⟩
  · obtain ⟨j, hj⟩ := hs.2.2
    exact ⟨j, fun p hp => hj p (Finset.mem_of_mem_erase hp)⟩
  · obtain ⟨h₁, h₂⟩ := bottom_corner_eq (s := s) (t := s.erase (lowPivot s)) (x := lowPivot s)
      (fun p hp => ⟨Finset.mem_of_mem_erase, fun h => Finset.mem_erase.2 ⟨hp, h⟩⟩)
      (by simp [lowPivot]) (by simpa [lowPivot] using hle)
      ⟨w, Finset.mem_erase.2 ⟨hwne, hw⟩, hwlo.ge⟩
    rw [lowPivot, h₁, h₂, lowPivot]

theorem lowRank_lt {s t : Finset (Fin (top k + 1))} (ht : IsMissingLow t)
    (hps : lowPivot s ∉ s) (hne : s ≠ t) (hcard : s.card = t.card)
    (hsub : s ⊆ insert (lowPivot t) t) :
    (bottom s : ℕ) * (k + 1) + corner s < (bottom t : ℕ) * (k + 1) + corner t := by
  have hmem : lowPivot t ∈ s := by
    by_contra h
    refine hne (Finset.eq_of_subset_of_card_le (fun j hj => ?_) hcard.symm.le)
    exact (Finset.mem_insert.1 (hsub hj)).resolve_left fun e => h (e ▸ hj)
  obtain ⟨hle, -⟩ := lowPivot_spec ht
  have hb : bottom s ≤ bottom t := Finset.sup_le fun p hp => by
    rcases Finset.mem_insert.1 (hsub hp) with rfl | hp
    · simpa [lowPivot] using hle
    · exact Finset.le_sup hp
  have h₁ := (corner s).isLt
  have h₃ := (corner t).isLt
  rcases hb.lt_or_eq with hlt | heq
  · have h₂ : (bottom s : ℕ) + 1 ≤ bottom t := hlt
    nlinarith
  · have hcle : corner s ≤ corner t := Finset.sup_le fun p hp => by
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.1 hp
      rcases Finset.mem_insert.1 (hsub hp) with rfl | hp''
      · simp [lowPivot, heq] at hp'
      · exact Finset.le_sup (Finset.mem_filter.2 ⟨hp'', heq ▸ hp'⟩)
    have hclt : corner s < corner t := lt_of_le_of_ne hcle fun e => hps (by
      rw [lowPivot, e, heq]
      exact hmem)
    rw [heq]
    exact Nat.add_lt_add_left hclt _

/-- The subdivided boundary inside the low boundary. -/
abbrev boundaryInLow (k : ℕ) : (lowBoundary.{u} k : SSet.{u}).Subcomplex :=
  (subdividedBoundary k).preimage (lowBoundary k).ι

/-- The toggle data. -/
noncomputable def lowToggle (k : ℕ) :
    LeftToggle ((lowBoundary.{u} k).ι ≫ toPositions k) (boundaryInLow k) where
  Missing := IsMissingLow
  pivot := lowPivot
  rank s := (bottom s : ℕ) * (k + 1) + corner s
  missing_iff {d} y _ := by
    obtain ⟨z, hz⟩ := y
    have hmem : ∀ p, p ∈ imageVertexSet ((lowBoundary.{u} k).ι ≫ toPositions k)
        (⟨z, hz⟩ : (lowBoundary k : SSet.{u}) _⦋d⦌) ↔ ∃ i, code (low z i) (high z i) = p :=
      fun p => stdSimplex.mem_vertexSet
    constructor
    · rintro ⟨-, hcov, -⟩ ⟨j, hj⟩
      obtain ⟨p, hp, h⟩ := hcov j
      obtain ⟨i, rfl⟩ := (hmem p).1 hp
      rcases h with h | h
      · exact (hj i).1 (by simpa using h)
      · exact (hj i).2 (by simpa using h)
    · intro h
      refine ⟨isChainOfIntervals_image z, fun j => ?_, ?_⟩
      · by_contra h'
        refine h ⟨j, fun i => ⟨fun e => h' ⟨_, (hmem _).2 ⟨i, rfl⟩, Or.inl (by simpa using e)⟩,
          fun e => h' ⟨_, (hmem _).2 ⟨i, rfl⟩, Or.inr (by simpa using e)⟩⟩⟩
      · obtain ⟨j, hj⟩ := hz
        refine ⟨j, fun p hp => ?_⟩
        obtain ⟨i, rfl⟩ := (hmem p).1 hp
        simpa using hj i
  exists_simplex {s} hs {d} hd := by
    obtain ⟨z, hz, e⟩ := exists_simplex hs.1 hd
    have hzmem : z ∈ (lowBoundary k).obj (op ⦋d⦌) := by
      obtain ⟨j, hj⟩ := hs.2.2
      refine ⟨j, fun i hi => hj ((toPositions k).app _ z i) ?_ ?_⟩
      · rw [← e]
        exact stdSimplex.mem_vertexSet.2 ⟨i, rfl⟩
      · rw [toPositions_apply, lo_code]
        exact hi
    exact ⟨⟨z, hzmem⟩, (Subcomplex.mem_nonDegenerate_iff _ _).2 hz, e⟩
  insert_mem hs _ := isMissingLow_insert hs
  erase_mem hs _ := isMissingLow_erase hs
  exists_gt {s} hs := by
    obtain ⟨-, q, hq, hbq, eq⟩ := exists_corner hs.1 hs.2.1 hs.2.2
    refine ⟨q, hq, lt_of_le_of_ne ?_ fun e => by simp [← e, lowPivot] at hbq⟩
    rw [← code_lo_hi q, lowPivot, eq]
    exact code_le_code le_rfl hbq.le
  rank_lt _ ht hps _ hne hcard hsub := lowRank_lt ht hps hne hcard hsub

/-- The subdivided boundary is left anodyne in the low boundary. -/
theorem leftAnodyne_lowBoundary (k : ℕ) : leftAnodyne (boundaryInLow.{u} k).ι :=
  (lowToggle k).leftAnodyne

end SSet.Intervals
