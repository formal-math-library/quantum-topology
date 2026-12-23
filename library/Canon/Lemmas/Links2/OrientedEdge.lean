import Canon.Published2.OrientedEdge
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# Oriented edges and points of the glued space

A chain of face pairings carries one ordered pair of vertices of a tetrahedron to another exactly
when the points dividing the two segments in the same ratio, other than one half, are identified.
So the oriented edges of a gluing can be read off in the glued space.

* `Published2.OrientedEdge.eqvGen_glued_iff`: the ordered pairs of vertices that are identified.
* `Published2.OrientedEdge.of_eq_of_iff`: the oriented edges of tetrahedra that are identified.
* `Published2.OrientedEdge.noneReversed_iff`: no edge is folded onto itself exactly when no
  simplex is.
-/

namespace Published2.OrientedEdge

universe u

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- The point of the tetrahedron that divides the segment from the vertex `b` to the vertex `c` in
the ratio `s : 1 - s`. -/
def point (s : unitInterval) (b c : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨(1 - (s : ℝ)) • Pi.single b 1 + (s : ℝ) • Pi.single c 1,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ b) (single_mem_stdSimplex ℝ c)
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩

/-- The barycentric coordinates of a point of an edge. -/
theorem point_apply (s : unitInterval) (b c i : Fin 4) : (point s b c : Fin 4 → ℝ) i =
    (1 - (s : ℝ)) * (if i = b then 1 else 0) + s * if i = c then 1 else 0 := by
  change ((1 - (s : ℝ)) • Pi.single b 1 + (s : ℝ) • Pi.single c 1 : Fin 4 → ℝ) i = _
  simp [Pi.single_apply]

/-- A point of an edge that is neither an end nor the midpoint determines the ends and their
order. -/
theorem point_inj {s : unitInterval} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1 / 2) {b c b' c' : Fin 4}
    (h : point s b c = point s b' c') : b = b' ∧ c = c' := by
  have hb := congrArg (fun p : stdSimplex ℝ (Fin 4) => (p : Fin 4 → ℝ) b) h
  have hc := congrArg (fun p : stdSimplex ℝ (Fin 4) => (p : Fin 4 → ℝ) c) h
  simp only [point_apply, if_true] at hb hc
  split_ifs at hb hc <;> first | exact ⟨‹_›, ‹_›⟩ | (exfalso; linarith)

/-- A face pairing that carries one ordered pair of vertices to another identifies the points of
the two segments. -/
theorem Glued.point {x y : τ × Fin 4 × Fin 4} (h : Glued g x y) (s : unitInterval) :
    g.Glued ⟨x.1, point s x.2.1 x.2.2⟩ ⟨y.1, point s y.2.1 y.2.2⟩ := by
  obtain ⟨a, hb, hc, ht, hb', hc'⟩ := h
  refine ⟨a, ?_, ht, fun i => ?_⟩
  · rw [point_apply, if_neg hb, if_neg hc, mul_zero, mul_zero, add_zero]
  · simp only [point_apply, ← hb', ← hc', EmbeddingLike.apply_eq_iff_eq]

/-- A point that a face pairing identifies with an inner point of a segment is the corresponding
point of a segment to which the pairing carries the first one. -/
theorem exists_glued {x : τ × Fin 4 × Fin 4} {s : unitInterval} (h0 : 0 < (s : ℝ))
    (h1 : (s : ℝ) < 1) {q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : g.Glued ⟨x.1, OrientedEdge.point s x.2.1 x.2.2⟩ q) :
    ∃ y, Glued g x y ∧ q = ⟨y.1, OrientedEdge.point s y.2.1 y.2.2⟩ := by
  obtain ⟨a, ha, ht, hq⟩ := h
  rw [point_apply] at ha
  have hb : a ≠ x.2.1 := fun h => by
    rw [if_pos h] at ha
    split_ifs at ha <;> linarith
  have hc : a ≠ x.2.2 := fun h => by
    rw [if_pos h] at ha
    split_ifs at ha <;> linarith
  refine ⟨(_, g.vertexMap (x.1, a) x.2.1, g.vertexMap (x.1, a) x.2.2), ⟨a, hb, hc, rfl, rfl, rfl⟩,
    ?_⟩
  obtain ⟨t, q⟩ := q
  obtain rfl : _ = t := ht
  refine congrArg (Sigma.mk _) (Subtype.ext (funext fun i => ?_))
  obtain ⟨i, rfl⟩ := (g.vertexMap (x.1, a)).surjective i
  refine (hq i).trans ?_
  simp only [point_apply]
  change _ = (OrientedEdge.point s _ _ : Fin 4 → ℝ) _
  simp only [point_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The face pairings go both ways. -/
theorem Glued.symm {x y : τ × Fin 4 × Fin 4} (h : Glued g x y) : Glued g y x := by
  obtain ⟨a, hb, hc, ht, hb', hc'⟩ := h
  have hp : (y.1, g.vertexMap (x.1, a) a) = g.partner (x.1, a) :=
    Prod.ext ht.symm (g.vertexMap_self (x.1, a))
  refine ⟨g.vertexMap (x.1, a) a, ?_, ?_, ?_, ?_, ?_⟩
  · exact hb' ▸ (g.vertexMap (x.1, a)).injective.ne hb
  · exact hc' ▸ (g.vertexMap (x.1, a)).injective.ne hc
  · rw [hp, g.partner_partner]
  · rw [hp, g.vertexMap_partner, ← hb']
    exact (g.vertexMap (x.1, a)).symm_apply_apply _
  · rw [hp, g.vertexMap_partner, ← hc']
    exact (g.vertexMap (x.1, a)).symm_apply_apply _

private theorem glued_symm {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    g.Glued q p := by
  obtain ⟨a, ha, ht, hq⟩ := h
  have hp : (q.1, g.vertexMap (p.1, a) a) = g.partner (p.1, a) :=
    Prod.ext ht.symm (g.vertexMap_self (p.1, a))
  refine ⟨g.vertexMap (p.1, a) a, (hq a).trans ha, ?_, fun c => ?_⟩
  · rw [hp, g.partner_partner]
  · obtain ⟨c, rfl⟩ := (g.vertexMap (p.1, a)).surjective c
    rw [hp, g.vertexMap_partner, hq]
    exact congrArg (p.2 : Fin 4 → ℝ) ((g.vertexMap (p.1, a)).symm_apply_apply c)

private theorem exists_eqvGen {s : unitInterval} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1)
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : Relation.EqvGen g.Glued p q) :
    (∀ x : τ × Fin 4 × Fin 4, p = ⟨x.1, point s x.2.1 x.2.2⟩ →
      ∃ y : τ × Fin 4 × Fin 4, Relation.EqvGen (Glued g) x y ∧
        q = ⟨y.1, point s y.2.1 y.2.2⟩) ∧
      ∀ y : τ × Fin 4 × Fin 4, q = ⟨y.1, point s y.2.1 y.2.2⟩ →
        ∃ x : τ × Fin 4 × Fin 4, Relation.EqvGen (Glued g) x y ∧
          p = ⟨x.1, point s x.2.1 x.2.2⟩ := by
  induction h with
  | rel p q h =>
    refine ⟨?_, ?_⟩
    · rintro x rfl
      obtain ⟨y, hy, h⟩ := exists_glued h0 h1 h
      exact ⟨y, .rel _ _ hy, h⟩
    · rintro y rfl
      obtain ⟨x, hx, h⟩ := exists_glued h0 h1 (glued_symm h)
      exact ⟨x, .symm _ _ (.rel _ _ hx), h⟩
  | refl p => exact ⟨fun x hx => ⟨x, .refl _, hx⟩, fun y hy => ⟨y, .refl _, hy⟩⟩
  | symm p q _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, h⟩ := ih.2 x hx
      exact ⟨y, .symm _ _ hy, h⟩
    · obtain ⟨x, hx, h⟩ := ih.1 y hy
      exact ⟨x, .symm _ _ hx, h⟩
  | trans p q r _ _ ih ih' =>
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨y, hy, h⟩ := ih.1 x hx
      obtain ⟨z, hz, h'⟩ := ih'.1 y h
      exact ⟨z, .trans _ _ _ hy hz, h'⟩
    · obtain ⟨y, hy, h⟩ := ih'.2 z hz
      obtain ⟨x, hx, h'⟩ := ih.2 y h
      exact ⟨x, .trans _ _ _ hx hy, h'⟩

/-- A chain of face pairings carries one ordered pair of vertices to another exactly when it
identifies the points that divide the two segments in one ratio other than one half. -/
theorem eqvGen_glued_iff {s : unitInterval} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1 / 2)
    (x y : τ × Fin 4 × Fin 4) : Relation.EqvGen (Glued g) x y ↔
      Quot.mk g.Glued ⟨x.1, point s x.2.1 x.2.2⟩ = Quot.mk g.Glued ⟨y.1, point s y.2.1 y.2.2⟩ := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Quot.sound (h.point s)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h
    obtain ⟨z, hz, h'⟩ := (exists_eqvGen h0 (by linarith) (Quot.eqvGen_exact h)).1 x rfl
    obtain ⟨ht, hp⟩ := Sigma.mk.inj_iff.1 h'
    obtain ⟨hb, hc⟩ := point_inj h0 h1 (eq_of_heq hp)
    rwa [show y = z from Prod.ext ht (Prod.ext hb hc)]

/-- The ends of a pair stay different, or equal, under the face pairings. -/
theorem ne_iff_of_eqvGen {x y : τ × Fin 4 × Fin 4} (h : Relation.EqvGen (Glued g) x y) :
    x.2.1 ≠ x.2.2 ↔ y.2.1 ≠ y.2.2 := by
  induction h with
  | rel x y h =>
    obtain ⟨a, -, -, -, hb, hc⟩ := h
    rw [← hb, ← hc]
    exact (g.vertexMap (x.1, a)).injective.ne_iff.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two oriented edges of tetrahedra have the same image exactly when a chain of face pairings
carries one to the other. -/
theorem of_eq_of_iff {t t' : τ} {b c b' c' : Fin 4} (h : b ≠ c) (h' : b' ≠ c') :
    of g t h = of g t' h' ↔ Relation.EqvGen (Glued g) (t, b, c) (t', b', c') := by
  refine Quot.eq.trans ⟨fun H => ?_, fun H => ?_⟩
  · suffices ∀ x y : {x : τ × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2},
        Relation.EqvGen (fun x y : {x : τ × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2} => Glued g x y) x y →
          Relation.EqvGen (Glued g) x y from this _ _ H
    intro x y H
    induction H with
    | rel _ _ h => exact .rel _ _ h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · suffices ∀ x y : τ × Fin 4 × Fin 4, Relation.EqvGen (Glued g) x y →
        ∀ (hx : x.2.1 ≠ x.2.2) (hy : y.2.1 ≠ y.2.2),
          Relation.EqvGen (fun x y : {x : τ × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2} => Glued g x y)
            ⟨x, hx⟩ ⟨y, hy⟩ from this _ _ H h h'
    intro x y H
    induction H with
    | rel _ _ h => exact fun _ _ => .rel _ _ h
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ ih => exact fun hx hy => .symm _ _ (ih hy hx)
    | trans _ _ _ h _ ih ih' =>
      exact fun hx hz => .trans _ _ _ (ih hx ((ne_iff_of_eqvGen h).1 hx)) (ih' _ hz)

/-- No edge is reversed exactly when no chain of face pairings exchanges two vertices of a
tetrahedron. -/
theorem noneReversed_iff_eqvGen : NoneReversed g ↔
    ∀ t b c, b ≠ c → ¬ Relation.EqvGen (Glued g) (t, b, c) (t, c, b) := by
  refine ⟨fun h t b c hbc h' => h (of g t hbc) ((of_eq_of_iff _ _).2 h').symm, fun h e => ?_⟩
  obtain ⟨⟨⟨t, b, c⟩, hbc⟩, rfl⟩ := Quot.exists_rep e
  exact fun h' => h t b c hbc ((of_eq_of_iff hbc hbc.symm).1 h'.symm)

private theorem exists_pair : ∀ a a' : Fin 4, a ≠ a' →
    ∃ b c : Fin 4, b ≠ c ∧ ∀ i, i ≠ b → i ≠ c → i = a ∨ i = a' := by
  decide

/-- A point of a tetrahedron with two vanishing coordinates lies on an edge. -/
theorem exists_eq_point {x : stdSimplex ℝ (Fin 4)} {a a' : Fin 4} (hne : a ≠ a')
    (ha : (x : Fin 4 → ℝ) a = 0) (ha' : (x : Fin 4 → ℝ) a' = 0) :
    ∃ s b c, b ≠ c ∧ x = point s b c := by
  obtain ⟨b, c, hbc, h⟩ := exists_pair a a' hne
  have h0 : ∀ i, i ≠ b → i ≠ c → (x : Fin 4 → ℝ) i = 0 := fun i hb hc => by
    rcases h i hb hc with rfl | rfl
    exacts [ha, ha']
  have hsum : (x : Fin 4 → ℝ) b + (x : Fin 4 → ℝ) c = 1 := by
    rw [← Finset.sum_pair hbc, ← x.2.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h0 i
      (fun h => hi (h ▸ Finset.mem_insert_self _ _))
      fun h => hi (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb0 : 0 ≤ (x : Fin 4 → ℝ) b := x.2.1 b
  refine ⟨⟨(x : Fin 4 → ℝ) c, x.2.1 c, by linarith⟩, b, c, hbc, Subtype.ext (funext fun i => ?_)⟩
  change (x : Fin 4 → ℝ) i = (point _ b c : Fin 4 → ℝ) i
  rw [point_apply]
  by_cases hb : i = b
  · subst hb
    rw [if_pos rfl, if_neg hbc]
    linarith
  · by_cases hc : i = c
    · subst hc
      rw [if_neg hb, if_pos rfl]
      ring
    · rw [if_neg hb, if_neg hc, h0 i hb hc]
      ring

private theorem eq_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q)
    (hp : ∀ a a', (p.2 : Fin 4 → ℝ) a = 0 → (p.2 : Fin 4 → ℝ) a' = 0 → a = a') :
    (∀ a a', (q.2 : Fin 4 → ℝ) a = 0 → (q.2 : Fin 4 → ℝ) a' = 0 → a = a') ∧
      ∀ r, g.Glued q r → r = p := by
  obtain ⟨a, ha, ht, hq⟩ := h
  have hq' : ∀ c c', (q.2 : Fin 4 → ℝ) c = 0 → (q.2 : Fin 4 → ℝ) c' = 0 → c = c' := by
    intro c c' hc hc'
    obtain ⟨b, rfl⟩ := (g.vertexMap (p.1, a)).surjective c
    obtain ⟨b', rfl⟩ := (g.vertexMap (p.1, a)).surjective c'
    rw [hq] at hc hc'
    rw [hp b b' hc hc']
  refine ⟨hq', ?_⟩
  rintro r ⟨a', ha', ht', hr⟩
  obtain rfl : a' = g.vertexMap (p.1, a) a := hq' _ _ ha' ((hq a).trans ha)
  have hpart : (q.1, g.vertexMap (p.1, a) a) = g.partner (p.1, a) :=
    Prod.ext ht.symm (g.vertexMap_self (p.1, a))
  rw [hpart, g.partner_partner] at ht'
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := r
  obtain rfl : t = t' := ht'
  refine congrArg (Sigma.mk t) (Subtype.ext (funext fun c => ?_))
  have h := hr (g.vertexMap (t, a) c)
  rw [hpart, g.vertexMap_partner] at h
  refine Eq.trans ?_ (h.trans (hq c))
  exact congrArg (y : Fin 4 → ℝ) ((g.vertexMap (t, a)).symm_apply_apply c).symm

/-- A point that lies on no edge of its tetrahedron is identified with one other point at most. -/
private theorem eq_or_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen g.Glued p q) :
    ((∀ a a', (p.2 : Fin 4 → ℝ) a = 0 → (p.2 : Fin 4 → ℝ) a' = 0 → a = a') ↔
      ∀ a a', (q.2 : Fin 4 → ℝ) a = 0 → (q.2 : Fin 4 → ℝ) a' = 0 → a = a') ∧
    ((∀ a a', (p.2 : Fin 4 → ℝ) a = 0 → (p.2 : Fin 4 → ℝ) a' = 0 → a = a') →
      q = p ∨ g.Glued p q) := by
  induction h with
  | rel p q h =>
    exact ⟨⟨fun hp => (eq_of_glued h hp).1, fun hq => (eq_of_glued (glued_symm h) hq).1⟩,
      fun _ => .inr h⟩
  | refl p => exact ⟨Iff.rfl, fun _ => .inl rfl⟩
  | symm p q _ ih =>
    exact ⟨ih.1.symm, fun hq => (ih.2 (ih.1.2 hq)).imp Eq.symm glued_symm⟩
  | trans p q r _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hp => ?_⟩
    rcases ih.2 hp with rfl | h
    · exact ih'.2 hp
    · rcases ih'.2 (ih.1.1 hp) with rfl | h'
      · exact .inr h
      · exact .inl ((eq_of_glued h hp).2 r h')

private theorem ext_of_ne {x y : stdSimplex ℝ (Fin 4)} (b : Fin 4)
    (h : ∀ i, i ≠ b → (x : Fin 4 → ℝ) i = (y : Fin 4 → ℝ) i) : x = y := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : i = b
  · subst hi
    have hx := Fintype.sum_eq_add_sum_compl i (x : Fin 4 → ℝ)
    have hy := Fintype.sum_eq_add_sum_compl i (y : Fin 4 → ℝ)
    have hxy : ∑ j ∈ {i}ᶜ, (x : Fin 4 → ℝ) j = ∑ j ∈ {i}ᶜ, (y : Fin 4 → ℝ) j :=
      Finset.sum_congr rfl fun j hj => h j (by simpa using hj)
    have h1 : ∑ j, (x : Fin 4 → ℝ) j = 1 := x.2.2
    have h2 : ∑ j, (y : Fin 4 → ℝ) j = 1 := y.2.2
    change (x : Fin 4 → ℝ) i = (y : Fin 4 → ℝ) i
    linarith
  · exact h i hi

/-- No edge is identified with itself in the opposite orientation exactly when no simplex is folded
onto itself, that is, when the projection of the tetrahedra to the glued space is injective on the
interior of each simplex. -/
theorem noneReversed_iff : NoneReversed g ↔ g.InjectiveOnInteriors := by
  rw [noneReversed_iff_eqvGen]
  refine ⟨fun h t x y hxy hq => ?_, fun h t b c hbc h' => hbc ?_⟩
  · have hq' := Quot.eqvGen_exact hq
    by_cases hx : ∀ a a', (x : Fin 4 → ℝ) a = 0 → (x : Fin 4 → ℝ) a' = 0 → a = a'
    · rcases (eq_or_glued hq').2 hx with h | ⟨a, ha, ht, hy⟩
      · exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm
      · have ha' : g.vertexMap (t, a) a = a := hx _ _ ((hxy _).2 ((hy a).trans ha)) ha
        exact absurd (Prod.ext ht ((g.vertexMap_self (t, a)).symm.trans ha')) (g.partner_ne (t, a))
    · push Not at hx
      obtain ⟨a, a', ha, ha', hne⟩ := hx
      obtain ⟨s, b, c, hbc, rfl⟩ := exists_eq_point hne ha ha'
      simp only [point_apply] at hxy
      by_cases h0 : (s : ℝ) = 0
      · refine ext_of_ne b fun i hi => ?_
        have hi0 := (hxy i).1 (by rw [if_neg hi, h0]; ring)
        rw [hi0, point_apply, if_neg hi, h0]
        ring
      by_cases h1 : (s : ℝ) = 1
      · refine ext_of_ne c fun i hi => ?_
        have hi0 := (hxy i).1 (by rw [if_neg hi, h1]; ring)
        rw [hi0, point_apply, if_neg hi, h1]
        ring
      have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm h0)
      have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h1
      obtain ⟨⟨t', b', c'⟩, hy, h'⟩ := (exists_eqvGen h0 h1 hq').1 (t, b, c) rfl
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 h'
      obtain rfl := eq_of_heq hp
      have hbc' : b' ≠ c' := (ne_iff_of_eqvGen hy).1 hbc
      have hb' := mt (hxy b').1
      have hc' := mt (hxy c').1
      simp only [point_apply, if_true, if_neg hbc', if_neg hbc'.symm] at hb' hc'
      have hb : b' = b ∨ b' = c := by
        by_contra! hn
        exact hb' (by linarith) (by rw [if_neg hn.1, if_neg hn.2]; ring)
      have hc : c' = b ∨ c' = c := by
        by_contra! hn
        exact hc' (by linarith) (by rw [if_neg hn.1, if_neg hn.2]; ring)
      rcases hb with rfl | rfl
      · rw [hc.resolve_left hbc'.symm]
      · obtain rfl := hc.resolve_right hbc'.symm
        exact absurd hy (h _ _ _ hbc)
  · let s : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    have h0 : 0 < (s : ℝ) := by norm_num [s]
    have h1 : (s : ℝ) < 1 / 2 := by norm_num [s]
    refine (point_inj h0 h1 (h t _ _ (fun i => ?_) ((eqvGen_glued_iff h0 h1 _ _).1 h'))).1
    simp only [point_apply]
    split_ifs <;> norm_num [s]

end Published2.OrientedEdge
