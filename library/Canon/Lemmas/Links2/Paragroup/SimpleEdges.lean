import Canon.Published2.Paragroup.FourGraphs

/-!
# Connections on four graphs without multiple edges

When no two vertices are joined by more than one edge, a cell is determined by its four corners, so
a connection is a function of four vertices and biunitarity is a condition on finite sums over
vertices.  This file also extends values that are given only on the cells with left edge between
`V₀` and `V₂` to the mirrored cells.

## Main results

* `Published2.Paragroup.FourGraphs.IsSimple`: there are no multiple edges.
* `Published2.Paragroup.FourGraphs.isBiunitary_of_corners`: biunitarity as sums over vertices.
* `Published2.Paragroup.FourGraphs.Connection.renormalized`: extension to the mirrored cells.
-/

open scoped ComplexConjugate Matrix

namespace Published2.Paragroup.FourGraphs

variable {V W : Type} {Γ : FourGraphs V W}

/-- No two vertices of the four graphs are joined by more than one edge. -/
structure IsSimple (Γ : FourGraphs V W) : Prop where
  /-- The upper graph has no multiple edges. -/
  upper : ∀ a b, Γ.upper.adj a b ≤ 1
  /-- The lower graph has no multiple edges. -/
  lower : ∀ c d, Γ.lower.adj c d ≤ 1
  /-- There are no multiple vertical edges. -/
  vertical : ∀ a c, Fintype.card (Γ.Edge a c) ≤ 1

theorem IsSimple.subsingleton_edge (h : Γ.IsSimple) (a : V) (c : W) : Subsingleton (Γ.Edge a c) :=
  Fintype.card_le_one_iff_subsingleton.1 (h.vertical a c)

theorem IsSimple.subsingleton_upper (h : Γ.IsSimple) (a b : V) :
    Subsingleton (Fin (Γ.upper.adj a b)) :=
  Fintype.card_le_one_iff_subsingleton.1 (by simpa using h.upper a b)

theorem IsSimple.subsingleton_lower (h : Γ.IsSimple) (c d : W) :
    Subsingleton (Fin (Γ.lower.adj c d)) :=
  Fintype.card_le_one_iff_subsingleton.1 (by simpa using h.lower c d)

/-- The connection that agrees with `α` on the cells whose upper left corner lies in `V₀`, with the
mirrored cells given by renormalisation. -/
noncomputable def Connection.renormalized (α : Γ.Connection) : Γ.Connection :=
  fun a b c d k m n l =>
    if Γ.upper.side a = false then α k m n l
    else (√(Γ.upperWeight b * Γ.lowerWeight c / (Γ.upperWeight a * Γ.lowerWeight d)) : ℝ) *
      conj (α (k.cast (Γ.upper.adj_comm a b)) n m (l.cast (Γ.lower.adj_comm c d)))

/-- The extended connection satisfies renormalisation. -/
theorem Connection.renormalized_cast (α : Γ.Connection) ⦃a b : V⦄ ⦃c d : W⦄
    (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c) (n : Γ.Edge b d) (l : Fin (Γ.lower.adj c d)) :
    α.renormalized (k.cast (Γ.upper.adj_comm a b)) n m (l.cast (Γ.lower.adj_comm c d)) =
      (√(Γ.upperWeight a * Γ.lowerWeight d / (Γ.upperWeight b * Γ.lowerWeight c)) : ℝ) *
        conj (α.renormalized k m n l) := by
  have hab : Γ.upper.side a ≠ Γ.upper.side b := Γ.upper.side_ne a b k.pos.ne'
  unfold Connection.renormalized
  cases ha : Γ.upper.side a
  · have hb : Γ.upper.side b ≠ false := fun h => hab (ha.trans h.symm)
    rw [if_neg hb, if_pos rfl]
    rfl
  · have hb : Γ.upper.side b = false := by
      cases h : Γ.upper.side b
      · rfl
      · exact absurd (ha.trans h.symm) hab
    rw [if_pos hb, if_neg (by decide), map_mul, Complex.conj_ofReal, Complex.conj_conj,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul]
    · have h1 := (Γ.upperWeight_pos a).ne'
      have h2 := (Γ.upperWeight_pos b).ne'
      have h3 := (Γ.lowerWeight_pos c).ne'
      have h4 := (Γ.lowerWeight_pos d).ne'
      have : Γ.upperWeight a * Γ.lowerWeight d / (Γ.upperWeight b * Γ.lowerWeight c) *
          (Γ.upperWeight b * Γ.lowerWeight c / (Γ.upperWeight a * Γ.lowerWeight d)) = 1 := by
        field_simp
      rw [this, Real.sqrt_one, Complex.ofReal_one, one_mul]
    · have h1 := Γ.upperWeight_pos a
      have h2 := Γ.upperWeight_pos b
      have h3 := Γ.lowerWeight_pos c
      have h4 := Γ.lowerWeight_pos d
      positivity

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- The product of two rows of a block, when the values are given by a function of the corners. -/
theorem block_mul_conjTranspose_apply (α : Γ.Connection) (f : V → V → W → W → ℂ)
    (hα : ∀ ⦃a b : V⦄ ⦃c d : W⦄ (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c) (n : Γ.Edge b d)
      (l : Fin (Γ.lower.adj c d)), α k m n l = f a b c d) (a : V) (d : W)
    (x y : Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d)) :
    (α.block a d * (α.block a d)ᴴ) x y = ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) *
      (f a b x.1 d * conj (f a b y.1 d)) := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f a b x.1 d * conj (f a b y.1 d))]
  · simp [Fintype.card_prod]
  · rintro ⟨k, n⟩ -
    simp [Connection.block, Matrix.conjTranspose_apply, hα]

/-- Biunitarity of a connection on four graphs without multiple edges, whose values are given by a
function `f` of the four corners: the two unitarity conditions are sums over the fourth corner. -/
theorem isBiunitary_of_corners (h : Γ.IsSimple) (α : Γ.Connection) (f : V → V → W → W → ℂ)
    (hα : ∀ ⦃a b : V⦄ ⦃c d : W⦄ (k : Fin (Γ.upper.adj a b)) (m : Γ.Edge a c) (n : Γ.Edge b d)
      (l : Fin (Γ.lower.adj c d)), α k m n l = f a b c d)
    (hrow : ∀ a d c c', Fintype.card (Γ.Edge a c) * Γ.lower.adj c d ≠ 0 →
      Fintype.card (Γ.Edge a c') * Γ.lower.adj c' d ≠ 0 →
      ∑ b, (Γ.upper.adj a b * Fintype.card (Γ.Edge b d) : ℂ) * (f a b c d * conj (f a b c' d)) =
        if c = c' then 1 else 0)
    (hcol : ∀ a d b b', Γ.upper.adj a b * Fintype.card (Γ.Edge b d) ≠ 0 →
      Γ.upper.adj a b' * Fintype.card (Γ.Edge b' d) ≠ 0 →
      ∑ c, (Fintype.card (Γ.Edge a c) * Γ.lower.adj c d : ℂ) * (conj (f a b c d) * f a b' c d) =
        if b = b' then 1 else 0)
    (hmirror : ∀ a b c d, Γ.upper.adj a b * Fintype.card (Γ.Edge a c) * Fintype.card (Γ.Edge b d) *
      Γ.lower.adj c d ≠ 0 → f b a d c =
        (√(Γ.upperWeight a * Γ.lowerWeight d / (Γ.upperWeight b * Γ.lowerWeight c)) : ℝ) *
          conj (f a b c d)) :
    α.IsBiunitary where
  block_mul_conjTranspose a d := by
    ext ⟨c, m, l⟩ ⟨c', m', l'⟩
    have hc : Fintype.card (Γ.Edge a c) * Γ.lower.adj c d ≠ 0 :=
      mul_ne_zero ((Fintype.card_pos_iff.2 ⟨m⟩).ne') (l.pos).ne'
    have hc' : Fintype.card (Γ.Edge a c') * Γ.lower.adj c' d ≠ 0 :=
      mul_ne_zero ((Fintype.card_pos_iff.2 ⟨m'⟩).ne') (l'.pos).ne'
    have key := hrow a d c c' hc hc'
    have hone : (1 : Matrix (Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d))
        (Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d)) ℂ) ⟨c, m, l⟩ ⟨c', m', l'⟩ =
        if c = c' then 1 else 0 := by
      rw [Matrix.one_apply]
      refine if_congr ⟨fun e => congrArg Sigma.fst e, ?_⟩ rfl rfl
      rintro rfl
      have := h.subsingleton_edge a c
      have := h.subsingleton_lower c d
      rw [Subsingleton.elim m m', Subsingleton.elim l l']
    rw [hone, ← key, block_mul_conjTranspose_apply α f hα]
  conjTranspose_mul_block a d := by
    ext ⟨b, k, n⟩ ⟨b', k', n'⟩
    have hb : Γ.upper.adj a b * Fintype.card (Γ.Edge b d) ≠ 0 :=
      mul_ne_zero (k.pos).ne' ((Fintype.card_pos_iff.2 ⟨n⟩).ne')
    have hb' : Γ.upper.adj a b' * Fintype.card (Γ.Edge b' d) ≠ 0 :=
      mul_ne_zero (k'.pos).ne' ((Fintype.card_pos_iff.2 ⟨n'⟩).ne')
    have key := hcol a d b b' hb hb'
    have hone : (1 : Matrix (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d)
        (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) ℂ) ⟨b, k, n⟩ ⟨b', k', n'⟩ =
        if b = b' then 1 else 0 := by
      rw [Matrix.one_apply]
      refine if_congr ⟨fun e => congrArg Sigma.fst e, ?_⟩ rfl rfl
      rintro rfl
      have := h.subsingleton_edge b d
      have := h.subsingleton_upper a b
      rw [Subsingleton.elim k k', Subsingleton.elim n n']
    rw [hone, ← key, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => conj (f a b c d) * f a b' c d)]
    · simp [Fintype.card_prod]
    · rintro ⟨m, l⟩ -
      simp [Connection.block, Matrix.conjTranspose_apply, hα]
  renormalization a b c d k m n l := by
    rw [hα, hα]
    exact hmirror a b c d (mul_ne_zero (mul_ne_zero (mul_ne_zero k.pos.ne'
      ((Fintype.card_pos_iff.2 ⟨m⟩).ne')) ((Fintype.card_pos_iff.2 ⟨n⟩).ne')) l.pos.ne')

end Published2.Paragroup.FourGraphs
