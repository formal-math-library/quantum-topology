import Canon.Lemmas.KazhdanWenzl.PieriPath

/-!
# Idempotents along paths with one endpoint are retracts of each other

Let `A m` be a tower of monoids with maps `ι m : A m → A (m + 1)`, and let `p s ∈ A m` be
idempotents labelled by the paths `s` of a graded graph, such that the idempotent of a path
`s` followed by an edge is `ι (p s)` times an element that commutes with the image of `ι` and
depends only on the edge. If the idempotents of two paths that differ in their last two steps
are retracts of each other, then so are the idempotents of any two paths with the same
endpoint: `p s * u * p s' * u' * p s = p s` for suitable `u`, `u'`.

This is the step from the local exchange of two cells to the isomorphism of the summands of
the tensor powers cut out by two paths to one diagram.
-/

namespace KazhdanWenzl

namespace PieriPath

variable {I : ℕ → Type} {edge : ∀ m, I m → I (m + 1) → Prop}

/-- Being a retract is transitive: if `e = e u e' u' e` and `e' = e' v e'' v' e'`, then
`e = e w e'' w' e` for suitable `w`, `w'`. -/
theorem exists_mul_eq_self_trans {M : Type*} [Monoid M] {e e' e'' : M}
    (h : ∃ u u' : M, e * u * e' * u' * e = e) (h' : ∃ v v' : M, e' * v * e'' * v' * e' = e') :
    ∃ w w' : M, e * w * e'' * w' * e = e := by
  obtain ⟨u, u', hu⟩ := h
  obtain ⟨v, v', hv⟩ := h'
  refine ⟨u * e' * v, v' * e' * u', ?_⟩
  calc e * (u * e' * v) * e'' * (v' * e' * u') * e
      = e * u * (e' * v * e'' * v' * e') * u' * e := by simp only [mul_assoc]
    _ = e := by rw [hv, hu]

variable {A : ℕ → Type*} [∀ m, Monoid (A m)] (ι : ∀ m, A m →* A (m + 1))
  (p : ∀ (m : ℕ) (i : I m), PieriPath edge m i → A m)

/-- If the idempotent of a path `t` is a retract of that of a path `t'` with the same endpoint,
the same holds for the two paths followed by one edge. -/
theorem exists_mul_eq_self_succ (hidem : ∀ m i s, p m i s * p m i s = p m i s)
    (hrec : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j), ∃ y : A (m + 1),
      (∀ a : A m, ι m a * y = y * ι m a) ∧
        ∀ s, p (m + 1) j ⟨⟨i, h⟩, s⟩ = ι m (p m i s) * y)
    (m : ℕ) (i : I m) (j : I (m + 1)) (h : edge m i j) (t t' : PieriPath edge m i)
    (ht : ∃ u u' : A m, p m i t * u * p m i t' * u' * p m i t = p m i t) :
    ∃ u u' : A (m + 1), p (m + 1) j ⟨⟨i, h⟩, t⟩ * u * p (m + 1) j ⟨⟨i, h⟩, t'⟩ * u' *
      p (m + 1) j ⟨⟨i, h⟩, t⟩ = p (m + 1) j ⟨⟨i, h⟩, t⟩ := by
  obtain ⟨u, u', hu⟩ := ht
  obtain ⟨y, hy, hp⟩ := hrec m i j h
  refine ⟨ι m u, ι m u', ?_⟩
  have hyc : ∀ a, y * ι m a = ι m a * y := fun a => (hy a).symm
  have hyc' : ∀ a (b : A (m + 1)), y * (ι m a * b) = ι m a * (y * b) := fun a b => by
    rw [← mul_assoc, hyc, mul_assoc]
  have hPP : ι m (p m i t) * ι m (p m i t) = ι m (p m i t) := by rw [← map_mul, hidem]
  have h3 : ι m (p m i t) * (y * y) = ι m (p m i t) * y := by
    have h4 := hidem (m + 1) j ⟨⟨i, h⟩, t⟩
    rw [hp] at h4
    calc ι m (p m i t) * (y * y)
        = ι m (p m i t) * ι m (p m i t) * (y * y) := by rw [hPP]
      _ = ι m (p m i t) * y * (ι m (p m i t) * y) := by simp only [mul_assoc, hyc']
      _ = ι m (p m i t) * y := h4
  have hu' : ι m (p m i t) * (ι m u * (ι m (p m i t') * (ι m u' * ι m (p m i t)))) =
      ι m (p m i t) := by
    have h5 := congrArg (ι m) hu
    simpa only [map_mul, mul_assoc] using h5
  rw [hp, hp]
  calc ι m (p m i t) * y * ι m u * (ι m (p m i t') * y) * ι m u' * (ι m (p m i t) * y)
      = ι m (p m i t) * (ι m u * (ι m (p m i t') * (ι m u' * ι m (p m i t)))) *
          (y * (y * y)) := by simp only [mul_assoc, hyc, hyc']
    _ = ι m (p m i t) * (y * (y * y)) := by rw [hu']
    _ = ι m (p m i t) * (y * y) * y := by simp only [mul_assoc]
    _ = ι m (p m i t) * y := by rw [h3, mul_assoc, h3]

/-- **Idempotents of paths with one endpoint are retracts of each other.** Let there be one
label of level `0`, a path to every label, and a common predecessor of any two different
predecessors of one label. Let the `p s` be idempotents, the idempotent of a path followed by
an edge being `ι (p s) * y` with `y` commuting with the image of `ι` and depending only on the
edge, and let the idempotents of two paths that differ only in their last but one label be
retracts of each other. Then the idempotents of two paths to the same label are retracts of
each other. -/
theorem exists_mul_eq_self [Subsingleton (I 0)]
    (hpath : ∀ m (i : I m), Nonempty (PieriPath edge m i))
    (hmeet : ∀ m (i i' : I (m + 1)) (j : I (m + 2)), edge (m + 1) i j → edge (m + 1) i' j →
      i ≠ i' → ∃ k : I m, edge m k i ∧ edge m k i')
    (hidem : ∀ m i s, p m i s * p m i s = p m i s)
    (hrec : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j), ∃ y : A (m + 1),
      (∀ a : A m, ι m a * y = y * ι m a) ∧
        ∀ s, p (m + 1) j ⟨⟨i, h⟩, s⟩ = ι m (p m i s) * y)
    (hswap : ∀ m (k : I m) (i i' : I (m + 1)) (j : I (m + 2)) (h₁ : edge m k i)
      (h₂ : edge (m + 1) i j) (h₁' : edge m k i') (h₂' : edge (m + 1) i' j), i ≠ i' →
      ∀ r : PieriPath edge m k, ∃ x x' : A (m + 2),
        p (m + 2) j ⟨⟨i, h₂⟩, ⟨⟨k, h₁⟩, r⟩⟩ * x * p (m + 2) j ⟨⟨i', h₂'⟩, ⟨⟨k, h₁'⟩, r⟩⟩ * x' *
          p (m + 2) j ⟨⟨i, h₂⟩, ⟨⟨k, h₁⟩, r⟩⟩ = p (m + 2) j ⟨⟨i, h₂⟩, ⟨⟨k, h₁⟩, r⟩⟩)
    (m : ℕ) (i : I m) (s s' : PieriPath edge m i) :
    ∃ u u' : A m, p m i s * u * p m i s' * u' * p m i s = p m i s := by
  induction m with
  | zero =>
    have e : s' = s := Subsingleton.elim (α := Unit) s' s
    exact ⟨1, 1, by rw [e, mul_one, mul_one, hidem, hidem]⟩
  | succ m ih =>
    obtain ⟨⟨j, h⟩, t⟩ : Σ j : {j : I m // edge m j i}, PieriPath edge m j.1 := s
    obtain ⟨⟨j', h'⟩, t'⟩ : Σ j : {j : I m // edge m j i}, PieriPath edge m j.1 := s'
    by_cases hjj : j = j'
    · subst hjj
      exact exists_mul_eq_self_succ ι p hidem hrec m j i h t t' (ih j t t')
    · cases m with
      | zero => exact absurd (Subsingleton.elim j j') hjj
      | succ m =>
        obtain ⟨k, hk, hk'⟩ := hmeet m j j' i h h' hjj
        obtain ⟨r⟩ := hpath m k
        have e1 := exists_mul_eq_self_succ ι p hidem hrec (m + 1) j i h t ⟨⟨k, hk⟩, r⟩
          (ih j t _)
        have e2 := hswap m k j j' i hk h hk' h' hjj r
        have e3 := exists_mul_eq_self_succ ι p hidem hrec (m + 1) j' i h' ⟨⟨k, hk'⟩, r⟩ t'
          (ih j' _ t')
        exact exists_mul_eq_self_trans (exists_mul_eq_self_trans e1 e2) e3

end PieriPath

end KazhdanWenzl
