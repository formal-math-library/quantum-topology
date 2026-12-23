/-
Path idempotents of different labels are orthogonal when a natural endomorphism separates them.
-/
import Canon.Lemmas.KazhdanWenzl.PieriPath

/-!
# Orthogonality of path idempotents

Let the tensor powers of an object `X` of a linear monoidal category carry orthogonal idempotents
`p s` with sum `𝟙`, one for every path `s` of labels, such that the idempotent of a path lies
under that of its truncation tensored with `X` and `p s ≫ f ≫ p s` is always a multiple of
`p s`. Let `J m` be endomorphisms of the powers `lpow X (m + 1)` that commute with `u ▷ X` for
every endomorphism `u` of `lpow X m` and act on the idempotent of a path by a scalar `x` that
depends on the last edge of the path only.

If a nonzero `p s ≫ f ≫ p s'` can always be completed to a nonzero `p s ≫ f ≫ p s' ≫ g ≫ p s`,
then the relation "some `p s ≫ f ≫ p s'` is nonzero" between the end labels of `s` and `s'` is
symmetric and is carried along the edges with their scalars: for every edge out of the first
label there is an edge out of the second one with the same scalar whose ends are related again.
So when the graph of labels with these scalars admits no such relation between different
labels, `p s ≫ f ≫ p s' = 0` for paths to different labels
(`KazhdanWenzl.pathIdempotents_comp_comp_eq_zero`).
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory Limits

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Let `u ≫ v = c • e` with `c ≠ 0` and let `P ≠ 0` be an endomorphism of `Y ⊗ X` fixed by
`e ▷ X` on both sides. Then `v ▷ X ≫ P ≫ u ▷ X ≠ 0`. -/
theorem whiskerRight_comp_comp_ne_zero {Y X : C} {e u v : Y ⟶ Y} {P : Y ⊗ X ⟶ Y ⊗ X} {c : k}
    (hc : c ≠ 0) (huv : u ≫ v = c • e) (hP : e ▷ X ≫ P ≫ e ▷ X = P) (hP0 : P ≠ 0) :
    v ▷ X ≫ P ≫ u ▷ X ≠ 0 := by
  intro h0
  have h1 : u ▷ X ≫ (v ▷ X ≫ P ≫ u ▷ X) ≫ v ▷ X = (c * c) • P :=
    calc u ▷ X ≫ (v ▷ X ≫ P ≫ u ▷ X) ≫ v ▷ X = (u ≫ v) ▷ X ≫ P ≫ (u ≫ v) ▷ X := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = (c * c) • P := by
          rw [huv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
            Linear.comp_smul, hP, smul_smul]
  rw [h0, zero_comp, comp_zero] at h1
  exact hP0 ((smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero hc hc))

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}

open Classical in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Let the tensor powers of `X` carry orthogonal idempotents `p s` with sum `𝟙`, one for every
path `s` of labels, and let `J m ≫ p s = x • p s` for endomorphisms `J m` of `lpow X (m + 1)`
and scalars `x` that depend on the last edge of `s`. Then also `p s ≫ J m = x • p s`. -/
theorem comp_eq_smul_of_comp_eq_smul {X : C}
    (p : ∀ (m : ℕ) (i : I m), PieriPath edge m i → (lpow X m ⟶ lpow X m))
    (h_idem : ∀ m i s, p m i s ≫ p m i s = p m i s)
    (h_orth : ∀ m (a b : Σ i : I m, PieriPath edge m i), a ≠ b → p m a.1 a.2 ≫ p m b.1 b.2 = 0)
    (h_sum : ∀ m, ∑ a : Σ i : I m, PieriPath edge m i, p m a.1 a.2 = 𝟙 (lpow X m))
    (J : ∀ m, lpow X (m + 1) ⟶ lpow X (m + 1))
    (x : ∀ m (i : I m) (j : I (m + 1)), edge m i j → k)
    (hx : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
      J m ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ = x m i j h • p (m + 1) j ⟨⟨i, h⟩, s⟩)
    (m : ℕ) (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i) :
    p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m = x m i j h • p (m + 1) j ⟨⟨i, h⟩, s⟩ := by
  have key : ∀ a : Σ j : I (m + 1), PieriPath edge (m + 1) j,
      p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m ≫ p (m + 1) a.1 a.2 =
        if a = ⟨j, ⟨⟨i, h⟩, s⟩⟩ then x m i j h • p (m + 1) j ⟨⟨i, h⟩, s⟩ else 0 := by
    rintro ⟨j', ⟨⟨i', h'⟩, s'⟩⟩
    rw [hx m i' j' h' s', Linear.comp_smul]
    split_ifs with heq
    · cases heq
      exact congrArg (x m i j h • ·) (h_idem (m + 1) j ⟨⟨i, h⟩, s⟩)
    · rw [h_orth (m + 1) ⟨j, ⟨⟨i, h⟩, s⟩⟩ ⟨j', ⟨⟨i', h'⟩, s'⟩⟩ (Ne.symm heq), smul_zero]
  calc p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m = p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m ≫ 𝟙 _ := by
        rw [Category.comp_id]
    _ = p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m ≫
          ∑ a : Σ j : I (m + 1), PieriPath edge (m + 1) j, p (m + 1) a.1 a.2 := by rw [h_sum]
    _ = ∑ a : Σ j : I (m + 1), PieriPath edge (m + 1) j,
          p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m ≫ p (m + 1) a.1 a.2 := by
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
    _ = ∑ a : Σ j : I (m + 1), PieriPath edge (m + 1) j,
          if a = ⟨j, ⟨⟨i, h⟩, s⟩⟩ then x m i j h • p (m + 1) j ⟨⟨i, h⟩, s⟩ else 0 :=
        Finset.sum_congr rfl fun a _ => key a
    _ = x m i j h • p (m + 1) j ⟨⟨i, h⟩, s⟩ := by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- **Orthogonality of path idempotents.** Let the tensor powers of `X` carry orthogonal
idempotents `p s`, one for every path `s` of labels, nonzero, with sum `𝟙`, such that the
idempotent of a path lies under that of its truncation tensored with `X`, such that
`p s ≫ f ≫ p s` is a multiple of `p s` and a nonzero `p s ≫ f ≫ p s'` can be completed to a
nonzero `p s ≫ f ≫ p s' ≫ g ≫ p s`. Let `J m` be endomorphisms of `lpow X (m + 1)` that
commute with `u ▷ X` for all endomorphisms `u` of `lpow X m` and act on the idempotent of a
path by the scalar `x` of its last edge. If every symmetric relation between labels of equal
levels that is carried along the edges with their scalars relates equal labels only, then
`p s ≫ f ≫ p s' = 0` for paths `s`, `s'` to different labels. -/
theorem pathIdempotents_comp_comp_eq_zero (X : C)
    (p : ∀ (m : ℕ) (i : I m), PieriPath edge m i → (lpow X m ⟶ lpow X m))
    (h_idem : ∀ m i s, p m i s ≫ p m i s = p m i s)
    (h_orth : ∀ m (a b : Σ i : I m, PieriPath edge m i), a ≠ b → p m a.1 a.2 ≫ p m b.1 b.2 = 0)
    (h_sum : ∀ m, ∑ a : Σ i : I m, PieriPath edge m i, p m a.1 a.2 = 𝟙 (lpow X m))
    (h_ne : ∀ m i s, p m i s ≠ 0)
    (h_succ : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
      p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ (p m i s ▷ X) = p (m + 1) j ⟨⟨i, h⟩, s⟩ ∧
        (p m i s ▷ X) ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ = p (m + 1) j ⟨⟨i, h⟩, s⟩)
    (h_scalar : ∀ m i s (f : lpow X m ⟶ lpow X m), ∃ c : k,
      p m i s ≫ f ≫ p m i s = c • p m i s)
    (h_split : ∀ m (i i' : I m) s s' (f : lpow X m ⟶ lpow X m),
      p m i s ≫ f ≫ p m i' s' ≠ 0 →
        ∃ g : lpow X m ⟶ lpow X m, p m i s ≫ f ≫ p m i' s' ≫ g ≫ p m i s ≠ 0)
    (J : ∀ m, lpow X (m + 1) ⟶ lpow X (m + 1))
    (hJ : ∀ m (u : lpow X m ⟶ lpow X m), u ▷ X ≫ J m = J m ≫ u ▷ X)
    (x : ∀ m (i : I m) (j : I (m + 1)), edge m i j → k)
    (hx : ∀ m (i : I m) (j : I (m + 1)) (h : edge m i j) (s : PieriPath edge m i),
      J m ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ = x m i j h • p (m + 1) j ⟨⟨i, h⟩, s⟩)
    (h_sep : ∀ R : ∀ m, I m → I m → Prop, (∀ m i i', R m i i' → R m i' i) →
      (∀ m i i', R m i i' → ∀ (j : I (m + 1)) (h : edge m i j),
        ∃ (j' : I (m + 1)) (h' : edge m i' j'), x m i j h = x m i' j' h' ∧ R (m + 1) j j') →
      ∀ m i i', R m i i' → i = i')
    (m : ℕ) (i i' : I m) (hi : i ≠ i') (s : PieriPath edge m i) (s' : PieriPath edge m i')
    (f : lpow X m ⟶ lpow X m) : p m i s ≫ f ≫ p m i' s' = 0 := by
  by_contra hne
  refine hi (h_sep (fun m i i' => ∃ (s : PieriPath edge m i) (s' : PieriPath edge m i')
    (f : lpow X m ⟶ lpow X m), p m i s ≫ f ≫ p m i' s' ≠ 0) ?_ ?_ m i i' ⟨s, s', f, hne⟩)
  · rintro m i i' ⟨s, s', f, hf⟩
    obtain ⟨g, hg⟩ := h_split m i i' s s' f hf
    refine ⟨s', s, g, fun h0 => hg ?_⟩
    rw [h0, comp_zero, comp_zero]
  · rintro m i i' ⟨s, s', f, hf⟩ j h
    obtain ⟨g, hg⟩ := h_split m i i' s s' f hf
    obtain ⟨c, hc⟩ := h_scalar m i s (f ≫ p m i' s' ≫ g)
    simp only [Category.assoc] at hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hg (by rw [hc, zero_smul])
    have huv : (p m i s ≫ f ≫ p m i' s') ≫ (p m i' s' ≫ g ≫ p m i s) = c • p m i s :=
      calc (p m i s ≫ f ≫ p m i' s') ≫ (p m i' s' ≫ g ≫ p m i s) =
            p m i s ≫ f ≫ (p m i' s' ≫ p m i' s') ≫ g ≫ p m i s := by
            simp only [Category.assoc]
        _ = c • p m i s := by rw [h_idem, hc]
    have hP : p m i s ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ p m i s ▷ X = p (m + 1) j ⟨⟨i, h⟩, s⟩ := by
      rw [(h_succ m i j h s).1, (h_succ m i j h s).2]
    have hQ0 := whiskerRight_comp_comp_ne_zero hc0 huv hP (h_ne (m + 1) j ⟨⟨i, h⟩, s⟩)
    obtain ⟨a, ha⟩ : ∃ a : Σ j : I (m + 1), PieriPath edge (m + 1) j,
        ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
          (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) a.1 a.2 ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      apply hQ0
      calc (p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X =
            ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X) ≫
                ∑ a : Σ j : I (m + 1), PieriPath edge (m + 1) j, p (m + 1) a.1 a.2 := by
            rw [h_sum]
        _ = ∑ a : Σ j : I (m + 1), PieriPath edge (m + 1) j,
              ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
                (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) a.1 a.2 :=
            Preadditive.comp_sum _ _ _
        _ = 0 := Finset.sum_eq_zero fun a _ => hall a
    obtain ⟨j', ⟨⟨i'', h''⟩, s''⟩⟩ := a
    have hEq : (⟨i', s'⟩ : Σ i : I m, PieriPath edge m i) = ⟨i'', s''⟩ := by
      by_contra hneq
      apply ha
      have h1 := (h_succ m i'' j' h'' s'').2
      have h2 := h_orth m ⟨i', s'⟩ ⟨i'', s''⟩ hneq
      calc ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i'', h''⟩, s''⟩ =
            ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X) ≫
                (p m i'' s'' ▷ X ≫ p (m + 1) j' ⟨⟨i'', h''⟩, s''⟩) := by rw [h1]
        _ = (p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s' ≫ p m i'' s'') ▷ X ≫
                p (m + 1) j' ⟨⟨i'', h''⟩, s''⟩ := by
            simp only [comp_whiskerRight, Category.assoc]
        _ = 0 := by
            rw [h2, comp_zero, comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp,
              comp_zero, comp_zero]
    cases hEq
    refine ⟨j', h'', ?_, ⟨⟨i, h⟩, s⟩, ⟨⟨i', h''⟩, s'⟩, (p m i s ≫ f ≫ p m i' s') ▷ X,
      fun h0 => ha ?_⟩
    · have hx1 := comp_eq_smul_of_comp_eq_smul p h_idem h_orth h_sum J x hx m i j h s
      have hx2 := hx m i' j' h'' s'
      have key : x m i j h • (((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
            (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) =
          x m i' j' h'' • (((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
            (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) :=
        calc x m i j h • (((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
                (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) =
              ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ (p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫ J m) ≫
                (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩ := by
              rw [hx1, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp]
          _ = ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
                (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ (J m ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) := by
              have hJ' := congrArg (· ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩)
                (hJ m (p m i s ≫ f ≫ p m i' s'))
              simp only [Category.assoc] at hJ' ⊢
              rw [hJ']
          _ = x m i' j' h'' • (((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
                (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) := by
              rw [hx2, Linear.comp_smul]
      by_contra hxne
      have h3 : (x m i j h - x m i' j' h'') •
          (((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
            (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) = 0 := by
        rw [sub_smul, key, sub_self]
      exact ha ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hxne))
    · calc ((p m i' s' ≫ g ≫ p m i s) ▷ X ≫ p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X) ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩ =
            (p m i' s' ≫ g ≫ p m i s) ▷ X ≫ (p (m + 1) j ⟨⟨i, h⟩, s⟩ ≫
              (p m i s ≫ f ≫ p m i' s') ▷ X ≫ p (m + 1) j' ⟨⟨i', h''⟩, s'⟩) := by
            simp only [Category.assoc]
        _ = 0 := by rw [h0, comp_zero]

end KazhdanWenzl
