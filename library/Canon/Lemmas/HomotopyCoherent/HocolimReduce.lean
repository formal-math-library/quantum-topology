/-
Reduced representatives of the points of a homotopy colimit, with control of length and source.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.RefinementOfBoxes

/-!
# Reduced representatives in a homotopy colimit

Every point `(p; t; a)` of a piece of the homotopy colimit of a homotopy coherent diagram is
the base point or a point `(p'; t'; a')` of the piece of a sequence `p'` of non-identity
morphisms with all parameters strictly between `0` and `1` and `a'` not the base point.  The
reduction never makes the sequence longer, and it keeps the point `a` inside every family of
subsets of the spaces that is preserved by the maps of the diagram.

## Main results

* `HomotopyCoherentDiagram.exists_eq_cons_comp`: a sequence of morphisms is cut at one of its
  morphisms.
* `HomotopyCoherentDiagram.Hocolim.exists_reduced`: reduced representatives.
-/

universe v u w

open CategoryTheory unitInterval

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

/-- A sequence of composable morphisms is cut at its morphism number `i`: it is a sequence of
`i` morphisms, followed by one morphism, followed by a sequence. -/
theorem exists_eq_cons_comp : ∀ {x y : C} (p : Quiver.Path x y) (i : ℕ), i < p.length →
    ∃ (w z : C) (p₁ : Quiver.Path x w) (f : w ⟶ z) (q : Quiver.Path z y),
      p = (p₁.cons f).comp q ∧ p₁.length = i
  | _, _, .nil, _, h => absurd h (Nat.not_lt_zero _)
  | _, _, .cons p e, i, h => by
    by_cases hi : i = p.length
    · exact ⟨_, _, p, e, Quiver.Path.nil, rfl, hi.symm⟩
    · have hi' : i < p.length := by
        rw [Quiver.Path.length_cons] at h
        omega
      obtain ⟨w, z, p₁, f, q, rfl, hp₁⟩ := exists_eq_cons_comp p i hi'
      exact ⟨w, z, p₁, f, q.cons e, rfl, hp₁⟩

namespace Hocolim

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt)

/-- **Reduced representatives.**  Let `Z` be a family of subsets of the spaces of the diagram
`F` that is preserved by the maps of `F`.  A point `(p; t; a)` of a piece of the homotopy
colimit is the base point, or it is a point `(p'; t'; a')` such that `p'` contains no
identity, all parameters `t'` lie strictly between `0` and `1`, and `a'` is not the base point;
moreover `p'` is not longer than `p`, and `a'` lies in `Z` if `a` does. -/
theorem exists_reduced (Z : ∀ c, Set (X c))
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I), ∀ a ∈ Z x,
      F.map p (t, a) ∈ Z y)
    {x y : C} (p : Quiver.Path x y) (t : Fin p.length → I) (a : X x) :
    mk F p t a = (Hocolim F).pt ∨ ∃ (x' y' : C) (p' : Quiver.Path x' y')
      (t' : Fin p'.length → I) (a' : X x'), Burnside.NoIdentity p' ∧
        (∀ i, 0 < t' i ∧ t' i < 1) ∧ a' ≠ pt x' ∧ mk F p t a = mk F p' t' a' ∧
        p'.length ≤ p.length ∧ (a ∈ Z x → a' ∈ Z x') := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y) (t : Fin p.length → I) (a : X x),
      p.length = n → mk F p t a = (Hocolim F).pt ∨ ∃ (x' y' : C) (p' : Quiver.Path x' y')
        (t' : Fin p'.length → I) (a' : X x'), Burnside.NoIdentity p' ∧
          (∀ i, 0 < t' i ∧ t' i < 1) ∧ a' ≠ pt x' ∧ mk F p t a = mk F p' t' a' ∧
          p'.length ≤ p.length ∧ (a ∈ Z x → a' ∈ Z x') from
    key _ p t a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p t a hn
    -- a shorter representative gives the claim
    have step : ∀ {x₁ y₁ : C} (p₁ : Quiver.Path x₁ y₁) (t₁ : Fin p₁.length → I) (a₁ : X x₁),
        p₁.length < p.length → mk F p t a = mk F p₁ t₁ a₁ → (a ∈ Z x → a₁ ∈ Z x₁) →
        mk F p t a = (Hocolim F).pt ∨ ∃ (x' y' : C) (p' : Quiver.Path x' y')
          (t' : Fin p'.length → I) (a' : X x'), Burnside.NoIdentity p' ∧
            (∀ i, 0 < t' i ∧ t' i < 1) ∧ a' ≠ pt x' ∧ mk F p t a = mk F p' t' a' ∧
            p'.length ≤ p.length ∧ (a ∈ Z x → a' ∈ Z x') := by
      intro x₁ y₁ p₁ t₁ a₁ hlen heq hZ
      rcases ih p₁.length (hn ▸ hlen) p₁ t₁ a₁ rfl with h | ⟨x', y', p', t', a', h1, h2, h3, h4, h5,
        h6⟩
      · exact Or.inl (heq.trans h)
      · exact Or.inr ⟨x', y', p', t', a', h1, h2, h3, heq.trans h4, h5.trans hlen.le,
          fun ha => h6 (hZ ha)⟩
    by_cases ha : a = pt x
    · rw [ha]
      exact Or.inl (mk_base F p t)
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    by_cases hp : Burnside.NoIdentity p
    · by_cases h0 : ∃ i : Fin p.length, t' i = 0
      · -- a parameter is `0`: the first morphisms are applied to the point
        obtain ⟨i, hi⟩ := h0
        obtain ⟨w, z, p₁, f, q, rfl, hp₁⟩ := exists_eq_cons_comp p i i.2
        have hlen : ((p₁.cons f).comp q).length = p₁.length + 1 + q.length := by
          rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
        refine step q _ _ (by rw [hlen]; omega) (mk_zero F p₁ f q t' a (by rw [hp₁]; exact hi))
          fun haZ => hmap (p₁.cons f) _ a haZ
      · by_cases h1 : ∃ i : Fin p.length, t' i = 1
        · -- a parameter is `1`: two morphisms are composed, or the last one is removed
          obtain ⟨i, hi⟩ := h1
          obtain ⟨w, z, p₁, f, q, rfl, hp₁⟩ := exists_eq_cons_comp p i i.2
          have hlen : ((p₁.cons f).comp q).length = p₁.length + 1 + q.length := by
            rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
          by_cases hq : q.length = 0
          · obtain rfl := Quiver.Path.eq_of_length_zero q hq
            obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq
            exact step p₁ _ a (by rw [hlen]; omega)
              (mk_one_last F p₁ f t' a (by rw [hp₁]; exact hi)) id
          · obtain ⟨z', g, q', rfl⟩ := Burnside.exists_eq_toPath_comp q hq
            have hlen' : (g.toPath.comp q').length = 1 + q'.length := by
              rw [Quiver.Path.length_comp]
              rfl
            have hlen'' : ((p₁.cons (f ≫ g)).comp q').length = p₁.length + 1 + q'.length := by
              rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
            exact step ((p₁.cons (f ≫ g)).comp q') _ a (by rw [hlen, hlen', hlen'']; omega)
              (mk_one F p₁ f g q' t' a (by rw [hp₁]; exact hi)) id
        · -- the point is reduced
          refine Or.inr ⟨x, y, p, _, a, hp, fun i => ⟨?_, ?_⟩, ha, rfl, le_rfl, id⟩
          · exact unitInterval.pos_iff_ne_zero.2 fun h => h0 ⟨i, h⟩
          · exact unitInterval.lt_one_iff_ne_one.2 fun h => h1 ⟨i, h⟩
    · -- an identity is removed
      obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      cases p₁ with
      | nil =>
        refine step q₁ (fun j => skip 0 t' j) a ?_ ?_ id
        · rw [hlen]
          change q₁.length < 0 + (1 + q₁.length)
          omega
        · rw [Quiver.Path.nil_comp]
          exact mk_id_first F q₁ t' a
      | cons p₀ f =>
        refine step ((p₀.cons f).comp q₁) _ a ?_ (mk_id_later F p₀ f q₁ t' a) id
        rw [hlen, Quiver.Path.length_comp]
        omega

end Hocolim

end HomotopyCoherentDiagram
