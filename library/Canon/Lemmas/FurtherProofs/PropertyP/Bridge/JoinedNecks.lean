/-
Necks which are joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn

/-!
# Joined necks

A part of a piece is bounded by the middles of necks, and another piece is made from it by joining
its ends in pairs to new necks.  The neck may be any piece with a time.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsJoin τ e π c ι`: the necks `e` are joined to the necks `c`.

## Main results

* `FurtherProofs.PropertyP.Piece.IsJoin.comp`: smaller necks.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {P Q X Y : Piece G q} {I J : Type}

/-- The two halves of a neck with the time `τ`. -/
def half (τ : P → ℝ) : Bool → Set P
  | false => {x | τ x < 0}
  | true => {x | 0 < τ x}

theorem exists_mem_half {τ : P → ℝ} {x : P} (hx : τ x ≠ 0) : ∃ b, x ∈ half τ b :=
  (lt_or_gt_of_ne hx).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩

theorem ne_zero_of_mem_half {τ : P → ℝ} {x : P} {b : Bool} (hx : x ∈ half τ b) : τ x ≠ 0 := by
  cases b
  exacts [ne_of_lt hx, ne_of_gt hx]

theorem eq_of_mem_half {τ : P → ℝ} {x : P} {b b' : Bool} (hx : x ∈ half τ b)
    (hx' : x ∈ half τ b') : b = b' := by
  cases b <;> cases b'
  exacts [rfl, (lt_asymm (show τ x < 0 from hx) hx').elim,
    (lt_asymm (show τ x < 0 from hx') hx).elim, rfl]

/-- The piece `Y` is made from the open part `V` of `X`.  This part is bounded by the middles of the
necks `e j`, where the time `τ` is zero.  Its ends there are the first half of `e (π (i, false))` and
the second half of `e (π (i, true))`, and these are joined to the neck `c i` of `Y`. -/
structure IsJoin (τ : P → ℝ) (e : J → P → X) (π : I × Bool → J) (c : I → P → Y) {V : Opens X}
    {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} (ι : X.restrict V hV → Y) : Prop where
  injective (b : Bool) : Injective fun i => π (i, b)
  isPart_old (j : J) : IsPart (e j)
  disjoint_old : Pairwise (Disjoint on fun j => range (e j))
  mem_iff (j : J) (x : P) : e j x ∈ V ↔ ∃ k, π k = j ∧ x ∈ half τ k.2
  isOpen_rest : IsOpen {y | y ∉ V ∧ ∀ j x, τ x = 0 → e j x ≠ y}
  isPart : IsPart ι
  isPart_new (i : I) : IsPart (c i)
  disjoint_new : Pairwise (Disjoint on fun i => range (c i))
  apply_eq (k : I × Bool) (x : P) (h : e (π k) x ∈ V) : x ∈ half τ k.2 → ι ⟨_, h⟩ = c k.1 x
  mem_range_iff (y : Y) : y ∈ range ι ↔ ∀ i x, τ x = 0 → c i x ≠ y

namespace IsJoin

variable {τ : P → ℝ} {e : J → P → X} {π : I × Bool → J} {c : I → P → Y} {V : Opens X}
  {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {ι : X.restrict V hV → Y} (h : IsJoin τ e π c ι)

include h

theorem mem (k : I × Bool) {x : P} (hx : x ∈ half τ k.2) : e (π k) x ∈ V :=
  (h.mem_iff _ x).2 ⟨k, rfl, hx⟩

/-- The points of a new neck off its middle. -/
theorem apply_eq_iff (x : X.restrict V hV) (i : I) (y : P) :
    ι x = c i y ↔ ∃ b, y ∈ half τ b ∧ e (π (i, b)) y = x.1 := by
  constructor
  · intro h1
    obtain ⟨b, hb⟩ := exists_mem_half (τ := τ) (x := y) fun h2 =>
      (h.mem_range_iff _).1 ⟨x, h1⟩ i y h2 rfl
    exact ⟨b, hb, congrArg Subtype.val (h.isPart.injective
      ((h.apply_eq (i, b) y (h.mem (i, b) hb) hb).trans h1.symm))⟩
  · rintro ⟨b, hb, h1⟩
    rw [← h.apply_eq (i, b) y (h.mem (i, b) hb) hb]
    exact congrArg ι (Subtype.ext h1.symm)

/-- **Smaller necks** which contain the middles are joined, too. -/
theorem comp {S : Type} {s : S → Q → P} (hs : ∀ k, IsPart (s k))
    (hd : Pairwise (Disjoint on fun k => range (s k))) {σ : Q → ℝ}
    (hσ : ∀ k x b, x ∈ half σ b ↔ s k x ∈ half τ b)
    (h0 : ∀ x, τ x = 0 → ∃ k y, s k y = x) :
    IsJoin σ (fun j : J × S => e j.1 ∘ s j.2) (fun j : (I × S) × Bool => (π (j.1.1, j.2), j.1.2))
      (fun i : I × S => c i.1 ∘ s i.2) ι := by
  have hσ0 : ∀ k x, σ x = 0 ↔ τ (s k x) = 0 := fun k x => by
    refine not_iff_not.1 ⟨fun h1 => ?_, fun h1 => ?_⟩ <;> obtain ⟨b, hb⟩ := exists_mem_half h1
    exacts [ne_zero_of_mem_half ((hσ k x b).1 hb), ne_zero_of_mem_half ((hσ k x b).2 hb)]
  have hdis : ∀ {K : Type} {Z : Piece G q} {d : K → P → Z}, (∀ j, IsPart (d j)) →
      (Pairwise (Disjoint on fun j => range (d j))) →
      Pairwise (Disjoint on fun j : K × S => range (d j.1 ∘ s j.2)) := fun {K Z d} hd1 hd2 => by
    rintro ⟨j, k⟩ ⟨j', k'⟩ hjk
    by_cases hj : j = j'
    · subst hj
      have hk : k ≠ k' := fun hk => hjk (by rw [hk])
      simp only [onFun, range_comp]
      exact (hd hk).image (hd1 j).injective.injOn (subset_univ _) (subset_univ _)
    · exact (hd2 hj).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  refine ⟨fun b i i' hi => Prod.ext (h.injective b (Prod.ext_iff.1 hi).1) (Prod.ext_iff.1 hi).2,
    fun j => (h.isPart_old j.1).comp (hs j.2), hdis h.isPart_old h.disjoint_old,
    fun j x => ?_, ?_, h.isPart, fun i => (h.isPart_new i.1).comp (hs i.2),
    hdis h.isPart_new h.disjoint_new, fun k x hx hx' => h.apply_eq (k.1.1, k.2) (s k.1.2 x) hx
      ((hσ _ _ _).1 hx'), fun y => (h.mem_range_iff y).trans ?_⟩
  · obtain ⟨j, k⟩ := j
    refine (h.mem_iff j (s k x)).trans ⟨?_, ?_⟩
    · rintro ⟨⟨i, b⟩, rfl, hx⟩
      exact ⟨((i, k), b), rfl, (hσ k x b).2 hx⟩
    · rintro ⟨⟨⟨i, l⟩, b⟩, hil, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hil
      exact ⟨(i, b), rfl, (hσ _ x b).1 hx⟩
  · convert h.isOpen_rest using 1
    ext y
    refine and_congr_right fun _ => ⟨fun h1 j x hx => ?_, fun h1 j x hx => h1 _ _ ((hσ0 _ _).1 hx)⟩
    obtain ⟨k, x, rfl⟩ := h0 x hx
    exact h1 (j, k) x ((hσ0 k x).2 hx)
  · refine ⟨fun h1 i x hx => h1 _ _ ((hσ0 _ _).1 hx), fun h1 i x hx => ?_⟩
    obtain ⟨k, x, rfl⟩ := h0 x hx
    exact h1 (i, k) x ((hσ0 k x).2 hx)

end IsJoin

end FurtherProofs.PropertyP.Piece
