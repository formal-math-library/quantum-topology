/-
Lemmas only: weights of balanced levels of squares from an acyclic orientation of their dual graph.
-/
import Canon.Lemmas.Grid.CubicalTiles.LayeredSquares
import Canon.Lemmas.Grid.CubicalTiles.Star
import Mathlib.Data.Fintype.Card

/-!
# Weights of layers from the dual orientation

An edge of a level of signed squares that neither the curve nor a lower level uses points from the
squares where it is positive, read from the even to the odd end, to those where it is negative
(`Grid.Cubical.IsDualArrow`).  If the level is balanced and these arrows have no cycle, weights
that decrease along them make every such edge positive, so squares bounded by the curve in level
`0` and balanced in all levels are layers (`Grid.Cubical.exists_isLayers`).

A square is entered and left only across two edges that meet
(`Grid.Cubical.IsDualArrow.exists_turn`): a square whose free edges are opposite sides ends every
path of arrows (`Grid.Cubical.IsStraight.false_of_arrows`).
-/

open Relation

namespace Grid.Cubical

namespace Square

/-- The boundary of a square, read from the even to the odd end, is positive on two opposite sides
and negative on the other two. -/
theorem exists_boundary_eq_of_even (s : Square) :
    ∃ e₀ e₁ o₀ o₁ : Vertex, e₀ ≠ e₁ ∧ o₀ ≠ o₁ ∧
      e₀.translate e₁ = s.base.translate s.top ∧ o₀.translate o₁ = s.base.translate s.top ∧
      ∀ u v, u.level % 2 = 0 →
      s.boundary u v = (if u = e₀ ∧ v = o₀ then 1 else 0) + (if u = e₁ ∧ v = o₁ then 1 else 0) -
        (if u = e₀ ∧ v = o₁ then 1 else 0) - (if u = e₁ ∧ v = o₀ then 1 else 0) := by
  have h₁ : s.middle₁.level = s.base.level + 1 := by
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> simp only [middle₁, Vertex.level] <;> omega
  have h₂ : s.middle₂.level = s.base.level + 1 := by
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> simp only [middle₂, Vertex.level] <;> omega
  have h₃ := s.level_top
  have hm : s.middle₁ ≠ s.middle₂ := by
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> simp [middle₁, middle₂]
  have hb : s.base ≠ s.top := fun e => by
    rw [← e] at h₃
    omega
  have hne : ∀ {u w : Vertex}, u.level % 2 = 0 → w.level % 2 = 1 → u ≠ w := fun hu hw e => by
    rw [e] at hu
    omega
  have hsum : s.middle₁.translate s.middle₂ = s.base.translate s.top := by
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    cases p <;> simp [middle₁, middle₂, Square.top, Vertex.translate] <;> omega
  have hsum' : s.top.translate s.base = s.base.translate s.top := by
    simp [Vertex.translate, add_comm]
  rcases Int.emod_two_eq s.base.level with hp | hp
  · refine ⟨s.base, s.top, s.middle₁, s.middle₂, hb, hm, rfl, hsum, fun u v hu => ?_⟩
    have e₁ : u ≠ s.middle₁ := hne hu (by omega)
    have e₂ : u ≠ s.middle₂ := hne hu (by omega)
    simp only [boundary, edgeChain, e₁, e₂, false_and, if_false]
    ring
  · refine ⟨s.middle₁, s.middle₂, s.top, s.base, hm, hb.symm, hsum, hsum', fun u v hu => ?_⟩
    have e₁ : u ≠ s.base := hne hu hp
    have e₂ : u ≠ s.top := hne hu (by omega)
    simp only [boundary, edgeChain, e₁, e₂, false_and, if_false]
    ring

/-- The boundary of a square takes only the values `0`, `1` and `-1` from an even vertex. -/
theorem boundary_cases (s : Square) {u : Vertex} (v : Vertex) (hu : u.level % 2 = 0) :
    s.boundary u v = 0 ∨ s.boundary u v = 1 ∨ s.boundary u v = -1 := by
  obtain ⟨e₀, e₁, o₀, o₁, he, ho, -, -, h⟩ := s.exists_boundary_eq_of_even
  rw [h u v hu]
  split_ifs <;> simp_all

/-- The two even and the two odd vertices of a square have the same sum as its extreme vertices. -/
theorem add_eq_of_boundary_ne_zero (s : Square) {u v u' v' : Vertex} (hu : u.level % 2 = 0)
    (hu' : u'.level % 2 = 0) (h : s.boundary u v ≠ 0) (h' : s.boundary u' v' ≠ 0) :
    (u ≠ u' → u.translate u' = s.base.translate s.top) ∧
      (v ≠ v' → v.translate v' = s.base.translate s.top) := by
  obtain ⟨e₀, e₁, o₀, o₁, -, -, he, ho, hs⟩ := s.exists_boundary_eq_of_even
  have hcases : ∀ u v : Vertex, u.level % 2 = 0 → s.boundary u v ≠ 0 →
      (u = e₀ ∨ u = e₁) ∧ (v = o₀ ∨ v = o₁) := fun u v hu hne => by
    by_contra hc
    apply hne
    rw [hs u v hu]
    split_ifs <;> simp_all
  have hcomm : ∀ a b : Vertex, a.translate b = b.translate a := fun a b => by
    simp [Vertex.translate, add_comm]
  obtain ⟨hua, hvb⟩ := hcases u v hu h
  obtain ⟨hua', hvb'⟩ := hcases u' v' hu' h'
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · rcases hua with rfl | rfl <;> rcases hua' with rfl | rfl
    exacts [absurd rfl hne, he, (hcomm _ _).trans he, absurd rfl hne]
  · rcases hvb with rfl | rfl <;> rcases hvb' with rfl | rfl
    exacts [absurd rfl hne, ho, (hcomm _ _).trans ho, absurd rfl hne]

/-- Two sides of opposite signs meet. -/
theorem common_end_of_boundary_eq_neg (s : Square) {u v u' v' : Vertex}
    (hu : u.level % 2 = 0) (hu' : u'.level % 2 = 0) (h : s.boundary u v ≠ 0)
    (h' : s.boundary u' v' = -s.boundary u v) :
    (u = u' ∧ v ≠ v') ∨ (v = v' ∧ u ≠ u') := by
  obtain ⟨e₀, e₁, o₀, o₁, he, ho, -, -, hs⟩ := s.exists_boundary_eq_of_even
  have hcases : ∀ u v : Vertex, u.level % 2 = 0 → s.boundary u v ≠ 0 →
      (u = e₀ ∨ u = e₁) ∧ (v = o₀ ∨ v = o₁) := fun u v hu hne => by
    by_contra hc
    apply hne
    rw [hs u v hu]
    split_ifs <;> simp_all
  obtain ⟨hu₀, hv₀⟩ := hcases u v hu h
  obtain ⟨hu₁, hv₁⟩ := hcases u' v' hu' (by rw [h']; simpa using h)
  rw [hs u v hu, hs u' v' hu'] at h'
  rcases hu₀ with rfl | rfl <;> rcases hv₀ with rfl | rfl <;>
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
      simp [he, he.symm, ho, ho.symm] at h' ⊢

end Square

variable {ι : Type*}

/-- The arrow from `t` to `t'`: squares of one level along an edge that is free of the curve and of
the lower levels, positive in `t` and negative in `t'` from its even to its odd end. -/
def IsDualArrow (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square) (τ : ι → ℤˣ)
    (lev : ι → ℕ) (t t' : ι) : Prop :=
  lev t = lev t' ∧ ∃ u v, u.level % 2 = 0 ∧ curveChain S next u v = 0 ∧
    (∀ r, lev r < lev t → (sq r).boundary u v = 0) ∧
      (τ t : ℤ) * (sq t).boundary u v = 1 ∧ (τ t' : ℤ) * (sq t').boundary u v = -1

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ}
  {lev : ι → ℕ}

/-- **A path of arrows turns in every square.**  The edges by which two arrows enter and leave a
square are free and have just one end in common. -/
theorem IsDualArrow.exists_turn {t t' t'' : ι} (h : IsDualArrow S next sq τ lev t t')
    (h' : IsDualArrow S next sq τ lev t' t'') :
    ∃ u v u' v', u.level % 2 = 0 ∧ u'.level % 2 = 0 ∧
      curveChain S next u v = 0 ∧ curveChain S next u' v' = 0 ∧
      (∀ r, lev r < lev t' → (sq r).boundary u v = 0 ∧ (sq r).boundary u' v' = 0) ∧
      (sq t').boundary u v ≠ 0 ∧ (sq t').boundary u' v' ≠ 0 ∧
        ((u = u' ∧ v ≠ v') ∨ (v = v' ∧ u ≠ u')) := by
  obtain ⟨hl, u, v, hu, hc, hlow, -, hin⟩ := h
  obtain ⟨-, u', v', hu', hc', hlow', hout, -⟩ := h'
  have hne : (sq t').boundary u v ≠ 0 := fun e => by simp [e] at hin
  refine ⟨u, v, u', v', hu, hu', hc, hc', fun r hr => ⟨hlow r (hl ▸ hr), hlow' r hr⟩, hne,
    fun e => by simp [e] at hout, (sq t').common_end_of_boundary_eq_neg hu hu' hne ?_⟩
  have hτ : (τ t' : ℤ) * τ t' = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  linear_combination (τ t' : ℤ) * hout + (τ t' : ℤ) * hin -
    ((sq t').boundary u' v' + (sq t').boundary u v) * hτ

/-- A square is *straight* if its edges free of the curve and of the lower levels are opposite
sides: two of them with one common end are the same. -/
def IsStraight (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square) (lev : ι → ℕ)
    (t : ι) : Prop :=
  ∀ u v u' v', u.level % 2 = 0 → u'.level % 2 = 0 →
    curveChain S next u v = 0 → curveChain S next u' v' = 0 →
      (∀ r, lev r < lev t → (sq r).boundary u v = 0 ∧ (sq r).boundary u' v' = 0) →
        (sq t).boundary u v ≠ 0 → (sq t).boundary u' v' ≠ 0 → (u = u' ↔ v = v')

/-- A straight square ends every path of arrows. -/
theorem IsStraight.false_of_arrows {r t r' : ι} (hs : IsStraight S next sq lev t)
    (h : IsDualArrow S next sq τ lev r t) (h' : IsDualArrow S next sq τ lev t r') : False := by
  obtain ⟨u, v, u', v', hu, hu', hc, hc', hlow, hne, hne', hmeet⟩ := h.exists_turn h'
  have := hs u v u' v' hu hu' hc hc' hlow hne hne'
  tauto

variable [Fintype ι]

/-- Numbers that decrease along the arrows of a relation without cycles. -/
theorem exists_decreasing_of_acyclic {r : ι → ι → Prop} (h : ∀ t, ¬ TransGen r t t) :
    ∃ φ : ι → ℤ, ∀ t t', r t t' → φ t' < φ t := by
  classical
  refine ⟨fun t => ((Finset.univ.filter fun x => TransGen r t x).card : ℤ), fun t t' ht => ?_⟩
  refine Int.ofNat_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_))
  · exact fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, .head ht (Finset.mem_filter.1 hx).2⟩
  · exact ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ t', .single ht⟩,
      fun hx => h t' (Finset.mem_filter.1 hx).2⟩

/-- Numbers decreasing along the arrows, with the signs of the squares, are weights of every
balanced level. -/
theorem weights_pos_of_decreasing {φ : ι → ℤ}
    (hφ : ∀ t t', IsDualArrow S next sq τ lev t t' → φ t' < φ t) {j : ℕ} {u v : Vertex}
    (hu : u.level % 2 = 0) (hc : curveChain S next u v = 0)
    (hlow : ∀ t, lev t < j → (sq t).boundary u v = 0)
    (hbal : ∑ t ∈ Finset.univ.filter (fun t => lev t = j), (τ t : ℤ) * (sq t).boundary u v = 0)
    (hex : ∃ t, lev t = j ∧ (sq t).boundary u v ≠ 0) :
    0 < ∑ t ∈ Finset.univ.filter (fun t => lev t = j),
      ((τ t : ℤ) * φ t) * (sq t).boundary u v := by
  classical
  set F := Finset.univ.filter fun t => lev t = j with hF
  set x : ι → ℤ := fun t => (τ t : ℤ) * (sq t).boundary u v with hx
  have hx3 : ∀ t, x t = 0 ∨ x t = 1 ∨ x t = -1 := fun t => by
    rcases (sq t).boundary_cases v hu with e | e | e <;>
      rcases Int.units_eq_one_or (τ t) with e' | e' <;> simp [hx, e, e']
  have hmemF : ∀ {t}, t ∈ F ↔ lev t = j := fun {t} => by simp [hF]
  set P := F.filter fun t => x t = 1 with hP
  obtain ⟨t₀, ht₀, hb₀⟩ := hex
  have hne : x t₀ ≠ 0 := mul_ne_zero (Units.ne_zero _) hb₀
  have hPne : P.Nonempty := by
    by_contra hempty
    have hnonpos : ∀ t ∈ F, x t ≤ 0 := fun t ht => by
      rcases hx3 t with e | e | e <;> rw [e] <;> norm_num
      exact hempty ⟨t, Finset.mem_filter.2 ⟨ht, e⟩⟩
    exact hne ((Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hbal t₀ (hmemF.2 ht₀))
  obtain ⟨m, hmP, hmin⟩ := P.exists_min_image φ hPne
  have hmF : lev m = j := hmemF.1 (Finset.mem_filter.1 hmP).1
  have key : ∑ t ∈ F, ((τ t : ℤ) * φ t) * (sq t).boundary u v =
      ∑ t ∈ F, (φ t - φ m) * x t := by
    rw [Finset.sum_congr rfl fun t _ => sub_mul (φ t) (φ m) (x t), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hbal, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun t _ => by simp only [hx]; ring
  have hlt : ∀ t ∈ F, x t = -1 → φ t < φ m := fun t ht e =>
    hφ m t ⟨by rw [hmF, hmemF.1 ht], u, v, hu, hc, fun r hr => hlow r (hmF ▸ hr),
      (Finset.mem_filter.1 hmP).2, e⟩
  have hnonneg : ∀ t ∈ F, 0 ≤ (φ t - φ m) * x t := fun t ht => by
    rcases hx3 t with e | e | e <;> rw [e]
    · simp
    · have := hmin t (Finset.mem_filter.2 ⟨ht, e⟩)
      linarith
    · have := hlt t ht e
      linarith
  obtain ⟨t₁, ht₁, hneg⟩ : ∃ t ∈ F, x t = -1 := by
    by_contra hcon
    push Not at hcon
    have hnn : ∀ t ∈ F, 0 ≤ x t := fun t ht => by
      rcases hx3 t with e | e | e <;> rw [e] <;> norm_num
      exact hcon t ht e
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hbal m (hmemF.2 hmF)
    rw [(Finset.mem_filter.1 hmP).2] at this
    exact one_ne_zero this
  rw [key]
  refine Finset.sum_pos' hnonneg ⟨t₁, ht₁, ?_⟩
  have := hlt t₁ ht₁ hneg
  rw [hneg]
  linarith

/-- **Weights from an acyclic dual orientation.**  Signed squares bounded by the curve in level `0`
and balanced in every level, whose arrows have no cycle, are layers. -/
theorem exists_isLayers
    (hboundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0),
      (τ t : ℤ) * (sq t).boundary u v = curveChain S next u v)
    (hbalanced : ∀ j u v, curveChain S next u v = 0 →
      (∀ t, lev t < j → (sq t).boundary u v = 0) →
        ∑ t ∈ Finset.univ.filter (fun t => lev t = j), (τ t : ℤ) * (sq t).boundary u v = 0)
    (hacyclic : ∀ t, ¬ TransGen (IsDualArrow S next sq τ lev) t t) :
    ∃ a : ι → ℤ, IsLayers S next sq τ a lev := by
  obtain ⟨φ, hφ⟩ := exists_decreasing_of_acyclic hacyclic
  exact ⟨fun t => (τ t : ℤ) * φ t, hboundary, hbalanced, fun j u v hu hc hlow hex =>
    weights_pos_of_decreasing hφ hu hc hlow (hbalanced j u v hc hlow) hex⟩

end Grid.Cubical
