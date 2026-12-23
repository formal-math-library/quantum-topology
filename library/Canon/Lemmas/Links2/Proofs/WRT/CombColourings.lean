import Canon.Bridge.Proofs.GilmerMasbaum.LegPaths
import Canon.Lemmas.Checks.LollipopColourings

/-!
# Small colourings of combs with coloured points

The proofs colour surfaces with coloured points by combs: loops on sticks and legs that end in the
points are the teeth, in a row, and a path of colours runs along the back.  These are the official
small colourings of the lollipop trees of this shape.

## Main definition

* `Published2.Links.Lollipop.IsComb G loop leg b s`: the edges of the banded graph `G` form a comb
  with the edges `b` along its back and the teeth `s`.

## Main result

* `Published2.Links.Lollipop.exists_colouring_equiv_legPath`
-/

noncomputable section

open Set

namespace Published2.Links.Lollipop

open Canon.BHMVPlanar (LegPath)
open Canon.TL (truncatedCG)
open Checks.BandedGraph (AdmissibleAt)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g n : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE} {leg : Fin n → Fin nV}
  {b s : ℕ → Fin nE}

/-- The banded graph `G` is a **comb** with `N = g + n` teeth `s 0, …, s (N - 1)` and the edges
`b 1, …, b (N - 1)` along its back.  The first `g` teeth are the sticks of the loops `loop i`, the
other `n` end in the univalent vertices `leg i`.  The tooth `s t` meets the edges `b t` and
`b (t + 1)` of the back; at the two ends of the back the first and the last tooth are its first and
its last edge. -/
structure IsComb (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) (leg : Fin n → Fin nV)
    (b s : ℕ → Fin nE) : Prop where
  /-- Every edge is named once. -/
  edges : Function.Bijective (Sum.elim loop (Sum.elim (fun t : Fin (g + n - 1) => b (t + 1))
    fun t : Fin (g + n - 2) => s (t + 1)))
  /-- The first tooth. -/
  first : s 0 = b 1
  /-- The last tooth. -/
  last : s (g + n - 1) = b (g + n - 1)
  /-- The vertices of the loops. -/
  loops : ∀ i : Fin g, ∃ e,
    G.halfEdges (G.ends (loop i) false) = {(loop i, false), (loop i, true), (s i, e)}
  /-- The univalent vertices. -/
  legs : ∀ i : Fin n, ∃ e, G.halfEdges (leg i) = {(s (g + i), e)}
  /-- The vertices of the back. -/
  back : ∀ t, 1 ≤ t → t + 2 ≤ g + n → ∃ v e e' e'',
    G.halfEdges v = {(b t, e), (s t, e'), (b (t + 1), e'')}
  /-- There are no other vertices. -/
  vertices : ∀ v, (∃ i, v = G.ends (loop i) false) ∨ (∃ i, v = leg i) ∨ ∃ t e e' e'',
    1 ≤ t ∧ t + 2 ≤ g + n ∧ G.halfEdges v = {(b t, e), (s t, e'), (b (t + 1), e'')}

/-- Three colours are admissible at `p = 2 m + 1` when the truncated Clebsch–Gordan coefficient at
the level `2 m - 1` is one. -/
theorem admissibleAt_iff {m i j k : ℕ} (hm : 1 ≤ m) :
    AdmissibleAt m i j k ↔ truncatedCG (2 * m - 1) i j k = 1 := by
  rw [AdmissibleAt, abs_le, Nat.even_iff, truncatedCG]
  split_ifs with h
  · exact iff_of_true ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩ rfl
  · exact iff_of_false (fun h' => h ⟨by omega, by omega, by omega, by omega, by omega⟩) (by simp)

namespace IsComb

variable (h : IsComb G loop leg b s) (hN : 2 ≤ g + n)
include h

/-- A loop is no edge of the back. -/
theorem loop_ne_back (i : Fin g) {t : ℕ} (h1 : 1 ≤ t) (ht : t < g + n) : loop i ≠ b t := fun e => by
  have := h.edges.1 (a₁ := .inl i) (a₂ := .inr (.inl ⟨t - 1, by omega⟩)) (by
    simpa [Nat.sub_add_cancel h1] using e)
  simp at this

/-- The edges of the back are distinct. -/
theorem back_injective {t t' : ℕ} (h1 : 1 ≤ t) (ht : t < g + n) (h1' : 1 ≤ t') (ht' : t' < g + n)
    (e : b t = b t') : t = t' := by
  have := h.edges.1 (a₁ := .inr (.inl ⟨t - 1, by omega⟩)) (a₂ := .inr (.inl ⟨t' - 1, by omega⟩)) (by
    simpa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h1'] using e)
  simp at this
  omega

/-- An inner tooth is no edge of the back. -/
theorem back_ne_tooth {t t' : ℕ} (h1 : 1 ≤ t) (ht : t < g + n) (h1' : 1 ≤ t')
    (ht' : t' + 2 ≤ g + n) : b t ≠ s t' := fun e => by
  have := h.edges.1 (a₁ := .inr (.inl ⟨t - 1, by omega⟩)) (a₂ := .inr (.inr ⟨t' - 1, by omega⟩)) (by
    simpa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h1'] using e)
  simp at this

include hN

/-- A loop is no tooth. -/
theorem loop_ne_tooth (i : Fin g) {t : ℕ} (ht : t < g + n) : loop i ≠ s t := fun e => by
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · exact h.loop_ne_back i le_rfl (by omega) (e.trans h.first)
  by_cases h1 : t = g + n - 1
  · subst h1
    exact h.loop_ne_back i h0 ht (e.trans h.last)
  · have := h.edges.1 (a₁ := .inl i) (a₂ := .inr (.inr ⟨t - 1, by omega⟩)) (by
      simpa [Nat.sub_add_cancel h0] using e)
    simp at this

/-- The small colourings of a comb: the loops have colours below `m`, the legs end in the coloured
points, and the colours at the vertices of the loops and of the back are admissible. -/
theorem mem_lollipopColourings_iff (hG : WRT.IsLollipopShape G loop) {m : ℕ} (hm : 1 ≤ m)
    (point : Fin nV → ℕ) (σ : Fin nE → ℕ) :
    σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point ↔
      (∀ i, σ (loop i) < m) ∧
      (∀ i : Fin g, truncatedCG (2 * m - 1) (σ (loop i)) (σ (loop i)) (σ (s i)) = 1) ∧
      (∀ i : Fin n, σ (s (g + i)) = point (leg i)) ∧
      ∀ t, 1 ≤ t → t + 2 ≤ g + n →
        truncatedCG (2 * m - 1) (σ (b t)) (σ (s t)) (σ (b (t + 1))) = 1 := by
  classical
  have hl : ∀ (i : Fin g) (e : Bool), (loop i, false) ≠ (loop i, true) ∧
      (loop i, true) ≠ (s i, e) ∧ (s i, e) ≠ (loop i, false) := fun i e =>
    ⟨by simp, fun h' => h.loop_ne_tooth hN i (by omega) (congrArg Prod.fst h'),
      fun h' => h.loop_ne_tooth hN i (by omega) (congrArg Prod.fst h').symm⟩
  have hb : ∀ t (e e' e'' : Bool), 1 ≤ t → t + 2 ≤ g + n → (b t, e) ≠ (s t, e') ∧
      (s t, e') ≠ (b (t + 1), e'') ∧ (b (t + 1), e'') ≠ (b t, e) := fun t e e' e'' h1 h2 =>
    ⟨fun h' => h.back_ne_tooth h1 (by omega) h1 h2 (congrArg Prod.fst h'),
      fun h' => h.back_ne_tooth (by omega) (by omega) h1 h2 (congrArg Prod.fst h').symm,
      fun h' => by
        have := h.back_injective (by omega) (by omega) h1 (by omega) (congrArg Prod.fst h')
        omega⟩
  rw [Checks.BandedGraph.mem_lollipopColourings_iff hG hm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => by have := h3 i; omega, fun i => ?_, fun i => ?_, fun t ht ht' => ?_⟩
    · obtain ⟨e, he⟩ := h.loops i
      obtain ⟨n1, n2, n3⟩ := hl i e
      exact (admissibleAt_iff hm).1 (h1 _ _ _ _ n1 n2 n3 he)
    · obtain ⟨e, he⟩ := h.legs i
      exact h2 _ _ he
    · obtain ⟨v, e, e', e'', he⟩ := h.back t ht ht'
      obtain ⟨n1, n2, n3⟩ := hb t e e' e'' ht ht'
      exact (admissibleAt_iff hm).1 (h1 _ _ _ _ n1 n2 n3 he)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun v x y z hxy hyz hzx hv => ?_, fun v x hv => ?_, fun i => by have := h1 i; omega⟩
    · rw [Checks.BandedGraph.admissibleAt_iff_sum hxy hyz hzx hv]
      rcases h.vertices v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨t, e, e', e'', ht, ht', he⟩
      · obtain ⟨e, he⟩ := h.loops i
        obtain ⟨n1, n2, n3⟩ := hl i e
        exact (Checks.BandedGraph.admissibleAt_iff_sum n1 n2 n3 he σ).1
          ((admissibleAt_iff hm).2 (h2 i))
      · obtain ⟨e, he⟩ := h.legs i
        have hx : x ∈ G.halfEdges (leg i) := by simp [hv]
        have hy : y ∈ G.halfEdges (leg i) := by simp [hv]
        rw [he, Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · obtain ⟨n1, n2, n3⟩ := hb t e e' e'' ht ht'
        exact (Checks.BandedGraph.admissibleAt_iff_sum n1 n2 n3 he σ).1
          ((admissibleAt_iff hm).2 (h4 t ht ht'))
    · have key : ∀ y ∈ G.halfEdges v, ∀ z ∈ G.halfEdges v, y = z := fun y hy z hz => by
        rw [hv, Finset.mem_singleton] at hy hz
        rw [hy, hz]
      rcases h.vertices v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨t, e, e', e'', ht, ht', he⟩
      · obtain ⟨e, he⟩ := h.loops i
        exact absurd (key (loop i, false) (by simp [he]) (loop i, true) (by simp [he])) (hl i e).1
      · obtain ⟨e, he⟩ := h.legs i
        rw [← h3 i, key x (by simp [hv]) (s (g + i), e) (by simp [he])]
      · exact absurd (key (b t, e) (by simp [he]) (s t, e') (by simp [he])) (hb t e e' e'' ht ht').1

end IsComb

/-- The colours of the teeth of a coloured comb of the proofs, continued by zeros. -/
def teeth {k m : ℕ} {c : Fin n → ℕ} (x : LegPath k m g c) (t : ℕ) : ℕ :=
  if h : t < g + n then Fin.append (fun j => (x.1.2.1 j : ℕ)) c ⟨t, h⟩ else 0

theorem teeth_stick {k m : ℕ} {c : Fin n → ℕ} (x : LegPath k m g c) (i : Fin g) :
    teeth x i = x.1.2.1 i := by
  rw [teeth, dif_pos (by omega)]
  exact Fin.append_left _ _ i

theorem teeth_leg {k m : ℕ} {c : Fin n → ℕ} (x : LegPath k m g c) (i : Fin n) :
    teeth x (g + i) = c i := by
  rw [teeth, dif_pos (by omega)]
  exact Fin.append_right _ _ i

/-- The colours of a coloured comb of the proofs at the vertices of the back. -/
theorem truncatedCG_teeth {k m : ℕ} {c : Fin n → ℕ} (x : LegPath k m g c) {t : ℕ}
    (ht : t < g + n) : truncatedCG k (x.colours t) (teeth x t) (x.colours (t + 1)) = 1 := by
  rw [teeth, dif_pos ht, LegPath.colours, dif_pos (by omega), LegPath.colours, dif_pos (by omega)]
  exact (Finset.mem_filter.1 x.2.2).2.2.2 ⟨t, ht⟩

/-- The truncated Clebsch–Gordan coefficients with a colour zero. -/
theorem truncatedCG_zero_left {k i j : ℕ} : truncatedCG k 0 i j = 1 ↔ i = j ∧ i ≤ k := by
  rw [truncatedCG]
  split_ifs with h
  · exact iff_of_true rfl (by omega)
  · exact iff_of_false (by simp) (by omega)

theorem truncatedCG_zero_right {k i j : ℕ} : truncatedCG k i j 0 = 1 ↔ i = j ∧ i ≤ k := by
  rw [truncatedCG]
  split_ifs with h
  · exact iff_of_true rfl (by omega)
  · exact iff_of_false (by simp) (by omega)

namespace IsComb

variable (h : IsComb G loop leg b s) (hN : 2 ≤ g + n) (hG : WRT.IsLollipopShape G loop) {m : ℕ}
  (hm : 1 ≤ m) {point : Fin nV → ℕ} (hp : ∀ i, point (leg i) < 2 * m)
include h hN hG hm hp

/-- The teeth of a small colouring have colours at most `2 m - 1`. -/
theorem tooth_le {σ : Fin nE → ℕ} (hσ : σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point) {t : ℕ}
    (ht : t < g + n) : σ (s t) ≤ 2 * m - 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := (h.mem_lollipopColourings_iff hN hG hm point σ).1 hσ
  rcases Nat.lt_or_ge t g with hg | hg
  · have := (admissibleAt_iff hm).2 (h2 ⟨t, hg⟩)
    rw [AdmissibleAt, abs_le] at this
    simp only at this
    omega
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hg
    have := h3 ⟨i, by omega⟩
    have := hp ⟨i, by omega⟩
    simp only at *
    omega

/-- The edges along the back have in a small colouring colours at most `2 m - 1`. -/
theorem back_le {σ : Fin nE → ℕ} (hσ : σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point) {t : ℕ}
    (h0 : 1 ≤ t) (ht : t < g + n) : σ (b t) ≤ 2 * m - 1 := by
  by_cases h1 : t = 1
  · rw [h1, ← h.first]
    exact h.tooth_le hN hG hm hp hσ (by omega)
  by_cases h2 : t = g + n - 1
  · rw [h2, ← h.last]
    exact h.tooth_le hN hG hm hp hσ (by omega)
  · have := (admissibleAt_iff hm).2
      (((h.mem_lollipopColourings_iff hN hG hm point σ).1 hσ).2.2.2 t h0 (by omega))
    rw [AdmissibleAt, abs_le] at this
    omega

end IsComb

/-- **Small colourings of combs are combs of colours.**  Let the lollipop tree `G` be a comb with
`g` loops and `n` coloured points, `g + n ≥ 2`, whose points have colours below `2 m = p - 1`.  The
official small colourings of `G` at `p = 2 m + 1` that extend the colours of the points are the
coloured combs `Canon.BHMVPlanar.LegPath` of the proofs: the colours of the loops, of their sticks
and of the edges along the back are the same. -/
theorem exists_colouring_equiv_legPath (hG : WRT.IsLollipopTree G loop) (h : IsComb G loop leg b s)
    (hN : 2 ≤ g + n) {m : ℕ} (hm : 1 ≤ m) (point : Fin nV → ℕ)
    (hp : ∀ i, point (leg i) < 2 * m) :
    ∃ E : WRT.lollipopColourings G loop (2 * m + 1) point ≃
        LegPath (2 * m - 1) m g fun i => point (leg i),
      ∀ σ : WRT.lollipopColourings G loop (2 * m + 1) point,
        (∀ i, ((E σ).1.1 i : ℕ) = σ.1 (loop i)) ∧ (∀ i, ((E σ).1.2.1 i : ℕ) = σ.1 (s i)) ∧
        ∀ t, 1 ≤ t → t < g + n → (E σ).colours t = σ.1 (b t) := by
  set k := 2 * m - 1 with hk
  have hS := hG.2.2
  have hmem := h.mem_lollipopColourings_iff hN hS hm point
  have htl := fun σ hσ t => h.tooth_le hN hS hm hp (σ := σ) hσ (t := t)
  have hbl := fun σ hσ t => h.back_le hN hS hm hp (σ := σ) hσ (t := t)
  -- The colours along the back of a colouring.
  let c : (Fin nE → ℕ) → ℕ → ℕ := fun σ t => if t = 0 ∨ g + n ≤ t then 0 else σ (b t)
  have c0 : ∀ σ, c σ 0 = 0 := fun σ => if_pos (Or.inl rfl)
  have cN : ∀ σ t, g + n ≤ t → c σ t = 0 := fun σ t ht => if_pos (Or.inr ht)
  have cb : ∀ σ t, 1 ≤ t → t < g + n → c σ t = σ (b t) := fun σ t h1 h2 => if_neg (by omega)
  have hc : ∀ σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point, ∀ t, c σ t < k + 1 :=
    fun σ hσ t => by
      by_cases h' : t = 0 ∨ g + n ≤ t
      · exact (if_pos h').trans_lt (Nat.succ_pos _)
      · exact (if_neg h').trans_lt (Nat.lt_succ_of_le (hbl σ hσ t (by omega) (by omega)))
  have hpath : ∀ σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point, ∀ t < g + n,
      truncatedCG k (c σ t) (σ (s t)) (c σ (t + 1)) = 1 := fun σ hσ t ht => by
    by_cases h0 : t = 0
    · subst h0
      rw [c0, cb σ _ le_rfl (by omega), truncatedCG_zero_left, h.first]
      exact ⟨rfl, hbl σ hσ 1 le_rfl (by omega)⟩
    by_cases h1 : t = g + n - 1
    · rw [cN σ (t + 1) (by omega), cb σ t (by omega) ht, truncatedCG_zero_right, h1, h.last]
      exact ⟨rfl, hbl σ hσ _ (by omega) (by omega)⟩
    · rw [cb σ t (by omega) ht, cb σ (t + 1) (by omega) (by omega)]
      exact ((hmem σ).1 hσ).2.2.2 t (by omega) (by omega)
  have happ : ∀ σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point, ∀ t : Fin (g + n),
      Fin.append (fun j : Fin g => σ (s j)) (fun i => point (leg i)) t = σ (s t) := fun σ hσ t => by
    induction t using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.val_castAdd]
    | right i => rw [Fin.append_right, Fin.val_natAdd, ((hmem σ).1 hσ).2.2.1 i]
  let f : WRT.lollipopColourings G loop (2 * m + 1) point →
      LegPath k m g fun i => point (leg i) := fun σ =>
    ⟨(fun i => ⟨σ.1 (loop i), ((hmem σ).1 σ.2).1 i⟩,
      fun i => ⟨σ.1 (s i), Nat.lt_succ_of_le (htl σ σ.2 i (by omega))⟩,
      fun t => ⟨c σ t, hc σ σ.2 t⟩), ((hmem σ).1 σ.2).2.1,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, c0 σ, cN σ _ (by simp), fun t =>
        (congrArg (fun z => truncatedCG k (c σ t) z (c σ (t + 1))) (happ σ σ.2 t)).trans
          (hpath σ σ.2 t t.isLt)⟩⟩
  have hf3 : ∀ σ, ∀ t, 1 ≤ t → t < g + n → (f σ).colours t = σ.1 (b t) := fun σ t h1 h2 => by
    rw [LegPath.colours, dif_pos (by omega)]
    exact cb σ t h1 h2
  have hbij : Function.Bijective f := by
    constructor
    · intro σ σ' e
      have e1 : ∀ i, σ.1 (loop i) = σ'.1 (loop i) := fun i =>
        congrArg (fun x : LegPath k m g fun i => point (leg i) => (x.1.1 i : ℕ)) e
      have e2 : ∀ t, 1 ≤ t → t < g + n → σ.1 (b t) = σ'.1 (b t) := fun t h1 h2 => by
        rw [← hf3 σ t h1 h2, ← hf3 σ' t h1 h2, e]
      have e3 : ∀ t < g + n, σ.1 (s t) = σ'.1 (s t) := fun t ht => by
        rcases Nat.lt_or_ge t g with hg | hg
        · exact congrArg (fun x : LegPath k m g fun i => point (leg i) =>
            (x.1.2.1 ⟨t, hg⟩ : ℕ)) e
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hg
          exact (((hmem σ).1 σ.2).2.2.1 ⟨i, by omega⟩).trans
            (((hmem σ').1 σ'.2).2.2.1 ⟨i, by omega⟩).symm
      refine Subtype.ext (funext fun x => ?_)
      obtain ⟨i | t | t, rfl⟩ := h.edges.2 x
      exacts [e1 i, e2 _ (by omega) (by omega), e3 _ (by omega)]
    · intro x
      set E := Equiv.ofBijective _ h.edges with hE
      let u : Fin g ⊕ Fin (g + n - 1) ⊕ Fin (g + n - 2) → ℕ := Sum.elim (fun i => (x.1.1 i : ℕ))
        (Sum.elim (fun t => x.colours (t + 1)) fun t => teeth x (t + 1))
      let σ : Fin nE → ℕ := fun e => u (E.symm e)
      have hu : ∀ z, σ (E z) = u z := fun z => congrArg u (E.symm_apply_apply z)
      have s1 : ∀ i, σ (loop i) = x.1.1 i := fun i => hu (.inl i)
      have s2 : ∀ t, 1 ≤ t → t < g + n → σ (b t) = x.colours t := fun t h1 h2 => by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
        exact hu (.inr (.inl ⟨t, by omega⟩))
      have s3 : ∀ t < g + n, σ (s t) = teeth x t := fun t ht => by
        have h' := truncatedCG_teeth x ht
        by_cases h0 : t = 0
        · subst h0
          rw [x.colours_zero, truncatedCG_zero_left] at h'
          rw [h.first, s2 1 le_rfl (by omega), h'.1]
        by_cases h1 : t + 1 = g + n
        · obtain rfl : t = g + n - 1 := by omega
          rw [h.last, s2 _ (by omega) ht]
          rw [h1, x.colours_last, truncatedCG_zero_right] at h'
          exact h'.1
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.2 h0)
          exact hu (.inr (.inr ⟨t, by omega⟩))
      have hσ : σ ∈ WRT.lollipopColourings G loop (2 * m + 1) point := by
        refine (hmem σ).2 ⟨fun i => (s1 i).trans_lt (x.1.1 i).isLt, fun i => ?_, fun i => ?_,
          fun t h1 h2 => ?_⟩
        · rw [s1, s3 i (by omega), teeth_stick]
          exact x.2.1 i
        · rw [s3 _ (by omega), teeth_leg]
        · rw [s2 t h1 (by omega), s2 (t + 1) (by omega) (by omega), s3 t (by omega)]
          exact truncatedCG_teeth x (by omega)
      refine ⟨⟨σ, hσ⟩, LegPath.ext_of_eq (fun i => Fin.ext (s1 i)) (fun t ht => ?_) fun t ht => ?_⟩
      · rw [LegPath.sticks, dif_pos ht, LegPath.sticks, dif_pos ht]
        exact (s3 t (by omega)).trans (teeth_stick x ⟨t, ht⟩)
      · rw [LegPath.colours, dif_pos (by omega)]
        show c σ t = _
        by_cases h0 : t = 0
        · rw [h0, c0, x.colours_zero]
        by_cases h1 : t = g + n
        · rw [h1, cN σ _ le_rfl, x.colours_last]
        · rw [cb σ t (by omega) (by omega), s2 t (by omega) (by omega)]
  exact ⟨Equiv.ofBijective f hbij, fun σ => ⟨fun i => rfl, fun i => rfl, hf3 σ⟩⟩

end Published2.Links.Lollipop
