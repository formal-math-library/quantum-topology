/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.MarkedSurface.BandGraph.GoodMatching

/-!
# The good matchings of a band graph and their lifts

The band graph of a closed path of triangles, with its vertices, has the two copies of the cut edge
glued along their ends. A perfect matching of it is good if it contains the cut edge or if both
edges at the ends of the cut edge come from one side. The perfect matchings of the snake graph that contain a
copy of the cut edge descend to exactly these, each to another one.

## Main results

* `FurtherTheory.BandGraph.bijOn_descent`: the bijection.
-/

open MarkedSurface Cluster.Snake
open scoped Classical

noncomputable section

namespace FurtherTheory.BandGraph

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- **Gluing a graph to itself along two edges.**  The edges `e₁` and `e₂` without a common end are
made one edge by `q` and their ends are glued in pairs by `m`. The perfect matchings with one of the
two edges, which is then left out, are the perfect matchings of the glued graph that have the glued
edge or miss the ends of one of the two edges in the graph. -/
private theorem bijOn_glue {V W Ed B : Type*} [Fintype B] [Fintype Ed] {inc : Ed → V → Prop} {q : Ed → B}
    {m : V → W} {e₁ e₂ : Ed} (hq : Function.Surjective q) (hm : Function.Surjective m)
    (hqq : ∀ e e', q e = q e' ↔ e = e' ∨ (e = e₁ ∨ e = e₂) ∧ (e' = e₁ ∨ e' = e₂))
    (hend : ∀ e, ∃ v, inc e v) (hdisj : ∀ v, inc e₁ v → ¬ inc e₂ v)
    (hmm : ∀ u v, m u = m v → u = v ∨ (inc e₁ u ∧ inc e₂ v) ∨ (inc e₂ u ∧ inc e₁ v))
    (h12 : ∀ u, inc e₁ u → ∃ v, inc e₂ v ∧ m u = m v)
    (h21 : ∀ u, inc e₂ u → ∃ v, inc e₁ v ∧ m u = m v) :
    Set.BijOn (fun P : Finset Ed => Finset.univ.filter fun b => ∀ e, q e = b → e ∈ P)
      {P | (∀ v, ∃! e, e ∈ P ∧ inc e v) ∧ ∃ e ∈ P, e = e₁ ∨ e = e₂}
      {Q | (∀ w, ∃! b, b ∈ Q ∧ ∃ e u, q e = b ∧ m u = w ∧ inc e u) ∧
        (q e₁ ∈ Q ∨ (∀ e, q e ∈ Q → ∀ v, inc e₁ v → ¬ inc e v) ∨
          ∀ e, q e ∈ Q → ∀ v, inc e₂ v → ¬ inc e v)} := by
  have hmem : ∀ (P : Finset Ed) e, q e ∈ (Finset.univ.filter fun b => ∀ e, q e = b → e ∈ P) ↔
      e ∈ P ∧ (e = e₁ ∨ e = e₂ → ∀ e', e' = e₁ ∨ e' = e₂ → e' ∈ P) := by
    intro P e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hqq]
    exact ⟨fun h => ⟨h e (Or.inl rfl), fun he e' he' => h e' (Or.inr ⟨he', he⟩)⟩,
      fun h e' => fun he' => he'.elim (fun h' => h'.symm ▸ h.1) fun h' => h.2 h'.2 e' h'.1⟩
  have hqe : q e₁ = q e₂ := (hqq _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  -- the facts about the two copies, in either order
  have key : ∀ e₀, e₀ = e₁ ∨ e₀ = e₂ → ∃ e₀', (∀ e, (e = e₁ ∨ e = e₂) ↔ (e = e₀ ∨ e = e₀')) ∧
      (∀ v, inc e₀ v → ¬ inc e₀' v) ∧ q e₀ = q e₀' ∧
      (∀ u v, m u = m v → u = v ∨ (inc e₀ u ∧ inc e₀' v) ∨ (inc e₀' u ∧ inc e₀ v)) ∧
      ∀ u, inc e₀ u → ∃ v, inc e₀' v ∧ m u = m v := by
    rintro e₀ (rfl | rfl)
    · exact ⟨e₂, fun _ => Iff.rfl, hdisj, hqe, hmm, h12⟩
    · exact ⟨e₁, fun _ => or_comm, fun v h h' => hdisj v h' h, hqe.symm,
        fun u v h => (hmm u v h).imp_right Or.symm, h21⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro P ⟨hP, e₀, he₀, hcut⟩
    obtain ⟨e₀', hc, kd, kq, km, kp⟩ := key e₀ hcut
    have huniq : ∀ {e e' v}, e ∈ P → inc e v → e' ∈ P → inc e' v → e = e' := fun he hv he' hv' =>
      (hP _).unique ⟨he, hv⟩ ⟨he', hv'⟩
    have hmem' : ∀ e, q e ∈ (Finset.univ.filter fun b => ∀ e, q e = b → e ∈ P) ↔
        e ∈ P ∧ (e = e₀ ∨ e = e₀' → e₀' ∈ P) := by
      intro e
      rw [hmem, hc e]
      exact and_congr_right fun _ => ⟨fun h h' => h h' e₀' ((hc _).2 (Or.inr rfl)),
        fun h h' e' he' => ((hc e').1 he').elim (fun h => h.symm ▸ he₀) fun e => e.symm ▸ h h'⟩
    refine ⟨fun w => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ : ∃ v, ¬ inc e₀ v ∧ m v = w := by
        obtain ⟨v, rfl⟩ := hm w
        by_cases h : inc e₀ v
        · obtain ⟨v', h', e⟩ := kp v h
          exact ⟨v', fun h => kd v' h h', e.symm⟩
        · exact ⟨v, h, rfl⟩
      obtain ⟨e, ⟨he, hev⟩, -⟩ := hP v
      have hne : e ≠ e₀ := fun h => hv (h ▸ hev)
      refine ⟨q e, ⟨(hmem' e).2 ⟨he, fun h => h.elim (fun h => absurd h hne) (· ▸ he)⟩,
        e, v, rfl, rfl, hev⟩, ?_⟩
      rintro _ ⟨hb, e', u, rfl, hu, heu⟩
      obtain ⟨he', hcut'⟩ := (hmem' e').1 hb
      rcases km u v hu with rfl | ⟨h1, h2⟩ | ⟨-, h2⟩
      · rw [huniq he' heu he hev]
      · obtain rfl := huniq he' heu he₀ h1
        rw [huniq he hev (hcut' (Or.inl rfl)) h2, kq]
      · exact absurd h2 hv
    · by_cases h' : e₀' ∈ P
      · left
        rw [(hqq e₁ e₀).2 (Or.inr ⟨Or.inl rfl, hcut⟩)]
        exact (hmem' e₀).2 ⟨he₀, fun _ => h'⟩
      · right
        have : ∀ e, q e ∈ (Finset.univ.filter fun b => ∀ e, q e = b → e ∈ P) →
            ∀ v, inc e₀ v → ¬ inc e v := by
          intro e he v hv hev
          obtain ⟨he, hcut'⟩ := (hmem' e).1 he
          exact h' (hcut' (Or.inl (huniq he hev he₀ hv)))
        rcases hcut with rfl | rfl
        exacts [Or.inl this, Or.inr this]
  · rintro P ⟨hP, hPc⟩ P' ⟨hP', hPc'⟩ h
    have hsame : ∀ e, (e ∈ P ∧ (e = e₁ ∨ e = e₂ → ∀ e', e' = e₁ ∨ e' = e₂ → e' ∈ P)) ↔
        (e ∈ P' ∧ (e = e₁ ∨ e = e₂ → ∀ e', e' = e₁ ∨ e' = e₂ → e' ∈ P')) := fun e => by
      rw [← hmem, ← hmem]
      exact iff_of_eq (congrArg (q e ∈ ·) h)
    suffices hsub : ∀ R R' : Finset Ed, (∀ v, ∃! e, e ∈ R ∧ inc e v) →
        (∀ v, ∃! e, e ∈ R' ∧ inc e v) → (∃ e ∈ R', e = e₁ ∨ e = e₂) →
        (∀ e, (e ∈ R ∧ (e = e₁ ∨ e = e₂ → ∀ e', e' = e₁ ∨ e' = e₂ → e' ∈ R)) ↔
          (e ∈ R' ∧ (e = e₁ ∨ e = e₂ → ∀ e', e' = e₁ ∨ e' = e₂ → e' ∈ R'))) → R ⊆ R' from
      (hsub P P' hP hP' hPc' hsame).antisymm (hsub P' P hP' hP hPc fun e => (hsame e).symm)
    intro R R' hR hR' hRc hs e he
    by_cases hcut : e = e₁ ∨ e = e₂
    · by_contra hne
      obtain ⟨e', hc, kd, -⟩ := key e hcut
      obtain ⟨v, hv⟩ := hend e
      obtain ⟨x, ⟨hx, hxv⟩, -⟩ := hR' v
      have hxc : ¬ (x = e₁ ∨ x = e₂) := by
        rw [hc]
        rintro (rfl | rfl)
        exacts [hne hx, kd v hv hxv]
      have hxR : x ∈ R := ((hs x).2 ⟨hx, fun h => absurd h hxc⟩).1
      exact hxc ((hR v).unique ⟨hxR, hxv⟩ ⟨he, hv⟩ ▸ hcut)
    · exact ((hs e).1 ⟨he, fun h => absurd h hcut⟩).1
  · rintro Q ⟨hQ, hgood⟩
    obtain ⟨e₀, hcut, hgood⟩ : ∃ e₀, (e₀ = e₁ ∨ e₀ = e₂) ∧
        (q e₀ ∈ Q ∨ ∀ e, q e ∈ Q → ∀ v, inc e₀ v → ¬ inc e v) := by
      rcases hgood with h | h | h
      exacts [⟨e₁, Or.inl rfl, Or.inl h⟩, ⟨e₁, Or.inl rfl, Or.inr h⟩, ⟨e₂, Or.inr rfl, Or.inr h⟩]
    obtain ⟨e₀', hc, kd, kq, km, kp⟩ := key e₀ hcut
    have huniq : ∀ {e e' v}, q e ∈ Q → inc e v → q e' ∈ Q → inc e' v → q e = q e' :=
      fun he hv he' hv' => (hQ _).unique ⟨he, _, _, rfl, rfl, hv⟩ ⟨he', _, _, rfl, rfl, hv'⟩
    have hP : ∀ e, e ∈ Finset.univ.filter (fun e => q e ∈ Q ∨ e = e₀) ↔ q e ∈ Q ∨ e = e₀ := by simp
    refine ⟨Finset.univ.filter fun e => q e ∈ Q ∨ e = e₀, ⟨fun v => ?_, e₀, (hP _).2 (Or.inr rfl),
      hcut⟩, ?_⟩
    · simp only [hP]
      by_cases hv : inc e₀ v
      · refine ⟨e₀, ⟨Or.inr rfl, hv⟩, fun e ⟨he, hev⟩ => he.elim (fun he => ?_) id⟩
        rcases hgood with h | h
        · rcases (hqq _ _).1 (huniq he hev h hv) with h | h
          · exact h
          · exact ((hc e).1 h.1).resolve_right fun h => kd v hv (h ▸ hev)
        · exact absurd hev (h e he v hv)
      · obtain ⟨_, ⟨hb, e, u, rfl, hu, heu⟩, -⟩ := hQ (m v)
        have hex : ∃ e, q e ∈ Q ∧ inc e v := by
          rcases km u v hu with rfl | ⟨h1, h2⟩ | ⟨-, h2⟩
          · exact ⟨e, hb, heu⟩
          · exact ⟨e₀', kq ▸ hgood.resolve_right fun h => h e hb u h1 heu, h2⟩
          · exact absurd h2 hv
        obtain ⟨e, he, hev⟩ := hex
        refine ⟨e, ⟨Or.inl he, hev⟩, fun e' ⟨he', hev'⟩ => ?_⟩
        rcases (hqq _ _).1 (huniq (he'.resolve_right fun h => hv (h ▸ hev')) hev' he hev) with h | h
        · exact h
        · exact (((hc e').1 h.1).resolve_left fun h => hv (h ▸ hev')).trans
            (((hc e).1 h.2).resolve_left fun h => hv (h ▸ hev)).symm
    · ext b
      obtain ⟨e, rfl⟩ := hq b
      rw [hmem]
      simp only [hP]
      constructor
      · rintro ⟨he | rfl, h⟩
        · exact he
        · rcases h hcut e₀' ((hc _).2 (Or.inr rfl)) with h | h
          · exact kq ▸ h
          · obtain ⟨v, hv⟩ := hend e
            exact absurd (h ▸ hv) (kd v hv)
      · exact fun he => ⟨Or.inl he, fun h e' h' =>
          Or.inl ((hqq e' e).2 (Or.inr ⟨h', h⟩) ▸ he)⟩

/-- The first corners at two neighbouring corners of a tile differ. -/
theorem canon_ne_canon_add_one (b : ℕ → Bool) (j : ℕ) (k : Fin 4) :
    canon b j k ≠ canon b j (k + 1) := by
  rcases j with _ | j
  · fin_cases k <;> simp [canon_first]
  have h0 : canon b j 0 ≠ (j, 3) := by
    rcases j with _ | j
    · simp [canon_first]
    · cases h : b j <;> simp [canon_succ_zero, h]
  have h2 : canon b j 2 ≠ (j, 3) := by
    rcases j with _ | j
    · simp [canon_first]
    · cases h : b j <;> simp [canon_succ_two, h]
  have h3 := fun k k' => canon_ne b k k' (Nat.lt_succ_self j)
  fin_cases k <;> cases h : b j <;>
    simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, h, h0.symm, h2, h3, (h3 _ _).symm]

/-- The ends of an edge of the snake graph differ. -/
theorem ne_of_edgeEnds_eq {e : c.SnakeEdge} {x y : c.SnakeVertex} (h : c.edgeEnds e = s(x, y)) :
    x ≠ y := by
  rintro rfl
  have hx : ∀ v ∈ c.edgeEnds e, v = x := fun v hv => by
    rw [h] at hv
    exact (Sym2.mem_iff.1 hv).elim id id
  exact canon_ne_canon_add_one c.turn e.1.1 e.1.2 (congrArg c.firstCorner
    ((hx _ (Sym2.mem_mk_left _ _)).trans (hx _ (Sym2.mem_mk_right _ _)).symm))

/-- The two copies of the cut edge have no end in common if the path has two crossings or more. -/
theorem notMem_edgeEnds (hd : 2 ≤ d) {e e' : c.SnakeEdge} (he : c.IsCutEdge e)
    (he' : c.IsCutEdge e') (hne : e ≠ e') {v : c.SnakeVertex} (hv : v ∈ c.edgeEnds e) :
    v ∉ c.edgeEnds e' := by
  have key : ∀ {e e' : c.SnakeEdge}, (e.1.1 : ℕ) = 0 → (e.1.2 = 0 ∨ e.1.2 = 1) →
      (e'.1.1 : ℕ) + 1 = d → (e'.1.2 = 2 ∨ e'.1.2 = 3) → v ∈ c.edgeEnds e →
      v ∉ c.edgeEnds e' := by
    intro e e' h1 h2 h3 h4 hv hv'
    rw [c.mem_edgeEnds_iff, Inc, h1] at hv
    obtain ⟨j, hj⟩ : ∃ j, (e'.1.1 : ℕ) = j + 1 := ⟨e'.1.1 - 1, by omega⟩
    rw [c.mem_edgeEnds_iff, Inc, hj] at hv'
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;> rw [h2] at hv <;> rw [h4] at hv' <;>
      rcases hv with hv | hv <;> rw [← hv] at hv' <;> cases t : c.turn j <;>
      simp [canon_first, canon_succ_zero, canon_succ_two, canon_three, t] at hv'
  obtain ⟨j, j', hj, hj', h⟩ := he
  obtain ⟨i, i', hi, hi', h'⟩ := he'
  obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
  obtain rfl : i' = j' := Fin.ext (by omega)
  have h01 : ∀ (p : Prop) [Decidable p], (if p then (1 : Fin 4) else 0) = 0 ∨
      (if p then (1 : Fin 4) else 0) = 1 := fun p _ => by split_ifs <;> simp
  have h23 : ∀ (p : Prop) [Decidable p], (if p then (3 : Fin 4) else 2) = 2 ∨
      (if p then (3 : Fin 4) else 2) = 3 := fun p _ => by split_ifs <;> simp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact absurd (Subtype.ext (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))) hne
  · exact key (h1 ▸ hj) (h2 ▸ h01 _) (h3 ▸ hj') (h4 ▸ h23 _) hv
  · exact fun hv' => key (h3 ▸ hj) (h4 ▸ h01 _) (h1 ▸ hj') (h2 ▸ h23 _) hv' hv
  · exact absurd (Subtype.ext (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))) hne

/-- **The good matchings of a band graph are the matchings to which lifts descend**, one lift to
each. The ends `x`, `y` of one copy of the cut edge are glued to the ends `x'`, `y'` of the other,
whichever way round, and a perfect matching is good if it contains the cut edge or none of its edges
meets one of the two copies in the snake graph. -/
theorem bijOn_descent (hd : 2 ≤ d) {e e' : c.SnakeEdge} (he : c.IsCutEdge e)
    (he' : c.IsCutEdge e') (hne : e ≠ e') {x y x' y' : c.SnakeVertex}
    (h : c.edgeEnds e = s(x, y)) (h' : c.edgeEnds e' = s(x', y')) :
    Set.BijOn c.descent c.goodMatchings
      {Q | (∀ v : Quot fun v v' : c.SnakeVertex => (v = x ∧ v' = x') ∨ (v = y ∧ v' = y'),
          ∃! b, b ∈ Q ∧ ∃ e u, c.toBandEdge e = b ∧ Quot.mk _ u = v ∧ u ∈ c.edgeEnds e) ∧
        ((∃ e, c.IsCutEdge e ∧ c.toBandEdge e ∈ Q) ∨
          (∀ e, c.toBandEdge e ∈ Q → x ∉ c.edgeEnds e ∧ y ∉ c.edgeEnds e) ∨
          ∀ e, c.toBandEdge e ∈ Q → x' ∉ c.edgeEnds e ∧ y' ∉ c.edgeEnds e)} := by
  let r : c.SnakeVertex → c.SnakeVertex → Prop := fun v v' => (v = x ∧ v' = x') ∨ (v = y ∧ v' = y')
  have hiff : ∀ z, c.IsCutEdge z ↔ z = e ∨ z = e' := by
    obtain ⟨e₁, e₂, -, hiff⟩ := c.exists_cut_copies (by omega : 0 < d)
    grind
  have hin : ∀ v, v ∈ c.edgeEnds e ↔ v = x ∨ v = y := fun v => by rw [h, Sym2.mem_iff]
  have hin' : ∀ v, v ∈ c.edgeEnds e' ↔ v = x' ∨ v = y' := fun v => by rw [h', Sym2.mem_iff]
  have hdisj : ∀ v, v ∈ c.edgeEnds e → v ∉ c.edgeEnds e' := fun v => notMem_edgeEnds c hd he he' hne
  have hxy := ne_of_edgeEnds_eq c h
  have hxy' := ne_of_edgeEnds_eq c h'
  have hglue : ∀ u v : c.SnakeVertex, (Quot.mk _ u : Quot r) = Quot.mk _ v → u = v ∨
      (u ∈ c.edgeEnds e ∧ v ∈ c.edgeEnds e') ∨ (u ∈ c.edgeEnds e' ∧ v ∈ c.edgeEnds e) := by
    intro u v huv
    have hx := hdisj x ((hin x).2 (Or.inl rfl))
    have hy := hdisj y ((hin y).2 (Or.inr rfl))
    rw [hin'] at hx hy
    have := congrArg (Quot.lift (fun v => if v = x' then x else if v = y' then y else v) (by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> grind)) huv
    simp only at this
    grind
  have sx : (Quot.mk _ x : Quot r) = Quot.mk _ x' := Quot.sound (Or.inl ⟨rfl, rfl⟩)
  have sy : (Quot.mk _ y : Quot r) = Quot.mk _ y' := Quot.sound (Or.inr ⟨rfl, rfl⟩)
  have key := bijOn_glue (q := c.toBandEdge) (m := (Quot.mk _ : _ → Quot r))
    (inc := fun e v => v ∈ c.edgeEnds e) (e₁ := e) (e₂ := e') Quot.mk_surjective
    Quot.mk_surjective (fun a b => by rw [c.toBandEdge_eq_iff, hiff, hiff])
    (fun e => ⟨_, Sym2.mem_mk_left _ _⟩) hdisj hglue
    (fun u hu => by
      rcases (hin u).1 hu with rfl | rfl
      exacts [⟨x', (hin' _).2 (Or.inl rfl), sx⟩, ⟨y', (hin' _).2 (Or.inr rfl), sy⟩])
    fun u hu => by
      rcases (hin' u).1 hu with rfl | rfl
      exacts [⟨x, (hin _).2 (Or.inl rfl), sx.symm⟩, ⟨y, (hin _).2 (Or.inr rfl), sy.symm⟩]
  have hP : (c.goodMatchings : Set (Finset c.SnakeEdge)) =
      {P | (∀ v, ∃! z, z ∈ P ∧ v ∈ c.edgeEnds z) ∧ ∃ z ∈ P, z = e ∨ z = e'} := by
    ext P
    simp only [CrossingPath.goodMatchings_eq_filter, CrossingPath.perfectMatchings,
      Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hiff,
      CrossingPath.IsPerfectMatching]
  have hQ : ∀ Q : Finset c.BandEdge, ((∃ z, c.IsCutEdge z ∧ c.toBandEdge z ∈ Q) ∨
      (∀ z, c.toBandEdge z ∈ Q → x ∉ c.edgeEnds z ∧ y ∉ c.edgeEnds z) ∨
        ∀ z, c.toBandEdge z ∈ Q → x' ∉ c.edgeEnds z ∧ y' ∉ c.edgeEnds z) ↔
      (c.toBandEdge e ∈ Q ∨ (∀ z, c.toBandEdge z ∈ Q → ∀ v ∈ c.edgeEnds e, v ∉ c.edgeEnds z) ∨
        ∀ z, c.toBandEdge z ∈ Q → ∀ v ∈ c.edgeEnds e', v ∉ c.edgeEnds z) := by
    intro Q
    refine or_congr ⟨fun ⟨z, hz, hQ⟩ => ?_, fun h => ⟨e, he, h⟩⟩ ?_
    · rwa [c.toBandEdge_eq_iff.2 (Or.inr ⟨hz, he⟩)] at hQ
    · simp only [hin, hin', or_imp, forall_and, forall_eq]
  simp only [hP, hQ]
  exact key

/-- A snake graph with `d` tiles has `3 * d + 1` edges. -/
theorem card_snakeEdge (hd : 0 < d) : Fintype.card c.SnakeEdge = 3 * d + 1 := by
  have h : ∀ j : Fin d, (Finset.univ.filter fun i : Fin 4 =>
      ∀ j' : Fin d, (j' : ℕ) + 1 = j → i ≠ c.sharedIn j' j).card = if (j : ℕ) = 0 then 4 else 3 := by
    intro j
    split_ifs with hj
    · rw [Finset.filter_true_of_mem fun i _ j' h => absurd (h.trans hj) (Nat.succ_ne_zero _)]
      rfl
    · have : (Finset.univ.filter fun i : Fin 4 => ∀ j' : Fin d, (j' : ℕ) + 1 = j →
          i ≠ c.sharedIn j' j) = {c.sharedIn ⟨j - 1, by omega⟩ j}ᶜ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
          Finset.mem_singleton]
        refine ⟨fun h => h _ (show (j : ℕ) - 1 + 1 = j by omega), fun h j' hj' => ?_⟩
        rwa [show j' = ⟨j - 1, by omega⟩ from Fin.ext (show (j' : ℕ) = j - 1 by omega)]
      rw [this, Finset.card_compl]
      rfl
  rw [show Fintype.card c.SnakeEdge = Fintype.card {p : Fin d × Fin 4 //
    ∀ j : Fin d, (j : ℕ) + 1 = p.1 → p.2 ≠ c.sharedIn j p.1} from rfl, Fintype.card_subtype,
    ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  simp only [← Finset.card_filter, h]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Fin.sum_univ_succ]
  simp
  ring

/-- A band graph with `d` tiles has `3 * d` edges. -/
theorem card_bandEdge (hd : 0 < d) : Fintype.card c.BandEdge = 3 * d := by
  obtain ⟨e₁, e₂, hne, hiff⟩ := c.exists_cut_copies hd
  have hb : Function.Bijective fun e : {e : c.SnakeEdge // e ≠ e₂} => c.toBandEdge e := by
    refine ⟨fun x y h => Subtype.ext ?_, fun b => ?_⟩
    · have := c.toBandEdge_eq_iff.1 h
      grind
    · obtain ⟨e, rfl⟩ := Quot.mk_surjective b
      by_cases h : e = e₂
      · exact ⟨⟨e₁, hne⟩, c.toBandEdge_eq_iff.2 (Or.inr ⟨(hiff _).2 (Or.inl rfl),
          (hiff _).2 (Or.inr h)⟩)⟩
      · exact ⟨⟨e, h⟩, rfl⟩
  rw [← Fintype.card_of_bijective hb, Fintype.card_subtype_compl, card_snakeEdge c hd]
  simp

end FurtherTheory.BandGraph

end
