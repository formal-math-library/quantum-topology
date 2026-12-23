/-
The strands of a proper power in the free product with an infinite cyclic group.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeProduct

/-!
# The strands of a proper power in the free product with an infinite cyclic group

Let `A` be locally indicable, let `D = C * ⟨t⟩` in `A * ⟨t⟩` and let `w = η₀α₀ ⋯ η_{m-1}α_{m-1}`
with every `η` in `D` and every `α` in `A`, none of them in `C`.  In the quotient by the normal
closure of `wⁿ`, `n ≥ 2`, the translates of the line of `w` that pass through `D` at different
strands `η` lie in different orbits of `D`: otherwise the edges of fewer than `n - 1` periods,
counted by the cosets of `D`, would spell an axis.

## Main results

* `TreeSpelling.CoprodInt.eq_of_mk_prefix_eq`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling.CoprodInt

open NormalSurfaces.Haken Monoid
open scoped Classical

variable {A : Type*} [Group A]

theorem smul_vertex (g x : CoprodInt A) : g • vertex x = vertex (g * x) :=
  MulAction.Quotient.smul_mk _ _ _

/-- The product of `c` strands and the letters that follow them, going around cyclically. -/
def cyclicPrefix (η α : ℕ → CoprodInt A) (m c : ℕ) : CoprodInt A :=
  ((List.range c).map fun q => η (q % m) * α (q % m)).prod

variable {η α : ℕ → CoprodInt A} {m : ℕ}

theorem cyclicPrefix_succ (c : ℕ) :
    cyclicPrefix η α m (c + 1) = cyclicPrefix η α m c * (η (c % m) * α (c % m)) := by
  simp [cyclicPrefix, List.range_succ]

theorem cyclicPrefix_add_period (c : ℕ) :
    cyclicPrefix η α m (m + c) = cyclicPrefix η α m m * cyclicPrefix η α m c := by
  simp [cyclicPrefix, List.range_add, List.map_append, Function.comp_def]

theorem cyclicPrefix_mul_period (k c : ℕ) :
    cyclicPrefix η α m (k * m + c) = cyclicPrefix η α m m ^ k * cyclicPrefix η α m c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * m + c = m + (k * m + c) by ring, cyclicPrefix_add_period, ih, pow_succ',
      mul_assoc]

variable (C : Subgroup A)

/-- The blocks of a periodic line: each strand gives a piece inside one coset of `C * ⟨t⟩`. -/
theorem exists_blocks
    (hη : ∀ q < m, η q ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hηA : ∀ q < m, η q ∉ (Coprod.inl : A →* CoprodInt A).range)
    (hα : ∀ q < m, α q ∈ (Coprod.inl : A →* CoprodInt A).range) (hm : 0 < m) :
    ∃ β : ℕ → List (CoprodInt A × Bool), ∀ c,
      IsEdgeWalk (tree A).ends (vertex (cyclicPrefix η α m c)) (β c)
          (vertex (cyclicPrefix η α m (c + 1))) ∧ IsReducedWalk (β c) ∧ β c ≠ [] ∧
        ∀ e ∈ (β c).map Prod.fst, (cyclicPrefix η α m c)⁻¹ * e ∈
          (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range := by
  refine ⟨fun c => ((tree A).path (vertex 1) (vertex (η (c % m)))).map
    (moveDart (cyclicPrefix η α m c)), fun c => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := FreeTree.isEdgeWalk_moveDart (cyclicPrefix η α m c)
      ((tree A).path_walk (vertex 1) (vertex (η (c % m))))
    obtain ⟨a, ha⟩ := hα _ (Nat.mod_lt c hm)
    rwa [smul_vertex, smul_vertex, mul_one, ← vertex_mul_inl (_ * η (c % m)) a, ha, mul_assoc,
      ← cyclicPrefix_succ] at h
  · exact FreeTree.isReducedWalk_moveDart _ ((tree A).path_reduced _ _)
  · rw [ne_eq, List.map_eq_nil_iff]
    refine FreeTree.path_ne_nil fun h => hηA _ (Nat.mod_lt c hm) ?_
    simpa using QuotientGroup.eq.1 h
  · intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    rw [moveDart_fst, smul_eq_mul, inv_mul_cancel_left]
    exact mem_range_of_mem_path C (hη _ (Nat.mod_lt c hm)) _ (List.mem_map_of_mem ht)

/-- Different blocks lie in different cosets. -/
theorem mk_cyclicPrefix_injective
    (hη : ∀ q < m, η q ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hηA : ∀ q < m, η q ∉ (Coprod.inl : A →* CoprodInt A).range)
    (hα : ∀ q < m, α q ∈ (Coprod.inl : A →* CoprodInt A).range)
    (hαD : ∀ q < m, α q ∉ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hm : 0 < m) :
    Function.Injective fun c => (QuotientGroup.mk (cyclicPrefix η α m c) :
      CoprodInt A ⧸ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range) := by
  set D := (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range
  obtain ⟨β, hβ⟩ := exists_blocks C hη hηA hα hm
  have hadj : ∀ c, (cyclicPrefix η α m c)⁻¹ * cyclicPrefix η α m (c + 1) ∉ D := fun c h => by
    rw [cyclicPrefix_succ, inv_mul_cancel_left] at h
    exact hαD _ (Nat.mod_lt c hm) ((mul_mem_cancel_left (hη _ (Nat.mod_lt c hm))).1 h)
  -- The concatenated blocks form a reduced walk.
  have hcat : ∀ d c, ∃ l : List (CoprodInt A × Bool),
      IsEdgeWalk (tree A).ends (vertex (cyclicPrefix η α m c)) l
        (vertex (cyclicPrefix η α m (c + d + 1))) ∧ IsReducedWalk l ∧
      (∀ hne : l ≠ [], (cyclicPrefix η α m c)⁻¹ * (l.head hne).1 ∈ D) ∧
      ∀ q, c ≤ q → q ≤ c + d → ∀ e ∈ (β q).map Prod.fst, e ∈ l.map Prod.fst := by
    intro d
    induction d with
    | zero =>
      intro c
      obtain ⟨h₁, h₂, -, h₄⟩ := hβ c
      refine ⟨β c, h₁, h₂, fun hne => h₄ _ (List.mem_map_of_mem (List.head_mem hne)),
        fun q hq hq' e he => ?_⟩
      rwa [show q = c by omega] at he
    | succ d ih =>
      intro c
      obtain ⟨l, hl, hlr, hhead, hall⟩ := ih (c + 1)
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hβ c
      refine ⟨β c ++ l, h₁.append (by rwa [show c + (d + 1) + 1 = c + 1 + d + 1 by omega]), ?_,
        fun hne => ?_, fun q hq hq' e he => ?_⟩
      · rw [IsReducedWalk, List.map_append, List.isChain_append]
        refine ⟨h₂, hlr, fun a ha b hb hab => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_of_mem_getLast? ha)
        have hln : l ≠ [] := by rintro rfl; simp at hb
        rw [List.head?_map, List.head?_eq_some_head hln] at hb
        obtain rfl : (l.head hln).1 = b := by simpa using hb
        have h₅ := h₄ _ (List.mem_map_of_mem ht)
        rw [hab] at h₅
        refine hadj c ?_
        have := mul_mem h₅ (inv_mem (hhead hln))
        simpa [mul_assoc, D] using this
      · rw [List.head_append_of_ne_nil h₃]
        exact h₄ _ (List.mem_map_of_mem (List.head_mem h₃))
      · rw [List.map_append, List.mem_append]
        rcases hq.eq_or_lt with rfl | hlt
        · exact .inl he
        · exact .inr (hall q (by omega) (by omega) e he)
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (by omega)
  have habD : (cyclicPrefix η α m a)⁻¹ * cyclicPrefix η α m b ∈ D := QuotientGroup.eq.1 hab
  rcases (show b = a + 1 ∨ a + 1 < b by omega) with rfl | hgap
  · exact hadj a habD
  obtain ⟨l, hl, hlr, -, hall⟩ := hcat (b - a - 1) a
  rw [show a + (b - a - 1) + 1 = b by omega] at hl
  obtain ⟨-, -, h₃, h₄⟩ := hβ (a + 1)
  have he : ((β (a + 1)).head h₃).1 ∈ (β (a + 1)).map Prod.fst :=
    List.mem_map_of_mem (List.head_mem h₃)
  have hmem := hall (a + 1) (by omega) (by omega) _ he
  rw [FreeTree.eq_path hl hlr] at hmem
  have h₅ := mem_range_of_mem_path C habD ((cyclicPrefix η α m a)⁻¹ * ((β (a + 1)).head h₃).1) <| by
    have h := (FreeTree.mem_path_smul (T := tree A) (g := (cyclicPrefix η α m a)⁻¹)).2 hmem
    rwa [smul_vertex, smul_vertex, inv_mul_cancel, smul_eq_mul] at h
  refine hadj a ?_
  have := mul_mem h₅ (inv_mem (h₄ _ he))
  simpa [mul_assoc, D] using this

/-- The axis of a product of strands, with a position in each block. -/
theorem exists_strandAxis
    (hη : ∀ q < m, η q ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hηA : ∀ q < m, η q ∉ (Coprod.inl : A →* CoprodInt A).range)
    (hα : ∀ q < m, α q ∈ (Coprod.inl : A →* CoprodInt A).range)
    (hαD : ∀ q < m, α q ∉ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hm : 0 < m) :
    ∃ (Ax : Axis (tree A) (cyclicPrefix η α m m)) (pos : Fin m → ℤ),
      ∀ q : Fin m, (cyclicPrefix η α m q)⁻¹ * (Ax.dart (pos q)).1 ∈
        (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range := by
  set D := (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range
  obtain ⟨β, hβ⟩ := exists_blocks C hη hηA hα hm
  have hinj := mk_cyclicPrefix_injective C hη hηA hα hαD hm
  have hcat : ∀ c, IsEdgeWalk (tree A).ends (vertex 1) ((List.range c).flatMap β)
      (vertex (cyclicPrefix η α m c)) ∧ IsReducedWalk ((List.range c).flatMap β) := by
    intro c
    induction c with
    | zero => exact ⟨by show vertex 1 = _; simp [cyclicPrefix], List.isChain_nil⟩
    | succ c ih =>
      obtain ⟨h₁, h₂, -, h₄⟩ := hβ c
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨ih.1.append h₁, ?_⟩
      rw [IsReducedWalk, List.map_append, List.isChain_append]
      refine ⟨ih.2, h₂, fun a ha b hb hab => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_of_mem_getLast? ha)
      obtain ⟨q, hq, htq⟩ := List.mem_flatMap.1 ht
      have h₅ := h₄ b (List.mem_of_mem_head? hb)
      rw [← hab] at h₅
      have h₆ := mul_mem ((hβ q).2.2.2 _ (List.mem_map_of_mem htq)) (inv_mem h₅)
      refine absurd (hinj (show QuotientGroup.mk _ = (QuotientGroup.mk _ : CoprodInt A ⧸ D) from
        QuotientGroup.eq.2 (show (cyclicPrefix η α m q)⁻¹ * cyclicPrefix η α m c ∈ D by
          simpa [mul_assoc, D] using h₆))) ?_
      exact ne_of_lt (List.mem_range.1 hq)
  obtain ⟨hwalk, hred⟩ := hcat m
  set p := (List.range m).flatMap β with hp
  rw [← mul_one (cyclicPrefix η α m m), ← smul_vertex] at hwalk
  have hmem : ∀ q < m, ∀ t ∈ β q, t ∈ p := fun q hq t ht =>
    List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, ht⟩
  have hne : p ≠ [] := List.ne_nil_of_mem (hmem 0 hm _ (List.head_mem (hβ 0).2.2.1))
  obtain ⟨Ax, -, hdart⟩ := (tree A).exists_axis_of_walk hwalk hred hne fun heq => by
    obtain ⟨q, hq, hhead⟩ := List.mem_flatMap.1 (List.head_mem hne)
    obtain ⟨q', hq', hlast⟩ := List.mem_flatMap.1 (List.getLast_mem hne)
    have h₁ := (hβ q).2.2.2 _ (List.mem_map_of_mem hhead)
    have h₂ := (hβ q').2.2.2 _ (List.mem_map_of_mem hlast)
    rw [← heq, smul_eq_mul] at h₂
    have h₃ : (cyclicPrefix η α m (m + q))⁻¹ * cyclicPrefix η α m q' ∈ D := by
      have := mul_mem h₁ (inv_mem h₂)
      rw [cyclicPrefix_add_period]
      simpa [mul_assoc, D] using this
    have := hinj (show QuotientGroup.mk _ = (QuotientGroup.mk _ : CoprodInt A ⧸ D) from
      QuotientGroup.eq.2 h₃)
    have := List.mem_range.1 hq'
    omega
  have hpos : ∀ q : Fin m, ∃ j, ∃ hj : j < p.length, p[j] = (β q).head (hβ q).2.2.1 := fun q =>
    List.mem_iff_getElem.1 (hmem q q.2 _ (List.head_mem _))
  choose j hj hjq using hpos
  refine ⟨Ax, fun q => j q, fun q => ?_⟩
  rw [hdart _ (hj q), hjq]
  exact (hβ q).2.2.2 _ (List.mem_map_of_mem (List.head_mem _))

/-- **Few cosets cannot spell.**  Two points of the line of `w` less than `n - 1` periods apart
stay in different orbits. -/
theorem mk_prefix_ne (hA : IsLocallyIndicable A)
    (hη : ∀ q < m, η q ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hηA : ∀ q < m, η q ∉ (Coprod.inl : A →* CoprodInt A).range)
    (hα : ∀ q < m, α q ∈ (Coprod.inl : A →* CoprodInt A).range)
    (hαD : ∀ q < m, α q ∉ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range)
    (hm : 0 < m) {n : ℕ} (hn : 2 ≤ n) {b c : ℕ} (hbc : b < c) (hlt : c - b < (n - 1) * m)
    {u d : CoprodInt A} (hu : u ∈ Subgroup.normalClosure {cyclicPrefix η α m m ^ n})
    (hd : d ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range) :
    (cyclicPrefix η α m b)⁻¹ * cyclicPrefix η α m c ≠ u * d := by
  set D := (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range
  set Q := cyclicPrefix η α m
  intro hud
  replace hud := hud.symm
  obtain ⟨β, hβ⟩ := exists_blocks C hη hηA hα hm
  have hinj := mk_cyclicPrefix_injective C hη hηA hα hαD hm
  obtain ⟨Ax, pos, hpos⟩ := exists_strandAxis C hη hηA hα hαD hm
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [one_mul] at hud
    exact absurd (hinj (show QuotientGroup.mk _ = (QuotientGroup.mk _ : CoprodInt A ⧸ D) from
      QuotientGroup.eq.2 (hud ▸ hd))) hbc.ne
  obtain ⟨r, B, k, hk, hwr, hBdart, hB⟩ := Ax.exists_primitive
  have hper : Ax.period = k * B.period := by
    have h₁ := B.translates_zpow k
    have h₂ : B.Translates (r ^ (k : ℤ)) Ax.period := fun i => by
      rw [zpow_natCast, ← hwr, hBdart]; exact Ax.moveDart_dart i
    have h₃ := congrArg Prod.fst ((h₁ 0).symm.trans (h₂ 0))
    exact_mod_cast (by simpa using B.edge_injective h₃.symm : (Ax.period : ℤ) = k * B.period)
  -- The start of the path is the end of the block `b`.
  set x := vertex ((Q b)⁻¹ * Q (b + 1))
  have hspelt := B.isSpelt_path hB (stabilizer_isLocallyIndicable hA)
    (n := k * n) (by nlinarith) (u := u) (by rw [pow_mul, ← hwr]; exact hu) hu1 x
  obtain ⟨y, i, hyi⟩ := hspelt
  -- A walk with few cosets.
  have hwalk : ∀ e, ∃ l, IsEdgeWalk (tree A).ends x l (vertex ((Q b)⁻¹ * Q (b + 1 + e))) ∧
      ∀ s ∈ l, ∃ q, b + 1 ≤ q ∧ q < b + 1 + e ∧ (Q q)⁻¹ * (Q b * s.1) ∈ D := by
    intro e
    induction e with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ e ih =>
      obtain ⟨l, hl, hlq⟩ := ih
      obtain ⟨h₁, -, -, h₄⟩ := hβ (b + 1 + e)
      refine ⟨l ++ (β (b + 1 + e)).map (moveDart (Q b)⁻¹), hl.append ?_, fun s hs => ?_⟩
      · have h := FreeTree.isEdgeWalk_moveDart (Q b)⁻¹ h₁
        rwa [smul_vertex, smul_vertex] at h
      · rcases List.mem_append.1 hs with hs | hs
        · obtain ⟨q, h₅, h₆, h₇⟩ := hlq s hs
          exact ⟨q, h₅, by omega, h₇⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
          refine ⟨b + 1 + e, by omega, by omega, ?_⟩
          rw [moveDart_fst, smul_eq_mul, mul_inv_cancel_left]
          exact h₄ _ (List.mem_map_of_mem ht)
  obtain ⟨l, hl, hlq⟩ := hwalk (c - b - 1)
  rw [show b + 1 + (c - b - 1) = c by omega] at hl hlq
  set g := (Q b)⁻¹ * Q c
  have hu' : u = g * d⁻¹ := eq_mul_inv_of_mul_eq hud
  -- Inside the coset of `g`.
  set z := d⁻¹ * η (b % m)
  have hz : z ∈ D := mul_mem (inv_mem hd) (hη _ (Nat.mod_lt b hm))
  have hend : u • x = g • vertex z := by
    obtain ⟨a, ha⟩ := hα _ (Nat.mod_lt b hm)
    show u • vertex ((Q b)⁻¹ * Q (b + 1)) = _
    rw [show Q (b + 1) = Q b * (η (b % m) * α (b % m)) from cyclicPrefix_succ b,
      inv_mul_cancel_left, smul_vertex, smul_vertex, ← ha, ← mul_assoc, vertex_mul_inl, hu', mul_assoc]
  -- All edges of the path lie in few cosets.
  let cosets : Finset (CoprodInt A ⧸ D) :=
    (Finset.Icc (b + 1) c).image fun q => QuotientGroup.mk ((Q b)⁻¹ * Q q)
  have hsub : ∀ e ∈ ((tree A).path x (u • x)).map Prod.fst,
      (QuotientGroup.mk e : CoprodInt A ⧸ D) ∈ cosets := by
    intro e he
    rw [hend] at he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (FreeTree.mem_of_mem_path
      (l := l ++ ((tree A).path (vertex 1) (vertex z)).map (moveDart g)) (hl.append (by
        have h := FreeTree.isEdgeWalk_moveDart g ((tree A).path_walk (vertex 1) (vertex z))
        rwa [smul_vertex, mul_one] at h)) he)
    refine Finset.mem_image.2 ?_
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨q, h₁, h₂, h₃⟩ := hlq s hs
      exact ⟨q, Finset.mem_Icc.2 ⟨h₁, h₂.le⟩, QuotientGroup.eq.2 (by simpa [mul_assoc, D] using h₃)⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      refine ⟨c, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, QuotientGroup.eq.2 ?_⟩
      rw [moveDart_fst, smul_eq_mul, inv_mul_cancel_left]
      exact mem_range_of_mem_path C hz _ (List.mem_map_of_mem ht)
  -- The spelt piece meets many cosets.
  have hpiece : ∀ j, i ≤ j → j < i + ((((n - 1) * Ax.period : ℕ)) : ℤ) →
      (QuotientGroup.mk (y * (Ax.dart j).1) : CoprodInt A ⧸ D) ∈ cosets := by
    intro j h₁ h₂
    refine hsub _ ?_
    have hle : (n - 1) * Ax.period ≤ (k * n - 1) * B.period + 1 := by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [hper, Nat.add_sub_cancel, show k * (p + 1) - 1 = k * p + (k - 1) by rw [mul_add]; omega]
      nlinarith
    have hmem : y * (Ax.dart j).1 ∈
        ((B.segment i ((k * n - 1) * B.period + 1)).map (moveDart y)).map Prod.fst := by
      rw [← hBdart]
      exact List.mem_map.2 ⟨_, List.mem_map_of_mem (B.mem_segment h₁
        (h₂.trans_le (by have : (((n - 1) * Ax.period : ℕ) : ℤ) ≤
          (((k * n - 1) * B.period + 1 : ℕ) : ℤ) := by exact_mod_cast hle
                         linarith))), rfl⟩
    rcases hyi with h | h
    · exact (h.map Prod.fst).subset hmem
    · refine (h.map Prod.fst).subset ?_
      simpa [List.map_reverse, List.map_map, Function.comp_def] using hmem
  have hL : (0 : ℤ) < Ax.period := by exact_mod_cast Ax.period_pos
  let j : Fin m × Fin (n - 1) → ℤ := fun qt =>
    pos qt.1 + (-((pos qt.1 - i) / (Ax.period : ℤ)) + (qt.2 : ℤ)) * Ax.period
  have hj : ∀ qt, i ≤ j qt ∧ j qt < i + (((n - 1) * Ax.period : ℕ) : ℤ) := by
    intro qt
    have h₁ := Int.emod_nonneg (pos qt.1 - i) hL.ne'
    have h₂ := Int.emod_lt_of_pos (pos qt.1 - i) hL
    have h₃ := Int.emod_add_mul_ediv (pos qt.1 - i) (Ax.period : ℤ)
    have h₄ : ((qt.2 : ℕ) : ℤ) + 1 ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast qt.2.2
    simp only [j]
    push_cast
    constructor <;> nlinarith
  have hcard : (n - 1) * m ≤ cosets.card := by
    rw [show (n - 1) * m = (Finset.univ : Finset (Fin m × Fin (n - 1))).card by simp [mul_comm]]
    refine Finset.card_le_card_of_injOn
      (fun qt => (QuotientGroup.mk (y * (Ax.dart (j qt)).1) : CoprodInt A ⧸ D))
      (fun qt _ => hpiece _ (hj qt).1 (hj qt).2) ?_
    rintro ⟨q, t⟩ - ⟨q', t'⟩ - heq
    set a := -((pos q - i) / (Ax.period : ℤ)) + (t : ℤ)
    set a' := -((pos q' - i) / (Ax.period : ℤ)) + (t' : ℤ)
    have hmk : ∀ (q : Fin m) (a : ℤ), (QuotientGroup.mk (y * (Ax.dart (pos q + a * Ax.period)).1) :
        CoprodInt A ⧸ D) = QuotientGroup.mk (y * (Q m ^ a * Q q)) := fun q a => by
      rw [← Ax.translates_zpow a, moveDart_fst, smul_eq_mul]
      refine QuotientGroup.eq.2 ?_
      have := inv_mem (hpos q)
      simpa [mul_assoc, Q, D] using this
    change (QuotientGroup.mk (y * (Ax.dart (pos q + a * Ax.period)).1) : CoprodInt A ⧸ D) =
      QuotientGroup.mk (y * (Ax.dart (pos q' + a' * Ax.period)).1) at heq
    rw [hmk, hmk] at heq
    have key : ∀ {q q' : Fin m} {a a' : ℤ}, a ≤ a' →
        (QuotientGroup.mk (y * (Q m ^ a * Q q)) : CoprodInt A ⧸ D) =
          QuotientGroup.mk (y * (Q m ^ a' * Q q')) → a = a' ∧ q = q' := by
      intro q q' a a' haa h
      obtain ⟨e, rfl⟩ : ∃ e : ℕ, a' = a + e := ⟨(a' - a).toNat, by omega⟩
      have h' := QuotientGroup.eq.1 h
      rw [zpow_add, zpow_natCast, show (y * (Q m ^ a * Q q))⁻¹ * (y * (Q m ^ a * Q m ^ e * Q q')) =
        (Q q)⁻¹ * (Q m ^ e * Q q') by group, ← cyclicPrefix_mul_period] at h'
      have h₁ : (q : ℕ) = e * m + q' := hinj (QuotientGroup.eq.2 h')
      rcases Nat.eq_zero_or_pos e with rfl | he
      · exact ⟨by simp, Fin.ext (by simpa using h₁)⟩
      · have := Nat.le_mul_of_pos_left m he
        have := q.2
        omega
    obtain ⟨haa, rfl⟩ : a = a' ∧ q = q' := (le_total a a').elim (fun h => key h heq) fun h =>
      (key h heq.symm).imp Eq.symm Eq.symm
    simp only [a, a', add_right_inj, Nat.cast_inj, Fin.val_inj] at haa
    rw [haa]
  have hle : cosets.card ≤ c - b := Finset.card_image_le.trans (by simp)
  omega

/-- **Different strands stay apart.** -/
theorem eq_of_mk_prefix_eq (hA : IsLocallyIndicable A) {m : ℕ} (η : ℕ → CoprodInt ↥C) (α : ℕ → A)
    (hη : ∀ q < m, η q ∉ (Coprod.inl : ↥C →* CoprodInt ↥C).range) (hα : ∀ q < m, α q ∉ C) {n : ℕ}
    (hn : 2 ≤ n) {i j : ℕ} (hi : i < m) (hj : j < m) (h : CoprodInt ↥C) (k : ℤ) :
    let φ := Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))
    let P : ℕ → CoprodInt A := fun c => ((List.range c).map fun q => φ (η q) * Coprod.inl (α q)).prod
    let π := QuotientGroup.mk' (Subgroup.normalClosure {P m ^ n})
    π (P i * φ h * (P j)⁻¹) = π (P m) ^ k → i = j := by
  intro φ P π heq
  by_contra hij
  have hm : 0 < m := by omega
  let η' : ℕ → CoprodInt A := fun q => φ (η q)
  let α' : ℕ → CoprodInt A := fun q => Coprod.inl (α q)
  set Q := cyclicPrefix η' α' m
  have hPQ : ∀ c ≤ m, P c = Q c := fun c hc => by
    refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
    rw [Nat.mod_eq_of_lt ((List.mem_range.1 hq).trans_le hc)]
  have hη₁ : ∀ q < m, η' q ∈ φ.range := fun q _ => ⟨η q, rfl⟩
  have hfst : ∀ z, Coprod.fst (φ z) ∈ C := fun z => by
    induction z using Coprod.induction_on with
    | inl c => simp [φ]
    | inr _ => simp [φ]
    | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
  have hη₂ : ∀ q < m, η' q ∉ (Coprod.inl : A →* CoprodInt A).range := by
    rintro q hq ⟨a, ha⟩
    have haC : a ∈ C := by simpa [η', ← ha] using hfst (η q)
    exact hη q hq ⟨⟨a, haC⟩, map_subtype_injective C (by simpa [η', φ] using ha)⟩
  have hα₁ : ∀ q < m, α' q ∈ (Coprod.inl : A →* CoprodInt A).range := fun q _ => ⟨α q, rfl⟩
  have hα₂ : ∀ q < m, α' q ∉ φ.range := by
    rintro q hq ⟨z, hz⟩
    exact hα q hq (by simpa [hz, α'] using hfst z)
  -- Two points on the line, less than `n` periods apart.
  set N := Subgroup.normalClosure {P m ^ n}
  have hwn : π (Q m) ^ n = 1 := by
    rw [← map_pow, ← hPQ m le_rfl]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hQ : ∀ e c, π (Q (e * m + c)) = π (Q m) ^ e * π (Q c) := fun e c => by
    show π (cyclicPrefix η' α' m (e * m + c)) = _
    rw [cyclicPrefix_mul_period, map_mul, map_pow]
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at heq
  replace heq : π (Q i) * π (φ h) = π (Q m) ^ k * π (Q j) := by
    rw [← hPQ i hi.le, ← hPQ j hj.le, ← hPQ m le_rfl]
    exact heq
  -- An equation between two orbits.
  have hno : ∀ {b c : ℕ} {z : CoprodInt ↥C}, b < c → c - b < (n - 1) * m →
      π (Q b) * π (φ z) ≠ π (Q c) := fun {b c z} hbc hlt he => by
    have hu : (Q b)⁻¹ * Q c * (φ z)⁻¹ ∈ Subgroup.normalClosure {Q m ^ n} := by
      rw [← hPQ m le_rfl]
      refine (QuotientGroup.eq_one_iff _).1 (show π _ = 1 from ?_)
      rw [map_mul, map_mul, map_inv, map_inv, ← he, inv_mul_cancel_left, mul_inv_cancel]
    exact mk_prefix_ne C hA hη₁ hη₂ hα₁ hα₂ hm hn hbc hlt hu
      ⟨z, rfl⟩ (by simp [mul_assoc, Q, φ])
  obtain ⟨e, he, hd₀, hd⟩ : ∃ e : ℕ, π (Q i) * π (φ h) = π (Q m) ^ e * π (Q j) ∧
      i < e * m + j ∧ e * m + j - i < n * m := by
    have hmod : ∀ e : ℕ, (n : ℤ) ∣ (k - e) → π (Q i) * π (φ h) = π (Q m) ^ e * π (Q j) := by
      rintro e ⟨t, ht⟩
      rw [heq]
      congr 1
      rw [show k = (n : ℤ) * t + e by linarith, zpow_add, zpow_mul, zpow_natCast, hwn, one_zpow,
        one_mul, zpow_natCast]
    have hnz : (0 : ℤ) < n := by omega
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h₁ := Int.emod_nonneg k hnz.ne'
      have h₂ := Int.emod_lt_of_pos k hnz
      refine ⟨(k % n).toNat, hmod _ ⟨k / n, ?_⟩, by omega, ?_⟩
      · rw [Int.toNat_of_nonneg h₁]; have := Int.emod_add_mul_ediv k (n : ℤ); linarith
      · have h₃ : (k % n).toNat * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
        have h₄ : (n - 1) * m + m = n * m := by rw [← Nat.succ_mul]; congr 1; omega
        omega
    · have h₁ := Int.emod_nonneg (k - 1) hnz.ne'
      have h₂ := Int.emod_lt_of_pos (k - 1) hnz
      refine ⟨((k - 1) % n).toNat + 1, hmod _ ⟨(k - 1) / n, ?_⟩, ?_, ?_⟩
      · rw [Nat.cast_succ, Int.toNat_of_nonneg h₁]
        have := Int.emod_add_mul_ediv (k - 1) (n : ℤ)
        linarith
      · rw [Nat.succ_mul]; omega
      · have h₃ : (((k - 1) % n).toNat + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
        have := Nat.mul_pos (show 0 < n by omega) hm
        omega
  rw [← hQ] at he
  set c := e * m + j with hc
  by_cases hlt : c - i < (n - 1) * m
  · exact hno hd₀ hlt he
  · refine hno (b := c) (c := i + n * m) (z := h⁻¹) (by omega) ?_ ?_
    · have h₄ : (n - 1) * m + m = n * m := by rw [← Nat.succ_mul]; congr 1; omega
      by_contra hge
      -- The distance would be a multiple of `m`.
      have h₅ : n * m - (c - i) = (n - 1) * m := by
        have : m ≤ (n - 1) * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      have h₆ : e * m + j = i + m := by omega
      rcases Nat.lt_trichotomy e 1 with he' | rfl | he'
      · obtain rfl : e = 0 := by omega
        omega
      · omega
      · have : 2 * m ≤ e * m := Nat.mul_le_mul_right m he'
        omega
    · rw [← he, map_inv, map_inv, mul_inv_cancel_right, add_comm i, hQ, hwn, one_mul]

end TreeSpelling.CoprodInt
