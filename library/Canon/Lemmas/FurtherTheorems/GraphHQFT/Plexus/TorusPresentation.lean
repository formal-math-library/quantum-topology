/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Torus

/-!
# A presentation of a graph in the torus

The torus `ℝ³ / ℤ³` is cut into 27 cubes and each of them into six tetrahedra.  With the vertices
renumbered, this triangulation presents the graph of two coupons joined by an arc: its strips are
squares of the lattice, each of them cut into two triangles.

## Main definitions

* `FurtherTheory.GraphHQFT.TorusPlexus.gGraph`: the graph, with a map that is constant where the
  second coordinate is a third of an integer.
* `FurtherTheory.GraphHQFT.TorusPlexus.presentation`: its presentation for the state sum.
-/

open Set AbstractSimplicialComplex
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
  (σ : Equiv.Perm (Fin T.numVertices))

theorem symm_reindex (x : X) (v : Fin T.numVertices) :
    ((T.reindex σ).toHomeomorph.symm x).1 (T.reindexVertex σ v) = (T.toHomeomorph.symm x).1 v :=
  congrArg (T.toHomeomorph.symm x).1 (σ.symm_apply_apply v)

/-- Renumbering does not move the vertices. -/
theorem vertex_reindex (v : Fin T.numVertices) :
    (T.reindex σ).vertex (T.reindexVertex σ v) = T.vertex v := by
  refine reindex_apply _ _ fun w => ?_
  classical
  rw [vertex_apply, vertex_apply]
  simp

theorem mem_simplex_iff_symm {x : X} {s : Finset (Fin T.numVertices)} :
    x ∈ T.simplex s ↔ ∀ v ∉ s, (T.toHomeomorph.symm x).1 v = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ v hv
    rw [T.toHomeomorph.symm_apply_apply]
    exact hy.2 v hv
  · exact fun h => ⟨T.toHomeomorph.symm x,
      ⟨T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm x).2, h⟩,
      T.toHomeomorph.apply_symm_apply x⟩

/-- Renumbering does not move the simplices. -/
theorem simplex_reindex (s : Finset (Fin T.numVertices)) :
    (T.reindex σ).simplex (s.image (T.reindexVertex σ)) = T.simplex s := by
  ext x
  rw [mem_simplex_iff_symm, mem_simplex_iff_symm]
  refine (T.reindexVertex σ).surjective.forall.trans (forall_congr' fun v => ?_)
  rw [symm_reindex]
  simp

end TriangulationB

namespace FurtherTheory.GraphHQFT.TorusPlexus

open TorusCobordism Manifold.FlatTorus TorusKuhn
open FieldTheoryResults.SurgeryHQFT (toSpace)

/-! ### The coordinates of points of the torus -/

/-- The coordinates of a point of space. -/
def coord (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1, p.2.1, p.2.2]

/-- A point of a cube, in the torus. -/
theorem toHomeomorph_eq_wind_iff {y : (complex 3).stdRealization} {b : Fin 3 → Fin 3}
    (hb : IsCubePoint b y.1) {p : ℝ × ℝ × ℝ} : triangulation.toHomeomorph y = wind p ↔
      ∀ j, ∃ n : ℤ, coord p j - ((b j : ℕ) + weight y.1 j (b j + 1)) / 3 = n := by
  have h : triangulation.toHomeomorph y =
    Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞ (toTorus y) := rfl
  rw [h, wind, EmbeddingLike.apply_eq_iff_eq, toTorus_eq y hb, proj_eq_proj_iff]
  rfl

/-- The weight of a level near a point. -/
theorem weight_eq {y : (complex 3).stdRealization} {p : ℝ × ℝ × ℝ}
    (h : triangulation.toHomeomorph y = wind p) {j i : Fin 3} {n : ℤ}
    (hn : |3 * coord p j - (i : ℕ) - 3 * n| ≤ 1) :
    weight y.1 j i = 1 - |3 * coord p j - (i : ℕ) - 3 * n| := by
  obtain ⟨b, hb⟩ := exists_isCubePoint y.2
  obtain ⟨m, hm⟩ := (toHomeomorph_eq_wind_iff hb).1 h j
  have hs := weight_mem_stdSimplex ((complex 3).realization_subset_stdSimplex y.2) j
  have h₂ := hb.weight_add_two j
  have hsum := hs.2
  have h₀ := hs.1
  generalize coord p j = u at *
  generalize weight y.1 j = w at *
  generalize b j = c at *
  rw [Fin.sum_univ_three] at hsum
  have hu : 3 * u - (i : ℕ) - 3 * n = (c : ℕ) - (i : ℕ) + w (c + 1) + 3 * (m - n : ℤ) := by
    push_cast
    linarith
  rw [hu] at hn ⊢
  generalize m - n = l at hn ⊢
  have h₁ := h₀ 0
  have h₃ := h₀ 1
  have h₄ := h₀ 2
  rw [abs_le] at hn
  have hl : -1 ≤ l ∧ l ≤ 1 := by
    have hc : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
    have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hc' : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
    have hi' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hw : w (c + 1) ≤ 1 := by fin_cases c <;> simp <;> linarith
    have hw' := h₀ (c + 1)
    have e₁ : (-2 : ℝ) < l := by linarith
    have e₂ : (l : ℝ) < 2 := by linarith
    have e₁ : -2 < l := by exact_mod_cast e₁
    have e₂ : l < 2 := by exact_mod_cast e₂
    omega
  obtain ⟨hl, hl'⟩ := hl
  interval_cases l <;> fin_cases c <;> fin_cases i <;> simp at hn hsum h₂ h₁ h₃ h₄ ⊢ <;>
    first
    | linarith
    | (rw [abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith)]; linarith)

/-- A vertex is a point of the cube above it. -/
theorem isCubePoint_single (v : Fin (3 ^ 3)) : IsCubePoint (level v) (Pi.single v (1 : ℝ)) := by
  have h : ∀ k, (Pi.single v (1 : ℝ) : Fin (3 ^ 3) → ℝ) k ≠ 0 →
      k = TorusKuhn.cubeVertex (level v) ∅ := fun k hk => by
    have : k = v := by
      by_contra h
      exact hk (Pi.single_eq_of_ne h _)
    rw [this, TorusKuhn.cubeVertex]
    simp [vertexAt_level]
  refine ⟨fun k hk => ⟨∅, h k hk⟩, fun S T hS hT => ?_⟩
  rw [TorusKuhn.cubeVertex_injective _ (h _ hS)]
  exact Or.inl (Finset.empty_subset T)

/-- The vertices of the triangulation. -/
theorem vertex_eq (v : Fin (3 ^ 3)) : triangulation.vertex v =
    wind ((level v 0 : ℕ) / 3, (level v 1 : ℕ) / 3, (level v 2 : ℕ) / 3) := by
  have hy : (triangulation.complex.vertex v).1 = Pi.single v 1 := coe_vertex _ v
  refine (toHomeomorph_eq_wind_iff (b := level v) (hy ▸ isCubePoint_single v)).2 fun j => ⟨0, ?_⟩
  have hw : weight (triangulation.complex.vertex v).1 j (level v j + 1) = 0 := by
    rw [hy, weight_single, if_neg (by simp)]
  rw [hw]
  fin_cases j <;> simp [coord]

/-- A vertex near a point has a positive coordinate. -/
theorem pos_of_sum_lt {y : Fin (3 ^ 3) → ℝ} (hy : y ∈ stdSimplex ℝ (Fin (3 ^ 3))) {v : Fin (3 ^ 3)}
    (h : ∑ j, (1 - weight y j (level v j)) < 1) : 0 < y v := by
  have key : ∑ k, y k - y v ≤ ∑ j, (1 - weight y j (level v j)) := by
    have h₁ : ∀ j, 1 - weight y j (level v j) = ∑ k, if level k j = level v j then 0 else y k := by
      intro j
      rw [← hy.2, weight, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp only [h₁]
    rw [Finset.sum_comm, ← Finset.sum_erase_eq_sub (Finset.mem_univ v)]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun k => ?_)
    · have hk : level k ≠ level v := fun h => (Finset.mem_erase.1 hk).1 <| by
        rw [← vertexAt_level k, h, vertexAt_level]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
      refine le_trans (by rw [if_neg hj]) (Finset.single_le_sum (f := fun j =>
        if level k j = level v j then 0 else y k) (fun j _ => ?_) (Finset.mem_univ j))
      split_ifs
      exacts [le_rfl, hy.1 k]
    · refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      exacts [le_rfl, hy.1 k]
  rw [hy.2] at key
  linarith

/-- The vertices of the squares around the arc: behind it and in front of it, to the left and to the
right. -/
def square (a : Fin 2) : Fin 4 → Fin (3 ^ 3) :=
  ![![0, 1, 9, 10], ![1, 2, 10, 11]] a

/-- The triangles of a square, below and above its diagonal. -/
def triangle (a : Fin 2) (up : Bool) : Finset (Fin (3 ^ 3)) :=
  {square a 0, square a (if up then 2 else 1), square a 3}

/-- The cube of a square. -/
def base (a : Fin 2) : Fin 3 → Fin 3 :=
  ![a.castSucc, 0, 0]

theorem exists_eq_of_mem_triangle : ∀ a up, ∀ k ∈ triangle a up,
    ∃ S, k = TorusKuhn.cubeVertex (base a) S := by
  decide +kernel

theorem chain_triangle : ∀ a up S T, TorusKuhn.cubeVertex (base a) S ∈ triangle a up →
    TorusKuhn.cubeVertex (base a) T ∈ triangle a up → S ⊆ T ∨ T ⊆ S := by
  decide +kernel

theorem triangle_mem (a : Fin 2) (up : Bool) : triangle a up ∈ (complex 3).faces :=
  ⟨⟨square a 0, by simp [triangle]⟩, base a, exists_eq_of_mem_triangle a up, chain_triangle a up⟩

theorem isCubePoint_triangle {a : Fin 2} {up : Bool} {w : Fin (3 ^ 3) → ℝ}
    (hw : ∀ k, k ∉ triangle a up → w k = 0) : IsCubePoint (base a) w :=
  ⟨fun k hk => exists_eq_of_mem_triangle a up k (not_imp_comm.1 (hw k) hk), fun S T hS hT =>
    chain_triangle a up S T (not_imp_comm.1 (hw _) hS) (not_imp_comm.1 (hw _) hT)⟩

theorem level_square : ∀ (a : Fin 2) (up : Bool), level (square a 0) = base a ∧
    level (square a 3) = ![a.castSucc + 1, 0, 1] ∧
    level (square a (if up then 2 else 1)) = if up then ![a.castSucc, 0, 1] else
      ![a.castSucc + 1, 0, 0] := by
  decide +kernel

theorem square_ne : ∀ (a : Fin 2) (up : Bool), square a 0 ≠ square a (if up then 2 else 1) ∧
    square a 0 ≠ square a 3 ∧ square a (if up then 2 else 1) ≠ square a 3 := by
  decide +kernel

theorem sum_triangle (a : Fin 2) (up : Bool) (f : Fin (3 ^ 3) → ℝ) : ∑ k ∈ triangle a up, f k =
    f (square a 0) + f (square a (if up then 2 else 1)) + f (square a 3) := by
  have h := square_ne a up
  rw [triangle, Finset.sum_insert (by simp [h.1, h.2.1]), Finset.sum_pair h.2.2, add_assoc]

theorem add_eq_one {a : Fin 2} {up : Bool} {y : Fin (3 ^ 3) → ℝ}
    (hy : y ∈ closedFace (triangle a up)) :
    y (square a 0) + y (square a (if up then 2 else 1)) + y (square a 3) = 1 := by
  rw [← sum_triangle, ← hy.1.2]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hy.2 k hk

/-- The place of a point of a triangle. -/
theorem toHomeomorph_eq_of_mem {a : Fin 2} {up : Bool} {y : (complex 3).stdRealization}
    (hy : y.1 ∈ closedFace (triangle a up)) : triangulation.toHomeomorph y =
      wind (((a : ℕ) + (y.1 (square a 3) + if up then 0 else y.1 (square a 1))) / 3, 0,
        (y.1 (square a 3) + if up then y.1 (square a 2) else 0) / 3) := by
  have hb := isCubePoint_triangle hy.2
  have hw : ∀ j i, weight y.1 j i = ∑ k ∈ triangle a up, if level k j = i then y.1 k else 0 :=
    fun j i => (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by simp [hy.2 k hk]).symm
  obtain ⟨h₀, h₃, h₁⟩ := level_square a up
  refine (toHomeomorph_eq_wind_iff hb).2 fun j => ⟨0, ?_⟩
  rw [hw, sum_triangle]
  simp only [h₀, h₁, h₃]
  fin_cases a <;> fin_cases j <;> cases up <;> simp [base, coord] <;> ring

/-- Two triangles fill a square. -/
theorem simplex_union (a : Fin 2) : triangulation.simplex (triangle a false) ∪
    triangulation.simplex (triangle a true) =
      (fun q : ℝ × ℝ => wind (((a : ℕ) + q.1) / 3, 0, q.2 / 3)) '' (Icc 0 1 ×ˢ Icc 0 1) := by
  apply Subset.antisymm
  · have key : ∀ up, triangulation.simplex (triangle a up) ⊆
        (fun q : ℝ × ℝ => wind (((a : ℕ) + q.1) / 3, 0, q.2 / 3)) '' (Icc 0 1 ×ˢ Icc 0 1) := by
      rintro up _ ⟨y, hy, rfl⟩
      have hsum := add_eq_one hy
      have h₀ := hy.1.1
      refine ⟨(_, _), ⟨?_, ?_⟩, (toHomeomorph_eq_of_mem hy).symm⟩ <;> cases up <;>
        simp at hsum ⊢ <;> constructor <;>
        linarith [h₀ (square a 0), h₀ (square a 1), h₀ (square a 2), h₀ (square a 3)]
    exact union_subset (key _) (key _)
  · rintro _ ⟨⟨u, w⟩, ⟨⟨hu, hu'⟩, hw, hw'⟩, rfl⟩
    have key : ∀ up : Bool, (if up then u ≤ w else w ≤ u) →
        wind (((a : ℕ) + u) / 3, 0, w / 3) ∈ triangulation.simplex (triangle a up) := by
      intro up h
      have hne := square_ne a up
      let y : Fin (3 ^ 3) → ℝ := Pi.single (square a 0) (1 - max u w) +
        Pi.single (square a (if up then 2 else 1)) |u - w| + Pi.single (square a 3) (min u w)
      have h₀ : y (square a 0) = 1 - max u w := by
        simp [y, hne.1, hne.2.1]
      have h₁ : y (square a (if up then 2 else 1)) = |u - w| := by
        simp [y, hne.1.symm, hne.2.2]
      have h₃ : y (square a 3) = min u w := by
        simp [y, hne.2.1.symm, hne.2.2.symm]
      have hout : ∀ k, k ∉ triangle a up → y k = 0 := fun k hk => by
        simp only [triangle, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [y, hk.1, hk.2.1, hk.2.2]
      have hy : y ∈ closedFace (triangle a up) := by
        refine ⟨⟨fun k => ?_, ?_⟩, hout⟩
        · by_cases hk : k ∈ triangle a up
          · simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl
            · rw [h₀]
              exact sub_nonneg.2 (max_le hu' hw')
            · rw [h₁]
              exact abs_nonneg _
            · rw [h₃]
              exact le_min hu hw
          · rw [hout k hk]
        · rw [← Finset.sum_subset (Finset.subset_univ (triangle a up)) fun k _ hk => hout k hk,
            sum_triangle, h₀, h₁, h₃]
          linarith [max_sub_min_eq_abs' u w]
      refine ⟨⟨y, closedFace_subset_realization _ (triangle_mem a up) hy⟩, hy,
        (toHomeomorph_eq_of_mem hy).trans ?_⟩
      cases up
      · simp only [Bool.false_eq_true, if_false] at h h₁ ⊢
        rw [h₁, h₃, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
        simp
      · simp only [if_true] at h h₁ ⊢
        rw [h₁, h₃, min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
        simp
    rcases le_total u w with h | h
    · exact Or.inr (key true h)
    · exact Or.inl (key false h)

/-! ### The strips -/

open RibbonGraphB (level unitSquare)

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The new numbers of the vertices. -/
def number : Equiv.Perm (Fin triangulation.numVertices) :=
  (Equiv.swap 1 2 * Equiv.swap 9 10 : Equiv.Perm (Fin (3 ^ 3)))

/-- The place of a stratum along the arc. -/
def rank : (graph x).Stratum → Fin 3 :=
  Sum.elim (fun _ => 1) ![0, 2]

/-- The vertices behind and in front of the strata. -/
def mark (f : Bool) (i : Fin 3) : Fin (3 ^ 3) :=
  vertexAt ![i, 0, if f then 1 else 0]

theorem bottom_eq : ∀ c : Fin 2, bottom c = 2 / 5 * (![0, 2] c : Fin 3) := by
  rw [Fin.forall_fin_two]
  norm_num [bottom]

theorem thick_eq (e : (graph x).Stratum) (z : ℝ) :
    (graph x).thick e (1 / 2, 1 / 2, z) = wind ((rank x e : ℕ) / 3, 0, (1 + z) / 6) := by
  rcases e with r | c
  · refine congrArg wind (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change -1 / 12 + 5 / 6 * (1 / 5 + 3 / 5 * (1 / 2)) = ((1 : ℕ) : ℝ) / 3
      norm_num
    · change 1 / 24 + -1 / 12 * (1 / 3 + 1 / 3 * (1 / 2)) = (0 : ℝ)
      norm_num
    · change 1 / 6 + 1 / 6 * z = (1 + z) / 6
      ring
  · refine congrArg wind (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change -1 / 12 + 5 / 6 * (bottom c + 1 / 5 * (1 / 2)) = ((![0, 2] c : Fin 3) : ℕ) / 3
      exact bottom_eq c ▸ by ring
    · change 1 / 24 + -1 / 12 * (0 + 1 * (1 / 2)) = (0 : ℝ)
      norm_num
    · change 1 / 6 + 1 / 6 * z = (1 + z) / 6
      ring

theorem vertex_mark (f : Bool) (i : Fin 3) :
    triangulation.vertex (mark f i) = wind ((i : ℕ) / 3, 0, if f then 1 / 3 else 0) := by
  rw [vertex_eq, mark, level_vertexAt]
  cases f <;> simp

theorem coupon_pos (c : Fin 2) (f : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (triangulation.toHomeomorph.symm ((graph x).coupon c (q.1, q.2, 0))).1
      (mark f (![0, 2] c)) := by
  have h : triangulation.toHomeomorph (triangulation.toHomeomorph.symm
      ((graph x).coupon c (q.1, q.2, 0))) = wind (place (subBox 0 1 (bottom c) (1 / 5)
        (q.1, q.2, 0))) := triangulation.toHomeomorph.apply_symm_apply _
  refine pos_of_sum_lt ((complex 3).realization_subset_stdSimplex (Subtype.property _)) ?_
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hq
  have key : ∀ (j : Fin 3) (r : ℝ), |3 * coord (place (subBox 0 1 (bottom c) (1 / 5)
      (q.1, q.2, 0))) j - (TorusKuhn.level (mark f (![0, 2] c)) j : ℕ)| ≤ r → r ≤ 1 →
      1 - weight (triangulation.toHomeomorph.symm ((graph x).coupon c (q.1, q.2, 0))).1 j
        (TorusKuhn.level (mark f (![0, 2] c)) j) ≤ r := fun j r hr hr' => by
    rw [weight_eq h (n := 0) (by simpa using hr.trans hr')]
    simpa using hr
  rw [Fin.sum_univ_three]
  have e₀ := key 0 (1 / 4) ?_ (by norm_num)
  have e₁ := key 1 (1 / 8) ?_ (by norm_num)
  have e₂ := key 2 (1 / 2) ?_ (by norm_num)
  · linarith
  all_goals rw [mark, level_vertexAt]
  · change |3 * (1 / 6 + 1 / 6 * 0) - (((if f then 1 else 0 : Fin 3) : ℕ) : ℝ)| ≤ 1 / 2
    cases f <;> norm_num [abs_of_nonpos]
  · change |3 * (1 / 24 + -1 / 12 * (0 + 1 * q.1)) - ((0 : ℕ) : ℝ)| ≤ 1 / 8
    rw [Nat.cast_zero, abs_le]
    constructor <;> linarith
  · change |3 * (-1 / 12 + 5 / 6 * (bottom c + 1 / 5 * q.2)) - (![0, 2] c : Fin 3)| ≤ 1 / 4
    rw [bottom_eq, abs_le]
    constructor <;> linarith

/-- The places of the arc on the coupons. -/
def leg (a : Fin 2) : (graph x).Leg :=
  match a with
  | 0 => ⟨(0 : Fin 2), true, (0 : Fin 1)⟩
  | 1 => ⟨(1 : Fin 2), false, (0 : Fin 1)⟩

theorem eq_leg (l : (graph x).Leg) : l = leg x l.1 := by
  obtain ⟨⟨c, hc⟩, top, i⟩ := l
  change c < 2 at hc
  interval_cases c <;> cases top
  · exact i.elim0
  · obtain rfl := Fin.fin_one_eq_zero i
    rfl
  · obtain rfl := Fin.fin_one_eq_zero i
    rfl
  · exact i.elim0

theorem legPlace_leg (a : Fin 2) :
    (RibbonGraph.legPlace (leg x a).2.2 (leg x a).2.1).1.1 = 1 / 2 := by
  match a with
  | 0 | 1 =>
    change (4 * ((0 : ℕ) : ℝ) + 1 + 1 / 2) / (4 * ((1 : ℕ) : ℝ) - 1) = 1 / 2
    norm_num

theorem way_leg (a : Fin 2) : (leg x a).way = {1 / 2} ×ˢ uIcc (1 / 2) (level (leg x a).2.1) := by
  rw [RibbonGraph.Leg.way, legPlace_leg, ← segment_eq_uIcc, segment_eq_image_lineMap]
  ext ⟨u, v⟩
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨by simp, t, ht, rfl⟩
  · rintro ⟨rfl : u = 1 / 2, t, ht, rfl⟩
    exact ⟨t, ht, by simp⟩

/-- The middle of the box around the graph. -/
def middle (q : ℝ × ℝ) : Torus :=
  column (1 / 2, q)

theorem middle_eq (q : ℝ × ℝ) : middle q = wind ((5 / 2 * q.1 - 1 / 4) / 3, 0, (q.2 + 1) / 2 / 3) :=
  congrArg wind <| Prod.ext (by simp only [place]; ring) (Prod.ext (by norm_num [place])
    (by simp only [place]; ring))

/-- The middle of a part of the box. -/
theorem image_subBox {a b c d : ℝ} (hab : a + b * (1 / 2) = 1 / 2) (hd : 0 < d) (u v : ℝ) :
    column ∘ subBox a b c d '' {q | q.1 = 1 / 2 ∧ q.2.1 ∈ Icc u v ∧ q.2.2 ∈ Icc (-1 : ℝ) 1} =
      middle '' (Icc (c + d * u) (c + d * v) ×ˢ Icc (-1) 1) := by
  have h : Icc (c + d * u) (c + d * v) = (fun t => d * t + c) '' Icc u v := by
    rw [image_affine_Icc' hd, add_comm, add_comm c]
  rw [h]
  ext w
  constructor
  · rintro ⟨⟨_, t, z⟩, ⟨rfl, ht, hz⟩, rfl⟩
    exact ⟨(d * t + c, z), ⟨⟨t, ht, rfl⟩, hz⟩,
      congrArg column (Prod.ext hab.symm (Prod.ext (add_comm _ _) rfl))⟩
  · rintro ⟨⟨_, z⟩, ⟨⟨t, ht, rfl⟩, hz⟩, rfl⟩
    exact ⟨(1 / 2, t, z), ⟨rfl, ht, hz⟩,
      congrArg column (Prod.ext hab (Prod.ext (add_comm _ _) rfl))⟩

theorem strip_leg_eq (a : Fin 2) : (leg x a).strip = middle '' (Icc ((1 + 4 * (a : ℕ) : ℝ) / 10)
    ((5 + 4 * (a : ℕ)) / 10) ×ˢ Icc (-1) 1) := by
  have hc := image_subBox (a := 0) (b := 1) (c := bottom a) (d := 1 / 5) (by norm_num) (by norm_num)
  have ha := image_subBox (a := 1 / 3) (b := 1 / 3) (c := 1 / 5) (d := 3 / 5) (by norm_num)
    (by norm_num)
  have h₀ : uIcc (1 / 2 : ℝ) (level true) = Icc (1 / 2) 1 :=
    uIcc_of_le (by norm_num [RibbonGraphB.level])
  have h₁ : uIcc (1 / 2 : ℝ) (level false) = Icc 0 (1 / 2) :=
    uIcc_of_ge (by norm_num [RibbonGraphB.level])
  rw [RibbonGraph.Leg.strip, way_leg]
  match a with
  | 0 =>
    change column ∘ subBox 0 1 (bottom 0) (1 / 5) '' {q | (q.1 = 1 / 2 ∧ q.2.1 ∈ uIcc (1 / 2)
      (level true)) ∧ q.2.2 ∈ Icc (-1 : ℝ) 1} ∪ column ∘ subBox (1 / 3) (1 / 3) (1 / 5) (3 / 5) ''
        {q | q.1 = 1 / 2 ∧ q.2.1 ∈ uIcc (level false) (1 / 2) ∧ q.2.2 ∈ Icc (-1 : ℝ) 1} = _
    simp only [and_assoc]
    rw [h₀, uIcc_comm, h₁, hc, ha, ← image_union, union_comm, ← union_prod]
    congr 2
    rw [union_comm]
    norm_num [bottom, Icc_union_Icc_eq_Icc]
  | 1 =>
    change column ∘ subBox 0 1 (bottom 1) (1 / 5) '' {q | (q.1 = 1 / 2 ∧ q.2.1 ∈ uIcc (1 / 2)
      (level false)) ∧ q.2.2 ∈ Icc (-1 : ℝ) 1} ∪ column ∘ subBox (1 / 3) (1 / 3) (1 / 5) (3 / 5) ''
        {q | q.1 = 1 / 2 ∧ q.2.1 ∈ uIcc (level true) (1 / 2) ∧ q.2.2 ∈ Icc (-1 : ℝ) 1} = _
    simp only [and_assoc]
    rw [h₁, uIcc_comm, h₀, hc, ha, ← image_union, ← union_prod]
    congr 2
    rw [union_comm]
    norm_num [bottom, Icc_union_Icc_eq_Icc]

/-- The strips are squares. -/
theorem strip_leg (a : Fin 2) : (leg x a).strip =
    (fun q : ℝ × ℝ => wind (((a : ℕ) + q.1) / 3, 0, q.2 / 3)) '' (Icc 0 1 ×ˢ Icc 0 1) := by
  have h₁ : Icc ((1 + 4 * (a : ℕ) : ℝ) / 10) ((5 + 4 * (a : ℕ)) / 10) =
      (fun t : ℝ => 2 / 5 * t + (1 + 4 * (a : ℕ)) / 10) '' Icc 0 1 := by
    rw [image_affine_Icc' (by norm_num)]
    congr 1 <;> ring
  have h₂ : Icc (-1 : ℝ) 1 = (fun t => 2 * t + -1) '' Icc 0 1 := by
    rw [image_affine_Icc' two_pos]
    norm_num
  rw [strip_leg_eq, h₁, h₂, prod_image_image_eq, image_image]
  refine image_congr fun q _ => ?_
  rw [middle_eq]
  refine congrArg wind (Prod.ext ?_ (Prod.ext rfl ?_)) <;> simp only <;> ring

/-! ### The presentation -/

theorem boundary_eq : (𝓡∂ (2 + 1)).boundary (xCobordism x).W = ∅ :=
  (ModelWithCorners.Boundaryless.boundary_eq_empty : (𝓡∂ 3).boundary Torus = ∅)

theorem connectedSpace_torus : ConnectedSpace Torus :=
  haveI : ConnectedSpace (Manifold.FlatTorus 3) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).surjective.connectedSpace
    (Manifold.OverHalfSpace.diffeomorph 3 (Manifold.FlatTorus 3) ∞).continuous

theorem connectedComponent_eq (p : (xCobordism x).W) : connectedComponent p = univ :=
  haveI := connectedSpace_torus
  PreconnectedSpace.connectedComponent_eq_univ (X := Torus) p

/-- The vertices behind and in front of the strata. -/
def spot (f : Bool) (e : (graph x).Stratum) : Fin (triangulation.reindex number).numVertices :=
  triangulation.reindexVertex number (mark f (rank x e))

theorem vertex_spot (f : Bool) (e : (graph x).Stratum) :
    (triangulation.reindex number).vertex (spot x f e) =
      (graph x).thick e (1 / 2, 1 / 2, if f then 1 else -1) := by
  refine (TriangulationB.vertex_reindex triangulation number _).trans ((vertex_mark f _).trans ?_)
  rw [thick_eq]
  cases f <;> norm_num

theorem card_triangle : ∀ (a : Fin 2) (up : Bool), (triangle a up).card = 3 := by
  decide +kernel

/-- The triangles of the strips. -/
def renumbered (a : Fin 2) (up : Bool) : (triangulation.reindex number).Simplex 2 :=
  ⟨(triangle a up).image (triangulation.reindexVertex number),
    (TriangulationB.image_mem_reindex_faces_iff _).2 (triangle_mem a up),
    (Finset.card_image_of_injective _ (Equiv.injective _)).trans (card_triangle a up)⟩

/-- Whether the diagonal of a strip rises. -/
def rising (a : Fin 2) : Bool :=
  decide (a = 0)

/-- The corners of the triangle of a strip next to the coupon. -/
def nearCorner (a : Fin 2) : Fin 3 → Fin (3 ^ 3) :=
  if rising a then ![mark false (![0, 2] a), mark true 1, mark true (![0, 2] a)]
  else ![mark false (![0, 2] a), mark false 1, mark true (![0, 2] a)]

/-- The corners of the triangle of a strip next to the middle of the arc. -/
def farCorner (a : Fin 2) : Fin 3 → Fin (3 ^ 3) :=
  if rising a then ![mark false (![0, 2] a), mark false 1, mark true 1]
  else ![mark false 1, mark true 1, mark true (![0, 2] a)]

theorem nearCorner_mem : ∀ a i, nearCorner a i ∈ triangle a (rising a) := by
  decide +kernel

theorem farCorner_mem : ∀ a i, farCorner a i ∈ triangle a (!rising a) := by
  decide +kernel

theorem number_nearCorner_lt : ∀ a i j, i < j →
    (number : Equiv.Perm (Fin (3 ^ 3))) (nearCorner a i) < number (nearCorner a j) := by
  decide +kernel

theorem number_farCorner_lt : ∀ a i j, i < j →
    (number : Equiv.Perm (Fin (3 ^ 3))) (farCorner a i) < number (farCorner a j) := by
  decide +kernel

theorem vertex_near (a : Fin 2) (i : Fin 3) : (renumbered a (rising a)).vertex i =
    triangulation.reindexVertex number (nearCorner a i) := by
  refine TriangulationB.Simplex.vertex_eq_of_strictMono (renumbered a (rising a))
    (fun i => triangulation.reindexVertex number (nearCorner a i)) (fun i j h => ?_) (fun i => ?_) i
  · exact number_nearCorner_lt a i j h
  · exact Finset.mem_image_of_mem _ (nearCorner_mem a i)

theorem vertex_far (a : Fin 2) (i : Fin 3) : (renumbered a (!rising a)).vertex i =
    triangulation.reindexVertex number (farCorner a i) := by
  refine TriangulationB.Simplex.vertex_eq_of_strictMono (renumbered a (!rising a))
    (fun i => triangulation.reindexVertex number (farCorner a i)) (fun i j h => ?_) (fun i => ?_) i
  · exact number_farCorner_lt a i j h
  · exact Finset.mem_image_of_mem _ (farCorner_mem a i)

theorem forall_leg {p : (graph x).Leg → Prop} (h : ∀ a, p (leg x a)) (l : (graph x).Leg) : p l :=
  eq_leg x l ▸ h _

theorem exists_of_mem_support {w : Torus} (hw : w ∈ (graph x).support) :
    ∃ p : ℝ × ℝ × ℝ, p.2.2 = 1 / 6 ∧ wind p = w := by
  rcases hw with h | h <;> obtain ⟨c, ⟨s, t, z⟩, ⟨-, -, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h <;>
    exact ⟨_, by simp [place, subBox], rfl⟩

theorem vertex_notMem (v : Fin (3 ^ 3)) : triangulation.vertex v ∈ (graph x).supportᶜ := by
  intro h
  obtain ⟨p, hp, h⟩ := exists_of_mem_support x h
  obtain ⟨-, -, n, hn⟩ := wind_eq_wind_iff.1 (h.trans (vertex_eq v))
  rw [hp] at hn
  have : 2 * ((TorusKuhn.level v 2 : ℕ) : ℤ) - 1 = 6 * n := by
    have : 2 * ((TorusKuhn.level v 2 : ℕ) : ℝ) - 1 = 6 * n := by
      rw [← hn]
      ring
    exact_mod_cast this
  omega

theorem simplex_renumbered (a : Fin 2) (up : Bool) :
    (triangulation.reindex number).simplex (renumbered a up).1 =
      triangulation.simplex (triangle a up) :=
  TriangulationB.simplex_reindex _ _ _

theorem strip_eq (a : Fin 2) : (leg x a).strip =
    (triangulation.reindex number).simplex (renumbered a (rising a)).1 ∪
      (triangulation.reindex number).simplex (renumbered a (!rising a)).1 := by
  rw [strip_leg, ← simplex_union, simplex_renumbered, simplex_renumbered]
  cases rising a
  · rfl
  · exact union_comm _ _

/-- The paths in front of the graph from the middle of the arc to those of the strata. -/
def path (e : (graph x).Stratum) : Path ((graph x).copy (.inl (0 : Fin 1))) ((graph x).copy e) :=
  match e with
  | .inl (0 : Fin 1) => .refl _
  | .inr (0 : Fin 2) => ((graph x).legPath (0 : Fin 2) true (0 : Fin 1)).symm
  | .inr (1 : Fin 2) => ((graph x).legPath (1 : Fin 2) false (0 : Fin 1)).symm

theorem exists_sign : ∃ ε : (triangulation.reindex number).Simplex 3 → ℤˣ,
    Manifold.IsFundamentalCycle (xCobordism x).orientation.toOrientation
      ((triangulation.reindex number).signedChain ε) :=
  (isOfClass_triangulation.reindex number).exists_signedChain_isFundamentalCycle _
    finrank_euclideanSpace_fin

variable {x} (f : C(Torus, X)) (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x)

include hf in
theorem map_thick (e : (graph x).Stratum) (t z : ℝ) : f ((graph x).thick e (1 / 2, t, z)) = x := by
  rcases e with r | c
  · refine (congrArg (fun u => f (wind (_, u, _))) ?_).trans (hf _ 0 _)
    change 1 / 24 + -1 / 12 * (1 / 3 + 1 / 3 * (1 / 2)) = ((0 : ℤ) / 3 : ℝ)
    norm_num
  · refine (congrArg (fun u => f (wind (_, u, _))) ?_).trans (hf _ 0 _)
    change 1 / 24 + -1 / 12 * (0 + 1 * (1 / 2)) = ((0 : ℤ) / 3 : ℝ)
    norm_num

include hf in
theorem map_copyPath (e : (graph x).Stratum) {a b : unitSquare} (ha : a.1.1 = 1 / 2)
    (hb : b.1.1 = 1 / 2) (s : unitInterval) : f ((graph x).copyPath e a b s).1 = x := by
  refine (congrArg (fun u => f ((graph x).thick e (u, _, _))) ?_).trans (map_thick f hf e _ _)
  change AffineMap.lineMap a.1.1 b.1.1 (s : ℝ) = 1 / 2
  rw [ha, hb, AffineMap.lineMap_same_apply]

include hf in
theorem map_path (e : (graph x).Stratum) (s : unitInterval) : f (path x e s).1 = x := by
  have h : ∀ c top (i : Fin ((graph x).legs c top).length),
      (RibbonGraph.legPlace i top).1.1 = 1 / 2 → ∀ s, f ((graph x).legPath c top i s).1 = x := by
    intro c top i hi s
    rw [RibbonGraph.legPath, Path.trans_apply]
    split_ifs
    · exact map_copyPath f hf _ rfl hi _
    · exact map_copyPath f hf _ rfl rfl _
  match e with
  | .inl (0 : Fin 1) => exact map_thick f hf (.inl (0 : Fin 1)) (1 / 2) 1
  | .inr (0 : Fin 2) =>
    exact h (0 : Fin 2) true (0 : Fin 1) (legPlace_leg x 0) (unitInterval.symm s)
  | .inr (1 : Fin 2) =>
    exact h (1 : Fin 2) false (0 : Fin 1) (legPlace_leg x 1) (unitInterval.symm s)

/-- The restriction of `f` to the complement of the graph. -/
def based : HQFT.BasedMap X x ↥(graph x).supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints (xCobordism x).toCobordism ∪
      {((graph x).copy (.inl (0 : Fin 1))).1})) :=
  ⟨f.comp ⟨Subtype.val, continuous_subtype_val⟩, by
    rintro p ((⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩) | hp)
    exact (congrArg f hp).trans (map_thick f hf (.inl (0 : Fin 1)) (1 / 2) 1)⟩

/-- The graph, with the map `f`. -/
def gGraph : GGraph X x where
  space := (xCobordism x).toCobordism
  graph := graph x
  points := {((graph x).copy (.inl (0 : Fin 1))).1}
  point_mem := by
    rintro p rfl
    refine ⟨((graph x).copy (.inl (0 : Fin 1))).2, ?_, ?_⟩
    · rw [boundary_eq x]
      exact disjoint_empty _
    · rw [connectedComponent_eq, univ_inter]
      exact ⟨_, Or.inr (mem_iUnion.2
        ⟨(0 : Fin 1), (1 / 2, 0, 0), ⟨rfl, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩)⟩
  existsUnique_point w _ _ := by
    refine ⟨_, ⟨rfl, ?_⟩, fun q hq => hq.1⟩
    rw [connectedComponent_eq]
    exact mem_univ _
  mapClass := .mk (based f hf)

/-- **A presentation** of the graph. -/
def presentation : StateSumPresentation (gGraph f hf) where
  boundary_eq := boundary_eq x
  T := triangulation.reindex number
  isOfClass := isOfClass_triangulation.reindex number
  sign := (exists_sign x).choose
  isFundamentalCycle := (exists_sign x).choose_spec
  vertex_mem := (triangulation.reindexVertex number).surjective.forall.2 fun v =>
    (TriangulationB.vertex_reindex triangulation number v).symm ▸ vertex_notMem x v
  back := spot x false
  front := spot x true
  vertex_back := vertex_spot x false
  vertex_front := vertex_spot x true
  coupon_pos c q hq := ⟨(coupon_pos x c false hq).trans_eq
    (TriangulationB.symm_reindex triangulation number _ _).symm, (coupon_pos x c true hq).trans_eq
    (TriangulationB.symm_reindex triangulation number _ _).symm⟩
  rises l := rising l.1
  near l := renumbered l.1 (rising l.1)
  near_vertex := forall_leg x fun a => funext fun i => (vertex_near _ i).trans <| by
    unfold nearCorner
    split_ifs <;> fin_cases i <;> rfl
  far l := renumbered l.1 (!rising l.1)
  far_vertex := forall_leg x fun a => funext fun i => (vertex_far _ i).trans <| by
    unfold farCorner
    split_ifs <;> fin_cases i <;> rfl
  strip_eq := forall_leg x fun a => match a with
    | 0 => strip_eq x 0
    | 1 => strip_eq x 1
  map := ⟨based f hf, rfl⟩
  map_vertex := (triangulation.reindexVertex number).surjective.forall.2 fun v =>
    (congrArg f ((TriangulationB.vertex_reindex triangulation number v).trans (vertex_eq v))).trans
      (hf _ (TorusKuhn.level v 1 : ℕ) _)
  point _ := ⟨(graph x).copy (.inl (0 : Fin 1)), Or.inr rfl⟩
  track e := .mk (path x e)
  track_map e := ⟨(map_thick f hf e _ _).symm,
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext (map_path f hf e)))⟩

end FurtherTheory.GraphHQFT.TorusPlexus
