/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HomotopicAvoidThin
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.UnitInterval

/-!
# Paths through a simplex

A path in a closed simplex is pulled a little into its inside.  Two paths through the inside of a
tetrahedron off finitely many points are homotopic there, off these points.

## Main definitions

* `FurtherTheorems.GraphHQFT.pull`: the points on the way to the barycentre.

## Main results

* `FurtherTheorems.GraphHQFT.exists_pull_mem`: short ways stay in an open set.
* `FurtherTheorems.GraphHQFT.exists_homotopy_tetrahedron`: the homotopy through the tetrahedron.
-/

open Set Filter Topology
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {n : ℕ}

/-- The straight path between two points of a simplex. -/
def seg (a b : stdSimplex ℝ (Fin (n + 1))) : Path a b where
  toFun t := ⟨AffineMap.lineMap a.1 b.1 (t : ℝ),
    (convex_stdSimplex ℝ (Fin (n + 1))).lineMap_mem a.2 b.2 t.2⟩
  continuous_toFun := .subtype_mk (by
    simp only [AffineMap.lineMap_apply]
    fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem seg_apply (a b : stdSimplex ℝ (Fin (n + 1))) (t : I) (i : Fin (n + 1)) :
    seg a b t i = (1 - t) * a i + t * b i := by
  change AffineMap.lineMap a.1 b.1 (t : ℝ) i = _
  rw [AffineMap.lineMap_apply_module]
  rfl

/-- The point on the way from a point of a simplex to the barycentre. -/
def pull (μ : I) (x : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨AffineMap.lineMap x.1 (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).1 (μ : ℝ),
    (convex_stdSimplex ℝ (Fin (n + 1))).lineMap_mem x.2 stdSimplex.barycenter.2 μ.2⟩

theorem continuous_pull : Continuous fun y : I × stdSimplex ℝ (Fin (n + 1)) => pull y.1 y.2 :=
  .subtype_mk (by
    simp only [AffineMap.lineMap_apply]
    fun_prop) _

@[simp]
theorem pull_zero (x : stdSimplex ℝ (Fin (n + 1))) : pull 0 x = x :=
  Subtype.ext (by simp [pull])

theorem pull_apply (μ : I) (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    pull μ x i = (1 - μ) * x i + μ * ((n : ℝ) + 1)⁻¹ := by
  change AffineMap.lineMap x.1 (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).1 (μ : ℝ) i = _
  rw [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    stdSimplex.barycenter_apply, Fintype.card_fin, Nat.cast_succ]
  rfl

/-- Points on the way are inside the simplex. -/
theorem pull_pos {μ : I} {x : stdSimplex ℝ (Fin (n + 1))} (h : 0 < μ ∨ ∀ i, 0 < x i)
    (i : Fin (n + 1)) : 0 < pull μ x i := by
  rw [pull_apply]
  have h₀ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have h₁ : 0 ≤ (1 - μ) * x i := mul_nonneg (sub_nonneg.2 μ.2.2) (x.2.1 i)
  rcases μ.2.1.eq_or_lt with hμ | hμ
  · rw [← hμ]
    simpa using (h.resolve_left fun h => h.ne (Subtype.ext hμ)) i
  · exact add_pos_of_nonneg_of_pos h₁ (mul_pos hμ h₀)

/-- A function on the unit interval that vanishes at its ends only. -/
def hump : C(I, I) :=
  ⟨fun t => t * unitInterval.symm t, by fun_prop⟩

@[simp]
theorem hump_zero : hump 0 = 0 :=
  zero_mul _

@[simp]
theorem hump_one : hump 1 = 0 := by
  simp [hump]

theorem hump_pos {t : I} (h : t ∈ Ioo (0 : I) 1) : 0 < hump t :=
  mul_pos (α := ℝ) h.1 (sub_pos.2 h.2)

/-- **Short ways stay in an open set**, uniformly on a compact space. -/
theorem exists_pull_mem {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, stdSimplex ℝ (Fin (n + 1)))) (w : C(K, I)) {U : Set (stdSimplex ℝ (Fin (n + 1)))}
    (hU : IsOpen U) (hf : ∀ k, f k ∈ U) :
    ∃ μ : I, 0 < μ ∧ ∀ μ' ≤ μ, ∀ k, pull (μ' * w k) (f k) ∈ U := by
  have h : ∀ᶠ μ : I in 𝓝 0, ∀ k ∈ (univ : Set K), pull (μ * w k) (f k) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
    refine (continuous_pull.comp (f := fun z : I × K => (z.1 * w z.2, f z.2))
      (by fun_prop)).continuousAt.eventually_mem (hU.mem_nhds ?_)
    simpa using hf k
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds h ⟨1, zero_lt_one⟩
  obtain ⟨μ, h₀, h₁⟩ := exists_between hu
  exact ⟨μ, h₀, fun μ' h' k => hsub ⟨μ'.2.1, h'.trans_lt h₁⟩ k trivial⟩

/-- The coordinates of a tetrahedron in euclidean space. -/
def flat (x : stdSimplex ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => x i.castSucc

/-- The barycentric coordinates of a point of euclidean space. -/
def coord (y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.snoc (α := fun _ => ℝ) y (1 - ∑ j, y j)

theorem sum_coord (y : EuclideanSpace ℝ (Fin 3)) : ∑ i, coord y i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [coord, Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem coord_flat (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) : coord (flat x) i = x i := by
  induction i using Fin.lastCases with
  | last =>
    have h : ∑ i, x i = 1 := x.2.2
    rw [Fin.sum_univ_castSucc] at h
    rw [coord, Fin.snoc_last, ← h]
    exact add_sub_cancel_left _ _
  | cast i => exact Fin.snoc_castSucc _ _ _

theorem one_le_sum (y : EuclideanSpace ℝ (Fin 3)) : 1 ≤ ∑ i, max 0 (coord y i) :=
  (sum_coord y).symm.trans_le (Finset.sum_le_sum fun _ _ => le_max_right _ _)

/-- The retraction of space to the tetrahedron. -/
def press (y : EuclideanSpace ℝ (Fin 3)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => max 0 (coord y i) / ∑ j, max 0 (coord y j), fun i => div_nonneg (le_max_left _ _)
    (zero_le_one.trans (one_le_sum y)), by
      rw [← Finset.sum_div, div_self (zero_lt_one.trans_le (one_le_sum y)).ne']⟩

theorem continuous_press : Continuous press := by
  have h : ∀ i, Continuous fun y => max 0 (coord y i) := fun i => by
    refine continuous_const.max ?_
    induction i using Fin.lastCases with
    | last => simpa [coord] using (by fun_prop)
    | cast i => simpa [coord] using (by fun_prop)
  refine .subtype_mk (continuous_pi fun i => (h i).div₀ (continuous_finsetSum _ fun j _ => h j)
    fun y => (zero_lt_one.trans_le (one_le_sum y)).ne') _

theorem press_apply_of_nonneg {y : EuclideanSpace ℝ (Fin 3)} (h : ∀ i, 0 ≤ coord y i) (i : Fin 4) :
    press y i = coord y i := by
  change max 0 (coord y i) / ∑ j, max 0 (coord y j) = _
  rw [Finset.sum_congr rfl fun j _ => max_eq_right (h j), sum_coord, div_one, max_eq_right (h i)]

theorem press_flat (x : stdSimplex ℝ (Fin 4)) : press (flat x) = x := by
  refine Subtype.ext (funext fun i => ?_)
  exact (press_apply_of_nonneg (fun i => (coord_flat x i).symm ▸ x.2.1 i) i).trans (coord_flat x i)

/-- Only the points of the open tetrahedron are sent there. -/
theorem flat_press {y : EuclideanSpace ℝ (Fin 3)} (h : ∀ i, 0 < press y i) :
    flat (press y) = y := by
  have h' : ∀ i, 0 ≤ coord y i := fun i => by
    by_contra hn
    have := h i
    change 0 < max 0 (coord y i) / ∑ j, max 0 (coord y j) at this
    rw [max_eq_left (not_le.1 hn).le, zero_div] at this
    exact this.false
  ext i
  exact (press_apply_of_nonneg h' i.castSucc).trans (Fin.snoc_castSucc _ _ _)

/-- **Paths in a tetrahedron off finitely many inner points** are homotopic off these points. -/
theorem exists_homotopy_off {Z : Set (stdSimplex ℝ (Fin 4))} (hZ : Z.Finite)
    (hZ' : ∀ z ∈ Z, ∀ i, 0 < z i) {a b : stdSimplex ℝ (Fin 4)} {p q : Path a b}
    (hp : ∀ t, p t ∉ Z) (hq : ∀ t, q t ∉ Z) : ∃ H : p.Homotopy q, ∀ z, H z ∉ Z := by
  have hflat : Continuous flat := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val)
  have hD : IsClosed (flat '' Z) := (hZ.image flat).isClosed
  have : Countable ↥(flat '' Z) := (hZ.image flat).countable.to_subtype
  have hmem : ∀ {x}, x ∉ Z → flat x ∈ (flat '' Z)ᶜ := by
    rintro x hx ⟨z, hz, e⟩
    exact hx (by rwa [← press_flat x, ← e, press_flat])
  obtain ⟨H⟩ := Manifold.homotopic_of_thin (n := 3) (M := EuclideanSpace ℝ (Fin 3))
    (P := EuclideanSpace ℝ (Fin 0)) (ι := ↥(flat '' Z)) (g := fun i _ => i.1) (W := fun _ => univ)
    (D := (flat '' Z)ᶜ) (by simp) (fun _ => isOpen_univ) (fun _ => contMDiffOn_const)
    hD.isOpen_compl
    (by
      rw [compl_compl]
      exact fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, 0, trivial, rfl⟩)
    (p := p.map hflat) (q := q.map hflat) (fun t => hmem (hp t)) (fun t => hmem (hq t))
    (SimplyConnectedSpace.paths_homotopic _ _)
  let F (z : I × I) : EuclideanSpace ℝ (Fin 3) := (H z).1
  have hF : Continuous F := continuous_subtype_val.comp H.continuous
  have hFZ : ∀ z, F z ∉ flat '' Z := fun z => (H z).2
  have h₀ : ∀ t, F (0, t) = flat (p t) := fun t => congrArg Subtype.val (H.apply_zero t)
  have h₁ : ∀ t, F (1, t) = flat (q t) := fun t => congrArg Subtype.val (H.apply_one t)
  have h₂ : ∀ s, ∀ t ∈ ({0, 1} : Set I), F (s, t) = flat (p t) := fun s t ht =>
    congrArg Subtype.val (H.eq_fst s ht)
  clear_value F
  exact ⟨{ toFun := fun z => press (F z)
           continuous_toFun := continuous_press.comp hF
           map_zero_left := fun t => (congrArg press (h₀ t)).trans (press_flat _)
           map_one_left := fun t => (congrArg press (h₁ t)).trans (press_flat _)
           prop' := fun s t ht => (congrArg press (h₂ s t ht)).trans (press_flat _) },
    fun z hz => hFZ z ⟨press (F z), hz, flat_press (hZ' _ hz)⟩⟩

/-- **Paths through the inside of a tetrahedron off finitely many points** are homotopic there, off
these points. -/
theorem exists_homotopy_tetrahedron {Z : Set (stdSimplex ℝ (Fin 4))} (hZ : Z.Finite)
    (hZ' : ∀ z ∈ Z, ∀ i, 0 < z i) {a b : stdSimplex ℝ (Fin 4)} {p q : Path a b}
    (hp : ∀ t, p t ∉ Z) (hq : ∀ t, q t ∉ Z) (hp' : ∀ t ∈ Ioo (0 : I) 1, ∀ i, 0 < p t i)
    (hq' : ∀ t ∈ Ioo (0 : I) 1, ∀ i, 0 < q t i) :
    ∃ H : p.Homotopy q, ∀ z, H z ∉ Z ∧ (z.2 ∈ Ioo (0 : I) 1 → ∀ i, 0 < H z i) := by
  obtain ⟨H, hH⟩ := exists_homotopy_off hZ hZ' hp hq
  obtain ⟨F, hF, h₀, h₁, h₂⟩ : ∃ F : C(I × I, stdSimplex ℝ (Fin 4)), (∀ z, F z ∉ Z) ∧
      (∀ t, F (0, t) = p t) ∧ (∀ t, F (1, t) = q t) ∧ ∀ s, ∀ t ∈ ({0, 1} : Set I), F (s, t) = p t :=
    ⟨H.toContinuousMap, hH, H.apply_zero, H.apply_one, fun s t ht => H.eq_fst s ht⟩
  let w : C(I × I, I) := ⟨fun z => hump z.1 * hump z.2, by fun_prop⟩
  obtain ⟨μ, hμ, h⟩ := exists_pull_mem F w hZ.isClosed.isOpen_compl hF
  have hc : Continuous fun z => pull (μ * w z) (F z) :=
    continuous_pull.comp (f := fun z => (μ * w z, F z)) (by fun_prop)
  refine ⟨{ toFun := fun z => pull (μ * w z) (F z)
            continuous_toFun := hc
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }, fun z => ⟨h μ le_rfl z, fun hz => pull_pos ?_⟩⟩
  · have : w (0, t) = 0 := by simp [w]
    change pull (μ * w (0, t)) (F (0, t)) = p t
    rw [this, mul_zero, pull_zero, h₀]
  · have : w (1, t) = 0 := by simp [w]
    change pull (μ * w (1, t)) (F (1, t)) = q t
    rw [this, mul_zero, pull_zero, h₁]
  · have : w (s, t) = 0 := by rcases ht with rfl | rfl <;> simp [w]
    change pull (μ * w (s, t)) (F (s, t)) = p t
    rw [this, mul_zero, pull_zero, h₂ s t ht]
  · obtain ⟨s, t⟩ := z
    by_cases hs : s ∈ Ioo (0 : I) 1
    · exact Or.inl (mul_pos (α := ℝ) hμ (mul_pos (α := ℝ) (hump_pos hs) (hump_pos hz)))
    · have : s = 0 ∨ s = 1 := by
        rcases s.2.1.eq_or_lt with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · exact Or.inr (Subtype.ext (s.2.2.eq_of_not_lt fun h' => hs ⟨h, h'⟩))
      rcases this with rfl | rfl
      · exact Or.inr fun i => (h₀ t).symm ▸ hp' t hz i
      · exact Or.inr fun i => (h₁ t).symm ▸ hq' t hz i

end FurtherTheorems.GraphHQFT
