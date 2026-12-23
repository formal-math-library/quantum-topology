/-
Coordinates on both sides of the end of a tube.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze
import Canon.Lemmas.Topology.LocalDegree

/-!
# The ends of tubes

A tube, a triangle times an interval, starts at a triangle of a truncated tetrahedron in some space.
Near the triangle both are parts of one injective map of an open set of `ℝ³`.

## Main definitions

* `FurtherNotions.ShadowDrawing.blockCoord`, `FurtherNotions.ShadowDrawing.prismCoord`: coordinates in
  truncated tetrahedra and in tubes.
* `FurtherNotions.ShadowDrawing.endMap`: the change of coordinates.

## Main results

* `FurtherNotions.ShadowDrawing.exists_cross`: the map near the triangle.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink (Block permBlock slab)

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

/-- A point of a truncated tetrahedron, by three of its coordinates. -/
def blockCoord (p : Block) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => 3 * p.1 k.succ

/-- A point of a triangle times an interval, by its height and two of its coordinates. -/
def prismCoord (x : stdSimplex ℝ (Fin 3) × I) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x.2, x.1.1 1, x.1.1 2]

theorem continuous_blockCoord : Continuous blockCoord :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k =>
    continuous_const.mul ((continuous_apply k.succ).comp continuous_subtype_val)

theorem injective_blockCoord : Function.Injective blockCoord := fun p q h => by
  have h1 : ∀ k : Fin 3, p.1 k.succ = q.1 k.succ := fun k =>
    mul_left_cancel₀ three_ne_zero (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y k) h)
  have h2 := p.2.2.trans q.2.2.symm
  rw [Fin.sum_univ_succ p.1, Fin.sum_univ_succ q.1, Finset.sum_congr rfl fun k _ => h1 k] at h2
  exact Subtype.ext (funext (Fin.cases (add_right_cancel h2) h1))

theorem continuous_prismCoord : Continuous prismCoord := by
  have h : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 3) × I => x.1.1 k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  exacts [continuous_subtype_val.comp continuous_snd, h 1, h 2]

theorem injective_prismCoord : Function.Injective prismCoord := fun x y h => by
  have h0 : (x.2 : ℝ) = y.2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
  have h1 : x.1.1 1 = y.1.1 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
  have h2 : x.1.1 2 = y.1.1 2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
  have h3 := x.1.2.2.trans y.1.2.2.symm
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h1, h2] at h3
  refine Prod.ext (Subtype.ext (funext fun k => ?_)) (Subtype.ext h0)
  fin_cases k
  exacts [by simpa using h3, h1, h2]

/-- A continuous map on a compact space, in coordinates. -/
theorem continuousOn_extend {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {c : X → Y} (hc : Continuous c)
    (hc' : Function.Injective c) {f : X → Z} (hf : Continuous f) (e : Y → Z) :
    ContinuousOn (Function.extend c f e) (range c) := by
  rw [← image_univ, (hc.isClosedEmbedding hc').isInducing.continuousOn_image_iff,
    Function.extend_comp hc']
  exact hf.continuousOn

/-- An injective map, in coordinates. -/
theorem injOn_extend {X Y Z : Type*} {c : X → Y} (hc : Function.Injective c) {f : X → Z}
    (hf : Function.Injective f) (e : Y → Z) : InjOn (Function.extend c f e) (range c) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [hc.extend_apply, hc.extend_apply] at h
  rw [hf h]

/-- The coordinates of the points inside a truncated tetrahedron. -/
def core : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | (∀ k, 0 < y k ∧ y k < 2) ∧ 1 < ∑ k, y k ∧ ∑ k, y k < 3}

theorem isOpen_core : IsOpen core := by
  simp only [core, ofPred_and, ofPred_forall]
  have h : ∀ k, Continuous fun y : EuclideanSpace ℝ (Fin 3) => y k := fun k => by fun_prop
  exact (isOpen_iInter_of_finite fun k => (isOpen_lt continuous_const (h k)).inter
    (isOpen_lt (h k) continuous_const)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

theorem convex_core : Convex ℝ core := by
  rintro y ⟨h1, h2, h3⟩ z ⟨h1', h2', h3'⟩ r s hr hs hrs
  refine ⟨fun k => ?_, ?_⟩
  · exact ⟨convex_Ioi (0 : ℝ) (h1 k).1 (h1' k).1 hr hs hrs,
      convex_Iio (2 : ℝ) (h1 k).2 (h1' k).2 hr hs hrs⟩
  · have h : ∑ k, (r • y + s • z) k = r • ∑ k, y k + s • ∑ k, z k := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [h]
    exact ⟨convex_Ioi (1 : ℝ) h2 h2' hr hs hrs, convex_Iio (3 : ℝ) h3 h3' hr hs hrs⟩

theorem core_subset : core ⊆ range blockCoord := by
  rintro y ⟨h1, h2, h3⟩
  let p : Fin 4 → ℝ := Fin.cons (1 - (∑ k, y k) / 3) fun k => y k / 3
  have hp : (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1 := by
    constructor
    · refine Fin.cases ?_ fun k => ?_
      · simp only [p, Fin.cons_zero]
        constructor <;> linarith
      · simp only [p, Fin.cons_succ]
        constructor <;> linarith [(h1 k).1, (h1 k).2]
    · rw [Fin.sum_univ_succ]
      simp only [p, Fin.cons_zero, Fin.cons_succ, ← Finset.sum_div]
      ring
  refine ⟨⟨p, hp⟩, ?_⟩
  ext k
  exact mul_div_cancel₀ (y k) three_ne_zero

theorem blockCoord_mem_core_iff {p : Block} :
    blockCoord p ∈ core ↔ ∀ k, 0 < p.1 k ∧ p.1 k < 2 / 3 := by
  have h : ∑ k : Fin 3, 3 * p.1 k.succ = 3 * (1 - p.1 0) := by
    have h1 := p.2.2
    rw [Fin.sum_univ_succ p.1] at h1
    rw [← Finset.mul_sum]
    linarith
  have h2 : ∀ k : Fin 3, blockCoord p k = 3 * p.1 k.succ := fun _ => rfl
  simp only [core, mem_ofPred_eq, h2, h]
  constructor
  · rintro ⟨h3, h4, h5⟩
    exact Fin.cases ⟨by linarith, by linarith⟩ fun k => ⟨by linarith [(h3 k).1],
      by linarith [(h3 k).2]⟩
  · intro h3
    have h4 := h3 0
    exact ⟨fun k => ⟨by linarith [(h3 k.succ).1], by linarith [(h3 k.succ).2]⟩, by linarith,
      by linarith⟩

/-- The coordinates on both sides of a triangle where a tube starts. -/
def nhd : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | (-1 < z 0 ∧ z 0 < 1) ∧ 0 < z 1 ∧ 0 < z 2 ∧ z 1 + z 2 < 1}

theorem isOpen_nhd : IsOpen nhd := by
  simp only [nhd, ofPred_and]
  exact ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt (by fun_prop) continuous_const)))

theorem convex_nhd : Convex ℝ nhd := by
  rintro y ⟨⟨h1, h2⟩, h3, h4, h5⟩ z ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ r s hr hs hrs
  refine ⟨⟨convex_Ioi (-1 : ℝ) h1 h1' hr hs hrs, convex_Iio (1 : ℝ) h2 h2' hr hs hrs⟩,
    convex_Ioi (0 : ℝ) h3 h3' hr hs hrs, convex_Ioi (0 : ℝ) h4 h4' hr hs hrs, ?_⟩
  have h : (r • y + s • z) 1 + (r • y + s • z) 2 = r • (y 1 + y 2) + s • (z 1 + z 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact convex_Iio (1 : ℝ) h5 h5' hr hs hrs

/-- The point of the tube. -/
theorem exists_prismCoord_eq {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ nhd) (h0 : 0 ≤ z 0) :
    ∃ (w : stdSimplex ℝ (Fin 3)) (t : I), t = z 0 ∧ prismCoord (w, t) = z := by
  obtain ⟨⟨-, h1⟩, h2, h3, h4⟩ := hz
  refine ⟨⟨![1 - z 1 - z 2, z 1, z 2], fun k => ?_, ?_⟩, ⟨z 0, h0, h1.le⟩, rfl, ?_⟩
  · fin_cases k
    exacts [show 0 ≤ 1 - z 1 - z 2 by linarith, h2.le, h3.le]
  · rw [Fin.sum_univ_three]
    show 1 - z 1 - z 2 + z 1 + z 2 = 1
    ring
  · ext k
    fin_cases k <;> rfl

theorem prismCoord_mem_nhd_iff {w : stdSimplex ℝ (Fin 3)} {t : I} :
    prismCoord (w, t) ∈ nhd ↔ (∀ j, 0 < w.1 j) ∧ t < 1 := by
  have h := w.2.2
  rw [Fin.sum_univ_three] at h
  constructor
  · rintro ⟨⟨-, h1⟩, h2, h3, h4⟩
    replace h4 : w.1 1 + w.1 2 < 1 := h4
    refine ⟨fun j => ?_, h1⟩
    fin_cases j
    exacts [show 0 < w.1 0 by linarith, h2, h3]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨show -1 < (t : ℝ) by linarith [t.2.1], h2⟩, h1 1, h1 2,
      show w.1 1 + w.1 2 < 1 by linarith [h1 0]⟩

/-- The coordinates on the other side, up to the factor `3`. -/
def endCoord (z : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![2 + z 0, 1 - z 0 - z 1 - z 2, z 1, z 2]

/-- The linear part of the change of coordinates. -/
def endMatrix (π : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  .of fun k => ![![1, 0, 0], ![-1, -1, -1], ![0, 1, 0], ![0, 0, 1]] (π.symm k.succ)

theorem det_endMatrix : ∀ π, (endMatrix π).det = -Equiv.Perm.sign π := by
  simp only [Matrix.det_fin_three]
  decide +kernel

/-- The change of coordinates. -/
def endMap (π : Equiv.Perm (Fin 4)) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => endCoord z (π.symm k.succ)

/-- Its linear part. -/
def endLinear (π : Equiv.Perm (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) ((endMatrix π).map (Int.castRingHom ℝ))

theorem det_endLinear (π : Equiv.Perm (Fin 4)) :
    (endLinear π).det = ((-Equiv.Perm.sign π : ℤ) : ℝ) := by
  rw [endLinear, _root_.Matrix.det_toEuclideanCLM, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_endMatrix]
  rfl

theorem endMap_eq (π : Equiv.Perm (Fin 4)) (z : EuclideanSpace ℝ (Fin 3)) :
    endMap π z = endLinear π z + endMap π 0 := by
  ext k
  simp only [endMap, endLinear, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, Matrix.map_apply, endMatrix, Matrix.of_apply, Fin.sum_univ_three]
  generalize π.symm k.succ = c
  fin_cases c <;> simp [endCoord] <;> ring

theorem injective_endMap (π : Equiv.Perm (Fin 4)) : Function.Injective (endMap π) := by
  have hne : (endLinear π).det ≠ 0 := by
    rw [det_endLinear]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  intro y z h
  rw [endMap_eq, endMap_eq π z] at h
  exact ((endLinear π).toContinuousLinearEquivOfDetNeZero hne).injective (add_right_cancel h)

theorem continuous_endMap (π : Equiv.Perm (Fin 4)) : Continuous (endMap π) :=
  ((endLinear π).continuous.add continuous_const).congr fun y => (endMap_eq π y).symm

/-- The points of the triangle. -/
theorem endCoord_prismCoord (w : stdSimplex ℝ (Fin 3)) (c : Fin 4) :
    endCoord (prismCoord (w, 0)) c / 3 = (slab 1 w).1 c := by
  have h := w.2.2
  rw [Fin.sum_univ_three] at h
  fin_cases c
  · show (2 + (0 : ℝ)) / 3 = (7 + 1) / 12
    norm_num
  · show (1 - (0 : ℝ) - w.1 1 - w.1 2) / 3 = (5 - 1) / 12 * w.1 0
    linarith
  · show w.1 1 / 3 = (5 - 1) / 12 * w.1 1
    ring
  · show w.1 2 / 3 = (5 - 1) / 12 * w.1 2
    ring

/-- The points of the truncated tetrahedron near the triangle. -/
theorem exists_blockCoord_eq (π : Equiv.Perm (Fin 4)) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ nhd)
    (h0 : z 0 ≤ 0) : ∃ p : Block, blockCoord p = endMap π z ∧ ∀ c,
      p.1 (π c) = endCoord z c / 3 ∧ 0 < p.1 (π c) ∧ (p.1 (π c) = 2 / 3 → c = 0 ∧ z 0 = 0) := by
  obtain ⟨⟨h1, -⟩, h2, h3, h4⟩ := hz
  have h : ∀ c, 0 < endCoord z c ∧ endCoord z c ≤ 2 ∧ (endCoord z c = 2 → c = 0 ∧ z 0 = 0) := by
    intro c
    fin_cases c
    · exact ⟨show 0 < 2 + z 0 by linarith, show 2 + z 0 ≤ 2 by linarith,
        fun (h : 2 + z 0 = 2) => ⟨rfl, by linarith⟩⟩
    · exact ⟨show 0 < 1 - z 0 - z 1 - z 2 by linarith, show 1 - z 0 - z 1 - z 2 ≤ 2 by linarith,
        fun (h : 1 - z 0 - z 1 - z 2 = 2) => by linarith⟩
    · exact ⟨h2, show z 1 ≤ 2 by linarith, fun (h : z 1 = 2) => by linarith⟩
    · exact ⟨h3, show z 2 ≤ 2 by linarith, fun (h : z 2 = 2) => by linarith⟩
  let q : Block := ⟨fun c => endCoord z c / 3,
    fun c => ⟨div_nonneg (h c).1.le zero_le_three, by linarith [(h c).2.1]⟩, by
      rw [Fin.sum_univ_four]
      show (2 + z 0) / 3 + (1 - z 0 - z 1 - z 2) / 3 + z 1 / 3 + z 2 / 3 = 1
      ring⟩
  refine ⟨permBlock π q, ?_, fun c => ?_⟩
  · ext k
    exact mul_div_cancel₀ _ three_ne_zero
  · have h5 : (permBlock π q).1 (π c) = endCoord z c / 3 := congrArg q.1 (π.symm_apply_apply c)
    rw [h5]
    exact ⟨rfl, div_pos (h c).1 zero_lt_three, fun h6 => (h c).2.2 (by linarith)⟩

/-- Inside the truncated tetrahedron. -/
theorem endMap_mem_core (π : Equiv.Perm (Fin 4)) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ nhd)
    (h0 : z 0 < 0) : endMap π z ∈ core := by
  obtain ⟨p, hp, h⟩ := exists_blockCoord_eq π hz h0.le
  rw [← hp, blockCoord_mem_core_iff]
  intro c
  obtain ⟨c, rfl⟩ := π.surjective c
  exact ⟨(h c).2.1, lt_of_le_of_ne (p.2.1 _).2 fun h1 => h0.ne ((h c).2.2 h1).2⟩

variable {M : Type*} [TopologicalSpace M]

/-- **The map near a triangle** where a tube starts at a truncated tetrahedron. -/
theorem exists_cross {b : C(Block, M)} (hb : Function.Injective b)
    {t : C(stdSimplex ℝ (Fin 3) × I, M)} (ht : Function.Injective t) {π : Equiv.Perm (Fin 4)}
    (h0 : ∀ w, t (w, 0) = b (permBlock π (slab 1 w)))
    (hbt : ∀ w k p, t (w, k) = b p → k = 0 ∨ k = 1) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → M, ContinuousOn f nhd ∧ InjOn f nhd ∧
      (∀ y ∈ nhd, y 0 ≤ 0 → ∀ p, blockCoord p = endMap π y → f y = b p) ∧
      ∀ x, prismCoord x ∈ nhd → f (prismCoord x) = t x := by
  classical
  have hl : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 := by fun_prop
  let e : EuclideanSpace ℝ (Fin 3) → M := fun _ => t (stdSimplex.vertex 0, 0)
  let f : EuclideanSpace ℝ (Fin 3) → M := fun y =>
    if y 0 ≤ 0 then Function.extend blockCoord b e (endMap π y)
    else Function.extend prismCoord t e y
  have h1 : ∀ y ∈ nhd, y 0 ≤ 0 → ∀ p, blockCoord p = endMap π y → f y = b p := by
    intro y hy h p hp
    simp only [f]
    rw [if_pos h, ← hp, injective_blockCoord.extend_apply]
  have h2 : ∀ x, prismCoord x ∈ nhd → f (prismCoord x) = t x := by
    rintro ⟨w, k⟩ hx
    by_cases h : prismCoord (w, k) 0 ≤ 0
    · obtain rfl : k = 0 := Subtype.ext (le_antisymm h k.2.1)
      obtain ⟨p, hp', hp⟩ := exists_blockCoord_eq π hx h
      rw [h1 _ hx h p hp', h0]
      refine congrArg b (Subtype.ext (funext fun c => ?_))
      obtain ⟨c, rfl⟩ := π.surjective c
      have h3 : (permBlock π (slab 1 w)).1 (π c) = (slab 1 w).1 c :=
        congrArg (slab 1 w).1 (π.symm_apply_apply c)
      rw [(hp c).1, h3, endCoord_prismCoord]
    · simp only [f]
      rw [if_neg h, injective_prismCoord.extend_apply]
  refine ⟨f, ?_, ?_, h1, h2⟩
  · refine ContinuousOn.if (fun y hy => ?_) ?_ ?_
    · have h : y 0 = 0 := frontier_le_subset_eq hl continuous_const hy.2
      obtain ⟨w, k, -, rfl⟩ := exists_prismCoord_eq hy.1 h.ge
      rw [injective_prismCoord.extend_apply, ← h2 _ hy.1]
      exact (if_pos h.le).symm
    · refine (continuousOn_extend continuous_blockCoord injective_blockCoord b.continuous e).comp
        (continuous_endMap π).continuousOn fun y hy => ?_
      obtain ⟨p, hp, -⟩ := exists_blockCoord_eq π hy.1
        ((isClosed_le hl continuous_const).closure_subset hy.2)
      exact ⟨p, hp⟩
    · refine (continuousOn_extend continuous_prismCoord injective_prismCoord t.continuous e).mono
        fun y hy => ?_
      obtain ⟨w, k, -, hw⟩ := exists_prismCoord_eq hy.1 (closure_minimal
        (fun y hy => (not_le.1 hy).le) (isClosed_le continuous_const hl) hy.2)
      exact ⟨_, hw⟩
  · have hcross : ∀ y ∈ nhd, ∀ z ∈ nhd, y 0 ≤ 0 → ¬z 0 ≤ 0 → f y ≠ f z := by
      intro y hy z hz h h' heq
      obtain ⟨p, hp, -⟩ := exists_blockCoord_eq π hy h
      obtain ⟨w, k, hk, rfl⟩ := exists_prismCoord_eq hz (not_le.1 h').le
      rw [h1 y hy h p hp, h2 _ hz] at heq
      rcases hbt w k p heq.symm with rfl | rfl
      · exact h' hk.ge
      · exact hz.1.2.ne hk.symm
    intro y hy z hz heq
    by_cases h : y 0 ≤ 0 <;> by_cases h' : z 0 ≤ 0
    · obtain ⟨p, hp, -⟩ := exists_blockCoord_eq π hy h
      obtain ⟨q, hq, -⟩ := exists_blockCoord_eq π hz h'
      rw [h1 y hy h p hp, h1 z hz h' q hq] at heq
      exact injective_endMap π (hp.symm.trans ((congrArg blockCoord (hb heq)).trans hq))
    · exact (hcross y hy z hz h h' heq).elim
    · exact (hcross z hz y hy h' h heq.symm).elim
    · obtain ⟨w, k, -, rfl⟩ := exists_prismCoord_eq hy (not_le.1 h).le
      obtain ⟨w', k', -, rfl⟩ := exists_prismCoord_eq hz (not_le.1 h').le
      rw [h2 _ hy, h2 _ hz] at heq
      rw [ht heq]

end FurtherNotions.ShadowDrawing
