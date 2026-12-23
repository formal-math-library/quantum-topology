/-
Infinite cyclic groups of isometries of hyperbolic 3-space have infinite covolume.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Cyclic groups of isometries of hyperbolic 3-space have infinite covolume

Let `g` be an isometry of the upper half-space such that every ball contains only finitely many
points `gⁿ x` of the orbit of a point `x`, counted by `n`.  The cells
`Hyperbolic.UpperHalfSpace.orbitCell g x n` of the orbit, the points nearest to `gⁿ x` with ties
given to the least `n`, are measurable, pairwise disjoint, permuted by the powers of `g`, and
cover the space.  They have infinite hyperbolic volume.

The proof uses no classification of isometries.  The map `Hyperbolic.UpperHalfSpace.raise` that
doubles the height multiplies volumes by `4` and moves every point by at most `1`.  If a cell
had finite volume `V`, the union of the first `k` cells would have volume `k V`, and its
preimage under the doubling, of volume `4 k V`, would lie in the union up to translates of
subsets of a cell whose volumes tend to `0`; for large `k` this is absurd.

## Main results

* `Hyperbolic.UpperHalfSpace.volume_preimage_raise`, `dist_raise_le`: the doubling of the
  height.
* `Hyperbolic.UpperHalfSpace.volume_orbitCell_zero`: the cells have infinite volume.
* `Hyperbolic.UpperHalfSpace.exists_measurableSet_disjoint_zpow_volume_eq_top`: a measurable set
  of infinite volume that is disjoint from its images under the nontrivial powers of `g`.
* `Hyperbolic.UpperHalfSpace.finite_setOf_dist_zpow_apply_le`: the hypothesis holds when `g` has
  infinite order and its powers act properly discontinuously.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-! ### Doubling the height -/

/-- The point at twice the height above the same point of the plane. -/
def raise (p : UpperHalfSpace) : UpperHalfSpace :=
  mk p.z (2 * p.t) (mul_pos two_pos p.t_pos)

/-- The point of the plane below a point is not changed when its height is doubled. -/
theorem raise_z (p : UpperHalfSpace) : (raise p).z = p.z := rfl

/-- The height of the point at twice the height. -/
theorem raise_t (p : UpperHalfSpace) : (raise p).t = 2 * p.t := rfl

/-- Doubling the height moves every point by the same hyperbolic distance `log 2`, which is at
most `1`. -/
theorem dist_raise_le (p : UpperHalfSpace) : dist (raise p) p ≤ 1 := by
  have hp := p.t_pos
  have h1 : Real.cosh (dist (raise p) p) = 5 / 4 := by
    rw [cosh_dist, raise_z, raise_t, sub_self, map_zero, zero_add]
    field_simp
    ring
  have h2 : (5 / 4 : ℝ) ≤ Real.cosh 1 := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp (1 : ℝ)
    have := Real.add_one_le_exp (-1 : ℝ)
    have h3 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos (1 : ℝ)
    have := Real.exp_pos (-1 : ℝ)
    nlinarith
  have h3 := Real.cosh_le_cosh.1 (h1 ▸ h2)
  rwa [abs_of_nonneg dist_nonneg, abs_one] at h3

/-- Doubling the height is continuous. -/
theorem continuous_raise : Continuous raise := by
  rw [isOpenEmbedding_coords.isInducing.continuous_iff]
  have hz : Continuous fun p : UpperHalfSpace => (coords p).1 :=
    continuous_fst.comp continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => (coords p).2 :=
    continuous_snd.comp continuous_coords
  exact hz.prodMk (continuous_const.mul ht)

/-- Doubling the second coordinate of `ℂ × ℝ` halves the Lebesgue measure. -/
theorem map_prodMap_two_mul_volume :
    Measure.map (Prod.map (id : ℂ → ℂ) fun t : ℝ => 2 * t) (volume : Measure (ℂ × ℝ)) =
      ENNReal.ofReal 2⁻¹ • (volume : Measure (ℂ × ℝ)) := by
  have h : (volume : Measure (ℂ × ℝ)) = (volume : Measure ℂ).prod (volume : Measure ℝ) := rfl
  rw [h, ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul (2 : ℝ)),
    Measure.map_id, Real.map_volume_mul_left two_ne_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    Measure.prod_smul_right]

/-- The preimage of a measurable set under the doubling of the height has four times its
hyperbolic volume. -/
theorem volume_preimage_raise {A : Set UpperHalfSpace} (hA : MeasurableSet A) :
    volume (raise ⁻¹' A) = 4 * volume A := by
  set D : ℂ × ℝ → ℂ × ℝ := Prod.map (id : ℂ → ℂ) fun t : ℝ => 2 * t with hD
  have hDm : Measurable D := measurable_id.prodMap (measurable_const_mul (2 : ℝ))
  set f : ℂ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (1 / q.2 ^ 3) with hf
  have hfm : Measurable f := by fun_prop
  have hB : MeasurableSet (coords '' A) := measurableEmbedding_coords.measurableSet_image.mpr hA
  have himg : coords '' (raise ⁻¹' A) = D ⁻¹' (coords '' A) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨raise p, hp, rfl⟩
    · rintro ⟨p, hp, hpq⟩
      have h1 : (coords p).1 = (D q).1 := congrArg Prod.fst hpq
      have h2 : (coords p).2 = (D q).2 := congrArg Prod.snd hpq
      rw [coords_fst] at h1
      rw [coords_snd] at h2
      change p.z = q.1 at h1
      change p.t = 2 * q.2 at h2
      have hq : 0 < q.2 := by
        have := p.t_pos
        linarith
      refine ⟨mk q.1 q.2 hq, ?_, rfl⟩
      have h3 : raise (mk q.1 q.2 hq) = p := ext h1.symm h2.symm
      change raise (mk q.1 q.2 hq) ∈ A
      rw [h3]
      exact hp
  have hfD : ∀ q : ℂ × ℝ, f q = 8 * f (D q) := by
    intro q
    have h1 : (1 : ℝ) / q.2 ^ 3 = 8 * (1 / (2 * q.2) ^ 3) := by
      rcases eq_or_ne q.2 0 with h0 | h0
      · simp [h0]
      · field_simp
        ring
    change ENNReal.ofReal (1 / q.2 ^ 3) = 8 * ENNReal.ofReal (1 / (2 * q.2) ^ 3)
    rw [h1, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [volume_eq_lintegral (continuous_raise.measurable hA), volume_eq_lintegral hA, himg,
    ← lintegral_indicator (hDm hB)]
  have h1 : ∀ q : ℂ × ℝ, (D ⁻¹' (coords '' A)).indicator f q =
      8 * (coords '' A).indicator f (D q) := by
    intro q
    by_cases hq : D q ∈ coords '' A
    · rw [indicator_of_mem (mem_preimage.2 hq), indicator_of_mem hq, hfD]
    · rw [indicator_of_notMem (fun h => hq (mem_preimage.1 h)), indicator_of_notMem hq, mul_zero]
  rw [lintegral_congr h1, lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_map (hfm.indicator hB) hDm,
    map_prodMap_two_mul_volume, lintegral_smul_measure, lintegral_indicator hB, smul_eq_mul,
    ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ### The cells of an orbit -/

section Cells

variable (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x : UpperHalfSpace)

/-- The `n`-th cell of the orbit of `x` under the powers of the isometry `g`: the points that are
at least as near to `gⁿ x` as to every point of the orbit, and nearer to it than to `gᵏ x` for
`k < n`. -/
def orbitCell (n : ℤ) : Set UpperHalfSpace :=
  {p | (∀ k : ℤ, dist p ((g ^ n) x) ≤ dist p ((g ^ k) x)) ∧
    ∀ k : ℤ, k < n → dist p ((g ^ n) x) < dist p ((g ^ k) x)}

/-- The powers of `g` shift the orbit of `x`. -/
theorem dist_zpow_apply (m n : ℤ) (p : UpperHalfSpace) :
    dist ((g ^ m) p) ((g ^ (n + m)) x) = dist p ((g ^ n) x) := by
  rw [add_comm, zpow_add, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]

/-- The cells of an orbit are measurable. -/
theorem measurableSet_orbitCell (n : ℤ) : MeasurableSet (orbitCell g x n) := by
  have hc : ∀ k : ℤ, Continuous fun p : UpperHalfSpace => dist p ((g ^ k) x) :=
    fun k => continuous_id.dist continuous_const
  have h1 : orbitCell g x n = (⋂ k : ℤ, {p | dist p ((g ^ n) x) ≤ dist p ((g ^ k) x)}) ∩
      ⋂ k : ℤ, ⋂ (_ : k < n), {p | dist p ((g ^ n) x) < dist p ((g ^ k) x)} := by
    ext p
    simp only [orbitCell, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h1]
  refine (MeasurableSet.iInter fun k => ?_).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
  · exact (isClosed_le (hc n) (hc k)).measurableSet
  · exact (isOpen_lt (hc n) (hc k)).measurableSet

/-- The power `gᵐ` maps the `n`-th cell to the cell `n + m`. -/
theorem zpow_apply_mem_orbitCell_iff (m n : ℤ) (p : UpperHalfSpace) :
    (g ^ m) p ∈ orbitCell g x (n + m) ↔ p ∈ orbitCell g x n := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · have h := h1 (k + m)
      rwa [dist_zpow_apply, dist_zpow_apply] at h
    · have h := h2 (k + m) (by omega)
      rwa [dist_zpow_apply, dist_zpow_apply] at h
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + m := ⟨k - m, by ring⟩
      rw [dist_zpow_apply, dist_zpow_apply]
      exact h1 k'
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + m := ⟨k - m, by ring⟩
      rw [dist_zpow_apply, dist_zpow_apply]
      exact h2 k' (by omega)

/-- The image of the `n`-th cell under `gᵐ` is the cell `n + m`. -/
theorem image_zpow_orbitCell (m n : ℤ) :
    (g ^ m) '' orbitCell g x n = orbitCell g x (n + m) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (zpow_apply_mem_orbitCell_iff g x m n p).2 hp
  · intro hq
    refine ⟨(g ^ m).symm q, ?_, (g ^ m).apply_symm_apply q⟩
    rw [← zpow_apply_mem_orbitCell_iff g x m n, IsometryEquiv.apply_symm_apply]
    exact hq

/-- Different cells of an orbit are disjoint. -/
theorem disjoint_orbitCell {n n' : ℤ} (h : n ≠ n') :
    Disjoint (orbitCell g x n) (orbitCell g x n') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact absurd (hp.1 n') (not_le.2 (hp'.2 n hlt))
  · exact absurd (hp'.1 n) (not_le.2 (hp.2 n' hlt))

/-- All cells of an orbit have the same hyperbolic volume. -/
theorem volume_orbitCell (n : ℤ) : volume (orbitCell g x n) = volume (orbitCell g x 0) := by
  have h := image_zpow_orbitCell g x n 0
  rw [zero_add] at h
  rw [← h, volume_image_isometryEquiv]

variable {g x}

/-- If every ball contains only finitely many points `gⁿ x`, counted by `n`, then every point
lies in a cell of the orbit. -/
theorem exists_mem_orbitCell
    (hfin : ∀ (p : UpperHalfSpace) (r : ℝ), {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite)
    (p : UpperHalfSpace) : ∃ n : ℤ, p ∈ orbitCell g x n := by
  classical
  set A : Finset ℤ := (hfin p (dist p x)).toFinset with hA
  have hmemA : ∀ k : ℤ, k ∈ A ↔ dist p ((g ^ k) x) ≤ dist p x := by
    intro k
    rw [hA, Set.Finite.mem_toFinset]
    rfl
  have h0 : (0 : ℤ) ∈ A := by
    rw [hmemA, zpow_zero]
    exact le_rfl
  obtain ⟨a, haA, hamin⟩ := A.exists_min_image (fun k => dist p ((g ^ k) x)) ⟨0, h0⟩
  have hax : dist p ((g ^ a) x) ≤ dist p x := (hmemA a).1 haA
  have hall : ∀ k : ℤ, dist p ((g ^ a) x) ≤ dist p ((g ^ k) x) := by
    intro k
    by_cases hk : k ∈ A
    · exact hamin k hk
    · rw [hmemA, not_le] at hk
      linarith
  have haB : a ∈ A.filter fun k => dist p ((g ^ k) x) = dist p ((g ^ a) x) :=
    Finset.mem_filter.2 ⟨haA, rfl⟩
  have hm := Finset.mem_filter.1 (Finset.min'_mem _ ⟨a, haB⟩)
  refine ⟨Finset.min' _ ⟨a, haB⟩, fun k => ?_, fun k hk => ?_⟩
  · rw [hm.2]
    exact hall k
  · rw [hm.2]
    refine lt_of_le_of_ne (hall k) fun heq => ?_
    have hkB : k ∈ A.filter fun k => dist p ((g ^ k) x) = dist p ((g ^ a) x) :=
      Finset.mem_filter.2 ⟨(hmemA k).2 (heq ▸ hax), heq.symm⟩
    exact absurd (Finset.min'_le _ k hkB) (not_le.2 hk)

/-- A point at distance at most `1` from a point of the `j`-th cell is at most `2` farther from
`gʲ x` than from any other point of the orbit. -/
theorem dist_le_of_mem_orbitCell {p q : UpperHalfSpace} {j : ℤ} (hq : q ∈ orbitCell g x j)
    (hpq : dist p q ≤ 1) (n : ℤ) : dist p ((g ^ j) x) ≤ dist p ((g ^ n) x) + 2 := by
  have h1 := dist_triangle p q ((g ^ j) x)
  have h2 := hq.1 n
  have h3 := dist_triangle q p ((g ^ n) x)
  rw [dist_comm q p] at h3
  linarith

variable (g x)

/-- The points of the cell of `x` that are at most `2` farther from some `gʲ x` with `|j| > i`
than from `x`. -/
def farSet (i : ℕ) : Set UpperHalfSpace :=
  {p | p ∈ orbitCell g x 0 ∧ ∃ j : ℤ, (i : ℤ) < |j| ∧ dist p ((g ^ j) x) ≤ dist p x + 2}

/-- The sets `farSet` are measurable. -/
theorem measurableSet_farSet (i : ℕ) : MeasurableSet (farSet g x i) := by
  have h1 : farSet g x i = orbitCell g x 0 ∩
      ⋃ j : ℤ, ⋃ (_ : (i : ℤ) < |j|), {p | dist p ((g ^ j) x) ≤ dist p x + 2} := by
    ext p
    simp only [farSet, mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
  rw [h1]
  refine (measurableSet_orbitCell g x 0).inter
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_)
  exact (isClosed_le (continuous_id.dist continuous_const)
    ((continuous_id.dist continuous_const).add continuous_const)).measurableSet

/-- The sets `farSet` lie in the cell of `x`. -/
theorem farSet_subset_orbitCell (i : ℕ) : farSet g x i ⊆ orbitCell g x 0 := fun _ hp => hp.1

/-- The sets `farSet` decrease. -/
theorem antitone_farSet : Antitone (farSet g x) := by
  intro i i' hii' p hp
  obtain ⟨j, hj, hd⟩ := hp.2
  exact ⟨hp.1, j, lt_of_le_of_lt (by exact_mod_cast hii') hj, hd⟩

variable {g x}

/-- If every ball contains only finitely many points `gⁿ x`, counted by `n`, then no point lies
in all the sets `farSet`. -/
theorem iInter_farSet
    (hfin : ∀ (p : UpperHalfSpace) (r : ℝ), {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite) :
    ⋂ i, farSet g x i = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_iInter] at hp
  obtain ⟨N, hN⟩ := ((hfin p (dist p x + 2)).image Int.natAbs).bddAbove
  obtain ⟨j, hj, hd⟩ := (hp N).2
  have h1 : j.natAbs ≤ N := hN ⟨j, hd, rfl⟩
  have h2 : |j| = (j.natAbs : ℤ) := Int.abs_eq_natAbs j
  omega

/-- If the cell of `x` has finite volume, then the volumes of the sets `farSet` tend to `0`. -/
theorem tendsto_volume_farSet
    (hfin : ∀ (p : UpperHalfSpace) (r : ℝ), {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite)
    (hV : volume (orbitCell g x 0) ≠ ⊤) :
    Tendsto (fun i => volume (farSet g x i)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := (volume : Measure UpperHalfSpace))
    (fun i => (measurableSet_farSet g x i).nullMeasurableSet) (antitone_farSet g x)
    ⟨0, ne_top_of_le_ne_top hV (measure_mono (farSet_subset_orbitCell g x 0))⟩
  rw [iInter_farSet hfin, measure_empty] at h
  exact h

/-- The points whose double height lies in one of the first `k` cells lie in one of these cells
themselves, up to the translates of the sets `farSet`. -/
theorem preimage_raise_subset
    (hfin : ∀ (p : UpperHalfSpace) (r : ℝ), {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite) (k : ℕ) :
    raise ⁻¹' (⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)) ⊆
      (⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)) ∪
        raise ⁻¹' (⋃ n ∈ Finset.range k,
          (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n))) := by
  intro q hq
  by_cases hqU : q ∈ ⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)
  · exact Or.inl hqU
  refine Or.inr ?_
  rw [mem_preimage] at hq ⊢
  simp only [mem_iUnion, Finset.mem_range, exists_prop] at hq hqU ⊢
  obtain ⟨n, hnk, hp⟩ := hq
  obtain ⟨j, hj⟩ := exists_mem_orbitCell hfin q
  have hjk : j < 0 ∨ (k : ℤ) ≤ j := by
    by_contra hcon
    rw [not_or, not_lt, not_le] at hcon
    refine hqU ⟨j.toNat, ?_, ?_⟩
    · omega
    · rwa [Int.toNat_of_nonneg hcon.1]
  have hgp₀ : (g ^ (n : ℤ)) ((g ^ (n : ℤ)).symm (raise q)) = raise q :=
    (g ^ (n : ℤ)).apply_symm_apply _
  refine ⟨n, hnk, (g ^ (n : ℤ)).symm (raise q), ?_, hgp₀⟩
  generalize (g ^ (n : ℤ)).symm (raise q) = p₀ at hgp₀
  have hcell : p₀ ∈ orbitCell g x 0 := by
    rw [← zpow_apply_mem_orbitCell_iff g x n 0, hgp₀, zero_add]
    exact hp
  have hd : dist p₀ ((g ^ (j - n)) x) ≤ dist p₀ x + 2 := by
    have h1 := dist_le_of_mem_orbitCell hj (dist_raise_le q) (n : ℤ)
    have h2 : dist p₀ ((g ^ (j - n)) x) = dist (raise q) ((g ^ j) x) := by
      rw [← hgp₀, ← dist_zpow_apply g x n (j - n) p₀, sub_add_cancel]
    have h3 : dist p₀ x = dist (raise q) ((g ^ (n : ℤ)) x) := by
      have h4 := dist_zpow_apply g x n 0 p₀
      rw [zero_add, zpow_zero, hgp₀] at h4
      exact h4.symm
    rw [h2, h3]
    exact h1
  rcases hjk with hneg | hge
  · refine Or.inl ⟨hcell, j - n, ?_, hd⟩
    rw [abs_of_neg (by omega)]
    omega
  · refine Or.inr ⟨hcell, j - n, ?_, hd⟩
    rw [abs_of_nonneg (by omega)]
    omega

/-- **Infinite cyclic groups have infinite covolume.**  If every ball of hyperbolic 3-space
contains only finitely many points `gⁿ x` of the orbit of `x` under the powers of an isometry
`g`, counted by `n`, then the cell of `x` has infinite hyperbolic volume.

Doubling the height multiplies volumes by `4` and moves points by at most `1`.  The union of the
first `k` cells would have volume `k V` for the volume `V` of a cell, and its preimage under the
doubling, of volume `4 k V`, lies in the union up to translates of sets whose volumes tend to
`0` when `V` is finite; this is impossible for large `k`. -/
theorem volume_orbitCell_zero
    (hfin : ∀ (p : UpperHalfSpace) (r : ℝ), {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite) :
    volume (orbitCell g x 0) = ⊤ := by
  by_contra hV
  have heV : ∀ i, volume (farSet g x i) ≤ volume (orbitCell g x 0) :=
    fun i => measure_mono (farSet_subset_orbitCell g x i)
  have hefin : ∀ i, volume (farSet g x i) ≠ ⊤ := fun i => ne_top_of_le_ne_top hV (heV i)
  have hVpos : volume (orbitCell g x 0) ≠ 0 := by
    intro h0
    have hcov : (univ : Set UpperHalfSpace) = ⋃ n : ℤ, orbitCell g x n := by
      rw [eq_comm, eq_univ_iff_forall]
      intro p
      exact mem_iUnion.2 (exists_mem_orbitCell hfin p)
    have h1 : volume (univ : Set UpperHalfSpace) ≤ ∑' n : ℤ, volume (orbitCell g x n) := by
      rw [hcov]
      exact measure_iUnion_le _
    simp_rw [volume_orbitCell g x, h0, tsum_zero] at h1
    rw [volume_univ] at h1
    exact absurd h1 (by simp)
  have hineq : ∀ k : ℕ, 4 * (k * volume (orbitCell g x 0)) ≤
      k * volume (orbitCell g x 0) + 8 * ∑ i ∈ Finset.range k, volume (farSet g x i) := by
    intro k
    have hUm : MeasurableSet (⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)) :=
      Finset.measurableSet_biUnion _ fun n _ => measurableSet_orbitCell g x n
    have hCm : MeasurableSet (⋃ n ∈ Finset.range k,
        (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n))) :=
      Finset.measurableSet_biUnion _ fun n _ => measurableSet_image_isometryEquiv _
        ((measurableSet_farSet g x n).union (measurableSet_farSet g x _))
    have hUvol : volume (⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)) =
        k * volume (orbitCell g x 0) := by
      rw [measure_biUnion_finset (f := fun n : ℕ => orbitCell g x (n : ℤ))
        (fun n _ n' _ hnn' => disjoint_orbitCell g x (by exact_mod_cast hnn'))
        fun n _ => measurableSet_orbitCell g x n]
      simp_rw [volume_orbitCell g x]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hCvol : volume (⋃ n ∈ Finset.range k,
        (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n))) ≤
          2 * ∑ i ∈ Finset.range k, volume (farSet g x i) := by
      calc volume (⋃ n ∈ Finset.range k,
            (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n)))
          ≤ ∑ n ∈ Finset.range k,
            volume ((g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n))) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ n ∈ Finset.range k, (volume (farSet g x n) + volume (farSet g x (k - 1 - n))) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [volume_image_isometryEquiv]
            exact measure_union_le _ _
        _ = 2 * ∑ i ∈ Finset.range k, volume (farSet g x i) := by
            rw [Finset.sum_add_distrib,
              Finset.sum_range_reflect (fun i => volume (farSet g x i)) k, two_mul]
    calc 4 * (k * volume (orbitCell g x 0))
        = volume (raise ⁻¹' (⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ))) := by
          rw [volume_preimage_raise hUm, hUvol]
      _ ≤ volume ((⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)) ∪
            raise ⁻¹' (⋃ n ∈ Finset.range k,
              (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n)))) :=
          measure_mono (preimage_raise_subset hfin k)
      _ ≤ volume (⋃ n ∈ Finset.range k, orbitCell g x (n : ℤ)) +
            volume (raise ⁻¹' (⋃ n ∈ Finset.range k,
              (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n)))) :=
          measure_union_le _ _
      _ = k * volume (orbitCell g x 0) + 4 * volume (⋃ n ∈ Finset.range k,
            (g ^ (n : ℤ)) '' (farSet g x n ∪ farSet g x (k - 1 - n))) := by
          rw [hUvol, volume_preimage_raise hCm]
      _ ≤ k * volume (orbitCell g x 0) +
            4 * (2 * ∑ i ∈ Finset.range k, volume (farSet g x i)) := by
          gcongr
      _ = k * volume (orbitCell g x 0) + 8 * ∑ i ∈ Finset.range k, volume (farSet g x i) := by
          rw [← mul_assoc]
          norm_num
  have hvpos : 0 < (volume (orbitCell g x 0)).toReal := ENNReal.toReal_pos hVpos hV
  have hsumfin : ∀ k : ℕ, ∑ i ∈ Finset.range k, volume (farSet g x i) ≠ ⊤ :=
    fun k => ENNReal.sum_ne_top.2 fun i _ => hefin i
  have hreal : ∀ k : ℕ, 3 * (k * (volume (orbitCell g x 0)).toReal) ≤
      8 * ∑ i ∈ Finset.range k, (volume (farSet g x i)).toReal := by
    intro k
    have hkV : (k : ℝ≥0∞) * volume (orbitCell g x 0) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hV
    have h8 : 8 * ∑ i ∈ Finset.range k, volume (farSet g x i) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (hsumfin k)
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hkV, h8⟩) (hineq k)
    rw [ENNReal.toReal_add hkV h8, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sum fun i _ => hefin i, ENNReal.toReal_natCast] at h
    norm_num at h
    linarith
  have hu0 : Tendsto (fun i => (volume (farSet g x i)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_volume_farSet hfin hV)
    rw [ENNReal.toReal_zero] at h
    exact h
  have hev := (hu0.cesaro.eventually (gt_mem_nhds
    (show (0 : ℝ) < 3 * (volume (orbitCell g x 0)).toReal / 8 by positivity))).and
      (eventually_gt_atTop 0)
  obtain ⟨k, hk1, hk0⟩ := hev.exists
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have h5 : ∑ i ∈ Finset.range k, (volume (farSet g x i)).toReal <
      k * (3 * (volume (orbitCell g x 0)).toReal / 8) := by
    rwa [inv_mul_lt_iff₀ hkpos] at hk1
  have h6 := hreal k
  linarith

/-- If every ball of hyperbolic 3-space contains only finitely many points `gⁿ x` of the orbit of
`x` under the powers of an isometry `g`, counted by `n`, then there is a measurable set of
infinite hyperbolic volume that is disjoint from its images under the powers `gⁿ`, `n ≠ 0`. -/
theorem exists_measurableSet_disjoint_zpow_volume_eq_top
    (hfin : ∀ (p : UpperHalfSpace) (r : ℝ), {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧
      (∀ n : ℤ, n ≠ 0 → Disjoint ((g ^ n) '' F) F) ∧ volume F = ⊤ := by
  refine ⟨orbitCell g x 0, measurableSet_orbitCell g x 0, fun n hn => ?_,
    volume_orbitCell_zero hfin⟩
  rw [image_zpow_orbitCell, zero_add]
  exact disjoint_orbitCell g x hn

end Cells

/-- If an isometry `g` of hyperbolic 3-space has infinite order and every closed ball meets only
finitely many of its images under the powers of `g`, then every ball contains only finitely
many points `gⁿ x` of each orbit, counted by `n`. -/
theorem finite_setOf_dist_zpow_apply_le {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ n : ℤ, g ^ n = 1 → n = 0)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {h : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      h ∈ Subgroup.zpowers g ∧ (h '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (x p : UpperHalfSpace) (r : ℝ) : {n : ℤ | dist p ((g ^ n) x) ≤ r}.Finite := by
  have hinj : Function.Injective fun n : ℤ => g ^ n := by
    intro m n hmn
    have h1 : g ^ (m - n) = 1 := by
      rw [zpow_sub, show g ^ m = g ^ n from hmn, mul_inv_cancel]
    have := hg _ h1
    omega
  refine ((hpd x (r + dist p x)).preimage hinj.injOn).subset fun n hn => ?_
  have hn' : dist p ((g ^ n) x) ≤ r := hn
  have hr : 0 ≤ r + dist p x := by
    have := dist_nonneg (x := p) (y := (g ^ n) x)
    have := dist_nonneg (x := p) (y := x)
    linarith
  refine ⟨⟨n, rfl⟩, (g ^ n) x, ⟨x, mem_closedBall_self hr, rfl⟩, ?_⟩
  rw [mem_closedBall]
  have := dist_triangle ((g ^ n) x) p x
  rw [dist_comm ((g ^ n) x) p] at this
  linarith

end UpperHalfSpace

end Hyperbolic
