/-
The graph of the blow-up of a truncated tetrahedron at its ideal edge points.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Blowing up a truncated tetrahedron at its ideal points

Let `V` be the pairings of the dual vertices of a truncated tetrahedron with small angles.  In the
coordinates dual to the faces it is the set of the `p` of the simplex with `V *ᵥ p ≥ 0`, without
the points where an edge of angle zero has shrunk to a point.  Adding to `2 • p` the point `δ` of
the simplex proportional to `pᵢ / (V *ᵥ p)ᵢ` blows these points up into segments: the result fills
the polytope of the `q` with `∑ qᵢ = 3`, `q ≥ 0` and `(V *ᵥ q)ᵢ ≥ Vᵢᵢ`, and is injective.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.injOn_blowUp`: injectivity, by monotonicity.
* `UpperHalfSpace.TruncatedTetrahedron.image_blowUp`: the image.
-/

noncomputable section

open Finset Matrix Set Topology

namespace UpperHalfSpace.TruncatedTetrahedron

/-- Pairings of dual vertices close to those of the regular ideal octahedron, with every edge
meeting the closure of hyperbolic space. -/
structure IsNearRegular (V : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  symm : V.IsSymm
  near : ∀ i j, |V i j - if i = j then -(1 / 4) else 1 / 4| ≤ 1 / 100
  edge : ∀ i j, i ≠ j → V i i * V j j ≤ V i j ^ 2

/-- The truncated tetrahedron in the simplex of coordinates dual to the faces. -/
def dualPolytope (V : Matrix (Fin 4) (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  {p | p ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, 0 ≤ (V *ᵥ p) i}

/-- The graph of `p ↦ δ ∝ p / (V *ᵥ p)`, closed up over the ideal points. -/
def blowUpGraph (V : Matrix (Fin 4) (Fin 4) ℝ) : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {z | z.1 ∈ dualPolytope V ∧ z.2 ∈ stdSimplex ℝ (Fin 4) ∧
    ∀ i j, z.2 i * (V *ᵥ z.1) i * z.1 j = z.2 j * (V *ᵥ z.1) j * z.1 i}

/-- The blow-up `(p, δ) ↦ 2 p + δ`. -/
def blowUp (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Fin 4 → ℝ := fun i => 2 * z.1 i + z.2 i

/-- The affine function that cuts the corner `i` of the blown-up tetrahedron. -/
def cornerForm (V : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  (V *ᵥ q) i - V i i * ((∑ j, q j) / 3)

/-- The blown-up tetrahedron. -/
def blownUpPolytope (V : Matrix (Fin 4) (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 3 ∧ ∀ i, 0 ≤ cornerForm V i q}

variable {V : Matrix (Fin 4) (Fin 4) ℝ}

namespace IsNearRegular

variable (h : IsNearRegular V)
include h

/-- The diagonal entries. -/
theorem diag (i : Fin 4) : -(26 / 100) ≤ V i i ∧ V i i ≤ -(24 / 100) := by
  have := abs_le.1 (h.near i i)
  rw [if_pos rfl] at this
  constructor <;> linarith [this.1, this.2]

/-- The entries off the diagonal. -/
theorem off {i j : Fin 4} (hij : i ≠ j) : 24 / 100 ≤ V i j ∧ V i j ≤ 26 / 100 := by
  have := abs_le.1 (h.near i j)
  rw [if_neg hij] at this
  constructor <;> linarith [this.1, this.2]

/-- The truncation `i` is off the face `i`. -/
theorem mulVec_pos_of_eq_zero {p : Fin 4 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 4)) {i : Fin 4}
    (hi : p i = 0) : 0 < (V *ᵥ p) i := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 24 / 100 * p j ≤ V i j * p j := fun j _ => by
    rcases eq_or_ne i j with rfl | hj
    · simp [hi]
    · exact mul_le_mul_of_nonneg_right (h.off hj).1 (hp.1 j)
  have := Finset.sum_le_sum hle
  rw [← mul_sum, hp.2] at this
  rw [mulVec, dotProduct]
  linarith

/-- Two truncations meet only in the ideal point of an edge of angle zero. -/
theorem of_mulVec_eq_zero_pair {p : Fin 4 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 4)) {i j : Fin 4}
    (hij : i ≠ j) (hi : (V *ᵥ p) i = 0) (hj : (V *ᵥ p) j = 0) :
    (∀ k, k ≠ i → k ≠ j → p k = 0) ∧ V i i * V j j = V i j ^ 2 := by
  have hsum : ∑ k, (V i j * V i k - V i i * V j k) * p k = 0 := by
    simp only [mulVec, dotProduct] at hi hj
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hi, hj, mul_zero, sub_zero]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ (V i j * V i k - V i i * V j k) * p k := by
    intro k _
    refine mul_nonneg ?_ (hp.1 k)
    rcases eq_or_ne k i with rfl | hki
    · rw [h.symm.apply k j]; linarith
    rcases eq_or_ne k j with rfl | hkj
    · linarith [h.edge i k hij, sq (V i k)]
    · have := mul_nonneg (le_trans (by norm_num) (h.off hij).1)
        (le_trans (by norm_num : (0 : ℝ) ≤ 24 / 100) (h.off (Ne.symm hki)).1)
      have := mul_nonpos_of_nonpos_of_nonneg ((h.diag i).2.trans (by norm_num))
        (le_trans (by norm_num : (0 : ℝ) ≤ 24 / 100) (h.off (Ne.symm hkj)).1)
      linarith
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 hsum
  have hk : ∀ k, k ≠ i → k ≠ j → p k = 0 := by
    intro k hki hkj
    refine (mul_eq_zero.1 (hz k (Finset.mem_univ k))).resolve_left ?_
    have := mul_pos (lt_of_lt_of_le (by norm_num) (h.off hij).1)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 24 / 100) (h.off (Ne.symm hki)).1)
    have := mul_nonpos_of_nonpos_of_nonneg ((h.diag i).2.trans (by norm_num))
      (le_trans (by norm_num : (0 : ℝ) ≤ 24 / 100) (h.off (Ne.symm hkj)).1)
    linarith
  refine ⟨hk, ?_⟩
  rcases mul_eq_zero.1 (hz j (Finset.mem_univ j)) with h1 | h1
  · linarith [sq (V i j)]
  · exfalso
    have hpi : p i = 1 := by
      rw [← hp.2]
      exact (sum_eq_single i (fun k _ hki => by
        rcases eq_or_ne k j with rfl | hkj
        · exact h1
        · exact hk k hki hkj) (fun hn => absurd (Finset.mem_univ i) hn)).symm
    have : (V *ᵥ p) i = V i i := by
      rw [mulVec, dotProduct]
      rw [sum_eq_single i (fun k _ hki => by
        rcases eq_or_ne k j with rfl | hkj
        · simp [h1]
        · simp [hk k hki hkj]) (fun hn => absurd (Finset.mem_univ i) hn), hpi, mul_one]
    linarith [(h.diag i).2]

end IsNearRegular

/-- The common factor of a point of the graph. -/
theorem mul_mulVec_of_mem_blowUpGraph {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hz : z ∈ blowUpGraph V)
    (i : Fin 4) : z.2 i * (V *ᵥ z.1) i = (z.2 ⬝ᵥ (V *ᵥ z.1)) * z.1 i := by
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hz.2.2 i j
  rw [← mul_sum, hz.1.1.2, mul_one, ← sum_mul] at this
  exact this

/-- **The blow-up is injective.**  If `2 p + δ = 2 p' + δ'` and the common factor of `(p', δ')` is
at most that of `(p, δ)`, then where `p'` is below `p` the pairings with the truncations are too,
and the sum over these indices shows that `p' = p`. -/
theorem injOn_blowUp (h : IsNearRegular V) : InjOn blowUp (blowUpGraph V) := by
  suffices key : ∀ z ∈ blowUpGraph V, ∀ z' ∈ blowUpGraph V, blowUp z = blowUp z' →
      z'.2 ⬝ᵥ (V *ᵥ z'.1) ≤ z.2 ⬝ᵥ (V *ᵥ z.1) → z.1 = z'.1 by
    intro z hz z' hz' e
    have h1 : z.1 = z'.1 := by
      rcases le_total (z'.2 ⬝ᵥ (V *ᵥ z'.1)) (z.2 ⬝ᵥ (V *ᵥ z.1)) with hle | hle
      · exact key z hz z' hz' e hle
      · exact (key z' hz' z hz e.symm hle).symm
    refine Prod.ext h1 (funext fun i => ?_)
    have := congrFun e i
    simp only [blowUp, h1] at this
    linarith
  intro z hz z' hz' e hlam
  set d := z'.1 - z.1 with hd
  have hδ : ∀ i, z'.2 i - z.2 i = -2 * d i := fun i => by
    have := congrFun e i
    simp only [blowUp] at this
    simp only [hd, Pi.sub_apply]
    linarith
  set S := Finset.univ.filter fun i => d i < 0 with hS
  have hle : ∀ i ∈ S, (V *ᵥ d) i ≤ 0 := by
    intro i hi
    have hdi : d i < 0 := (mem_filter.1 hi).2
    have h1 : z.2 i < z'.2 i := by linarith [hδ i]
    have h2 : z'.2 i * (V *ᵥ z'.1) i ≤ z.2 i * (V *ᵥ z.1) i := by
      rw [mul_mulVec_of_mem_blowUpGraph hz, mul_mulVec_of_mem_blowUpGraph hz']
      have hdz : z'.1 i ≤ z.1 i := by
        simp only [hd, Pi.sub_apply] at hdi
        linarith
      have hnn : 0 ≤ z.2 ⬝ᵥ (V *ᵥ z.1) :=
        sum_nonneg fun j _ => mul_nonneg (hz.2.1.1 j) (hz.1.2 j)
      exact mul_le_mul hlam hdz (hz'.1.1.1 i) hnn
    have h3 : z.2 i * (V *ᵥ z.1) i ≤ z'.2 i * (V *ᵥ z.1) i :=
      mul_le_mul_of_nonneg_right h1.le (hz.1.2 i)
    have h4 : (V *ᵥ z'.1) i ≤ (V *ᵥ z.1) i :=
      le_of_mul_le_mul_left (h2.trans h3) (lt_of_le_of_lt (hz.2.1.1 i) h1)
    simp only [hd, mulVec_sub, Pi.sub_apply]
    linarith
  have hd0 : ∑ j, d j = 0 := by simp [hd, sum_sub_distrib, hz.1.1.2, hz'.1.1.2]
  have habs : ∑ j, |d j| = -(2 * ∑ j ∈ S, d j) := by
    rw [← sum_filter_add_sum_filter_not Finset.univ (fun i => d i < 0)] at hd0 ⊢
    rw [sum_congr rfl fun j hj => abs_of_neg (mem_filter.1 hj).2,
      sum_congr rfl fun j hj => abs_of_nonneg (not_lt.1 (mem_filter.1 hj).2), sum_neg_distrib]
    rw [hS]
    linarith
  have hVd : ∀ i ∈ S, -(1 / 2) * d i - 1 / 100 * ∑ j, |d j| ≤ (V *ᵥ d) i := by
    intro i _
    have : ∀ j, (if i = j then -(1 / 4) else 1 / 4) * d j - 1 / 100 * |d j| ≤ V i j * d j := by
      intro j
      have h1 := abs_mul (V i j - if i = j then -(1 / 4) else 1 / 4) (d j)
      have h2 := mul_le_mul_of_nonneg_right (h.near i j) (abs_nonneg (d j))
      have h3 := neg_abs_le ((V i j - if i = j then -(1 / 4) else 1 / 4) * d j)
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => this j
    rw [sum_sub_distrib, ← mul_sum] at hsum
    have hreg : ∑ j, (if i = j then -(1 / 4) else 1 / 4) * d j = -(1 / 2) * d i := by
      have : ∀ j, (if i = j then -(1 / 4) else 1 / 4) * d j =
          1 / 4 * d j - (if i = j then 1 / 2 * d j else 0) := fun j => by split_ifs <;> ring
      rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← mul_sum, hd0, sum_ite_eq]
      simp
    rw [hreg] at hsum
    exact hsum
  have hcard : (S.card : ℝ) ≤ 4 := by
    exact_mod_cast (card_le_univ S).trans (by simp)
  have hs := Finset.sum_le_sum fun i hi => (hVd i hi).trans (hle i hi)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_const_zero, habs] at hs
  have hneg : ∑ i ∈ S, d i ≤ 0 := sum_nonpos fun i hi => (mem_filter.1 hi).2.le
  have hSd : ∑ i ∈ S, d i = 0 := by nlinarith
  rw [hSd, mul_zero, neg_zero] at habs
  refine funext fun j => ?_
  have := abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg (d k)).1 habs j (Finset.mem_univ j))
  simp only [hd, Pi.sub_apply] at this
  linarith

/-- The corner form of a blown-up point. -/
theorem cornerForm_blowUp {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hp : ∑ j, z.1 j = 1)
    (hδ : ∑ j, z.2 j = 1) (i : Fin 4) :
    cornerForm V i (blowUp z) = 2 * (V *ᵥ z.1) i + ∑ j, (V i j - V i i) * z.2 j := by
  simp only [cornerForm, blowUp, mulVec, dotProduct, mul_add, sum_add_distrib, sub_mul,
    sum_sub_distrib, ← mul_sum, hp, hδ, mul_one]
  simp only [mul_left_comm (V i _) 2, ← mul_sum]
  ring

/-- The blow-up lands in the blown-up tetrahedron. -/
theorem mapsTo_blowUp (h : IsNearRegular V) :
    MapsTo blowUp (blowUpGraph V) (blownUpPolytope V) := by
  intro z hz
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · simp only [blowUp]
    linarith [hz.1.1.1 i, hz.2.1.1 i]
  · simp only [blowUp, sum_add_distrib, ← mul_sum, hz.1.1.2, hz.2.1.2]
    norm_num
  · rw [cornerForm_blowUp hz.1.1.2 hz.2.1.2]
    refine add_nonneg (mul_nonneg zero_le_two (hz.1.2 i)) (sum_nonneg fun j _ => ?_)
    refine mul_nonneg ?_ (hz.2.1.1 j)
    rcases eq_or_ne i j with rfl | hij
    · simp
    · linarith [(h.off hij).1, (h.diag i).2]

/-- A vanishing coordinate is kept. -/
theorem blowUp_apply_eq_zero_iff (h : IsNearRegular V) {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hz : z ∈ blowUpGraph V) (i : Fin 4) : blowUp z i = 0 ↔ z.1 i = 0 := by
  have h1 := hz.1.1.1 i
  have h2 := hz.2.1.1 i
  simp only [blowUp]
  refine ⟨fun e => by linarith, fun e => ?_⟩
  have h3 := mul_mulVec_of_mem_blowUpGraph hz i
  rw [e, mul_zero] at h3
  have := (mul_eq_zero.1 h3).resolve_right (h.mulVec_pos_of_eq_zero hz.1.1 e).ne'
  rw [e, this]
  ring

/-- At the truncation `i`, away from the ideal points, `δ` is the vertex `i`. -/
theorem eq_single_of_mulVec_eq_zero (h : IsNearRegular V) {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hz : z ∈ blowUpGraph V) {i : Fin 4} (hi : (V *ᵥ z.1) i = 0)
    (hone : ∀ j, j ≠ i → (V *ᵥ z.1) j ≠ 0) : z.2 = Pi.single i 1 := by
  have hpi : z.1 i ≠ 0 := fun e => (h.mulVec_pos_of_eq_zero hz.1.1 e).ne' hi
  have hzero : ∀ j, j ≠ i → z.2 j = 0 := fun j hj => by
    have := hz.2.2 j i
    rw [hi, mul_zero, zero_mul] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_right (hone j hj)
    · exact absurd h1 hpi
  refine funext fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, ← hz.2.1.2]
    exact (sum_eq_single j (fun k _ hk => hzero k hk) fun hn => absurd (Finset.mem_univ j) hn).symm
  · rw [Pi.single_eq_of_ne hj, hzero j hj]

/-- The graph is compact. -/
theorem isCompact_blowUpGraph : IsCompact (blowUpGraph V) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_stdSimplex ℝ (Fin 4)).prod (isCompact_stdSimplex ℝ (Fin 4))) ?_
    fun z hz => ⟨hz.1.1, hz.2.1⟩
  have hc : ∀ i, Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (V *ᵥ z.1) i := fun i => by
    simp only [mulVec, dotProduct]; fun_prop
  have h1 := (isClosed_stdSimplex (𝕜 := ℝ) (Fin 4)).preimage
    (continuous_fst (X := Fin 4 → ℝ) (Y := Fin 4 → ℝ))
  have h2 := (isClosed_stdSimplex (𝕜 := ℝ) (Fin 4)).preimage
    (continuous_snd (X := Fin 4 → ℝ) (Y := Fin 4 → ℝ))
  have e : blowUpGraph V = (Prod.fst ⁻¹' stdSimplex ℝ (Fin 4) ∩ ⋂ i, {z | 0 ≤ (V *ᵥ z.1) i}) ∩
      (Prod.snd ⁻¹' stdSimplex ℝ (Fin 4) ∩
        ⋂ i, ⋂ j, {z | z.2 i * (V *ᵥ z.1) i * z.1 j = z.2 j * (V *ᵥ z.1) j * z.1 i}) := by
    ext z
    simp [blowUpGraph, dualPolytope]
  rw [e]
  refine (h1.inter (isClosed_iInter fun i => isClosed_le continuous_const (hc i))).inter
    (h2.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_))
  exact isClosed_eq (((continuous_apply i).comp continuous_snd).mul (hc i) |>.mul
    ((continuous_apply j).comp continuous_fst))
    (((continuous_apply j).comp continuous_snd).mul (hc j) |>.mul
    ((continuous_apply i).comp continuous_fst))

/-- The homogeneous blow-up on the open cone of interior points. -/
def coneBlowUp (V : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => 2 * x i + (∑ j, x j) / (∑ j, x j / (V *ᵥ x) j) * (x i / (V *ᵥ x) i)

/-- A point with positive coordinates and pairings, normalised, gives a point of the graph. -/
theorem coneBlowUp_spec {x : Fin 4 → ℝ} (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < (V *ᵥ x) i) :
    ((∑ j, x j)⁻¹ • x, (∑ j, x j / (V *ᵥ x) j)⁻¹ • fun i => x i / (V *ᵥ x) i) ∈ blowUpGraph V ∧
      coneBlowUp V x = (∑ j, x j) • blowUp ((∑ j, x j)⁻¹ • x,
        (∑ j, x j / (V *ᵥ x) j)⁻¹ • fun i => x i / (V *ᵥ x) i) := by
  have hs : 0 < ∑ j, x j := sum_pos (fun j _ => hx j) univ_nonempty
  have hZ : 0 < ∑ j, x j / (V *ᵥ x) j :=
    sum_pos (fun j _ => div_pos (hx j) (hw j)) univ_nonempty
  refine ⟨⟨⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ⟨fun i => ?_, ?_⟩, fun i j => ?_⟩, ?_⟩
  · exact mul_nonneg (inv_nonneg.2 hs.le) (hx i).le
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hs.ne']
  · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs.le) (hw i).le
  · exact mul_nonneg (inv_nonneg.2 hZ.le) (div_nonneg (hx i).le (hw i).le)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hZ.ne']
  · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have := hw i; have := hw j
    field_simp
  · ext i
    simp only [coneBlowUp, blowUp, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- **The blow-up fills the blown-up tetrahedron.**  Its interior is a connected open set in which
the image is open, by invariance of domain, and closed, the graph being compact. -/
theorem image_blowUp (h : IsNearRegular V) : blowUp '' blowUpGraph V = blownUpPolytope V := by
  refine subset_antisymm (image_subset_iff.2 (mapsTo_blowUp h)) ?_
  have hG : IsClosed (blowUp '' blowUpGraph V) :=
    (isCompact_blowUpGraph.image (by unfold blowUp; fun_prop)).isClosed
  set K : Set (Fin 4 → ℝ) := {q | (∀ i, 0 < q i) ∧ ∀ i, 0 < cornerForm V i q} with hK
  set U : Set (Fin 4 → ℝ) := {x | (∀ i, 0 < x i) ∧ ∀ i, 0 < (V *ᵥ x) i} with hU
  have hcf : ∀ i, Continuous (cornerForm V i) := fun i => by
    unfold cornerForm mulVec dotProduct; fun_prop
  have hVc : ∀ i, Continuous fun x : Fin 4 → ℝ => (V *ᵥ x) i := fun i => by
    simp only [mulVec, dotProduct]; fun_prop
  have hUo : IsOpen U := by
    simp only [hU, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hVc i))
  have hcont : ContinuousOn (coneBlowUp V) U := by
    unfold coneBlowUp
    have hd : ∀ j, ContinuousOn (fun x : Fin 4 → ℝ => x j / (V *ᵥ x) j) U := fun j =>
      (continuous_apply j).continuousOn.div (hVc j).continuousOn fun x hx => (hx.2 j).ne'
    refine continuousOn_pi.2 fun i => (Continuous.continuousOn (by fun_prop)).add
      (ContinuousOn.mul (.div (Continuous.continuousOn (by fun_prop)) ?_ fun x hx => ?_) (hd i))
    · exact continuousOn_finsetSum _ fun j _ => hd j
    · exact (sum_pos (fun j _ => div_pos (hx.1 j) (hx.2 j)) univ_nonempty).ne'
  have hsum : ∀ x ∈ U, ∑ i, coneBlowUp V x i = 3 * ∑ i, x i := fun x hx => by
    obtain ⟨hg, he⟩ := coneBlowUp_spec hx.1 hx.2
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, (mapsTo_blowUp h hg).2.1]
    ring
  have hinj : InjOn (coneBlowUp V) U := by
    intro x hx y hy e
    have hs : ∑ i, x i = ∑ i, y i := by
      have := hsum x hx; rw [e, hsum y hy] at this; linarith
    have hs0 : 0 < ∑ i, x i := sum_pos (fun j _ => hx.1 j) univ_nonempty
    obtain ⟨hgx, hex⟩ := coneBlowUp_spec hx.1 hx.2
    obtain ⟨hgy, hey⟩ := coneBlowUp_spec hy.1 hy.2
    rw [hex, hey, ← hs] at e
    have := congrArg Prod.fst (injOn_blowUp h hgx (hs ▸ hgy) (smul_right_injective _ hs0.ne' e))
    exact smul_right_injective _ (inv_ne_zero hs0.ne') this
  have hopen : IsOpen (coneBlowUp V '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hUo hcont hinj
  have hreg : ∀ i, 1 / 4 ≤ ∑ j, V i j := fun i => by
    have : ∀ j, (if i = j then -(1 / 4) else 1 / 4 : ℝ) - 1 / 100 ≤ V i j := fun j => by
      linarith [(abs_le.1 (h.near i j)).1]
    refine le_trans ?_ (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => this j)
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  have hnorm : ∀ (s : ℝ) (q : Fin 4 → ℝ) i, cornerForm V i (s • q) = s * cornerForm V i q := by
    intro s q i
    simp only [cornerForm, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring
  have hmem : coneBlowUp V '' U ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hg, he⟩ := coneBlowUp_spec hx.1 hx.2
    have hs0 : 0 < ∑ i, x i := sum_pos (fun j _ => hx.1 j) univ_nonempty
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [coneBlowUp]
      exact add_pos (by linarith [hx.1 i]) (mul_pos (div_pos hs0 (sum_pos
        (fun j _ => div_pos (hx.1 j) (hx.2 j)) univ_nonempty)) (div_pos (hx.1 i) (hx.2 i)))
    · rw [he, hnorm, cornerForm_blowUp hg.1.1.2 hg.2.1.2]
      refine mul_pos hs0 (add_pos_of_pos_of_nonneg ?_ (sum_nonneg fun j _ => ?_))
      · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_pos two_pos (mul_pos (inv_pos.2 hs0) (hx.2 i))
      · refine mul_nonneg ?_ (hg.2.1.1 j)
        rcases eq_or_ne i j with rfl | hij
        · simp
        · linarith [(h.off hij).1, (h.diag i).2]
  have hclosed : closure (coneBlowUp V '' U) ∩ K ⊆ coneBlowUp V '' U := by
    rintro q ⟨hq, hqK⟩
    have hs0 : 0 < ∑ i, q i := sum_pos (fun j _ => hqK.1 j) univ_nonempty
    have hsub : coneBlowUp V '' U ⊆
        {q | 0 < ∑ i, q i → (3 / ∑ i, q i) • q ∈ blowUp '' blowUpGraph V} := by
      rintro _ ⟨x, hx, rfl⟩ _
      obtain ⟨hg, he⟩ := coneBlowUp_spec hx.1 hx.2
      refine ⟨_, hg, ?_⟩
      have hx0 : 0 < ∑ i, x i := sum_pos (fun j _ => hx.1 j) univ_nonempty
      rw [hsum x hx, he, smul_smul]
      rw [show 3 / (3 * ∑ i, x i) * ∑ i, x i = 1 by field_simp, one_smul]
    obtain ⟨z, hz, hze⟩ : (3 / ∑ i, q i) • q ∈ blowUp '' blowUpGraph V := by
      have hc : ContinuousAt (fun q : Fin 4 → ℝ => (3 / ∑ i, q i) • q) q :=
        (continuousAt_const.div (Continuous.continuousAt (by fun_prop)) hs0.ne').smul continuousAt_id
      have hev : ∀ᶠ y in 𝓝 q, 0 < ∑ i, y i :=
        (Continuous.continuousAt (by fun_prop)).eventually (lt_mem_nhds hs0)
      refine hG.closure_subset (mem_closure_iff_nhds.2 fun W hW => ?_)
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff_nhds.1 hq _ (Filter.inter_mem (hc hW) hev)
      exact ⟨_, hy1, hsub hy3 hy2⟩
    have hzp : ∀ i, 0 < z.1 i := fun i => by
      refine (hz.1.1.1 i).lt_of_ne fun e => ?_
      have := congrFun hze i
      rw [(blowUp_apply_eq_zero_iff h hz i).2 e.symm] at this
      exact (mul_pos (div_pos three_pos hs0) (hqK.1 i)).ne this
    have hzw : ∀ i, 0 < (V *ᵥ z.1) i := fun i => by
      refine (hz.1.2 i).lt_of_ne fun e => ?_
      by_cases hone : ∀ j, j ≠ i → (V *ᵥ z.1) j ≠ 0
      · have hδ := eq_single_of_mulVec_eq_zero h hz e.symm hone
        have hcorner : cornerForm V i (blowUp z) = 0 := by
          rw [cornerForm_blowUp hz.1.1.2 hz.2.1.2, ← e, hδ]
          simp [Pi.single_apply]
        rw [hze, hnorm] at hcorner
        exact (mul_pos (div_pos three_pos hs0) (hqK.2 i)).ne' hcorner
      · simp only [not_forall, not_not] at hone
        obtain ⟨j, hji, hj⟩ := hone
        obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
          clear e hji hj
          revert i j
          decide
        exact (hzp k).ne' ((h.of_mulVec_eq_zero_pair hz.1.1 hji.symm e.symm hj).1 k hki hkj)
    refine ⟨((∑ i, q i) / 3) • z.1, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · exact mul_pos (by positivity) (hzp i)
    · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (by positivity) (hzw i)
    · have hx1 : ∀ i, 0 < (((∑ i, q i) / 3) • z.1) i := fun i => mul_pos (by positivity) (hzp i)
      have hw1 : ∀ i, 0 < (V *ᵥ (((∑ i, q i) / 3) • z.1)) i := fun i => by
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_pos (by positivity) (hzw i)
      obtain ⟨hg, he⟩ := coneBlowUp_spec hx1 hw1
      rw [he]
      have hsz : ∑ i, (((∑ i, q i) / 3) • z.1) i = (∑ i, q i) / 3 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hz.1.1.2, mul_one]
      have : blowUp ((∑ j, (((∑ i, q i) / 3) • z.1) j)⁻¹ • ((∑ i, q i) / 3) • z.1,
          (∑ j, (((∑ i, q i) / 3) • z.1) j / (V *ᵥ (((∑ i, q i) / 3) • z.1)) j)⁻¹ •
            fun i => (((∑ i, q i) / 3) • z.1) i / (V *ᵥ (((∑ i, q i) / 3) • z.1)) i) = blowUp z := by
        refine congrArg blowUp (Prod.ext ?_ (funext fun i => ?_))
        · rw [hsz, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        · have hm := mul_mulVec_of_mem_blowUpGraph hz
          have hl : 0 < z.2 ⬝ᵥ (V *ᵥ z.1) := by
            refine (sum_nonneg fun j _ => mul_nonneg (hz.2.1.1 j) (hz.1.2 j)).lt_of_ne fun e => ?_
            have h0 : ∀ j, z.2 j = 0 := fun j => by
              have := hm j
              rw [dotProduct, ← e, zero_mul] at this
              exact (mul_eq_zero.1 this).resolve_right (hzw j).ne'
            simpa [h0] using hz.2.1.2
          have hcancel : ∀ j, (((∑ i, q i) / 3) • z.1) j / (V *ᵥ (((∑ i, q i) / 3) • z.1)) j =
              z.2 j / (z.2 ⬝ᵥ (V *ᵥ z.1)) := fun j => by
            have := hzw j
            simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
            rw [mul_div_mul_left _ _ (by positivity), div_eq_div_iff this.ne' hl.ne']
            linarith [hm j]
          change (∑ j, (((∑ i, q i) / 3) • z.1) j / (V *ᵥ (((∑ i, q i) / 3) • z.1)) j)⁻¹ *
            ((((∑ i, q i) / 3) • z.1) i / (V *ᵥ (((∑ i, q i) / 3) • z.1)) i) = z.2 i
          rw [hcancel i, Finset.sum_congr rfl fun j _ => hcancel j, ← sum_div, hz.2.1.2]
          field_simp
      rw [this, hze, hsz, smul_smul, show (∑ i, q i) / 3 * (3 / ∑ i, q i) = 1 by field_simp,
        one_smul]
  have hKconn : IsPreconnected K := by
    refine Convex.isPreconnected fun a ha b hb s t hs ht hst => ?_
    have key : ∀ (f : (Fin 4 → ℝ) → ℝ), (∀ c q, f (c • q) = c * f q) →
        (∀ x y, f (x + y) = f x + f y) → 0 < f a → 0 < f b → 0 < f (s • a + t • b) := by
      intro f hf hadd fa fb
      rw [hadd, hf, hf]
      rcases hs.lt_or_eq with h' | h'
      · exact add_pos_of_pos_of_nonneg (mul_pos h' fa) (mul_nonneg ht fb.le)
      · rw [← h'] at hst ⊢
        rw [show t = 1 by linarith]
        simpa using fb
    refine ⟨fun i => key (fun q => q i) (fun _ _ => rfl) (fun _ _ => rfl) (ha.1 i) (hb.1 i),
      fun i => key _ (fun c q => hnorm c q i) (fun x y => ?_) (ha.2 i) (hb.2 i)⟩
    simp only [cornerForm, mulVec_add, Pi.add_apply, sum_add_distrib]
    ring
  have hone : ∀ i, (0 : ℝ) < ((1 : Fin 4 → ℝ)) i := fun i => one_pos
  have hVone : ∀ i, 0 < (V *ᵥ (1 : Fin 4 → ℝ)) i := fun i => by
    have := hreg i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    linarith
  have hKsub : K ⊆ coneBlowUp V '' U := by
    refine hKconn.subset_of_closure_inter_subset hopen ?_ hclosed
    exact ⟨_, hmem ⟨1, ⟨hone, hVone⟩, rfl⟩, ⟨1, ⟨hone, hVone⟩, rfl⟩⟩
  intro q hq
  have hq0 : ∀ i, 0 < cornerForm V i (fun _ => (3 / 4 : ℝ)) := fun i => by
    have := hreg i
    have := (h.diag i).2
    simp only [cornerForm, mulVec, dotProduct, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linarith
  have hin : ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) • q + t • (fun _ => (3 / 4 : ℝ)) ∈
      blowUp '' blowUpGraph V := by
    intro t ⟨ht0, ht1⟩
    have hmemK : (1 - t) • q + t • (fun _ => (3 / 4 : ℝ)) ∈ K := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := mul_nonneg (sub_nonneg.2 ht1) (hq.1 i)
        linarith
      · have hadd : ∀ x y, cornerForm V i (x + y) = cornerForm V i x + cornerForm V i y :=
          fun x y => by
            simp only [cornerForm, mulVec_add, Pi.add_apply, sum_add_distrib]; ring
        rw [hadd, hnorm, hnorm]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht1) (hq.2.2 i))
          (mul_pos ht0 (hq0 i))
    obtain ⟨x, hx, hxe⟩ := hKsub hmemK
    obtain ⟨hg, he⟩ := coneBlowUp_spec hx.1 hx.2
    refine ⟨_, hg, ?_⟩
    have hsx : ∑ i, x i = 1 := by
      have h1 := hsum x hx
      rw [hxe] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hq.2.1,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      push_cast at h1
      linarith
    rw [he, hsx, one_smul] at hxe
    rw [hsx]
    exact hxe
  have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) • q + t • (fun _ => (3 / 4 : ℝ)))
      (𝓝[>] 0) (𝓝 q) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      (1 - t) • q + t • (fun _ : Fin 4 => (3 / 4 : ℝ))).tendsto' 0 q (by simp)).mono_left
      nhdsWithin_le_nhds
  exact hG.mem_of_tendsto hlim (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) hin)

end UpperHalfSpace.TruncatedTetrahedron
