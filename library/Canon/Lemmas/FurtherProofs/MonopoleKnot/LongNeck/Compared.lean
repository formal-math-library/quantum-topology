/-
Nonlinear maps which are compared on a part of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.InverseFunction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Nonlinear maps compared on a part

On manifolds with longer and longer necks let nonlinear maps be given which on one half tend to a
fixed map near a zero.  On that half their derivatives tend to the derivative of the fixed map, also
at points which tend to zero.  If this is so on both halves and the derivatives there are
invertible, the maps have exactly one zero in a ball of a fixed radius, and the zeros tend to zero.

## Main definition

* `FurtherProofs.InstantonKnot.IsCompared`: nonlinear maps which tend to a fixed one on a part.

## Main results

* `FurtherProofs.InstantonKnot.IsCompared.eventually_norm_sub_le`: their derivatives there.
* `FurtherProofs.InstantonKnot.IsCompared.exists_zero`: their zeros.
-/

open Filter Topology Metric Set

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {A B : ι → Type*} [∀ i, NormedAddCommGroup (A i)]
  [∀ i, NormedSpace ℝ (A i)] [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
  {A' B' A'' B'' : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [NormedAddCommGroup B'']
  [NormedSpace ℝ B'']

/-- On a part the maps `S i` tend to the map `S'` near zero: the part of an element is given by
`ρ i`, that of a value by `k i`, and `t i` restricts the values of `S'`. -/
structure IsCompared (l : Filter ι) (k : ∀ i, B i →L[ℝ] B') (t : ι → B' →L[ℝ] B')
    (ρ : ∀ i, A i →L[ℝ] A') (S : ∀ i, A i → B i) (S' : A' → B') : Prop where
  exists_norm_le : ∃ C, ∀ᶠ i in l, (∀ w, ‖t i w‖ ≤ C * ‖w‖) ∧ ∀ v, ‖ρ i v‖ ≤ C * ‖v‖
  exists_norm_sub_le {ε : ℝ} : 0 < ε → ∀ᶠ i in l, ∃ e, ‖e‖ ≤ ε ∧ ‖k i (S i 0) - t i (S' e)‖ ≤ ε ∧
    ∀ y z, ‖k i (S i y - S i z) - t i (S' (e + ρ i y) - S' (e + ρ i z))‖ ≤ ε * ‖y - z‖

namespace IsCompared

variable {k : ∀ i, B i →L[ℝ] B'} {t : ι → B' →L[ℝ] B'} {ρ : ∀ i, A i →L[ℝ] A'} {S : ∀ i, A i → B i}
  {S' : A' → B'} {D' : A' →L[ℝ] B'} {ε : ℝ}

/-- On small balls the maps are close to the derivative of `S'`. -/
theorem exists_norm_apply_sub_le (h : IsCompared l k t ρ S S') (hS' : HasStrictFDerivAt S' D' 0)
    (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ i in l, ∀ y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ →
      ‖k i (S i y - S i z) - t i (D' (ρ i (y - z)))‖ ≤ ε * ‖y - z‖ := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  set c := max C 1
  have hc : 0 < c := lt_max_of_lt_right one_pos
  have hc' : 0 < ε / (2 * c ^ 2) := by positivity
  obtain ⟨U, hU, h1⟩ := hS'.approximates_deriv_on_nhds (c := .mk (ε / (2 * c ^ 2)) hc'.le)
    (.inr hc')
  obtain ⟨δ, hδ, h2⟩ := nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨δ / (2 * c), by positivity, ?_⟩
  filter_upwards [hC, h.exists_norm_sub_le (ε := min (δ / 2) (ε / 2)) (by positivity)] with
    i ⟨ht, hρ⟩ ⟨e, he, _, h3⟩ y z hy hz
  have hρ' (v : A i) : ‖ρ i v‖ ≤ c * ‖v‖ :=
    (hρ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  have h4 {y : A i} (hy : ‖y‖ ≤ δ / (2 * c)) : e + ρ i y ∈ U := h2 (by
    rw [mem_closedBall_zero_iff]
    have h5 : c * ‖y‖ ≤ δ / 2 := (mul_le_mul_of_nonneg_left hy hc.le).trans_eq (by field_simp)
    linarith [norm_add_le e (ρ i y), hρ' y, he.trans (min_le_left _ _)])
  have h5 := h1 _ (h4 hy) _ (h4 hz)
  rw [add_sub_add_left_eq_sub, ← map_sub] at h5
  have h6 : ‖t i (S' (e + ρ i y) - S' (e + ρ i z)) - t i (D' (ρ i (y - z)))‖ ≤
      ε / 2 * ‖y - z‖ := by
    rw [← map_sub]
    refine (ht _).trans ((mul_le_mul (le_max_left C 1) (h5.trans (mul_le_mul_of_nonneg_left
      (hρ' _) hc'.le)) (norm_nonneg _) hc.le).trans_eq ?_)
    show c * (ε / (2 * c ^ 2) * (c * ‖y - z‖)) = ε / 2 * ‖y - z‖
    field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ((h3 y z).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) h6).trans_eq (by ring))

/-- **The derivatives**, at points which tend to zero, tend to the derivative of `S'`. -/
theorem eventually_norm_sub_le (h : IsCompared l k t ρ S S') (hS' : HasStrictFDerivAt S' D' 0)
    {z : ∀ i, A i} (hz : Tendsto (fun i => ‖z i‖) l (𝓝 0)) {D : ∀ i, A i →L[ℝ] B i}
    (hS : ∀ᶠ i in l, HasFDerivAt (S i) (D i) (z i)) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ u, ‖k i (D i u) - t i (D' (ρ i u))‖ ≤ ε * ‖u‖ := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_norm_apply_sub_le hS' hε
  filter_upwards [h1, hS, hz.eventually_lt_const hδ] with i h2 h3 h5 y
  have h4 : HasFDerivAt (fun x => k i (S i x) - (t i ∘L D' ∘L ρ i) x)
      (k i ∘L D i - t i ∘L D' ∘L ρ i) (z i) :=
    ((k i).hasFDerivAt.comp _ h3).sub (t i ∘L D' ∘L ρ i).hasFDerivAt
  refine ContinuousLinearMap.le_of_opNorm_le _ (h4.le_of_lip' hε.le ?_) y
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const h5] with x hx
  refine (congrArg norm ?_).trans_le (h2 x (z i) hx.le h5.le)
  rw [map_sub, sub_sub_sub_comm]
  exact congrArg _ (map_sub (t i ∘L D' ∘L ρ i) x (z i)).symm

/-- The values at zero tend to zero. -/
theorem tendsto_norm_apply_zero (h : IsCompared l k t ρ S S') (hS' : ContinuousAt S' 0)
    (h0 : S' 0 = 0) : Tendsto (fun i => ‖k i (S i 0)‖) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  set c := max C 1
  have hc : 0 < c := lt_max_of_lt_right one_pos
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  have h1 : Tendsto (fun e => ‖S' e‖) (𝓝 0) (𝓝 0) := by
    simpa only [h0, norm_zero] using hS'.tendsto.norm
  obtain ⟨δ, hδ, h2⟩ := nhds_basis_closedBall.mem_iff.1
    (h1.eventually_lt_const (show 0 < ε / (2 * c) by positivity))
  filter_upwards [hC, h.exists_norm_sub_le (ε := min δ (ε / 3)) (by positivity)] with
    i ⟨ht, _⟩ ⟨e, he, h3, _⟩
  have h4 : ‖S' e‖ < ε / (2 * c) := h2 (mem_closedBall_zero_iff.2 (he.trans (min_le_left _ _)))
  have h5 : ‖t i (S' e)‖ ≤ ε / 2 := by
    refine (ht _).trans ((mul_le_mul (le_max_left C 1) h4.le (norm_nonneg _) hc.le).trans_eq ?_)
    show c * (ε / (2 * c)) = ε / 2
    field_simp
  rw [norm_norm]
  linarith [norm_le_norm_sub_add (k i (S i 0)) (t i (S' e)), h3.trans (min_le_right _ _)]

/-- Maps of pairs, with the factors exchanged. -/
theorem comp_swap {X Y : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] {ρ : ∀ i, X i × Y i →L[ℝ] A'}
    {S : ∀ i, X i × Y i → B i} (h : IsCompared l k t ρ S S') :
    IsCompared l (A := fun i => Y i × X i) k t
      (fun i => ρ i ∘L (ContinuousLinearEquiv.prodComm ℝ (Y i) (X i) : _ →L[ℝ] _))
      (fun i y => S i y.swap) S' where
  exists_norm_le := h.exists_norm_le.imp fun C hC => hC.mono fun _ hi =>
    ⟨hi.1, fun v => (hi.2 v.swap).trans_eq (congrArg (C * ·) (max_comm _ _))⟩
  exists_norm_sub_le hε := (h.exists_norm_sub_le hε).mono fun _ ⟨e, he, h0, h1⟩ =>
    ⟨e, he, h0, fun y z => (h1 y.swap z.swap).trans_eq (congrArg (_ * ·) (max_comm _ _))⟩

section Zero

variable {k'' : ∀ i, B i →L[ℝ] B''} {t'' : ι → B'' →L[ℝ] B''} {ρ'' : ∀ i, A i →L[ℝ] A''}
  {S'' : A'' → B''} {D'' : A'' →L[ℝ] B''} {C : ℝ}
  (h : IsCompared l k t ρ S S') (h'' : IsCompared l k'' t'' ρ'' S S'')
  (hk : ∀ᶠ i in l, ∀ y, ‖y‖ ≤ C * (‖k i y‖ + ‖k'' i y‖))
include h h'' hk

/-- On small balls the maps are close to their derivatives, uniformly. -/
private theorem exists_norm_sub_sub_le (hS' : HasStrictFDerivAt S' D' 0)
    (hS'' : HasStrictFDerivAt S'' D'' 0) {D : ∀ i, A i →L[ℝ] B i}
    (hS : ∀ᶠ i in l, HasFDerivAt (S i) (D i) 0) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ y ∈ closedBall 0 δ, ∀ z ∈ closedBall 0 δ,
      ‖S i y - S i z - D i (y - z)‖ ≤ ε * ‖y - z‖ := by
  set c := max C 1
  have hc : 0 < c := lt_max_of_lt_right one_pos
  have hε' : 0 < ε / (4 * c) := by positivity
  have hz : Tendsto (fun i => ‖(0 : A i)‖) l (𝓝 0) := by
    simpa only [norm_zero] using tendsto_const_nhds
  obtain ⟨δ, hδ, h1⟩ := h.exists_norm_apply_sub_le hS' hε'
  obtain ⟨δ'', hδ'', h2⟩ := h''.exists_norm_apply_sub_le hS'' hε'
  refine ⟨min δ δ'', lt_min hδ hδ'', ?_⟩
  filter_upwards [hk, h1, h2, h.eventually_norm_sub_le hS' hz hS hε',
    h''.eventually_norm_sub_le hS'' hz hS hε'] with i a0 a1 a2 a3 a4 y hy z hz
  rw [mem_closedBall_zero_iff] at hy hz
  have h3 := a1 y z (hy.trans (min_le_left _ _)) (hz.trans (min_le_left _ _))
  have h4 := a2 y z (hy.trans (min_le_right _ _)) (hz.trans (min_le_right _ _))
  have h5 := a3 (y - z)
  have h6 := a4 (y - z)
  rw [norm_sub_rev] at h5 h6
  have h7 := norm_sub_le_norm_sub_add_norm_sub (k i (S i y - S i z)) (t i (D' (ρ i (y - z))))
    (k i (D i (y - z)))
  have h8 := norm_sub_le_norm_sub_add_norm_sub (k'' i (S i y - S i z))
    (t'' i (D'' (ρ'' i (y - z)))) (k'' i (D i (y - z)))
  rw [← map_sub] at h7 h8
  have h9 : ‖k i (S i y - S i z - D i (y - z))‖ + ‖k'' i (S i y - S i z - D i (y - z))‖ ≤
      4 * (ε / (4 * c) * ‖y - z‖) := by linarith
  refine (a0 _).trans ((mul_le_mul (le_max_left C 1) h9 (by positivity) hc.le).trans_eq ?_)
  show c * (4 * (ε / (4 * c) * ‖y - z‖)) = ε * ‖y - z‖
  field_simp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : ∀ i, Pieces (A i) (B i) E F} {T : E →L[ℝ] F}

/-- **Zeros of the maps.**  They have exactly one zero in a ball of a fixed radius, the zeros tend
to zero, and there the derivatives are invertible. -/
theorem exists_zero [∀ i, CompleteSpace (A i)] [∀ i, CompleteSpace (B i)]
    (hS' : HasStrictFDerivAt S' D' 0) (hS'' : HasStrictFDerivAt S'' D'' 0) (h0' : S' 0 = 0)
    (h0'' : S'' 0 = 0) (hS : ∀ i, Differentiable ℝ (S i)) (hP : IsExhausting l P)
    (hD : ∀ z : ∀ i, A i, Tendsto (fun i => ‖z i‖) l (𝓝 0) →
      IsSplitting l P (fun i => fderiv ℝ (S i) (z i)) T) (hT : T.IsInvertible) :
    ∃ δ > 0, ∃ z : ∀ i, A i, Tendsto (fun i => ‖z i‖) l (𝓝 0) ∧ ∀ᶠ i in l, S i (z i) = 0 ∧
      (fderiv ℝ (S i) (z i)).IsInvertible ∧ ∀ y, ‖y‖ ≤ δ → S i y = 0 → y = z i := by
  have hD0 := hD (fun _ => 0) (by simpa only [norm_zero] using tendsto_const_nhds)
  obtain ⟨c, hc, δ, hδ, h1⟩ := hP.exists_inverse hD0 hT fun ε hε =>
    exists_norm_sub_sub_le h h'' hk hS' hS'' (.of_forall fun i => (hS i 0).hasFDerivAt) hε
  have h2 := ((h.tendsto_norm_apply_zero hS'.continuousAt h0').add
    (h''.tendsto_norm_apply_zero hS''.continuousAt h0'')).const_mul C
  rw [add_zero, mul_zero] at h2
  have h3 : ∀ η > 0, ∀ᶠ i in l, ∃ z, ‖z‖ ≤ η ∧ S i z = 0 := fun η hη => by
    have h3 : 0 < min η δ := lt_min hη hδ
    filter_upwards [h1, hk, h2.eventually_le_const (div_pos h3 hc)] with i hi h4 h5
    obtain ⟨z, hz, h6⟩ := hi.2 _ ⟨h3.le, min_le_right _ _⟩ (show 0 ∈ closedBall (S i 0) _ by
      rw [mem_closedBall, dist_zero_left]
      exact (h4 _).trans h5)
    exact ⟨z, (mem_closedBall_zero_iff.1 hz).trans (min_le_left _ _), h6⟩
  have h4 : ∀ᶠ i in l, ∀ y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ → S i y = 0 → S i z = 0 → y = z :=
    h1.mono fun i hi y z hy hz h2 h3 => by
      have h4 := hi.1 y (mem_closedBall_zero_iff.2 hy) z (mem_closedBall_zero_iff.2 hz)
      rw [h2, h3, sub_self, norm_zero, mul_zero] at h4
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  have h5 (i : ι) : ∃ z, (∃ w, ‖w‖ ≤ δ ∧ S i w = 0) → ‖z‖ ≤ δ ∧ S i z = 0 :=
    (em (∃ w, ‖w‖ ≤ δ ∧ S i w = 0)).elim (fun ⟨w, hw⟩ => ⟨w, fun _ => hw⟩)
      fun h0 => ⟨0, fun h1 => (h0 h1).elim⟩
  choose z hz using h5
  have h5 : ∀ᶠ i in l, ‖z i‖ ≤ δ ∧ S i (z i) = 0 := (h3 δ hδ).mono hz
  have h6 : Tendsto (fun i => ‖z i‖) l (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
    filter_upwards [h3 (min (ε / 2) δ) (by positivity), h4, h5] with i ⟨w, hw, hw0⟩ h6 h7
    rw [h6 _ w h7.1 (hw.trans (min_le_right _ _)) h7.2 hw0, norm_norm]
    linarith [hw.trans (min_le_left _ _)]
  refine ⟨δ, hδ, z, h6, ?_⟩
  filter_upwards [h4, h5, hP.eventually_isInvertible (hD z h6) hT] with i h7 h8 h9
  exact ⟨h8.2, h9, fun y hy h0 => h7 y _ hy h8.1 h0 h8.2⟩

end Zero

end IsCompared

end FurtherProofs.InstantonKnot
