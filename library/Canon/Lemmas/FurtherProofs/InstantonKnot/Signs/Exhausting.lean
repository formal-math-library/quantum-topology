/-
The relative sign of operators that split in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Glued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StrongLimit

/-!
# Operators that split in the limit

A manifold with a long neck is cut in the middle of the neck.  As the neck grows, or as the place of
the cut moves away, the errors tend to zero, and every limit of operators of finite rank on the
pieces lives far from the cut.  So in the end an operator is invertible if those on the pieces are,
and relative signs are those on the pieces.

## Main definitions

* `FurtherProofs.InstantonKnot.IsExhausting`: the places of the cuts move away.
* `FurtherProofs.InstantonKnot.IsSplitting`: the errors tend to zero.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.eventually_isInvertible`: the operators are invertible
  in the end.
* `FurtherProofs.InstantonKnot.IsExhausting.eventually_relSign_eq`: their relative signs.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E' F' U W : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {P : ∀ i, Pieces (E i) (F i) E' F'} {T T' : ∀ i, E i →L[ℝ] F i} {S S' : E' →L[ℝ] F'} {ε : ℝ}

/-- **The places of the cuts move away**: the cutting and glueing maps stay bounded, and to glue
and cut tends to the identity at every element of `F'` and on every linear form on `E'`. -/
structure IsExhausting (l : Filter ι) (P : ∀ i, Pieces (E i) (F i) E' F') : Prop where
  exists_isBoundedBy : ∃ c, ∀ᶠ i in l, (P i).IsBoundedBy c
  tendsto_glueF (w : F') : Tendsto (fun i => (P i).cutF ((P i).glueF w)) l (𝓝 w)
  tendsto_comp (φ : E' →L[ℝ] ℝ) : Tendsto (fun i => φ ∘L (P i).cut ∘L (P i).glue) l (𝓝 φ)

/-- The operators almost split, with errors that tend to zero. -/
def IsSplitting (l : Filter ι) (P : ∀ i, Pieces (E i) (F i) E' F') (T : ∀ i, E i →L[ℝ] F i)
    (S : E' →L[ℝ] F') : Prop := ∀ ε > 0, ∀ᶠ i in l, (P i).IsSplit (T i) S ε

namespace Pieces.IsBoundedBy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Pieces E F E' F'} {c c' : ℝ}

theorem mono (h : P.IsBoundedBy c) (hc : c ≤ c') : P.IsBoundedBy c' where
  norm_cut u := (h.norm_cut u).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg u))
  norm_cutF w := (h.norm_cutF w).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg w))
  norm_glue v := (h.norm_glue v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg v))
  norm_glueF w := (h.norm_glueF w).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg w))

end Pieces.IsBoundedBy

namespace IsExhausting

theorem exists_one_le (hP : IsExhausting l P) (a : ℝ) :
    ∃ c, 1 ≤ c ∧ a ≤ c ∧ ∀ᶠ i in l, (P i).IsBoundedBy c := by
  obtain ⟨c, hc⟩ := hP.exists_isBoundedBy
  exact ⟨max (max 1 a) c, (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), hc.mono fun i hi => hi.mono (le_max_right _ _)⟩

/-- Limits of operators of finite rank take values far from the places of the cuts. -/
theorem eventually_norm_cutF_le (hP : IsExhausting l P) {K : U →L[ℝ] F'}
    (hK : K ∈ approximable U F') (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ u, ‖(P i).cutF ((P i).glueF (K u)) - K u‖ ≤ ε * ‖u‖ := by
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have h := tendsto_comp_of_mem_approximable hK (A := fun i => (P i).cutF ∘L (P i).glueF)
    (A₀ := .id ℝ F') (hc.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _
      (mul_self_nonneg c) fun w => ?_) hP.tendsto_glueF
  · filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi u
    exact ContinuousLinearMap.le_of_opNorm_le _ (by simpa [dist_eq_norm] using hi.le) u
  · exact (hi.norm_cutF _).trans ((mul_le_mul_of_nonneg_left (hi.norm_glueF w) hc0).trans_eq
      (mul_assoc _ _ _).symm)

/-- Limits of operators of finite rank only look at places far from the cuts. -/
theorem eventually_norm_cut_le (hP : IsExhausting l P) {K : E' →L[ℝ] W}
    (hK : K ∈ approximable E' W) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v, ‖K ((P i).cut ((P i).glue v)) - K v‖ ≤ ε * ‖v‖ := by
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have h := tendsto_of_mem_approximable_comp hK (A := fun i => (P i).cut ∘L (P i).glue)
    (A₀ := .id ℝ E') (hc.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _
      (mul_self_nonneg c) fun v => ?_) hP.tendsto_comp
  · filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi v
    exact ContinuousLinearMap.le_of_opNorm_le _ (by simpa [dist_eq_norm] using hi.le) v
  · exact (hi.norm_cut _).trans ((mul_le_mul_of_nonneg_left (hi.norm_glue v) hc0).trans_eq
      (mul_assoc _ _ _).symm)

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]

/-- **In the end the operators are invertible** if the operator on the pieces is. -/
theorem eventually_isInvertible (hP : IsExhausting l P) (hT : IsSplitting l P T S)
    (hS : S.IsInvertible) : ∀ᶠ i in l, (T i).IsInvertible := by
  obtain ⟨c, hc1, hSc, hc⟩ := hP.exists_one_le ‖S.inverse‖
  filter_upwards [hc, hT (1 / (2 * c ^ 2)) (by positivity)] with i hi h
  obtain ⟨D, hD, -⟩ := h.exists_equiv hi hS hc1
    (fun w => ContinuousLinearMap.le_of_opNorm_le _ hSc w) (by positivity)
    (mul_one_div_cancel (by positivity)).le
  exact ⟨D, hD⟩

/-- **In the end relative signs are those on the pieces.** -/
theorem eventually_relSign_eq [CompleteSpace E'] (hP : IsExhausting l P)
    (hT : IsSplitting l P T S) (hT' : IsSplitting l P T' S') (hS : S.IsInvertible)
    (hS' : S'.IsInvertible) (hSS' : S' - S ∈ approximable E' F')
    (hTT' : ∀ᶠ i in l, T' i - T i ∈ approximable (E i) (F i)) :
    ∀ᶠ i in l, relSign (T i) (T' i) = relSign S S' := by
  obtain ⟨c, hc1, ha, hc⟩ := hP.exists_one_le (max ‖S.inverse‖ (max ‖S'.inverse‖ ‖S' - S‖))
  have h1 := (le_max_left _ _).trans ha
  have h2 := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have h3 := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have hε : 0 < 1 / (100 * c ^ 12) := by positivity
  filter_upwards [hc, hT _ hε, hT' _ hε, hTT', hP.eventually_norm_cut_le hSS' hε]
    with i hi h h' hK hl
  exact Pieces.relSign_eq h h' hi hS hS' hc1 (ContinuousLinearMap.le_of_opNorm_le _ h1)
    (ContinuousLinearMap.le_of_opNorm_le _ h2) hK hSS' (ContinuousLinearMap.le_of_opNorm_le _ h3)
    hl hε.le (mul_one_div_cancel (by positivity)).le

end IsExhausting

end FurtherProofs.InstantonKnot
