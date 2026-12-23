/-
Zeros of nonlinear maps on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.InverseFunction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Cuttable
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitHalves

/-!
# Zeros of nonlinear maps on long necks

On manifolds with longer and longer necks let nonlinear maps be given which on both halves tend to
fixed maps near a zero.  If the derivatives of these are invertible, the maps have exactly one zero
in a ball of a fixed radius, and the zeros tend to zero.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isSplitting_of_isHalf`: operators which tend to operators
  on the halves split in the limit.
* `FurtherProofs.Orbifold.LongNeck.isSplitting_beside`: the derivatives split in the limit.
* `FurtherProofs.Orbifold.LongNeck.exists_inverse`: the maps are invertible on a ball of a
  fixed radius.
* `FurtherProofs.Orbifold.LongNeck.exists_zero`: their zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold Metric

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open FurtherProofs.InstantonKnot (IsSplitting beside isInvertible_beside)

open FurtherProofs.InstantonKnot (neckSlope)

open FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [MeasurableSpace E'']
  [BorelSpace E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']

omit [T2Space L] [T2Space R] in
/-- The size of functions and conditions is seen on both halves. -/
theorem norm_le_add_restrict {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M n} {r : ℝ} (X : LongNeck T' s T'' s' T r)
    (v : Lp W 2 T.volume × (Φ' × Φ'')) :
    ‖v‖ ≤ ‖X.restrict W (.fst ℝ Φ' Φ'') v‖ + ‖X.swap.restrict W (.snd ℝ Φ' Φ'') v‖ := by
  have h1 := norm_fst_le (X.restrict W (.fst ℝ Φ' Φ'') v)
  have h2 := norm_snd_le (X.restrict W (.fst ℝ Φ' Φ'') v)
  have h3 := norm_fst_le (X.swap.restrict W (.snd ℝ Φ' Φ'') v)
  have h4 := norm_snd_le (X.swap.restrict W (.snd ℝ Φ' Φ'') v)
  have h5 := norm_nonneg (X.restrict W (.fst ℝ Φ' Φ'') v)
  have h6 := norm_nonneg (X.swap.restrict W (.snd ℝ Φ' Φ'') v)
  refine norm_prod_le_iff.2 ⟨(X.norm_le_add v.1).trans (add_le_add h1 ?_),
    norm_prod_le_iff.2 ⟨h2.trans (by linarith), h4.trans (by linarith)⟩⟩
  rw [← X.swap.edge_leftLp]
  exact ((X.swap.isSharedCutoff_edge_self _).norm_cutLp_le _).trans h3

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}
  {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}
  {D : ∀ i, (Λ' × Λ'') × (F i).jets →L[ℝ] Lp W 2 (T i).volume × (Φ' × Φ'')}
  {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}
  {D'' : Λ'' × F''.jets →L[ℝ] Lp W 2 T''.volume × Φ''} {C : ℝ}

/-- **Operators split in the limit** if they tend to operators on the halves which commute with
functions of the time, up to their gradients. -/
theorem isSplitting_of_isHalf [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
    [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ''] (hr : Tendsto r l atTop) (hs : Measurable s)
    (hs' : Measurable s') (hD' : CommutesWithTime s D' C) (hD'' : CommutesWithTime s' D'' C)
    (h' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).IsHalf (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (D i) D' ε)
    (h'' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).swap.IsHalf (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (D i) D'' ε) :
    IsSplitting l (fun i => ((X i).pieces W (hF' i) (hF'' i)).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).jets (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.jets Λ'' : _ →L[ℝ] _))) := by
  intro ε hε
  have hε' : 0 < ε / 20 := by positivity
  filter_upwards [h' _ hε', h'' _ hε', hD'.eventually_isCuttable X hr hs hε',
    hD''.eventually_isCuttable (fun i => (X i).swap) hr hs' hε',
    hr.eventually_ge_atTop (8 * neckSlope)] with i a1 a2 a3 a4 a5
  have h := isSplit_beside a1 a2 a3 a4 a5 hε'.le
  rwa [mul_div_cancel₀ ε (by norm_num : (20 : ℝ) ≠ 0)] at h

section

variable
  (h' : ∀ ε > 0, ∀ᶠ i in l, (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (S i) S' (δ' i)
      ε)
  (h'' : ∀ ε > 0, ∀ᶠ i in l, (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (S i) S''
      (δ'' i) ε)
  (hδ' : Tendsto δ' l (𝓝 0)) (hδ'' : Tendsto δ'' l (𝓝 0)) (hr : Tendsto r l atTop)
include h' h'' hδ' hδ''

omit [∀ i, T2Space (M i)] in
/-- The values at zero tend to the values on the halves. -/
theorem tendsto_norm_apply_zero (hS' : ContinuousAt S' 0) (hS'' : ContinuousAt S'' 0)
    (h0' : S' 0 = 0) (h0'' : S'' 0 = 0) : Tendsto (fun i => ‖S i 0‖) l (𝓝 0) := by
  have h1 := hS'.tendsto.comp ((tendsto_const_nhds (x := (0 : Λ'))).prodMk_nhds hδ')
  have h2 := hS''.tendsto.comp ((tendsto_const_nhds (x := (0 : Λ''))).prodMk_nhds hδ'')
  rw [h0'] at h1
  rw [h0''] at h2
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [h' (ε / 4) (by positivity), h'' (ε / 4) (by positivity),
    NormedAddGroup.tendsto_nhds_zero.1 h1 (ε / 4) (by positivity),
    NormedAddGroup.tendsto_nhds_zero.1 h2 (ε / 4) (by positivity)] with i a1 a2 a3 a4
  have h3 := ((X i).norm_trim_le (S' (0, δ' i))).trans_lt a3
  have h4 := ((X i).swap.norm_trim_le (S'' (0, δ'' i))).trans_lt a4
  rw [norm_norm]
  linarith [(X i).norm_le_add_restrict (S i 0), a1.norm_zero_le, a2.norm_zero_le,
    norm_le_norm_sub_add ((X i).restrict W (.fst ℝ Φ' Φ'') (S i 0))
      ((X i).trim W Φ' (S' (0, δ' i))),
    norm_le_norm_sub_add ((X i).swap.restrict W (.snd ℝ Φ' Φ'') (S i 0))
      ((X i).swap.trim W Φ'' (S'' (0, δ'' i)))]

include hr

omit [∀ i, T2Space (M i)] in
/-- On small balls the maps are close to their derivatives, uniformly. -/
private theorem exists_norm_sub_le (hS' : HasStrictFDerivAt S' D' 0)
    (hS'' : HasStrictFDerivAt S'' D'' 0) (hS : ∀ᶠ i in l, HasFDerivAt (S i) (D i) 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ > 0, ∀ᶠ i in l, ∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
      ‖S i y - S i z - D i (y - z)‖ ≤ ε * ‖y - z‖ := by
  have hz : Tendsto (fun i => ‖(0 : (Λ' × Λ'') × (F i).jets)‖) l (𝓝 0) := by
    simpa only [norm_zero] using tendsto_const_nhds
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨ρ', hρ', h1⟩ := exists_norm_restrict_sub_le h' hδ' hr (fun l => norm_fst_le l) hS' hε'
  obtain ⟨ρ'', hρ'', h2⟩ := exists_norm_restrict_sub_le (X := fun i => (X i).swap) h'' hδ'' hr
    (fun l => norm_snd_le l) hS'' hε'
  refine ⟨min ρ' ρ'', lt_min hρ' hρ'', ?_⟩
  filter_upwards [h1, h2, eventually_isHalf h' hδ' hr (fun l => norm_fst_le l) hS' hz hS hε',
    eventually_isHalf (X := fun i => (X i).swap) h'' hδ'' hr (fun l => norm_snd_le l) hS'' hz hS
      hε'] with i a1 a2 a3 a4 y z hy hz
  have h3 := a1 y z (hy.trans (min_le_left _ _)) (hz.trans (min_le_left _ _))
  have h4 := a2 y z (hy.trans (min_le_right _ _)) (hz.trans (min_le_right _ _))
  have h5 := a3 (y - z)
  have h6 := a4 (y - z)
  refine ((X i).norm_le_add_restrict _).trans ?_
  rw [map_sub _ (S i y - S i z), map_sub _ (S i y - S i z)]
  rw [norm_sub_rev] at h5 h6
  linarith [norm_sub_le_norm_sub_add_norm_sub ((X i).restrict W (.fst ℝ Φ' Φ'') (S i y - S i z))
    ((X i).trim W Φ' (D' ((X i).toHalf (hF' i) (.fst ℝ Λ' Λ'') (y - z))))
    ((X i).restrict W (.fst ℝ Φ' Φ'') (D i (y - z))),
    norm_sub_le_norm_sub_add_norm_sub ((X i).swap.restrict W (.snd ℝ Φ' Φ'') (S i y - S i z))
    ((X i).swap.trim W Φ'' (D'' ((X i).swap.toHalf (hF'' i) (.snd ℝ Λ' Λ'') (y - z))))
    ((X i).swap.restrict W (.snd ℝ Φ' Φ'') (D i (y - z)))]

variable [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Φ']
  [FiniteDimensional ℝ Φ''] (hs : Measurable s) (hs' : Measurable s')
  (hS' : HasStrictFDerivAt S' D' 0) (hS'' : HasStrictFDerivAt S'' D'' 0)
  (hD' : CommutesWithTime s D' C) (hD'' : CommutesWithTime s' D'' C)
include hs hs' hS' hS'' hD' hD''

/-- **The derivatives split in the limit**, also at points which tend to zero. -/
theorem isSplitting_beside {z : ∀ i, (Λ' × Λ'') × (F i).jets}
    (hz : Tendsto (fun i => ‖z i‖) l (𝓝 0)) (hS : ∀ᶠ i in l, HasFDerivAt (S i) (D i) (z i)) :
    IsSplitting l (fun i => ((X i).pieces W (hF' i) (hF'' i)).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).jets (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.jets Λ'' : _ →L[ℝ] _))) :=
  isSplitting_of_isHalf hr hs hs' hD' hD''
    (fun _ hε => eventually_isHalf h' hδ' hr (fun l => norm_fst_le l) hS' hz hS hε)
    fun _ hε => eventually_isHalf (X := fun i => (X i).swap) h'' hδ'' hr (fun l => norm_snd_le l)
      hS'' hz hS hε

/-- **The maps are invertible on a ball of a fixed radius** if the derivatives on the halves are. -/
theorem exists_inverse [CompleteSpace W] (hS : ∀ᶠ i in l, DifferentiableAt ℝ (S i) 0)
    (hi' : D'.IsInvertible) (hi'' : D''.IsInvertible) : ∃ c > 0, ∃ ρ > 0, ∀ᶠ i in l,
      (∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖y - z‖ ≤ c * ‖S i y - S i z‖) ∧
      ∀ η ∈ Icc 0 ρ, closedBall (S i 0) (η / c) ⊆ S i '' closedBall 0 η := by
  have := FiniteDimensional.complete ℝ Λ'
  have := FiniteDimensional.complete ℝ Λ''
  have := FiniteDimensional.complete ℝ Φ'
  have := FiniteDimensional.complete ℝ Φ''
  have hS1 : ∀ᶠ i in l, HasFDerivAt (S i) (fderiv ℝ (S i) 0) 0 := hS.mono fun i hi => hi.hasFDerivAt
  have hz : Tendsto (fun i => ‖(0 : (Λ' × Λ'') × (F i).jets)‖) l (𝓝 0) := by
    simpa only [norm_zero] using tendsto_const_nhds
  have h1 := isSplitting_beside h' h'' hδ' hδ'' hr hs hs' hS' hS'' hD' hD'' hz hS1
  have h2 := (isExhausting_pieces W X hr hs hs' hF' hF'').extend (U := Λ' × Λ'') (W := Φ' × Φ'')
  have hn (i : ι) (x : (F i).jets × (Λ' × Λ'')) : ‖x.swap‖ = ‖x‖ := max_comm _ _
  have h4 := isInvertible_beside (hi'.comp (ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.prodComm ℝ F'.jets Λ'))) (hi''.comp
      (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.prodComm ℝ F''.jets Λ'')))
  have h5 : ∀ ε > 0, ∃ η > 0, ∀ᶠ i in l, ∀ x ∈ closedBall (0 : (F i).jets × (Λ' × Λ'')) η,
      ∀ y ∈ closedBall (0 : (F i).jets × (Λ' × Λ'')) η, ‖S i x.swap - S i y.swap -
        (fderiv ℝ (S i) 0 ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).jets (Λ' × Λ'') : _ →L[ℝ] _))
          (x - y)‖ ≤ ε * ‖x - y‖ := fun ε hε => by
    obtain ⟨ρ, hρ, h3⟩ := exists_norm_sub_le h' h'' hδ' hδ'' hr hS' hS'' hS1 hε
    refine ⟨ρ, hρ, h3.mono fun i hi x hx y hy => ?_⟩
    rw [← hn i (x - y)]
    exact hi x.swap y.swap ((hn i x).trans_le (mem_closedBall_zero_iff.1 hx))
      ((hn i y).trans_le (mem_closedBall_zero_iff.1 hy))
  obtain ⟨c, hc, ρ, hρ, h3⟩ := h2.exists_inverse h1 h4 h5
  refine ⟨c, hc, ρ, hρ, h3.mono fun i hi => ⟨fun y z hy hz => ?_, fun η hη w hw => ?_⟩⟩
  · refine (max_comm _ _).trans_le (hi.1 y.swap ?_ z.swap ?_)
    · exact mem_closedBall_zero_iff.2 ((max_comm _ _).trans_le hy)
    · exact mem_closedBall_zero_iff.2 ((max_comm _ _).trans_le hz)
  · obtain ⟨x, hx, hxw⟩ := hi.2 η hη hw
    exact ⟨x.swap, mem_closedBall_zero_iff.2 ((hn i x).trans_le (mem_closedBall_zero_iff.1 hx)),
      hxw⟩

/-- **Zeros on long necks.**  The maps have exactly one zero in a ball of a fixed radius, and the
zeros tend to zero. -/
theorem exists_zero [CompleteSpace W] (hS : ∀ᶠ i in l, DifferentiableAt ℝ (S i) 0)
    (hi' : D'.IsInvertible) (hi'' : D''.IsInvertible) (h0' : S' 0 = 0) (h0'' : S'' 0 = 0) :
    ∃ ρ > 0, (∀ᶠ i in l, ∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → S i y = 0 →
      S i z = 0 → y = z) ∧ ∀ η > 0, ∀ᶠ i in l, ∃ z, ‖z‖ ≤ η ∧ S i z = 0 := by
  obtain ⟨c, hc, ρ, hρ, h1⟩ :=
    exists_inverse h' h'' hδ' hδ'' hr hs hs' hS' hS'' hD' hD'' hS hi' hi''
  refine ⟨ρ, hρ, h1.mono fun i hi y z hy hz h2 h3 => ?_, fun η hη => ?_⟩
  · have h4 := hi.1 y z hy hz
    rw [h2, h3, sub_self, norm_zero, mul_zero] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  · have h2 := tendsto_norm_apply_zero h' h'' hδ' hδ'' hS'.continuousAt hS''.continuousAt h0' h0''
    have h3 : 0 < min η ρ := lt_min hη hρ
    filter_upwards [h1, h2.eventually_le_const (div_pos h3 hc)] with i hi h4
    obtain ⟨z, hz, h5⟩ := hi.2 _ ⟨h3.le, min_le_right _ _⟩ (show 0 ∈ closedBall (S i 0) _ by
      rwa [mem_closedBall, dist_zero_left])
    exact ⟨z, (mem_closedBall_zero_iff.1 hz).trans (min_le_left _ _), h5⟩

end

end FurtherProofs.Orbifold.LongNeck
