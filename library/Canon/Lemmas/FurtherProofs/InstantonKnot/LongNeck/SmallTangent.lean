/-
Tangent vectors on manifolds with long necks which are small away from a part of one half.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallTangent

/-!
# Small tangent vectors on long necks

A solution on a four-manifold with a long neck has much energy in a window on the neck or on another
end, far from the cores.  Then its velocity there, cut off where it is small, is almost a tangent
vector.  So there is a unit tangent vector which is exponentially small in the distance from this
window, with constants that do not depend on the length of the neck.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.HasNearVelocity X W' P A B k j d q a η`: the velocity of
  the solution `A` near a window on the left half is near a tangent vector.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.HasNearVelocity.hasTangentNear`: the unit tangent vector.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_hasNearVelocity`: solutions with much
  energy far from the cores.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {s : L → ℝ} {F' : QuaternionBundle T'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The time of the neck on the ends of the left half. -/
private theorem le_of_mem_piece {σ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) {t u : ℝ} (ht : 2 < t) :
    ∀ k, (k ∈ range Sum.inl → u + 1 ≤ 2 * t) → ∀ x ∈ W'.piece k (Iic u), s x ≤ 2 * t - 3 := by
  rintro (k | k) hk x ⟨hxk, hxu⟩
  · exact (hs.lt_of_lt (c := 2 * t - 3) (by linarith) (by
      linarith [hk ⟨k, rfl⟩, show W'.time x ≤ u from hxu])).le
  · rw [hs.eq_neg_one x fun h => ?_]
    · linarith
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (W'.isEndSystem.disjoint (Sum.inl_ne_inr (a := j) (b := k))) hj hxk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [FiniteDimensional ℝ E₁] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s' : R → ℝ}
  {F'' : QuaternionBundle T''}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {P : Perturbation F} {A : M → FormSpace} {B : L → FormSpace}
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]

/-- The velocity of the left half `B` near the window `j` of the end `k`, cut off at the distance
`d`, has a norm of at least `a` and a distance of at most `η` from a tangent vector at `A`.  Up to
the distance `q` from the times where it is cut off its norm is at most `η`. -/
def HasNearVelocity (X : LongNeck T' s T'' s' T r) (W' : F'.Ends N ε) (P : Perturbation F)
    (A : M → FormSpace) (B : L → FormSpace) (k : κ) (j d q : ℕ) (a η : ℝ) : Prop :=
  ∃ ψ, IsWindowCut j d ψ ∧ ∫⁻ x in W'.piece k (turningTimes ψ q), F'.endDensity W'.time B x
    ∂T'.volume ≤ ENNReal.ofReal η ^ 2 ∧ ∃ u, (∀ x ∈ X.left.source,
      u (X.left x) = W'.cutVelocity k ψ B x) ∧ (∀ y ∉ X.left.target, u y = 0) ∧
        P.IsNearlyTangent A u a η

/-- Larger distances. -/
theorem HasNearVelocity.mono {W' : F'.Ends N ε} {k : κ} {j d q : ℕ} {a η η' : ℝ}
    (h : X.HasNearVelocity W' P A B k j d q a η) (hη : η ≤ η') :
    X.HasNearVelocity W' P A B k j d q a η' :=
  let ⟨ψ, hψ, hE, u, hu, hu0, h⟩ := h
  ⟨ψ, hψ, hE.trans (by gcongr), u, hu, hu0, h.mono hη⟩

/-- **Unit tangent vectors** which are small far from the window. -/
theorem HasNearVelocity.hasTangentNear {W' : F'.Ends N ε} {k : κ} {j d q : ℕ} {a η : ℝ}
    (h : X.HasNearVelocity W' P A B k j d q a η) (ha : 0 < a) (hη : η ≤ a / 2) :
    P.HasTangentNear A (X.left '' W'.piece k (Icc (j - d) (j + 1 + d)))
      (ENNReal.ofReal (η / (a / 2))) := by
  obtain ⟨ψ, hψ, -, u, hu, hu0, h⟩ := h
  refine h.hasTangentNear ha hη fun y hy => ?_
  by_cases hy' : y ∈ X.left.target
  · rw [← X.left.right_inv hy', hu _ (X.left.map_target hy')]
    exact QuaternionBundle.Ends.cutVelocity_eq_zero hψ fun h => hy ⟨_, h, X.left.right_inv hy'⟩
  · exact hu0 y hy'

variable [T2Space L] [SigmaCompactSpace L] [BoundarylessManifold I₁ L] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {P' : Perturbation F'} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {c : Λ → (M → FormSpace) → Φ} {c' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}

/-- **Forms on the left half** as forms on the manifold.  The linearised equation does not see the
other half. -/
private theorem IsHalfProblem.exists_form
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    (hP : ∀ a, F.IsConnection a → HasCompactSupport a →
      P.deriv A (fun y => Real.smoothTransition (r - 1 - X.time y) • a y) =
        fun y => Real.smoothTransition (r - 1 - X.time y) • P.deriv A a y)
    (hA : F.IsConnection A) (hB : F'.IsConnection B)
    (hAB : ∀ x, s x < 2 * r - 1 → B x = A (X.left x)) (hr : 1 < r) {v : L → FormSpace}
    (hv : F'.IsConnection v) (hvc : HasCompactSupport v) (hvs : ∀ x, 2 * r - 3 < s x → v x = 0) :
    ∃ u, F.IsConnection u ∧ HasCompactSupport u ∧ (∀ x ∈ X.left.source, u (X.left x) = v x) ∧
      (∀ y ∉ X.left.target, u y = 0) ∧
        eLpNorm v 2 T'.volume ≤ eLpNorm u 2 T.volume ∧
          eLpNorm (fun y => F.deformation A u y + P.deriv A u y) 2 T.volume ≤
            eLpNorm (fun x => F'.deformation B v x + P'.deriv B v x) 2 T'.volume := by
  have hs : Continuous s := X.isNeckTime_left.contMDiff.continuous
  have hj (x : L) : x ∈ X.left.source ↔ s x < 2 * r := by rw [X.isNeckHalf_left.source_eq]; rfl
  have hK (x : L) (hx : x ∈ tsupport v) : s x ≤ 2 * r - 3 :=
    closure_minimal (t := {x | s x ≤ 2 * r - 3}) (Function.support_subset_iff'.2 fun x hx =>
      hvs x (not_le.1 hx)) (isClosed_le hs continuous_const) hx
  have hKj : tsupport v ⊆ X.left.source := fun x hx => (hj x).2 (by linarith [hK x hx])
  obtain ⟨hu, hu0⟩ := h.isIdentification.forms.isSmooth_indicator hv.1 hvc.isCompact hKj
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  set u := X.left.target.indicator (v ∘ X.left.symm) with hu'
  have huj (x : L) (hx : x ∈ X.left.source) : u (X.left x) = v x := by
    rw [hu', indicator_of_mem (X.left.map_source hx), Function.comp_apply, X.left.left_inv hx]
  have huc : F.IsConnection u := ⟨hu, re_indicator_eq_zero fun x => hv.2 _⟩
  have hKc : IsCompact (X.left '' tsupport v) :=
    hvc.isCompact.image_of_continuousOn (X.left.continuousOn.mono hKj)
  have hus : HasCompactSupport u := .intro hKc hu0
  refine ⟨u, huc, hus, huj, fun y hy => indicator_of_notMem hy _, ?_, ?_⟩
  · rw [← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport v).trans hKj)]
    refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem X.left.open_source.measurableSet fun x hx =>
      (huj x hx).symm)).trans_le (((h.isIdentification.toIsIdentification.eLpNorm_image subset_rfl u
        2).symm).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self))
  -- the time on the support of `u`
  have htime (y : M) (hy : y ∈ X.left '' tsupport v) : X.time y ≤ r - 2 := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [X.isNeckHalf_left.apply_eq x ((hj x).1 (hKj hx))]
    linarith [hK x hx]
  -- the linearised equation after the support
  have h1 (y : M) (hy : r - 1 ≤ X.time y) : F.deformation A u y + P.deriv A u y = 0 := by
    have h2 := hP u huc hus
    have h3 : (fun y => Real.smoothTransition (r - 1 - X.time y) • u y) = u := funext fun y => by
      by_cases hy : y ∈ X.left '' tsupport v
      · rw [Real.smoothTransition.one_of_one_le (by linarith [htime y hy]), one_smul]
      · rw [hu0 y hy, smul_zero]
    rw [h3] at h2
    rw [(congrFun h2 y).trans (smul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
      (by linarith)) _), add_zero]
    refine F.deformation_eq_zero A ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => by linarith [htime y h]] with z hz
      using hu0 z hz
  have h2 : {x | s x < 2 * r - 1} ⊆ X.left.source := fun x hx => (hj x).2 (by
    linarith [show s x < 2 * r - 1 from hx])
  have h3 (y : M) (hy : y ∉ X.left '' {x | s x < 2 * r - 1}) : r - 1 ≤ X.time y := by
    by_contra! h
    have h4 : y ∈ X.left.target := by
      rw [X.isNeckHalf_left.target_eq]
      exact h.trans (by linarith)
    refine hy ⟨_, ?_, X.left.right_inv h4⟩
    have h5 := X.left.map_target h4
    have h6 := X.isNeckHalf_left.apply_eq _ ((hj _).1 h5)
    rw [X.left.right_inv h4] at h6
    show s _ < _
    linarith
  rw [← eLpNorm_restrict_eq_of_support_subset (s := X.left '' {x | s x < 2 * r - 1})
    (Function.support_subset_iff'.2 fun y hy => h1 y (h3 y hy)),
    h.isIdentification.toIsIdentification.eLpNorm_image h2]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans' (eLpNorm_congr_ae
    (ae_restrict_of_forall_mem (isOpen_lt hs continuous_const).measurableSet fun x hx => ?_)).le
  exact h.deformation_add_deriv_eq hA huc hB hv (by linarith) (by linarith) hAB
    (fun x hx => (huj x (h2 hx)).symm) hx

end One

variable [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [SigmaCompactSpace L] [BoundarylessManifold I₁ L] {P' : Perturbation F'} [J.Boundaryless]
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {P : ∀ i, Perturbation (F i)}

/-- Solutions with much energy far out on the left half. -/
private theorem exists_hasNearVelocity_left {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    {c : ∀ i, Λ → (M i → FormSpace) → Φ} {c' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'}
    {ϖ : Φ →L[ℝ] Φ'}
    (h : ∀ i, (X i).IsHalfProblem (((P i).family Λ).problem (c i)) ((P'.family Λ').problem c') π ϖ)
    (hP : ∀ i A a, (F i).IsConnection A → (F i).IsConnection a → HasCompactSupport a → 1 < r i →
      (P i).deriv A (fun y => Real.smoothTransition (r i - 1 - (X i).time y) • a y) =
        fun y => Real.smoothTransition (r i - 1 - (X i).time y) • (P i).deriv A a y)
    [Finite κ] [Finite κ'] {W' : F'.Ends N ε} (W : ∀ i, (F i).Ends N' ε') {Z : Set κ} {R₀ : ℝ}
    (hR : 0 ≤ R₀) (hP' : ∀ k, (W'.toEnd k).IsSliceTermAfter P'.toFun R₀)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice)
    (hZ : ∀ i, 2 < r i → ∀ k t, (k ∈ Z → t + 1 ≤ 2 * r i) → ∀ x ∈ W'.piece k (Iic t),
      s x ≤ 2 * r i - 3) (C₀ : ℝ≥0) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ m q : ℕ, ∃ δ > 0, ∃ C > 0, ∃ D : ℕ, ∀ i, 2 < r i → ∀ A B,
      (F i).theory.IsField A → (∃ L, (P i).problem.IsLinearization ((), A) L) →
        (P i).HasDualBound A univ C₀ → F'.IsConnection B →
          (∀ x, s x < 2 * r i - 1 → B x = A ((X i).left x)) →
            (∀ x ∈ W'.beforeOn Z (2 * r i), P'.equation B x = 0) →
              ∀ Y, W'.IsQuietBefore Z (2 * r i) B Y e → Y.card ≤ m → ∀ (k : κ) (j d : ℕ), D ≤ d →
                D + d ≤ j → (k ∈ Z → j + d + 2 ≤ 2 * r i) → ∀ a : ℝ, ENNReal.ofReal a ^ 2 <
                  ∫⁻ x in W'.piece k (Ico j (j + 1)), F'.endDensity W'.time B x ∂T'.volume →
                    (X i).HasNearVelocity W' (P i) A B k j d q a (C * Real.exp (-δ * d)) := by
  obtain ⟨e, he, hv⟩ := QuaternionBundle.Ends.exists_isWindowCut hR hP' hN hc
  refine ⟨e, he, fun m q => ?_⟩
  obtain ⟨δ, hδ, C, hC, D, hv⟩ := hv m q
  refine ⟨δ, hδ, (C₀ + 1) * C, by positivity, D,
    fun i hi A B hA hL hC₀ hB hAB hB0 Y hY hm k j d hd hdj hdr a ha => ?_⟩
  obtain ⟨ψ, hψ, hv, hvc, hE, hD⟩ := hv Z (2 * r i) B Y hB hB0 hY hm k j d hd hdj hdr
  obtain ⟨u, hu, huc, huj, hu0, hvu, huD⟩ := (h i).exists_form (hP i A · hA.1 · · (by linarith))
    hA.1 hB hAB (by linarith) hv hvc fun x hx =>
      QuaternionBundle.Ends.cutVelocity_eq_zero hψ fun hxk =>
        hx.not_ge (hZ i hi k (j + 1 + d) (fun hk => by linarith [hdr hk]) x ⟨hxk.1, hxk.2.2⟩)
  refine ⟨ψ, hψ, hE.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2), u, huj, hu0,
    ((W i).isNearlyTangent hA hC₀ hL hu huc
      ((QuaternionBundle.Ends.le_eLpNorm_cutVelocity hψ le_rfl ha).trans hvu)
        (huD.trans hD)).mono ?_⟩
  · gcongr
    exact le_mul_of_one_le_left hC.le (le_add_of_nonneg_left C₀.coe_nonneg)
  · rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right zero_le_one

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] [SigmaCompactSpace R] [BoundarylessManifold I₂ R]
  {P'' : Perturbation F''} [l.IsCountablyGenerated]
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''} [Finite η] [Finite κ]
  [Finite κ'] [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]

/-- **Small tangent vectors on long necks.**  For solutions with much energy in a window far from
the cores the velocity there, cut off, is exponentially near to a tangent vector. -/
theorem IsStretching.exists_hasNearVelocity
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, (F i).theory.IsField A)
    (hL : ∀ i, ∀ A ∈ S i, ∃ L, (P i).problem.IsLinearization ((), A) L)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'}) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ m q : ℕ, ∃ δ > 0, ∃ C : ℝ≥0, ∃ D : ℕ, ∀ᶠ i in l, ∀ A ∈ S i, ∀ B B',
      (X i).HasHalves F' F'' A B B' → ∀ j d : ℕ, D ≤ d → D + d ≤ j → ∀ a : ℝ,
        (∀ Y, W'.IsQuietBefore (range Sum.inl) (2 * r i) B Y e → Y.card ≤ m →
          ∀ k, (k ∈ range Sum.inl → j + d + 2 ≤ 2 * r i) → ENNReal.ofReal a ^ 2 <
            ∫⁻ x in W'.piece k (Ico j (j + 1)), F'.endDensity W'.time B x ∂T'.volume →
              (X i).HasNearVelocity W' (P i) A B k j d q a (C * Real.exp (-δ * d))) ∧
        ∀ Y, W''.IsQuietBefore (range Sum.inl) (2 * r i) B' Y e → Y.card ≤ m →
          ∀ k, (k ∈ range Sum.inl → j + d + 2 ≤ 2 * r i) → ENNReal.ofReal a ^ 2 <
            ∫⁻ x in W''.piece k (Ico j (j + 1)), F''.endDensity W''.time B' x ∂T''.volume →
              (X i).swap.HasNearVelocity W'' (P i) A B' k j d q a
                (C * Real.exp (-δ * d)) := by
  have hc : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have hc' : ∀ k, ConnectedSpace (Sum.elim K N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  obtain ⟨R₁, h₁⟩ := h.isCylindrical_left.isAdapted
  obtain ⟨R₂, h₂⟩ := h.isCylindrical_right.isAdapted
  obtain ⟨C₀, hC₀⟩ := h.exists_hasDualBound hK hN hN' (fun i A hA => (hS i A hA).1) hS' hS''
  obtain ⟨e₁, he₁, h₁⟩ := exists_hasNearVelocity_left (fun i => (h.isGluedProblem i).left)
    (fun i A a hA ha hac hr => (h.isGluedProblem i).deriv_smul hA ha hac
      (q := fun t => Real.smoothTransition (r i - 1 - t))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
      (fun t ht => by
        rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le] <;> linarith)
      fun t ht => by
        rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos] <;>
          linarith)
    W (W' := W') (le_max_right R₁ 0)
    (fun k A hA t y ht => h₁ k A hA t y ((le_max_left _ _).trans_lt ht)) (Sum.rec hK hN) hc
    (Z := range Sum.inl) (fun i hi k t => le_of_mem_piece (h.joinsEnds i).isEndTime_left hi k) C₀
  obtain ⟨e₂, he₂, h₂⟩ := exists_hasNearVelocity_left (X := fun i => (X i).swap)
    (fun i => (h.isGluedProblem i).right)
    (fun i A a hA ha hac hr => by
      simpa only [swap_time, sub_neg_eq_add] using (h.isGluedProblem i).deriv_smul hA ha hac
        (q := fun t => Real.smoothTransition (r i - 1 + t))
        (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
        (fun t ht => by
          rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos] <;>
            linarith)
        fun t ht => by
          rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le] <;>
            linarith)
    W (W' := W'') (le_max_right R₂ 0)
    (fun k A hA t y ht => h₂ k A hA t y ((le_max_left _ _).trans_lt ht)) (Sum.rec hK hN') hc'
    (Z := range Sum.inl) (fun i hi k t => le_of_mem_piece (h.joinsEnds i).isEndTime_right hi k) C₀
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun m q => ?_⟩
  obtain ⟨δ₁, hδ₁, C₁, hC₁, D₁, h₁⟩ := h₁ m q
  obtain ⟨δ₂, hδ₂, C₂, hC₂, D₂, h₂⟩ := h₂ m q
  lift C₁ to ℝ≥0 using hC₁.le
  lift C₂ to ℝ≥0 using hC₂.le
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max C₁ C₂, max D₁ D₂, ?_⟩
  filter_upwards [hC₀, h.tendsto.eventually_gt_atTop 2] with i h3 h4 A hA B B' hAB j d hd hdj a
  have h5 {C δ : ℝ} (hC : C ≤ (max C₁ C₂ : ℝ≥0)) (hδ : min δ₁ δ₂ ≤ δ) :
      C * Real.exp (-δ * d) ≤ (max C₁ C₂ : ℝ≥0) * Real.exp (-min δ₁ δ₂ * d) := by
    gcongr
  exact ⟨fun Y hY hm k hk ha => (h₁ i h4 A B (hS i A hA) (hL i A hA) (h3 A hA)
    hAB.isConnection_left (fun x hx => (hAB.eventuallyEq_left x hx.le).eq_of_nhds)
      (hS'.equation_eq_zero ⟨A, hA, B', hAB⟩) Y (fun k j hj => (hY k j hj).trans (min_le_left _ _))
        hm k j d ((le_max_left _ _).trans hd) ((add_le_add_left (le_max_left _ _) d).trans hdj) hk a
          ha).mono (h5 (le_max_left _ _) (min_le_left _ _)),
    fun Y hY hm k hk ha => (h₂ i h4 A B' (hS i A hA) (hL i A hA) (h3 A hA) hAB.isConnection_right
      (fun x hx => (hAB.eventuallyEq_right x hx.le).eq_of_nhds)
        (hS''.equation_eq_zero ⟨A, hA, B, hAB⟩) Y
          (fun k j hj => (hY k j hj).trans (min_le_right _ _)) hm k j d
            ((le_max_right _ _).trans hd) ((add_le_add_left (le_max_right _ _) d).trans hdj) hk a
              ha).mono (h5 (le_max_right _ _) (min_le_right _ _))⟩

end FurtherProofs.InstantonKnot.LongNeck
