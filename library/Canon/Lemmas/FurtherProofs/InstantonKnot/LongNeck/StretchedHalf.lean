/-
Long necks and metrics which change on one half, off the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends

/-!
# Other metrics on one half

The metric of a manifold with a long neck is changed on the right half, away from the neck.  Then
the neck is still one, and its right half is the manifold on the right with the changed metric.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.IsStretchedRight`: the metric changes on the right half.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretchedRight.neck`: the neck for the other metric.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.stretchRight`,
  `FurtherProofs.InstantonKnot.LongNeck.HasOuterEnds.stretchRight`: its ends.
* `FurtherProofs.InstantonKnot.LongNeck.IsGluedProblem.stretchRight`: glued problems.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The time stands still where the metric changes. -/
private theorem MetricFrame.IsNeckTime.stretch_of_eventually {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
    {G : T.Stretch} {σ : M → ℝ} (h : T.IsNeckTime σ)
    (hG : ∀ x, G.toFun x ≠ 1 → ∀ᶠ y in 𝓝 x, σ y = σ x) : (T.stretch G).IsNeckTime σ where
  contMDiff := h.contMDiff
  sum_sq_frameDeriv_le x := by
    by_cases hx : G.toFun x = 1
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h.sum_sq_frameDeriv_le x)
      rw [frameDeriv_stretch, hx]
      simp [Matrix.one_apply]
    · refine (Finset.sum_eq_zero fun i _ => ?_).trans_le zero_le_one
      have h1 : σ =ᶠ[𝓝 x] fun _ => σ x := hG x hx
      rw [frameDeriv, h1.mfderiv_eq, mfderiv_const]
      exact zero_pow two_ne_zero

/-- Ends which begin where they did. -/
private theorem QuaternionBundle.Ends.stretch_map_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
    {G : T.Stretch} (h : ∀ x, 0 < W.time x → G.toFun x = 1) (k : κ) (p : ℝ × (N k).Slice) :
    ((W.stretch le_rfl h).endAt k).map p = (W.endAt k).map p := by
  rw [stretch_map, mul_zero, add_zero]

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} (X : LongNeck T' s T'' s' T r) {G : T.Stretch}
  {G' : T''.Stretch}

/-- The metric `G` of a manifold with the neck `X` is changed on the right half only, away from the
neck, and there it is the metric `G'`. -/
structure IsStretchedRight (G : T.Stretch) (G' : T''.Stretch) : Prop where
  left (x : L) : x ∈ X.left.source → G.toFun (X.left x) = 1
  right (x : R) : x ∈ X.right.source → G.toFun (X.right x) = G'.toFun x
  eventually_eq (x : R) : G'.toFun x ≠ 1 → ∀ᶠ y in 𝓝 x, s' y = s' x

variable {X}

/-- The time on the neck stands still where the metric changes. -/
private theorem IsStretchedRight.eventually_time_eq (h : X.IsStretchedRight G G') {y : M}
    (hy : G.toFun y ≠ 1) : ∀ᶠ z in 𝓝 y, X.time z = X.time y := by
  have h1 : ¬X.time y < r := fun h1 => by
    have h2 := X.isNeckHalf_left.target_eq.superset h1
    exact hy (X.left.right_inv h2 ▸ h.left _ (X.left.map_target h2))
  have h2 : y ∈ X.right.target :=
    X.isNeckHalf_right.target_eq.superset (show -X.time y < r by linarith [X.pos])
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.right.source, X.right x = y :=
    ⟨_, X.right.map_target h2, X.right.right_inv h2⟩
  have h3 := h.eventually_eq x (h.right x hx ▸ hy)
  have h4 := X.right.continuousAt_symm h2
  rw [ContinuousAt, X.right.left_inv hx] at h4
  have h5 (z : R) (hz : z ∈ X.right.source) := X.isNeckHalf_right.apply_eq z
    (X.isNeckHalf_right.source_eq.subset hz)
  filter_upwards [h4.eventually h3, X.right.open_target.mem_nhds h2] with z hz hz'
  have h6 := h5 _ (X.right.map_target hz')
  rw [X.right.right_inv hz'] at h6
  linarith [h5 x hx]

/-- Bundles on the left half. -/
private theorem IsStretchedRight.isIdentification_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (h : X.IsStretchedRight G G') (hF : F'.IsIdentification F X.left) :
    F'.IsIdentification (F.stretch G) X.left := by
  refine (hF.trans (F.isIdentification_stretch X.left.open_target fun y hy =>
    X.left.right_inv hy ▸ h.left _ (X.left.map_target hy))).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
  exact (inter_eq_left.2 fun x hx => X.left.map_source hx).symm

/-- **The neck for the other metric.** -/
def IsStretchedRight.neck (h : X.IsStretchedRight G G') :
    LongNeck T' s (T''.stretch G') s' (T.stretch G) r where
  left := X.left
  right := X.right
  time := X.time
  pos := X.pos
  isNeckTime := X.isNeckTime.stretch_of_eventually fun _ => h.eventually_time_eq
  isNeckTime_left := X.isNeckTime_left
  isNeckTime_right := X.isNeckTime_right.stretch_of_eventually h.eventually_eq
  isNeckHalf_left := { X.isNeckHalf_left with
    mfderiv_frame := fun i x hx => by
      refine (X.isNeckHalf_left.mfderiv_frame i x hx).trans ?_
      show _ = ∑ l, G.toFun (X.left x) i l • T.frame l (X.left x)
      rw [h.left x hx]
      simp [Matrix.one_apply] }
  isNeckHalf_right := { X.isNeckHalf_right with
    toIsIdentification := X.isNeckHalf_right.toIsIdentification.stretch h.right }

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  (h : X.IsStretchedRight G G')

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  (hG' : ∀ x, 0 < W''.time x → G'.toFun x = 1)

/-- **The ends are joined** in the neck for the other metric. -/
theorem JoinsEnds.stretchRight (hX : X.JoinsEnds F W' W'') :
    h.neck.JoinsEnds (F.stretch G) W' (W''.stretch le_rfl hG') where
  isIdentification_left := h.isIdentification_left hX.isIdentification_left
  isIdentification_right := hX.isIdentification_right.stretch h.right
  isEndTime_left := hX.isEndTime_left
  isEndTime_right :=
    { toIsNeckTime := h.neck.isNeckTime_right
      apply_map := fun k p hp => (congrArg s' (W''.stretch_map_zero hG' (.inl k) p)).trans
        (hX.isEndTime_right.apply_map k p (((W''.endAt (.inl k)).mem_source_map p).2
          ((((W''.stretch le_rfl hG').endAt (.inl k)).mem_source_map p).1 hp)))
      eq_neg_one := fun x hx => hX.isEndTime_right.eq_neg_one x fun hx' => hx <| by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
        have h1 := ((W''.stretch le_rfl hG').endAt (.inl k)).map.map_source
          ((((W''.stretch le_rfl hG').endAt (.inl k)).mem_source_map _).2
            (((W''.endAt (.inl k)).mem_source_map _).1 ((W''.endAt (.inl k)).map.map_target hk)))
        rw [W''.stretch_map_zero hG', (W''.endAt (.inl k)).map.right_inv hk] at h1
        exact mem_iUnion.2 ⟨k, h1⟩ }
  apply_neck k t y ht := (hX.apply_neck k t y ht).trans
    (congrArg X.right (W''.stretch_map_zero hG' (.inl k) _).symm)

/-- **The other ends** for the other metric. -/
theorem HasOuterEnds.stretchRight (hW : X.HasOuterEnds W' W'' W)
    (hG : ∀ x, 0 < W.time x → G.toFun x = 1) :
    h.neck.HasOuterEnds W' (W''.stretch le_rfl hG') (W.stretch le_rfl hG) where
  apply_left k p hp := (W.stretch_map_zero hG (.inl k) p).trans (hW.apply_left k p hp)
  apply_right k p hp := (W.stretch_map_zero hG (.inr k) p).trans ((hW.apply_right k p hp).trans
    (congrArg X.right (W''.stretch_map_zero hG' (.inr k) p).symm))

end Ends

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  {Λ' Λ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ'']

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Connections with respect to the first metric. -/
private theorem isConnection_inv {A : M → FormSpace} (hA : (F.stretch G).IsConnection A) :
    F.IsConnection (G.inv.components A) :=
  (F.isConnection_components G).1 (by rwa [G.components_components_inv])

/-- **Glued problems** with respect to the other metric. -/
theorem IsGluedProblem.stretchRight {P : Problem F.theory (Λ' × Λ'') (Unit × Unit)}
    {P' : Problem F'.theory Λ' Unit} {P'' : Problem F''.theory Λ'' Unit}
    (hP : X.IsGluedProblem P P' P'') :
    h.neck.IsGluedProblem (P.rebase G) P' (P''.rebase G') where
  left :=
    { isIdentification := h.isIdentification_left hP.left.isIdentification
      metric_eq := fun l x hx => by
        show (P.metric l).toFun (X.left x) * (G.toFun (X.left x))⁻¹ = _
        rw [h.left x (X.isNeckHalf_left.source_eq.superset hx), inv_one, mul_one]
        exact hP.left.metric_eq l hx
      term_eq := fun l A A' x hA hA' hx hAA' =>
        hP.left.term_eq l (isConnection_inv hA) hA' hx fun y hy => by
          have h1 : y ∈ X.left.source := X.isNeckHalf_left.source_eq.superset
            ((le_max_right 0 (s y)).trans_lt (hy.trans_lt (max_lt (by linarith [X.pos]) hx)))
          refine (G.inv.components_of_eq_one A ?_).trans (hAA' y hy)
          show (G.toFun (X.left y))⁻¹ = 1
          rw [h.left y h1, inv_one]
      condition_eq := fun l A A' _ _ _ => rfl }
  right :=
    { isIdentification := hP.right.isIdentification.stretch h.right
      metric_eq := fun l x hx => congrArg₂ (fun B B' : Matrix (Fin 4) (Fin 4) ℝ => B * B'⁻¹)
        (hP.right.metric_eq l hx) (h.right x (X.isNeckHalf_right.source_eq.superset hx))
      term_eq := fun l A A' x hA hA' hx hAA' =>
        hP.right.term_eq l (isConnection_inv hA) (isConnection_inv hA') hx fun y hy => by
          have h1 : y ∈ X.right.source := X.isNeckHalf_right.source_eq.superset
            ((le_max_right 0 (s' y)).trans_lt (hy.trans_lt (max_lt (by linarith [X.pos]) hx)))
          exact congrArg₂ (fun (B : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) =>
            (WithLp.toLp 2 fun i => ∑ j, B⁻¹ i j • a j : FormSpace)) (h.right y h1) (hAA' y hy)
      condition_eq := fun l A A' _ _ _ => rfl }

end LongNeck

end FurtherProofs.InstantonKnot
