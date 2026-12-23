/-
The form of a surface which crosses a long neck, cut off on the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JointField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FieldIntegrand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldFormComap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereBivector

/-!
# Surfaces which cross long necks

Let a surface in a closed four-manifold cross a long neck.  If it is cut off on the neck, the
two-forms of both parts belong to the halves.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.sideCut X D`: the cut-off at the time `D` from both
  sides.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsJointField.surfaceForm_eq`: the forms of both parts.
* `FurtherProofs.InstantonKnot.IsEndTime.exists_isIntegrand`: they can be integrated over
  solutions on the halves.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- The forms of two surfaces. -/
theorem QuaternionBundle.ConnectionField.surfaceForm_add {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O : Set M}
    (θ : F.ConnectionField 𝒟 O) (β β' : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :
    θ.surfaceForm (fun x => β x + β' x) = θ.surfaceForm β + θ.surfaceForm β' := by
  funext A
  refine AlternatingMap.ext fun a => (congrArg (linearIntegral _) (funext fun x => ?_)).trans
    (map_add _ _ _)
  simp [add_smul, Finset.sum_add_distrib, alternate_apply]
  ring

omit [MeasurableSpace M] [BorelSpace M] in
/-- A surface which is cut off after the time `D`. -/
theorem tsupport_halfCut_subset {f : M → ℝ} (hf : Continuous f) {D : ℝ} (c : ℝ) :
    tsupport (fun x => surfaceBivector (c * halfCut (f x - D))) ⊆ {x | f x ≤ D + 3 / 2} := by
  refine closure_minimal (fun x hx => ?_) (isClosed_le hf continuous_const)
  show f x ≤ D + 3 / 2
  by_contra! h
  refine hx ?_
  show surfaceBivector _ = 0
  rw [PropertyP.halfCut_eq_zero (by linarith), mul_zero]
  ext i j
  simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A surface which is cut off after the time `D`, if the part before this time is compact. -/
theorem MetricFrame.HasPlaneFactor.isBivector_halfCut {T : MetricFrame I M 4} {κ : M → ℝ}
    (hT : T.HasPlaneFactor κ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {C : Set M}
    (hC : IsCompact C) (hC' : IsClosed C) {D : ℝ} (h : ∀ x, f x < D + 2 → x ∈ C) (c : ℝ) :
    IsBivector T fun x => surfaceBivector (c * halfCut (f x - D)) := by
  refine hT.isBivector (contMDiff_const.mul (PropertyP.contDiff_halfCut.comp_contMDiff
    (hf.sub contMDiff_const))) (.intro' hC hC' fun x hx => ?_)
  rw [PropertyP.halfCut_eq_zero (by linarith [not_lt.1 (mt (h x) hx)]), mul_zero]

namespace LongNeck

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [SigmaCompactSpace L]
  [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {𝒟 : Set (M → FormSpace)}
  {𝒟' : Set (L → FormSpace)} {O : Set M} {O' : Set L}

/-- The form of a part of a surface in the left half is that of this half. -/
private theorem surfaceForm_eq_comap {X : LongNeck T' s T'' s' T r}
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (hr : 2 ≤ r)
    {θ : F.ConnectionField 𝒟 O} {θ' : F'.ConnectionField 𝒟' O'} (hO : IsOpen O) (hO' : IsOpen O')
    (hs : ∀ x ∈ O', s x < r + 1) (h : ∀ x ∈ O', X.left x ∈ O ∧
      (θ'.toFun x).IsCarried X.left (X.leftSection FormSpace) (θ.toFun (X.left x)))
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    {β' : L → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hβ : IsBivector T β) (hβ' : IsBivector T' β') (hβO' : tsupport β' ⊆ O')
    (hβO : tsupport β ⊆ X.left '' O') (hββ' : ∀ x ∈ X.left.source, β' x = β (X.left x))
    {A : M → FormSpace} {a : Fin 2 → M → FormSpace} (hA : A ∈ 𝒟) (h𝒟 : F.IsNeighbourhood 𝒟 A)
    (hA' : X.leftSection FormSpace A ∈ 𝒟') (ha : ∀ i, F.IsConnection (a i)) :
    θ.surfaceForm β A a = (θ'.surfaceForm β').comap (X.leftSection FormSpace) A a := by
  have hs' := X.isNeckTime_left
  have hsource (x : L) (hx : x ∈ O') : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact (hs x hx).trans_le (by linarith)
  refine (ConnectionField.surfaceForm_eq_of_isIdentification hX θ θ' hβ hβ' hO
    (hβO.trans (image_subset_iff.2 fun x hx => (h x hx).1))
    (fun x hx => ⟨hβO' hx, hsource x (hβO' hx)⟩)
    (hβO.trans (image_subset_iff.2 fun x hx => X.left.map_source (hsource x hx))) hββ' hA h𝒟 hA' ha
    (fun i => X.isNeckHalf_left.isConnection_toHalf hX hs' hr (ha i))
    (fun x hx => hs'.toHalf_eventuallyEq (hs x (hβO' hx)))
    (fun i x hx => X.leftSection_apply _ (hs x (hβO' hx)).le) (fun i x hx => ?_)
    fun x hx => ?_).symm
  · filter_upwards [hO'.mem_nhds (hβO' hx)] with y hy
    rw [(h y hy).2.form_eq]
    rfl
  · rw [(h x (hβO' hx)).2.curvature_eq]
    rfl

/-- The part of a surface up to the time `D` on the neck. -/
private theorem surfaceForm_halfCut [CompactSpace M] {X : LongNeck T' s T'' s' T r} {κ₁ : M → ℝ}
    {κ₂ : L → ℝ} (hT : T.HasPlaneFactor κ₁) (hT' : T'.HasPlaneFactor κ₂)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {D : ℝ} (hD : 0 ≤ D)
    (hr : D + 2 ≤ r) (hO' : IsOpen O') {C : Set L} (hC : IsCompact C) (hC' : IsClosed C)
    (hOC : O' ⊆ C) (hs : ∀ x, x ∈ O' ↔ s x < D + 2)
    {θ : F.ConnectionField 𝒟 univ} {θ' : F'.ConnectionField 𝒟' O'}
    (h : ∀ x ∈ O', (θ'.toFun x).IsCarried X.left (X.leftSection FormSpace) (θ.toFun (X.left x)))
    {A : M → FormSpace} {a : Fin 2 → M → FormSpace} (hA : A ∈ 𝒟) (h𝒟 : F.IsNeighbourhood 𝒟 A)
    (hA' : X.leftSection FormSpace A ∈ 𝒟') (ha : ∀ i, F.IsConnection (a i)) (c : ℝ) :
    θ.surfaceForm (fun x => surfaceBivector (c * halfCut (r + X.time x - D))) A a =
      (θ'.surfaceForm fun x => surfaceBivector (c * halfCut (s x - D))).comap
        (X.leftSection FormSpace) A a := by
  have h1 := X.isNeckTime_left.contMDiff
  have h2 : ContMDiff I 𝓘(ℝ) ∞ fun x => r + X.time x := contMDiff_const.add X.isNeckTime.contMDiff
  have h5 (x : L) (hx : s x ≤ D + 3 / 2) : x ∈ O' := (hs x).2 (by linarith)
  refine surfaceForm_eq_comap hX (by linarith) isOpen_univ hO' (fun x hx => ((hs x).1 hx).trans_le
    (by linarith)) (fun x hx => ⟨mem_univ _, h x hx⟩)
    (hT.isBivector_halfCut h2 isCompact_univ isClosed_univ (fun _ _ => mem_univ _) c)
    (hT'.isBivector_halfCut h1 hC hC' (fun x hx => hOC ((hs x).2 hx)) c)
    (fun x hx => h5 x (tsupport_halfCut_subset h1.continuous c hx)) (fun x hx => ?_)
    (fun x hx => ?_) hA h𝒟 hA' ha
  · have h6 : r + X.time x ≤ D + 3 / 2 := tsupport_halfCut_subset h2.continuous c hx
    have h7 : x ∈ X.left.target := X.isNeckHalf_left.target_eq ▸ (by
      show X.time x < r
      linarith)
    have h8 := X.left.map_target h7
    rw [X.isNeckHalf_left.source_eq] at h8
    have h9 := X.isNeckHalf_left.apply_eq _ h8
    rw [X.left.right_inv h7] at h9
    exact ⟨X.left.symm x, h5 _ (by linarith), X.left.right_inv h7⟩
  · rw [X.isNeckHalf_left.source_eq] at hx
    rw [X.isNeckHalf_left.apply_eq x hx, add_sub_cancel]

/-- A function which is one on both halves up to the time `D` on the neck and zero in the middle of
the neck. -/
def sideCut (X : LongNeck T' s T'' s' T r) (D : ℝ) (x : M) : ℝ :=
  halfCut (r + X.time x - D) + halfCut (r + X.swap.time x - D)

end LongNeck

section Joint

variable [CompactSpace M] [I.Boundaryless] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [SigmaCompactSpace L]
  [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [IsEmpty κ]
  [IsEmpty κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **The forms of both parts of a surface** which is cut off on the neck belong to the halves. -/
theorem LongNeck.IsJointField.surfaceForm_eq {X : LongNeck T' s T'' s' T r}
    (hX : X.JoinsEnds F W' W'') {κ₀ : M → ℝ} {κ₁ : L → ℝ} {κ₂ : R → ℝ} (hT : T.HasPlaneFactor κ₀)
    (hT' : T'.HasPlaneFactor κ₁) (hT'' : T''.HasPlaneFactor κ₂) {a b : ℝ}
    {θ' : W'.SliceFields a b} {θ'' : W''.SliceFields a b}
    {θ : F.ConnectionField (X.sliceIrreducibles F W' a) univ} (h : X.IsJointField θ' θ'' θ)
    (ha : 3 < a) (har : a + 1 ≤ r) {D : ℝ} (hD : 0 ≤ D) (hbD : b ≤ D + 5) (hDr : D + 2 ≤ r)
    {A : M → FormSpace} (hA : A ∈ X.sliceIrreducibles F W' a) {v : Fin 2 → M → FormSpace}
    (hv : ∀ i, F.IsConnection (v i)) (c : ℝ) :
    θ.surfaceForm (fun x => surfaceBivector (c * halfCut (r + X.time x - D))) A v =
        (θ'.surfaceForm (fun x => surfaceBivector (c * halfCut (s x - D))) hbD).comap
          (X.leftSection FormSpace) A v ∧
      θ.surfaceForm (fun x => surfaceBivector (c * halfCut (r + X.swap.time x - D))) A v =
        (θ''.surfaceForm (fun x => surfaceBivector (c * halfCut (s' x - D))) hbD).comap
          (X.swap.leftSection FormSpace) A v := by
  have h1 (x : L) : W'.time x < D + 5 ↔ s x < D + 2 :=
    ⟨fun hx => hX.isEndTime_left.lt_of_lt (by linarith) (by linarith),
      fun hx => (hX.isEndTime_left.time_lt (by linarith) hx).trans_eq (by ring)⟩
  have h2 (x : R) : W''.time x < D + 5 ↔ s' x < D + 2 :=
    ⟨fun hx => hX.isEndTime_right.lt_of_lt (by linarith) (by linarith),
      fun hx => (hX.isEndTime_right.time_lt (by linarith) hx).trans_eq (by ring)⟩
  have h3 := hX.isNeighbourhood_sliceIrreducibles ha hA
  have h4 := hX.leftSection_mem ha hA har (D := D + 5) (by linarith)
  have h5 := hX.rightSection_mem ha hA har (D := D + 5) (by linarith)
  constructor
  · refine (surfaceForm_halfCut hT hT' hX.isIdentification_left hD hDr
      (isOpen_lt W'.isEndSystem.contMDiff.continuous continuous_const)
      (W'.isEndSystem.isCompact_le (D + 5))
      (isClosed_le W'.isEndSystem.contMDiff.continuous continuous_const)
      (ofPred_subset_ofPred.2 fun x => le_of_lt) h1
      (fun x hx => h.left hbD (by linarith) hx) hA h3 h4 hv c).trans
        (θ'.surfaceForm_apply hbD ((tsupport_halfCut_subset
          X.isNeckTime_left.contMDiff.continuous c).trans fun x hx => (h1 x).2 ?_) h4.1 h4.2
            fun i => X.isNeckHalf_left.isConnection_toHalf hX.isIdentification_left
              X.isNeckTime_left (by linarith) (hv i)).symm
    linarith [show s x ≤ D + 3 / 2 from hx]
  · refine (surfaceForm_halfCut (X := X.swap) hT hT'' hX.isIdentification_right hD hDr
      (isOpen_lt W''.isEndSystem.contMDiff.continuous continuous_const)
      (W''.isEndSystem.isCompact_le (D + 5))
      (isClosed_le W''.isEndSystem.contMDiff.continuous continuous_const)
      (ofPred_subset_ofPred.2 fun x => le_of_lt) h2
      (fun x hx => h.right hbD (by linarith) hx) hA h3 h5 hv c).trans
        (θ''.surfaceForm_apply hbD ((tsupport_halfCut_subset
          X.isNeckTime_right.contMDiff.continuous c).trans fun x hx => (h2 x).2 ?_) h5.1 h5.2
            fun i => X.isNeckHalf_right.isConnection_toHalf hX.isIdentification_right
              X.isNeckTime_right (by linarith) (hv i)).symm
    linarith [show s' x ≤ D + 3 / 2 from hx]

end Joint

/-- **The forms of surfaces which are cut off on the end** can be integrated. -/
theorem IsEndTime.exists_isIntegrand [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ : Type*} [IsEmpty κ]
    {K : η → SliceDatum J} {N : κ → SliceDatum J} {ε : κ → ℝ} {σ : ℝ}
    {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)} {s : M → ℝ}
    (h : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {κ₀ : M → ℝ} (hT : T.HasPlaneFactor κ₀)
    {a b : ℝ} (θ : W.SliceFields a b) (ha : 0 ≤ a) {D : ℝ} (hD : 0 ≤ D) (hbD : b ≤ D + 5)
    {S : Set (M → FormSpace)} (hS : ∀ A ∈ S, F.IsNeighbourhood (W.irreducibleOn (Icc a (D + 5))) A)
    (c : ℝ) : ∃ Ω', F.IsIntegrand S
      (θ.surfaceForm (fun x => surfaceBivector (c * halfCut (s x - D))) hbD) Ω' := by
  have h1 (x : M) (hx : s x < D + 2) : W.time x < D + 5 :=
    (h.time_lt (by linarith) hx).trans_eq (by ring)
  refine θ.exists_isIntegrand hbD ((tsupport_halfCut_subset h.contMDiff.continuous c).trans
    fun x hx => h1 x ?_) ha (hT.isBivector_halfCut h.contMDiff (W.isEndSystem.isCompact_le (D + 5))
      (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const) (fun x hx => (h1 x hx).le)
        c) hS
  linarith [show s x ≤ D + 3 / 2 from hx]

end FurtherProofs.InstantonKnot
