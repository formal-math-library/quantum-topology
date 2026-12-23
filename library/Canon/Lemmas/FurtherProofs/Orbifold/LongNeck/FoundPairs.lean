/-
Limits on the two halves of one long neck can be joined.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CalmHalves
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearLimits

/-!
# Limits on the halves of one neck can be joined

On manifolds with one longer and longer neck let connections converge on both halves with no loss.
The gauge transformations of the halves which carry them to the limits have a quotient in the middle
of the neck.  It is near to each gauge transformation between the limits, up to the sign, and those
near one extend to the halves.  So the limits can be joined, also if the ends do not meet all
strata.

## Main result

* `FurtherProofs.Orbifold.LongNeck.canBeJoined_of_isCalmLimit`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η]
  [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

omit [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [T2Space L] [Finite η]
  [Finite κ] in
/-- A gauge transformation of one half, which is defined up to beyond the middle of the neck, is
held there. -/
private theorem exists_held {δ : ℝ} {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {r : ℝ} (hr : 1 < r) {u : L → ℍ[ℝ]}
    (hu : ∀ x, s x < r + 1 → F'.IsSmoothAt u x ∧ ‖u x‖ = 1) :
    ∃ g ∈ F'.gaugeGroup, ∃ v : ∀ k, (Sum.elim K N k).Slice → ℍ[ℝ],
      (∀ k, v k ∈ (Sum.elim K N k).bundle.gaugeGroup) ∧
      (∀ k t y, 2 < Sum.elim (fun _ => δ) ε k * t → g ((W.endAt k).map (t, y)) = v k y) ∧
      ∀ k y, v (.inl k) y = (u ((W.endAt (.inl k)).map (δ * (r + 3), y)))⁻¹ := by
  obtain ⟨g, hg, hgu⟩ := exists_mem_gaugeGroup_held (Φ := W.toEnd) W.isEndSystem
    (c := fun _ => r + 3) (w := fun x => (u x)⁻¹) (fun _ => by linarith) fun x hx => by
      have h1 := hu x (hs.lt_of_lt (by linarith) (by
        rcases le_or_gt (W.time x) 0 with h0 | h0
        · linarith
        · obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq h0
          linarith [hx k ((W.endAt k).map.map_source hq)]))
      exact ⟨isSmoothAt_inv h1.1 (norm_ne_zero_iff.1 (by rw [h1.2]; exact one_ne_zero)),
        by rw [norm_inv, h1.2, inv_one]⟩
  exact ⟨g, hg, _, fun k => (hgu k).1, fun k t y ht => (hgu k).2 t y (le_of_lt ht), fun k y => rfl⟩

/-- **Limits on the halves of one neck can be joined.** -/
theorem LongNeck.canBeJoined_of_isCalmLimit [Subsingleton η]
    [∀ k, ConnectedSpace (Sum.elim K N k).Slice] [∀ k, ConnectedSpace (Sum.elim K N' k).Slice]
    {l : Ultrafilter ι} (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hN : ∀ k, (Sum.elim K N k).term.IsRegular) (hN' : ∀ k, (Sum.elim K N' k).term.IsRegular)
    {A : ∀ i, M i → FormSpace} {B : ι → L → FormSpace} {B' : ι → R → FormSpace}
    (hB : ∀ i x, s x < r i + 1 → B i =ᶠ[𝓝 x] A i ∘ (X i).left)
    (hB' : ∀ i x, s' x < r i + 1 → B' i =ᶠ[𝓝 x] A i ∘ (X i).right) {a : L → FormSpace}
    {b : R → FormSpace} {x : ∀ k, (Sum.elim K N k).CriticalClass}
    {y : ∀ k, (Sum.elim K N' k).CriticalClass} (ha : W'.IsCalmLimit l r B a x s)
    (hb : W''.IsCalmLimit l r B' b y s') : W'.CanBeJoined W'' a b := by
  rintro _ _ C C' ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩ hC hC' h hh hCC'
  have hK (k : η) : ConnectedSpace (K k).Slice :=
    ‹∀ k, ConnectedSpace (Sum.elim K N k).Slice› (.inl k)
  obtain ⟨i₀⟩ := l.neBot.nonempty
  -- the limit of the right half has a gap on the neck
  obtain ⟨g, hg, D, -, hD⟩ := W''.exists_isAsymptotic hN' hb.isConnection_limit
    hb.mem_withLimits hb.exists_isSolutionAfter
  obtain ⟨D', hD', -⟩ := hD.exists_isCritical (hb.isConnection_limit.gaugeTransform hg) hN'
    (.trans (.symm ⟨g, hg, rfl⟩) ⟨g₂, hg₂, rfl⟩) hC'
  obtain ⟨δ, hδ, hs⟩ := LongNeck.exists_signs hr hX hC hC'
    (hb.isConnection_limit.gaugeTransform hg₂) hh hCC'
    (fun k => hD' (.inl k) ▸ (hN' (.inl k)).exists_hasGap (D' (.inl k)).2) one_half_pos
  obtain ⟨i, hs, hu, hv, hr1⟩ := (hs.and ((ha.eventually_isQuiet (hX i₀).isEndTime_left hN hr 1
    hδ).and ((hb.eventually_isQuiet (hX i₀).isEndTime_right hN' hr 1 hδ).and
      (hr.eventually_gt_atTop 1)))).exists
  obtain ⟨_, rfl, u, hu, -⟩ := hu.gaugeTransform (measurableSet_lt
    (X i).isNeckTime_left.contMDiff.continuous.measurable measurable_const) hg₁ fun x hx =>
      (hB i x hx).eq_of_nhds.symm
  obtain ⟨_, rfl, v, hv, -⟩ := hv.gaugeTransform (measurableSet_lt
    (X i).isNeckTime_right.contMDiff.continuous.measurable measurable_const) hg₂ fun x hx =>
      (hB' i x hx).eq_of_nhds.symm
  obtain ⟨ς, hς⟩ := hs (A i) u v hu hv
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ∀ k, ς k = σ := by
    rcases isEmpty_or_nonempty η with h0 | ⟨⟨k⟩⟩
    · exact ⟨1, fun k => isEmptyElim k⟩
    · exact ⟨ς k, fun k' => congrArg ς (Subsingleton.elim k' k)⟩
  -- both gauge transformations are held at the middle of the neck
  obtain ⟨p, hp, w, hw, hpw, hwu⟩ := exists_held (hX i).isEndTime_left hr1
    fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩
  obtain ⟨p', hp', w', hw', hpw', hwv⟩ := exists_held (hX i).isEndTime_right hr1
    fun x hx => ⟨(hv x hx).1, (hv x hx).2.1⟩
  -- there the quotient is near to one
  set f : ∀ k, (Sum.elim K N' k).Slice → ℍ[ℝ] := fun
    | .inl k => fun y => σ • ((w' (.inl k) y)⁻¹ * (h k y)⁻¹ * w (.inl k) y)
    | .inr _ => 1
  have hf : ∀ k, f k ∈ (Sum.elim K N' k).bundle.gaugeGroup
    | .inl k => sign_smul_mem_gaugeGroup (.const σ) (mul_mem (mul_mem
        (inv_mem_gaugeGroup (hw' (.inl k))) (inv_mem_gaugeGroup (hh k))) (hw (.inl k)))
    | .inr _ => one_mem _
  have hf1 : ∀ k y, ‖f k y - 1‖ < 1
    | .inl k, y => by
      have h1 := hς k (r i + 3) y (by rw [sub_self, abs_zero]; exact one_pos)
      rw [hσ, show r i + 3 - (2 * r i + 6) = -1 * (r i + 3) by ring] at h1
      have h2 := hwu k y
      rw [one_mul] at h2
      have h3 : ‖w (.inl k) y‖ = 1 := (hw (.inl k)).2 y
      have h4 := (hh k).2 y
      have h5 := hwv k y
      show ‖σ • ((w' (.inl k) y)⁻¹ * (h k y)⁻¹ * w (.inl k) y) - 1‖ < 1
      rw [h2, norm_inv, inv_eq_one] at h3
      rw [h2, h5, inv_inv]
      generalize u _ = U at h1 h3 ⊢
      generalize v _ = V at h1 ⊢
      generalize h k y = d at h1 h4 ⊢
      have h6 : σ • (V * d⁻¹ * U⁻¹) - 1 = -(U * d - σ • V) * (d⁻¹ * U⁻¹) := by
        rw [neg_sub, sub_mul, smul_mul_assoc, mul_assoc V, mul_assoc U, mul_inv_cancel_left₀
          (norm_ne_zero_iff.1 (by rw [h4]; exact one_ne_zero)), mul_inv_cancel₀
            (norm_ne_zero_iff.1 (by rw [h3]; exact one_ne_zero))]
      rw [h6, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv, h3, h4, inv_one, mul_one, mul_one]
      exact h1.trans_lt one_half_lt_one
    | .inr _, y => by
      show ‖(1 : ℍ[ℝ]) - 1‖ < 1
      rw [sub_self, norm_zero]
      exact one_pos
  obtain ⟨g', hg', hgf⟩ := exists_mem_gaugeGroup_map_eq (Φ := W''.toEnd) W''.isEndSystem hf hf1
  refine ⟨_, sign_smul_mem_gaugeGroup (.const σ) hp, p' * g', mul_mem hp' hg',
    fun k y => σ • w k y, fun k y => w' k y * f k y, 2, fun k => sign_smul_mem_gaugeGroup (.const σ)
      (hw k), fun k => mul_mem (hw' k) (hf k), fun k t y ht => congrArg (σ • ·) (hpw k t y ht),
        fun k t y ht => congrArg₂ (· * ·) (hpw' k t y ht) (hgf k (t, y)
          (((W''.endAt k).mem_source_map _).2 (two_pos.trans ht)) (le_of_lt ht)), fun k y => ?_⟩
  show σ • w (.inl k) y = h k y * (w' (.inl k) y * σ • ((w' (.inl k) y)⁻¹ * (h k y)⁻¹ *
    w (.inl k) y))
  rw [mul_smul_comm, mul_smul_comm, mul_assoc,
    mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup (hw' (.inl k)) y),
    mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup (hh k) y)]

end FurtherProofs.Orbifold
