/-
Ends of different kinds put together for the compactness theorem.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnionEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarOut

/-!
# Unions of quiet ends

If compactness has what it needs on two parts of the ends, then on both together: the models are the
sums of the models of the parts, connections are cut off on one part after the other, and gauge
transformations are multiplied.  If this holds for all ends of the manifold, then the manifold has
quiet ends.

## Main results

* `FurtherProofs.PropertyP.IsQuietPart.exists_forall_isCut`: far out a changed connection solves
  the same equation.
* `FurtherProofs.PropertyP.IsQuietPart.union`: two parts of the ends.
* `FurtherProofs.PropertyP.IsQuietPart.hasQuietEnds`: all ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Time

variable {M : Type*} {τ₁ τ₂ τ : M → ℝ} {B₁ B₂ : Fin 4 → M → ℍ[ℝ]} {x : M}

/-- The sum of two forms, each of them cut off before the time of its part. -/
def joinForm (τ₁ τ₂ : M → ℝ) (B₁ B₂ : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (x : M) : ℍ[ℝ] :=
  Real.smoothTransition (τ₁ x) • B₁ i x + Real.smoothTransition (τ₂ x) • B₂ i x

theorem joinForm_comm : joinForm τ₂ τ₁ B₂ B₁ = joinForm τ₁ τ₂ B₁ B₂ :=
  funext fun _ => funext fun _ => add_comm _ _

theorem image2_joinForm_comm (𝓑₁ 𝓑₂ : Set (Fin 4 → M → ℍ[ℝ])) :
    image2 (joinForm τ₂ τ₁) 𝓑₂ 𝓑₁ = image2 (joinForm τ₁ τ₂) 𝓑₁ 𝓑₂ := by
  rw [image2_swap]
  exact image2_congr fun _ _ _ _ => joinForm_comm

theorem IsTimeUnion.joinForm_eq (h : IsTimeUnion τ₁ τ₂ τ) (hx : 1 ≤ τ₁ x) (i : Fin 4) :
    joinForm τ₁ τ₂ B₁ B₂ i x = B₁ i x := by
  rw [joinForm, Real.smoothTransition.one_of_one_le hx,
    Real.smoothTransition.zero_of_nonpos (h.disjoint x (one_pos.trans_le hx)), one_smul, zero_smul,
    add_zero]

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {τ τ₁ τ₂ : M → ℝ} {𝓑 𝓑₁ 𝓑₂ : Set (Fin 4 → M → ℍ[ℝ])} {A A' : Fin 4 → M → ℍ[ℝ]} {t : ℝ}
  {δ δ₁ δ₂ : ℝ≥0}

/-- A connection which is close to the models of both parts is close to the models on a part. -/
theorem IsTimeUnion.isQuiet_left (h : IsTimeUnion τ₁ τ₂ τ) (hτ : Continuous τ₁) (ht : 1 ≤ t)
    (hA : IsQuiet he q τ (image2 (joinForm τ₁ τ₂) 𝓑₁ 𝓑₂) A t δ) : IsQuiet he q τ₁ 𝓑₁ A t δ := by
  have h1 : ∀ x, t < τ₁ x → 1 ≤ τ₁ x ∧ t < τ x := fun x hx =>
    ⟨ht.trans hx.le, hx.trans_eq (h.left x (by linarith)).symm⟩
  obtain ⟨_, ⟨B, hB, B', -, rfl⟩, w, hw, hwA, hwp⟩ := hA.exists_near
  have h2 : ∀ x, t < τ₁ x → toForm (gaugeTransform e w A - B) x =
      toForm (gaugeTransform e w A - joinForm τ₁ τ₂ B B') x := fun x hx => by
    ext i : 1
    exact congrArg (gaugeTransform e w A i x - ·) (h.joinForm_eq (h1 x hx).1 i).symm
  refine ⟨fun x hx => hA.energyDensity_le x (h1 x hx).2, B, hB, w, hw, fun x hx => ?_,
    fun p hp => ?_⟩
  · rw [h2 x hx]
    exact hwA x (h1 x hx).2
  · rw [eLpNorm_congr_ae ((ae_restrict_iff' (isOpen_lt continuous_const hτ).measurableSet).2
      (ae_of_all _ h2))]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => (h1 x hx).2) le_rfl)).trans
      (hwp p hp)

/-- A connection which is close to the models on two parts is close to the models of both. -/
theorem IsTimeUnion.isQuiet (h : IsTimeUnion τ₁ τ₂ τ) (hτ₁ : Continuous τ₁) (hτ₂ : Continuous τ₂)
    (hτG : ∀ (g : G) x, τ₁ (g • x) = τ₁ x) (ht : 1 ≤ t) (h₁ : IsQuiet he q τ₁ 𝓑₁ A t δ₁)
    (h₂ : IsQuiet he q τ₂ 𝓑₂ A t δ₂) :
    IsQuiet he q τ (image2 (joinForm τ₁ τ₂) 𝓑₁ 𝓑₂) A t (δ₁ + δ₂) := by
  classical
  obtain ⟨B₁, hB₁, w₁, hw₁, hwA₁, hwp₁⟩ := h₁.exists_near
  obtain ⟨B₂, hB₂, w₂, hw₂, hwA₂, hwp₂⟩ := h₂.exists_near
  have hor : ∀ x, t < τ x → t < τ₁ x ∨ t < τ₂ x := fun x hx => by
    refine (h.pos_or_pos x (ht.trans_lt hx)).imp (fun h1 => ?_) fun h1 => ?_
    · rwa [← h.left x h1]
    · rwa [← h.right x h1]
  set w : M → ℍ[ℝ] := fun x => if 0 < τ₁ x then w₁ x else w₂ x with hw
  have hw1 : ∀ x, 0 < τ₁ x → w =ᶠ[𝓝 x] w₁ := fun x hx => by
    filter_upwards [hτ₁.continuousAt.eventually_const_lt hx] with y hy using if_pos hy
  have hw2 : ∀ x, 0 < τ₂ x → w =ᶠ[𝓝 x] w₂ := fun x hx => by
    filter_upwards [hτ₂.continuousAt.eventually_const_lt hx] with y hy
      using if_neg (h.symm.disjoint y hy).not_gt
  have hf1 : ∀ x, t < τ₁ x → toForm (gaugeTransform e w A - joinForm τ₁ τ₂ B₁ B₂) x =
      toForm (gaugeTransform e w₁ A - B₁) x := fun x hx => by
    ext i : 1
    exact congrArg₂ (· - ·) (gaugeTransform_congr (hw1 x (by linarith)) i)
      (h.joinForm_eq (ht.trans hx.le) i)
  have hf2 : ∀ x, t < τ₂ x → toForm (gaugeTransform e w A - joinForm τ₁ τ₂ B₁ B₂) x =
      toForm (gaugeTransform e w₂ A - B₂) x := fun x hx => by
    ext i : 1
    rw [← joinForm_comm]
    exact congrArg₂ (· - ·) (gaugeTransform_congr (hw2 x (by linarith)) i)
      (h.symm.joinForm_eq (ht.trans hx.le) i)
  refine ⟨fun x hx => ?_, _, mem_image2_of_mem hB₁ hB₂, w, fun g x => ?_, fun x hx => ?_,
    fun p hp => ?_⟩
  · rcases hor x hx with h1 | h1
    · exact (h₁.energyDensity_le x h1).trans (by simp)
    · exact (h₂.energyDensity_le x h1).trans (by simp)
  · by_cases hx : 0 < τ₁ x
    · simp only [hw, hτG, if_pos hx, hw₁ g x]
    · simp only [hw, hτG, if_neg hx, hw₂ g x]
  · rcases hor x hx with h1 | h1
    · obtain ⟨h2, h3, h4⟩ := hwA₁ x h1
      have h5 := hw1 x (by linarith)
      rw [hf1 x h1, h5.eq_of_nhds]
      exact ⟨h2.congr_of_eventuallyEq h5, h3, h4.trans (by simp)⟩
    · obtain ⟨h2, h3, h4⟩ := hwA₂ x h1
      have h5 := hw2 x (by linarith)
      rw [hf2 x h1, h5.eq_of_nhds]
      exact ⟨h2.congr_of_eventuallyEq h5, h3, h4.trans (by simp)⟩
  · have hp1 : 1 ≤ p ∧ p ≠ ⊤ := by rcases hp with rfl | rfl <;> norm_num
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (s' := {x | t < τ₁ x} ∪ {x | t < τ₂ x})
      hor le_rfl)).trans ((eLpNorm_restrict_union_le hp1.1 hp1.2 _ _ _).trans ?_)
    rw [eLpNorm_congr_ae ((ae_restrict_iff' (isOpen_lt continuous_const hτ₁).measurableSet).2
      (ae_of_all _ hf1)), eLpNorm_congr_ae ((ae_restrict_iff' (isOpen_lt continuous_const
        hτ₂).measurableSet).2 (ae_of_all _ hf2)), ENNReal.coe_add]
    exact add_le_add (hwp₁ p hp) (hwp₂ p hp)

variable [BoundarylessManifold I M] [T2Space M] {Z : Set M} {η : ℝ≥0∞}

/-- A connection stays close to the models if it is changed elsewhere. -/
theorem IsCut.isQuiet (h : IsCut he P A A' Z η) (hA : IsConnection I q A) (hτ : Continuous τ)
    (hq : ∀ g, q g ≠ 0) (hZ : ∀ x, t < τ x → x ∉ Z) (hQ : IsQuiet he q τ 𝓑 A t δ) :
    IsQuiet he q τ 𝓑 A' t δ := by
  obtain ⟨u, hu, huA⟩ := h.exists_gauge
  obtain ⟨B, hB, w, hw, hwA, hwp⟩ := hQ.exists_near
  have hu0 : ∀ x, t < τ x → u x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 ((huA x (hZ x hx)).2.1 ▸ one_ne_zero)
  have hui : ∀ x, t < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u⁻¹ x := fun x hx =>
    contMDiffAt_inv (huA x (hZ x hx)).1 (hu0 x hx)
  have h1 : ∀ x, t < τ x → toForm (gaugeTransform e (u⁻¹ * w) A' - B) x =
      toForm (gaugeTransform e w A - B) x := fun x hx => by
    ext i : 1
    refine congrArg (· - B i x) ?_
    have h2 : gaugeTransform e u⁻¹ A' i x = A i x := by
      have h3 : u * u⁻¹ =ᶠ[𝓝 x] 1 := by
        filter_upwards [hτ.continuousAt.eventually_const_lt hx] with y hy
          using mul_inv_cancel₀ (hu0 y hy)
      calc gaugeTransform e u⁻¹ A' i x = gaugeTransform e u⁻¹ (gaugeTransform e u A) i x := by
            simp only [gaugeTransform, (huA x (hZ x hx)).2.2 i]
        _ = gaugeTransform e (u * u⁻¹) A i x :=
            (gaugeTransform_mul_apply ((huA x (hZ x hx)).1.mdifferentiableAt (by simp))
              ((hui x hx).mdifferentiableAt (by simp)) (hu0 x hx) A i).symm
        _ = A i x := by rw [gaugeTransform_congr h3, gaugeTransform_one]
    rw [gaugeTransform_mul_apply ((hui x hx).mdifferentiableAt (by simp))
      ((hwA x hx).1.mdifferentiableAt (by simp)) (inv_ne_zero (hu0 x hx))]
    simp only [gaugeTransform] at h2 ⊢
    rw [h2]
  refine ⟨fun x hx => ?_, B, hB, u⁻¹ * w, hu.inv.mul hq hw, fun x hx => ⟨?_, ?_, ?_⟩,
    fun p hp => ?_⟩
  · rw [h.energyDensity_eq hA (hZ x hx)]
    exact hQ.energyDensity_le x hx
  · exact contDiff_mul.contMDiff.contMDiffAt.comp x ((hui x hx).prodMk_space (hwA x hx).1)
  · rw [Pi.mul_apply, Pi.inv_apply, norm_mul, norm_inv, (huA x (hZ x hx)).2.1, (hwA x hx).2.1,
      inv_one, one_mul]
  · rw [h1 x hx]
    exact (hwA x hx).2.2
  · rw [eLpNorm_congr_ae ((ae_restrict_iff' (isOpen_lt continuous_const hτ).measurableSet).2
      (ae_of_all _ h1))]
    exact hwp p hp

/-- Far out a changed connection solves the same equation. -/
theorem IsQuietPart.exists_forall_isCut (hQ : IsQuietPart he P τ 𝓑) (hτ : Continuous τ) (R : ℝ) :
    ∃ R', R ≤ R' ∧ ∀ (A A' : Fin 4 → M → ℍ[ℝ]) (Z : Set M) (η : ℝ≥0∞), IsConnection I q A →
      IsCut he P A A' Z η → (∀ x ∈ Z, τ x ≤ R) → ∀ x, R' < τ x → ∀ i,
        selfDualCurvature he A i x + P.toFun A i x = 0 →
          selfDualCurvature he A' i x + P.toFun A' i x = 0 := by
  obtain ⟨R', hR'⟩ := hQ.exists_toFun_eq R
  refine ⟨max R R', le_max_left _ _, fun A A' Z η hA h hZ x hx i h0 => ?_⟩
  obtain ⟨u, hu, huZ⟩ := h.exists_gauge
  have huR : ∀ x, R < τ x → _ := fun x hx => huZ x fun hxZ => (hZ x hxZ).not_gt hx
  have h1 := hR' A A' u hA h.isConnection hu huR x ((le_max_right _ _).trans_lt hx) i
  have h2 : ∀ i j, curvature he A' i j x = (u x)⁻¹ * curvature he A i j x * u x := fun i j => by
    have hU : IsOpen {x | R < τ x} := isOpen_lt continuous_const hτ
    have hxU : x ∈ {x | R < τ x} := (le_max_left _ _).trans_lt hx
    rw [← curvature_gaugeTransform_of_contMDiffOn he hU
      (fun y hy => (huR y hy).1.contMDiffWithinAt) (fun y hy => (huR y hy).2.1) hxU
      (fun i => (hA i).1)]
    exact curvature_congr he (fun k => Filter.eventually_of_mem (hU.mem_nhds hxU)
      fun y hy => (huR y hy).2.2 k) i j
  have h3 : selfDualCurvature he A' i x = (u x)⁻¹ * selfDualCurvature he A i x * u x := by
    simp only [selfDualCurvature, selfDual, h2, ← add_mul, ← mul_add]
  rw [h1, h3, ← add_mul, ← mul_add, h0, mul_zero, zero_mul]

/-- **Two parts of the ends together** are quiet if each of them is. -/
theorem IsQuietPart.union (h₁ : IsQuietPart he P τ₁ 𝓑₁) (h₂ : IsQuietPart he P τ₂ 𝓑₂)
    (h : IsTimeUnion τ₁ τ₂ τ) (hτ₁ : Continuous τ₁) (hτ₂ : Continuous τ₂)
    (hτG : ∀ (g : G) x, τ₁ (g • x) = τ₁ x) (hq : ∀ g, q g ≠ 0) :
    IsQuietPart he P τ (image2 (joinForm τ₁ τ₂) 𝓑₁ 𝓑₂) where
  finite := h₁.finite.image2 _ h₂.finite
  continuous := by
    rintro _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩ i
    have hs : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    exact ((hs.comp hτ₁).smul (h₁.continuous B₁ hB₁ i)).add
      ((hs.comp hτ₂).smul (h₂.continuous B₂ hB₂ i))
  exists_norm_le := by
    rintro _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
    obtain ⟨K₁, hK₁⟩ := h₁.exists_norm_le B₁ hB₁
    obtain ⟨K₂, hK₂⟩ := h₂.exists_norm_le B₂ hB₂
    refine ⟨max K₁ K₂, fun i x hx => ?_⟩
    rcases h.pos_or_pos x hx with h3 | h3
    · rw [h.left x h3] at hx
      rw [h.joinForm_eq hx.le]
      exact (hK₁ i x hx).trans (le_max_left _ _)
    · rw [h.right x h3] at hx
      rw [← joinForm_comm, h.symm.joinForm_eq hx.le]
      exact (hK₂ i x hx).trans (le_max_right _ _)
  exists_toFun_eq R := by
    obtain ⟨R₁, hR₁⟩ := h₁.exists_toFun_eq (max R 0)
    obtain ⟨R₂, hR₂⟩ := h₂.exists_toFun_eq (max R 0)
    refine ⟨max 1 (max R₁ R₂), fun A A' u hA hA' hu huA x hx i => ?_⟩
    have hx1 := (le_max_left _ _).trans_lt hx
    have hx2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
    have hx3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
    rcases h.pos_or_pos x hx1 with h3 | h3
    · refine hR₁ A A' u hA hA' hu (fun y hy => huA y ?_) x (by rwa [← h.left x h3]) i
      rw [h.left y ((le_max_right _ _).trans_lt hy)]
      exact (le_max_left _ _).trans_lt hy
    · refine hR₂ A A' u hA hA' hu (fun y hy => huA y ?_) x (by rwa [← h.right x h3]) i
      rw [h.right y ((le_max_right _ _).trans_lt hy)]
      exact (le_max_left _ _).trans_lt hy
  exists_isQuiet := by
    obtain ⟨ε₁, hε₁, H₁⟩ := h₁.exists_isQuiet
    obtain ⟨ε₂, hε₂, H₂⟩ := h₂.exists_isQuiet
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun δ hδ => ?_⟩
    obtain ⟨T₁, hT₁⟩ := H₁ (δ / 2) (half_pos hδ)
    obtain ⟨T₂, hT₂⟩ := H₂ (δ / 2) (half_pos hδ)
    refine ⟨max 1 (max T₁ T₂), fun A t hA ht h0 hE => ?_⟩
    have ht1 := (le_max_left _ _).trans ht
    have hT1 := (le_max_left T₁ T₂).trans (le_max_right 1 _)
    have hT2 := (le_max_right T₁ T₂).trans (le_max_right 1 _)
    have hs1 : ∀ x, t - T₁ < τ₁ x → t - max 1 (max T₁ T₂) < τ x := fun x hx => by
      rw [h.left x (by linarith)]
      linarith
    have hs2 : ∀ x, t - T₂ < τ₂ x → t - max 1 (max T₁ T₂) < τ x := fun x hx => by
      rw [h.right x (by linarith)]
      linarith
    have h3 := h.isQuiet hτ₁ hτ₂ hτG ht1 (hT₁ A t hA (by linarith) (fun x hx => h0 x (hs1 x hx))
      ((lintegral_mono_set hs1).trans (hE.trans (by simp))))
      (hT₂ A t hA (by linarith) (fun x hx => h0 x (hs2 x hx))
        ((lintegral_mono_set hs2).trans (hE.trans (by simp))))
    rwa [add_halves] at h3
  exists_isCut := by
    obtain ⟨ε₁, hε₁, T₁, H₁⟩ := h₁.exists_isCut
    obtain ⟨ε₂, hε₂, T₂, H₂⟩ := h₂.exists_isCut
    obtain ⟨R₁, -, hR₁⟩ := h₁.exists_forall_isCut hτ₁ 0
    obtain ⟨R₂, hR₂0, hR₂⟩ := h₂.exists_forall_isCut hτ₂ 0
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun δ => max (max 2 (R₂ + 2)) (max (T₁ (δ / 2))
      (R₂ + T₂ (δ / 2))), fun η hη A t c hA ht hc h0 hE => ?_⟩
    set T : ℝ≥0 → ℝ := fun δ => max (max 2 (R₂ + 2)) (max (T₁ (δ / 2)) (R₂ + T₂ (δ / 2)))
    have hT2 : ∀ δ, 2 ≤ T δ := fun δ => (le_max_left _ _).trans (le_max_left _ _)
    have hTR : ∀ δ, R₂ + 2 ≤ T δ := fun δ => (le_max_right _ _).trans (le_max_left _ _)
    have hT₁ : ∀ δ, T₁ (δ / 2) ≤ T δ := fun δ => (le_max_left _ _).trans (le_max_right _ _)
    have hT₂ : ∀ δ, R₂ + T₂ (δ / 2) ≤ T δ := fun δ => (le_max_right _ _).trans (le_max_right _ _)
    have hc2 : 2 ≤ c := by linarith [hT2 η]
    have hs1 : ∀ x, t < τ₁ x ∧ τ₁ x < c + T₁ (η / 2) → t < τ x ∧ τ x < c + T η := fun x hx => by
      rw [h.left x (by linarith [hx.1])]
      exact ⟨hx.1, by linarith [hx.2, hT₁ η]⟩
    have hs2 : ∀ x, t + R₂ < τ₂ x ∧ τ₂ x < c + T₂ (η / 2) → t < τ x ∧ τ x < c + T η :=
      fun x hx => by
        rw [h.right x (by linarith [hx.1])]
        exact ⟨by linarith [hx.1], by linarith [hx.2, hT₂ η]⟩
    -- the first part
    obtain ⟨A₁, hA₁, hQ₁, S₁, hS₁⟩ := H₁ (η / 2) (half_pos hη) A t c hA ht
      (by linarith [hT₁ η]) (fun x hx hx' => h0 x (hs1 x ⟨hx, hx'⟩).1 (hs1 x ⟨hx, hx'⟩).2)
      ((lintegral_mono_set hs1).trans (hE.trans (by simp)))
    have hZ₁ : ∀ x ∈ {x | c ≤ τ₁ x}, τ₂ x ≤ 0 := fun x hx =>
      h.disjoint x (two_pos.trans_le (hc2.trans hx))
    -- the second part
    obtain ⟨A₂, hA₂, hQ₂, S₂, hS₂⟩ := H₂ (η / 2) (half_pos hη) A₁ (t + R₂) c hA₁.isConnection
      (by linarith) (by linarith [hT₂ η]) (fun x hx hx' i => hR₂ A A₁ _ _ hA hA₁ hZ₁ x (by linarith)
        i (h0 x (hs2 x ⟨hx, hx'⟩).1 (hs2 x ⟨hx, hx'⟩).2 i))
      ((setLIntegral_congr_fun (((isOpen_lt continuous_const hτ₂).inter
        (isOpen_lt hτ₂ continuous_const)).measurableSet) fun x hx => congrArg ENNReal.ofReal
          (hA₁.energyDensity_eq hA fun hx' => by
            linarith [hZ₁ x hx', show t + R₂ < τ₂ x from hx.1])).trans_le
        ((lintegral_mono_set hs2).trans (hE.trans (by simp))))
    have hZ₂ : ∀ x ∈ {x | c ≤ τ₂ x}, τ₁ x ≤ 0 := fun x hx =>
      h.symm.disjoint x (two_pos.trans_le (hc2.trans hx))
    have hZ : {x | c ≤ τ x} = {x | c ≤ τ₁ x} ∪ {x | c ≤ τ₂ x} := by
      refine Subset.antisymm (fun x (hx : c ≤ τ x) => ?_) (union_subset
        (fun x (hx : c ≤ τ₁ x) => ?_) fun x (hx : c ≤ τ₂ x) => ?_)
      · exact (h.pos_or_pos x (by linarith)).imp (fun h3 => hx.trans_eq (h.left x h3))
          fun h3 => hx.trans_eq (h.right x h3)
      · exact hx.trans_eq (h.left x (by linarith)).symm
      · exact hx.trans_eq (h.right x (by linarith)).symm
    refine ⟨A₂, ?_, fun δ hδ => ?_, ?_⟩
    · have h3 := hA₁.trans hA₂ hq
      rwa [← hZ, ← ENNReal.coe_add, add_halves] at h3
    · have hδ' : η / 2 ≤ δ / 2 := by gcongr
      have h3 := (hQ₁ (δ / 2) hδ').mono (t' := t + T δ) (by linarith [hT₁ δ])
      have h4 := (hQ₂ (δ / 2) hδ').mono (t' := t + T δ) (by linarith [hT₂ δ])
      have h5 := h.isQuiet hτ₁ hτ₂ hτG (by linarith [hT2 δ]) (hA₂.isQuiet hA₁.isConnection hτ₁ hq
        (fun x hx hx' => by linarith [hZ₂ x hx', hT2 δ]) h3) h4
      rwa [add_halves] at h5
    · refine ⟨max 1 (max (max R₁ S₁) S₂), fun x hx i => ?_⟩
      obtain ⟨hx1, hx2⟩ := max_lt_iff.1 hx
      obtain ⟨hx2, hx3⟩ := max_lt_iff.1 hx2
      rcases h.pos_or_pos x hx1 with h3 | h3
      · rw [h.left x h3, max_lt_iff] at hx2
        exact hR₁ A₁ A₂ _ _ hA₁.isConnection hA₂ hZ₂ x hx2.1 i (hS₁ x hx2.2 i)
      · rw [h.right x h3] at hx3
        exact hS₂ x hx3 i
  exists_eLpNorm_le := by
    obtain ⟨δ₁, C₁, hδ₁, H₁⟩ := h₁.exists_eLpNorm_le
    obtain ⟨δ₂, C₂, hδ₂, H₂⟩ := h₂.exists_eLpNorm_le
    refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, fun A t hA ht hQ φ hφ => ?_⟩
    have h3 := H₁ A t hA ht ((h.isQuiet_left hτ₁ ht hQ).mono_right (min_le_left _ _)) φ hφ
    rw [← image2_joinForm_comm] at hQ
    have h4 := H₂ A t hA ht ((h.symm.isQuiet_left hτ₂ ht hQ).mono_right (min_le_right _ _)) φ hφ
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono
      (s' := {x | t + 2 < τ₁ x} ∪ {x | t + 2 < τ₂ x}) (fun x (hx : t + 2 < τ x) => ?_)
      le_rfl)).trans ((eLpNorm_restrict_union_le one_le_two ENNReal.ofNat_ne_top _ _ _).trans ?_)
    · refine (h.pos_or_pos x (by linarith)).imp (fun h5 => ?_) fun h5 => ?_
      · exact hx.trans_eq (h.left x h5)
      · exact hx.trans_eq (h.right x h5)
    · rw [ENNReal.coe_add, add_mul]
      exact add_le_add h3 h4
  exists_mem_gaugeGroup := by
    obtain ⟨δ₁, hδ₁, H₁⟩ := h₁.exists_mem_gaugeGroup
    obtain ⟨δ₂, hδ₂, H₂⟩ := h₂.exists_mem_gaugeGroup
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun A t hA ht hQ => ?_⟩
    obtain ⟨g₁, hg₁, hg₁1, K₁, R₁, hK₁⟩ := H₁ A t hA ht
      ((h.isQuiet_left hτ₁ ht hQ).mono_right (min_le_left _ _))
    rw [← image2_joinForm_comm] at hQ
    obtain ⟨g₂, hg₂, hg₂1, K₂, R₂, hK₂⟩ := H₂ A t hA ht
      ((h.symm.isQuiet_left hτ₂ ht hQ).mono_right (min_le_right _ _))
    refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun x hx => ?_, max K₁ K₂, max 1 (max R₁ R₂),
      fun i x hx => ?_⟩
    · rw [Pi.mul_apply, hg₁1 x (not_lt.1 fun h3 => hx.not_gt (h3.trans_eq (h.left x h3).symm)),
        hg₂1 x (not_lt.1 fun h3 => hx.not_gt (h3.trans_eq (h.right x h3).symm)), one_mul]
    · have hx1 := (le_max_left _ _).trans_lt hx
      have hx2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
      have hx3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
      rcases h.pos_or_pos x hx1 with h3 | h3
      · have h4 : g₁ * g₂ =ᶠ[𝓝 x] g₁ := by
          filter_upwards [hτ₁.continuousAt.eventually_const_lt h3] with y hy
          rw [Pi.mul_apply, hg₂1 y (h.disjoint y hy), mul_one]
        rw [gaugeTransform_congr h4]
        exact (hK₁ i x (by rwa [← h.left x h3])).trans (le_max_left _ _)
      · have h4 : g₁ * g₂ =ᶠ[𝓝 x] g₂ := by
          filter_upwards [hτ₂.continuousAt.eventually_const_lt h3] with y hy
          rw [Pi.mul_apply, hg₁1 y (h.symm.disjoint y hy), one_mul]
        rw [gaugeTransform_congr h4]
        exact (hK₂ i x (by rwa [← h.right x h3])).trans (le_max_right _ _)

/-- **A manifold has quiet ends** if all its ends together are a quiet part and all its components
have ends. -/
theorem IsQuietPart.hasQuietEnds [SigmaCompactSpace M] (h : IsQuietPart he P τ 𝓑) (ht : IsTwist e q)
    (hτ : IsExhaustion e τ)
    (hx : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ x ∈ U, t < τ x) {r : ℝ}
    (hr : HasTranslations e fun x => τ x - r) : HasQuietEnds he P τ 𝓑 where
  toIsQuietPart := h
  exists_hasGap := by
    obtain ⟨δ, C, hδ, H⟩ := h.exists_eLpNorm_le
    refine ⟨δ, hδ, fun t => ?_⟩
    obtain ⟨D, hD⟩ := hτ.exists_hasGap_of_isClopen (q := q) he (hx (max t 1 + 2 + 1))
    exact ⟨D * (1 + C), fun A hA hQ => hD A C hA (H A _ hA (le_max_right t 1)
      (hQ.mono (le_max_left t 1)))⟩
  exists_bounded := by
    obtain ⟨δ, hδ, H⟩ := h.exists_mem_gaugeGroup
    refine ⟨δ, hδ, fun A t hA hQ => ?_⟩
    obtain ⟨g, hg, -, K, R, hK⟩ := H A _ hA (le_max_right t 1) (hQ.mono (le_max_left t 1))
    have h1 : ∀ i, ∃ D, ∀ x, τ x ≤ R → ‖gaugeTransform e g A i x‖ ≤ D := fun i =>
      (hτ.isCompact_le R).exists_bound_of_continuousOn
        (hA.gaugeTransform ht he hg i).1.continuous.continuousOn
    choose D hD using h1
    refine ⟨g, hg, max (∑ i, |D i|) K, fun i x => ?_⟩
    rcases le_or_gt (τ x) R with hx | hx
    · exact ((hD i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))).trans (le_max_left _ _)
    · exact (hK i x hx).trans (le_max_right _ _)
  tendsto_zero A w hA hAK hA0 hw hwA hw2 hw4 hw0 := by
    obtain ⟨K, hK⟩ := hAK
    obtain ⟨S, hS⟩ := hA0
    have hc : ∀ s, IsCompact {x | τ x - r ≤ s} := fun s => by
      simpa only [sub_le_iff_le_add] using hτ.isCompact_le (s + r)
    obtain ⟨N, hN⟩ := hr.exists_structureFunction_le he (hc 1)
    exact hr.tendsto_cocompact_of_sliceEquation (hτ.contMDiff.continuous.sub continuous_const) hc hA
      (R := S - r + 1) (fun x _ => norm_deformationPotential_le (hN x) fun i => hK i x)
      (fun x hx => P.norm_selfDualCurvature_le hA (hS x (by linarith))) hw hwA hw4
      fun x _ => congrFun hw0 x

end FurtherProofs.PropertyP
