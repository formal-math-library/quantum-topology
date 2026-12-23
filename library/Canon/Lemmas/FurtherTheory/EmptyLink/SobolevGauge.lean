/-
Gauge transformations of Sobolev class on a closed three-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints
import Canon.Lemmas.FurtherTheory.EmptyLink.BoundedProduct
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.ExistsMFDerivEq

/-!
# Gauge transformations of Sobolev class on a closed manifold

For the empty link and the trivial bundle the singular connections are the triples of functions of
class `L²_k` on a closed three-manifold.  Their gauge transformations are the maps to the unit
quaternions with derivatives of class `L²_k`, whatever the smooth base connection, and gauge
equivalence is an equivalence relation.

* `FurtherTheory.EmptyLink.isSingularGaugeTransform_iff`: the gauge transformations.
* `FurtherTheory.EmptyLink.isSingularGaugeTransform_symm`,
  `FurtherTheory.EmptyLink.isSingularGaugeTransform_trans`: the equivalence relation.
-/

open Set MeasureTheory Module Manifold InstantonFloer
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

section WeakDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {he : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On a closed manifold a function with a weak derivative along a field of a frame is locally
integrable. -/
theorem locallyIntegrable_of_isWeakFrameDeriv {i : ι} {f g : M → V}
    (h : IsWeakFrameDeriv he i f g) : LocallyIntegrable f (frameVolume e) := by
  intro x
  let L : E →ₗ[ℝ] ℝ := (he.toBasisAt (mem_univ x)).coord i
  have hL : L (e i x) = 1 := by
    have h0 := he.toBasisAt_coe (mem_univ x) i
    show (he.toBasisAt (mem_univ x)).coord i (e i x) = 1
    rw [← h0, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  let L' : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  obtain ⟨φ, hφ⟩ := exists_contMDiffMap_mfderiv_eq x L'
  have hφ' : frameDeriv e i φ x = 1 :=
    (congrArg (fun T : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ => T (e i x)) hφ).trans hL
  set w : M → ℝ := fun y => φ y + -φ x
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w := φ.contMDiff.add contMDiff_const
  set c : M → ℝ := fun y => frameDeriv e i w y + frameDivergence he i y * w y
  have hcc : Continuous c :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw
      (by simp)).add ((continuous_frameDivergence he i).mul hw.continuous)
  have hcx : c x = 1 := by
    have h0 : frameDeriv e i w x = 1 := by
      rw [frameDeriv_fun_add e i (φ.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        frameDeriv_fun_const, hφ', add_zero]
    show frameDeriv e i w x + frameDivergence he i x * (φ x + -φ x) = 1
    rw [h0, add_neg_cancel, mul_zero, add_zero]
  have h1 := (h w hw (HasCompactSupport.of_compactSpace w)).2.1
  have h2 : Integrable (fun y => (max (c y) (1 / 2))⁻¹ • (c y • f y)) (frameVolume e) := by
    refine h1.bdd_smul 2 ((hcc.max continuous_const).inv₀ fun y => ?_).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    · exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    · have h3 : (1 / 2 : ℝ) ≤ max (c y) (1 / 2) := le_max_right _ _
      rw [norm_inv, Real.norm_of_nonneg (le_trans (by norm_num) h3)]
      exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  refine ⟨{y | 1 / 2 < c y}, (isOpen_lt continuous_const hcc).mem_nhds
    (show 1 / 2 < c x by rw [hcx]; norm_num),
    h2.integrableOn.congr_fun (fun y hy => ?_) (isOpen_lt continuous_const hcc).measurableSet⟩
  have hy' : 1 / 2 < c y := hy
  simp only [max_eq_left hy'.le]
  exact inv_smul_smul₀ (lt_trans (by norm_num) hy').ne' _

end WeakDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace 𝓘(ℝ, E) x} {he : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ}
  {B₀ B B' B'' : Fin 3 → M → ℍ[ℝ]} {k : ℕ}

/-- On a closed manifold a map to the unit quaternions with a weak derivative is square
integrable. -/
theorem memLp_two_of_norm_eq_one {g D : M → ℍ[ℝ]} (h1 : ∀ᵐ x ∂frameVolume e, ‖g x‖ = 1) {a : Fin 3}
    (hD : IsWeakFrameDeriv he a g D) : MemLp g 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  exact MemLp.of_bound (locallyIntegrable_of_isWeakFrameDeriv hD).aestronglyMeasurable 1
    (h1.mono fun x hx => hx.le)

/-- **Gauge transformations on a closed manifold.**  For a smooth base connection they are the maps
to the unit quaternions with weak derivatives of class `L²_k`. -/
theorem isSingularGaugeTransform_iff (hB₀ : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℍ[ℝ]) ∞ (B₀ a)) :
    IsSingularGaugeTransform he B₀ k B B' ↔ ∃ (g : M → ℍ[ℝ]) (D : Fin 3 → M → ℍ[ℝ]),
      (∀ᵐ x ∂frameVolume e, ‖g x‖ = 1) ∧ (∀ a, IsWeakFrameDeriv he a g (D a)) ∧
        (∀ a, MemFrameL2Sobolev he k (D a)) ∧
          ∀ a, B' a =ᵐ[frameVolume e] fun x => (g x)⁻¹ * B a x * g x + (g x)⁻¹ * D a x := by
  constructor
  · rintro ⟨g, G, h1, hG, hGk, hB⟩
    have hD : ∀ a, IsWeakFrameDeriv he a g fun x => G a x - ⁅B₀ a x, g x⁆ := fun a => by
      simpa using hG a Fin.elim0
    have hDl : ∀ l ≤ k, MemFrameL2Sobolev he l g →
        ∀ a, MemFrameL2Sobolev he l fun x => G a x - ⁅B₀ a x, g x⁆ := fun l hl hg a =>
      ((memFrameL2Sobolev_mono hl ((memCovariantL2Sobolev_iff hB₀ k).1 hGk fun _ => a)).add
        ((memFrameL2Sobolev_lie_left (hB₀ a) hg).const_smul (-1))).congr_ae
        (ae_of_all _ fun x => by simp [sub_eq_add_neg])
    have hg : ∀ l ≤ k, MemFrameL2Sobolev he l g := by
      intro l
      induction l with
      | zero => exact fun _ => memLp_two_of_norm_eq_one h1 (hD 0)
      | succ l ih => exact fun hl => ⟨memLp_two_of_norm_eq_one h1 (hD 0), _, fun a =>
          ⟨hD a, hDl l (by omega) (ih (by omega)) a⟩⟩
    exact ⟨g, _, h1, hD, hDl k le_rfl (hg k le_rfl), hB⟩
  · rintro ⟨g, D, h1, hD, hDk, hB⟩
    have hg : MemFrameL2Sobolev he (k + 1) g :=
      ⟨memLp_two_of_norm_eq_one h1 (hD 0), D, fun a => ⟨hD a, hDk a⟩⟩
    refine ⟨g, fun a x => D a x + ⁅B₀ a x, g x⁆, h1, fun a J => ?_,
      (memCovariantL2Sobolev_iff hB₀ k).2 fun J => (hDk (J 0)).add
        (memFrameL2Sobolev_lie_left (hB₀ _) hg.of_succ),
      fun a => (hB a).mono fun x hx => by simpa using hx⟩
    simpa using hD a

/-- Gauge equivalence on a closed three-manifold is symmetric. -/
theorem isSingularGaugeTransform_symm (hB₀ : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℍ[ℝ]) ∞ (B₀ a))
    (h : IsSingularGaugeTransform he B₀ k B B') : IsSingularGaugeTransform he B₀ k B' B := by
  obtain ⟨g, D, h1, hD, hDk, hB⟩ := (isSingularGaugeTransform_iff hB₀).1 h
  obtain ⟨L, hL⟩ := Closed.exists_clm_eq_star
  have hg := memLp_two_of_norm_eq_one h1 (hD 0)
  -- the derivative of `g g⋆ = 1`
  have hz : ∀ a, ∀ᵐ x ∂frameVolume e, D a x * star (g x) + g x * star (D a x) = 0 := fun a => by
    have hmul := SobolevEmbedding.isWeakFrameDeriv_bilin he (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg
      (fun j => (hDk j).memLp) hD (L.comp_memLp' hg) (L.comp_memLp' (hDk a).memLp)
      ((hD a).clm_comp L)
    have hone : IsWeakFrameDeriv he a (fun _ : M => (1 : ℍ[ℝ])) fun _ => 0 :=
      (isWeakFrameDeriv_frameDeriv he a contMDiff_const).congr (ae_eq_refl _)
        (ae_of_all _ fun x => frameDeriv_fun_const e a (1 : ℍ[ℝ]) x)
    refine ((hmul.congr (h1.mono fun x hx => ?_) (ae_eq_refl _)).ae_eq hone).mono fun x hx => ?_
    · simp [hL, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx]
    · simpa [hL] using hx
  refine (isSingularGaugeTransform_iff hB₀).2 ⟨fun x => L (g x), fun a x => L (D a x),
    h1.mono fun x hx => by simp only [hL, norm_star, hx], fun a => (hD a).clm_comp L,
    fun a => (hDk a).clm_comp L, fun a => ?_⟩
  filter_upwards [h1, hB a, hz a] with x hx hBx hzx
  have hs : (g x)⁻¹ = star (g x) := by
    refine inv_eq_of_mul_eq_one_right ?_
    simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx]
  have hgx : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
  rw [hBx, hL, hL, ← hs, inv_inv, mul_add, add_mul, add_assoc]
  rw [← hs] at hzx
  rw [← mul_assoc (g x), ← mul_assoc (g x), mul_inv_cancel₀ hgx, one_mul, mul_assoc (B a x),
    mul_inv_cancel₀ hgx, mul_one, ← mul_assoc (g x), mul_inv_cancel₀ hgx, one_mul, hzx, add_zero]

/-- Gauge equivalence on a closed three-manifold is transitive. -/
theorem isSingularGaugeTransform_trans (hE : finrank ℝ E = 3)
    (hB₀ : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℍ[ℝ]) ∞ (B₀ a))
    (h : IsSingularGaugeTransform he B₀ k B B') (h' : IsSingularGaugeTransform he B₀ k B' B'') :
    IsSingularGaugeTransform he B₀ k B B'' := by
  obtain ⟨g, D, h1, hD, hDk, hB⟩ := (isSingularGaugeTransform_iff hB₀).1 h
  obtain ⟨g', D', h1', hD', hDk', hB'⟩ := (isSingularGaugeTransform_iff hB₀).1 h'
  have hg := memLp_two_of_norm_eq_one h1 (hD 0)
  have hg' := memLp_two_of_norm_eq_one h1' (hD' 0)
  refine (isSingularGaugeTransform_iff hB₀).2 ⟨fun x => g x * g' x,
    fun a x => D a x * g' x + g x * D' a x, ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · filter_upwards [h1, h1'] with x hx hx'
    rw [norm_mul, hx, hx', one_mul]
  · exact SobolevEmbedding.isWeakFrameDeriv_bilin he (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg
      (fun j => (hDk j).memLp) hD hg' (hDk' a).memLp (hD' a)
  · have hgk : MemFrameL2Sobolev he (k + 1) g := ⟨hg, D, fun a => ⟨hD a, hDk a⟩⟩
    have hgk' : MemFrameL2Sobolev he (k + 1) g' := ⟨hg', D', fun a => ⟨hD' a, hDk' a⟩⟩
    exact (memFrameL2Sobolev_bilin_of_bound hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hgk'
      (h1'.mono fun x hx => hx.le) (hDk a)).add
      (memFrameL2Sobolev_bilin_of_bound hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hgk
        (h1.mono fun x hx => hx.le) (hDk' a))
  · filter_upwards [h1, h1', hB a, hB' a] with x hx hx' hBx hBx'
    have hgx : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
    have hgx' : g' x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx'])
    rw [hBx', hBx, mul_inv_rev]
    have h0 : (g x)⁻¹ * g x = 1 := inv_mul_cancel₀ hgx
    simp only [mul_add, add_mul, mul_assoc]
    rw [← mul_assoc (g x)⁻¹ (g x), h0, one_mul, add_assoc]

end FurtherTheory.EmptyLink
