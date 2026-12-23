/-
The second variation of a layer of loops on a product end is bounded by the exterior derivative.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.CoordinateVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PeriodEstimate
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.VariationBound

/-!
# The second variation on a product end

The loops of a layer on the slices of a product end may be moved through the manifold to two of
their translates under a twist.  Then the second variation of the function of the layer at the
trivial connection, for the slices of a one-form on the manifold, is bounded by the exterior
derivative of the form.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_hasVariationBound`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The velocity of a path in a slice, for a one-form on the manifold. -/
theorem IsProductEnd.formPullback_slice (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (ht : 0 < t) {γ : ℝ → N}
    {s c : ℝ} {k : Fin 3} (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) J γ s
      ((ContinuousLinearMap.toSpanSingleton ℝ (c • f k (γ s) : E')))) :
    formPullback he (fun s => j (t, γ s)) A s 1 = c • productForm R j A k.succ (t, γ s) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun s => (t, γ s)) s _ :=
    (hasMFDerivAt_const t s).prodMk hγ
  have h2 := (((h.contMDiffAt (p := (t, γ s)) ht).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    h1).mfderiv
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun s => j (t, γ s)) s (1 : ℝ) =
      c • ∑ l, R (γ s) k.succ l • (e l (j (t, γ s)) : E) := by
    refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) h2).trans ?_
    rw [← h.mfderiv_eq (t, γ s) k.succ ht]
    refine Eq.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I j (t, γ s)) ?_)
      (map_smul (mfderiv (𝓘(ℝ, ℝ).prod J) I j (t, γ s)) c _)
    exact Prod.ext (mul_zero c).symm (one_smul ℝ _)
  set T := Manifold.ofFrameMap he A (j (t, γ s)) with hT
  refine (congrArg T h3).trans ((T.map_smul c _).trans (congrArg (c • ·) ?_))
  refine (map_sum T _ _).trans (Finset.sum_congr rfl fun l _ => (T.map_smul _ _).trans ?_)
  exact congrArg (R (γ s) k.succ l • ·) (Manifold.ofFrame_apply_frame he A l _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → N} {D K : Set F}
  {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {W : F → ℝ}

/-- The velocity of the loops of a layer. -/
theorem IsLoopCoordinates.hasMFDerivAt_line (hc : IsLoopCoordinates q f c D b k r) {x : F}
    (hx : x ∈ D) (s : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s : ℝ => c (x + (r * s) • b k)) s
      (ContinuousLinearMap.toSpanSingleton ℝ (r • f k (c (x + (r * s) • b k)) : E')) := by
  have h1 : HasFDerivAt (fun s : ℝ => x + (r * s) • b k)
      (ContinuousLinearMap.toSpanSingleton ℝ (r • b k)) s := by
    have h := (((hasDerivAt_id s).const_mul r).smul_const (b k)).const_add x
    simpa using h.hasFDerivAt
  have hD := hc.add_mem x (r * s) hx
  have h2 := ((hc.isLocalDiffeomorphAt _ hD).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    h1.hasMFDerivAt
  refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv 𝓘(ℝ, F) J c (x + (r * s) • b k)) (one_smul ℝ (r • b k))).trans ?_
  refine ((mfderiv 𝓘(ℝ, F) J c (x + (r * s) • b k)).map_smul r (b k)).trans ?_
  rw [hc.mfderiv_eq _ k hD]
  exact (one_smul ℝ _).symm

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [BoundarylessManifold I M] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [T2Space M]
  [Finite G]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [MeasurableSpace F] [BorelSpace F]

/-- **The second variation** of a layer of loops on a product end. -/
theorem IsProductEnd.exists_hasVariationBound (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hc : IsLoopCoordinates q f c D b k r) (hr : r ≠ 0)
    (hW : IsLoopWeight G c D (b k) K W) (ψ : (Fin 3 → ℝ) ≃L[ℝ] F)
    (hψ : ∀ i, ψ (Pi.single i 1) = b i) (hτ : IsCompact {x | τ x ≤ 1})
    {Q : Fin 3 → (ℝ × ℝ) × (ℝ × F) → M} {O : Set ((ℝ × ℝ) × (ℝ × F))}
    (hQ : IsLoopMotion I q Q O (Icc 0 1 ×ˢ K) {x | τ x ≤ 1})
    (hQj : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∃ g : G, ∀ s ∈ Ioo (0 : ℝ) 1,
      Q 0 ((s, 0), (t, x)) = g • j (t, c (x + (r * s) • b k))) :
    ∃ C : ℝ≥0, ((hc.loopLayer hf ht' hW).sliceTerm ht').HasVariationBound he τ R j C := by
  set L := hc.loopLayer hf ht' hW with hL
  obtain ⟨C₁, hC₁⟩ := hc.exists_lintegral_weight_le hf ht' hW ψ hψ
  obtain ⟨C₂, hC₂⟩ := hQ.exists_sq_period_le ((volume : Measure ℝ).prod (volume.map ψ)) he ht
    hτ.measurableSet
  refine ⟨‖r⁻¹‖₊ * C₁ * C₂, fun A hA => ?_⟩
  obtain ⟨φ, hφm, hφ, hφC⟩ := hC₂ A hA
  set a : ℝ → Fin 3 → N → ℍ[ℝ] := fun t i y => productForm R j A i.succ (t, y)
  set X : ℝ → ℝ := fun t => ∫ y, ∑ i, ⟪(L.sliceTerm ht').deriv 0 (a t) i y, a t i y⟫ ∂frameVolume f
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, IsConnection J q (a t) := fun t ht0 =>
    (h.isProductPart.isConnectionPath he ht ht' hA (φ := fun _ => t) contDiff_const
      fun _ => ht0.1).isConnection 0
  -- the second variation at one time
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖X t‖ₑ ≤
      ‖r⁻¹‖ₑ * C₁ * ∫⁻ x in K, φ (t, x) ∂(volume.map ψ) := fun t ht0 => by
    have h2 : X t = r⁻¹ * -∫ y, L.weight y * ‖∫ s in (0 : ℝ)..1, L.along (a t) y s‖ ^ 2
        ∂frameVolume f := by
      rw [← L.speed_mul_integral_inner_deriv_zero ht' (ha t ht0)]
      exact (inv_mul_cancel_left₀ hr _).symm
    have h3 : ∀ x ∈ D, ∀ g : G, ‖∫ s in (0 : ℝ)..1, L.along (a t) (g • c x) s‖ₑ =
        ‖∫ s in (0 : ℝ)..1, L.along (a t) (c x) s‖ₑ := fun x hx g => by
      have h0 : IsConnection J q (0 : Fin 3 → N → ℍ[ℝ]) := fun i =>
        ⟨contMDiff_const, fun x => rfl, fun g x => by simp⟩
      have h4 := L.holonomyDeriv_smul_point ht'.ne_zero h0 (ha t ht0) (x := c x)
        ⟨1, x, hx, one_smul _ _⟩ g
      rw [L.holonomyDeriv_zero, L.holonomyDeriv_zero] at h4
      rw [enorm_eq_iff_norm_eq, ← norm_neg, h4, norm_mul, norm_mul, norm_inv, ht'.norm_eq_one,
        inv_one, one_mul, mul_one, norm_neg]
    rw [h2, enorm_mul, enorm_neg, mul_assoc]
    refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans ?_) _
    simp only [enorm_mul, enorm_pow, enorm_norm]
    refine (hC₁ (fun y => ‖∫ s in (0 : ℝ)..1, L.along (a t) y s‖ₑ ^ 2) fun g x hx => by
      rw [h3 x (hW.subset hx)]).trans ?_
    refine mul_le_mul_right (setLIntegral_mono' hW.isCompact.measurableSet fun x hx => ?_) _
    refine le_trans (le_of_eq ?_) (hφ (t, x) ⟨Ioc_subset_Icc_self ht0, hx⟩)
    obtain ⟨g, hg⟩ := hQj t ht0 x hx
    have h4 : ∀ s : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => j (t, c (x + (r * s) • b k))) s :=
      fun s => MDifferentiableAt.comp s
        ((h.contMDiffAt (p := (t, c (x + (r * s) • b k))) ht0.1).mdifferentiableAt (by simp))
        ((hasMFDerivAt_const t s).prodMk
          (hc.hasMFDerivAt_line (hW.subset hx) s)).mdifferentiableAt
    have h5 : ∀ z : ℍ[ℝ], ‖q g * z * (q g)⁻¹‖ₑ = ‖z‖ₑ := fun z => by
      rw [enorm_eq_iff_norm_eq, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, one_mul,
        mul_one]
    rw [period_congr hg, period_smul ht hA g fun s _ => h4 s, h5]
    refine congrArg (‖·‖ₑ ^ 2) (intervalIntegral.integral_congr fun s _ => ?_)
    have h5 := hc.loopLayer_flow hf ht' hW 1 (hW.subset hx) s
    rw [one_smul, one_smul] at h5
    refine Eq.trans ?_ (h.formPullback_slice he ht0.1
      (hc.hasMFDerivAt_line (hW.subset hx) s)).symm
    exact congrArg (fun y => r • a t k y) h5
  -- all times
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : Continuous fun x => ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (continuous_extDeriv he (fun i => (hA i).1) i k).norm.pow 2
  have hE0 : ∀ x, 0 ≤ ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h2 : ∫⁻ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he A i k x‖ₑ ^ 2 ∂frameVolume e =
      ENNReal.ofReal
        (∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he A i k x‖ ^ 2 ∂frameVolume e) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hE.continuousOn.integrableOn_compact hτ)
      (.of_forall hE0)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun k _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h4 : (volume.restrict (Ioc (0 : ℝ) 1)).prod ((volume.map ψ).restrict K) ≤
      ((volume : Measure ℝ).prod (volume.map ψ)).restrict (Icc 0 1 ×ˢ K) := by
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono_left Ioc_subset_Icc_self) le_rfl
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top ENNReal.coe_ne_top),
    ← lintegral_prod _ (hφm.mono_measure h4), ENNReal.coe_mul, ENNReal.coe_mul,
    mul_assoc _ (C₂ : ℝ≥0∞), ← h2]
  exact mul_le_mul_right ((lintegral_mono' h4 le_rfl).trans hφC) _

end FurtherProofs.PropertyP
