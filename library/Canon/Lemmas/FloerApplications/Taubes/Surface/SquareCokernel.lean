/-
The cokernel in L² of an operator on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIndex
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.WeakAdjoint

/-!
# The cokernel in `L²`

By unique continuation a square integrable function on a connected punctured surface that is
orthogonal to the range of an operator of Cauchy-Riemann type, and to the smooth functions with
support in an open set, is zero.  So these functions represent the cokernel.

## Main results

* `FarFloer.Taubes.IsSurfacePotential.eq_zero_of_inner_eq_zero`: unique continuation.
* `FarFloer.Taubes.IsSurfacePotential.exists_forall_surfaceMap_add`: the cokernel.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (contMDiff_extend_zero)
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **Complements of the range.**  The range of a Fredholm operator into a Hilbert space has a
complement in every subspace that is not orthogonal to a nonzero vector orthogonal to the range. -/
theorem exists_forall_add_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {P : E →L[ℝ] F}
    (hP : P.IsFredholm) {S : Submodule ℝ F}
    (h : ∀ η : F, (∀ x, ⟪η, P x⟫_ℝ = 0) → (∀ y ∈ S, ⟪η, y⟫_ℝ = 0) → η = 0) :
    ∃ (q : ℕ) (y : Fin q → S), ∀ g, ∃ (x : E) (c : Fin q → ℝ), P x + ∑ i, c i • (y i : F) = g := by
  have : FiniteDimensional ℝ (F ⧸ P.range) := hP.finite_coker
  have : IsClosed (P.range : Set F) := hP.isClosed_range
  have h1 : Dense ((S ⊔ P.range : Submodule ℝ F) : Set F) := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.2
      (Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun η hη => ?_))
    rw [← Submodule.inf_orthogonal, Submodule.mem_inf] at hη
    exact h η (fun x => (Submodule.mem_orthogonal' _ _).1 hη.2 _ ⟨x, rfl⟩)
      ((Submodule.mem_orthogonal' _ _).1 hη.1)
  have h2 : S.map P.range.mkQ = ⊤ := by
    have h3 := P.range.mkQ_surjective.denseRange.dense_image continuous_quot_mk h1
    have h4 : ((S.map P.range.mkQ : Submodule ℝ (F ⧸ P.range)) : Set (F ⧸ P.range)) =
        P.range.mkQ '' (S ⊔ P.range : Submodule ℝ F) := by
      rw [← Submodule.map_coe, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
    refine SetLike.coe_injective ?_
    rw [← (Submodule.closed_of_finiteDimensional (S.map P.range.mkQ)).closure_eq, h4]
    exact h3.closure_eq
  let b := finBasis ℝ (F ⧸ P.range)
  have h3 (i) : ∃ y : S, P.range.mkQ y = b i := by
    obtain ⟨y, hy, h3⟩ := h2.ge (mem_univ (b i))
    exact ⟨⟨y, hy⟩, h3⟩
  choose y hy using h3
  refine ⟨_, y, fun g => ?_⟩
  have h3 : P.range.mkQ (g - ∑ i, b.repr (P.range.mkQ g) i • (y i : F)) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, hy, b.sum_repr]
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 h3
  exact ⟨x, _, by rw [← ContinuousLinearMap.coe_coe, hx, sub_add_cancel]⟩

/-- A connected surface stays connected without its punctures. -/
theorem preconnectedSpace_surface [T2Space v.Domain] [PreconnectedSpace v.Domain] :
    PreconnectedSpace (surface v) := by
  refine isPreconnected_iff_preconnectedSpace.1 ?_
  have h := isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (E := ℂ) (M := v.Domain) (by simp)
    isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    v.punctures.finite_toSet
  exact (congrArg IsPreconnected (compl_eq_univ_sdiff _).symm).mp h

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v.Domain]
  (hX : IsSurfaceField v σ l X)

/-- **Unique continuation.** -/
theorem IsSurfacePotential.eq_zero_of_inner_eq_zero [PreconnectedSpace v.Domain]
    (hT : IsSurfacePotential v σ l T A) {η : SquareField hX}
    (h : ∀ K, ⟪η, surfaceMap hX (hT.memLp hX) K⟫_ℝ = 0) {U : Set (surface v)} (hU : IsOpen U)
    (hU0 : U.Nonempty) (h0 : ∀ ψ : surface v → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U → ∫ z, ⟪η z, ψ z⟫_ℝ ∂(surfaceMetric hX).volume = 0) :
    η = 0 := by
  have := preconnectedSpace_surface (v := v)
  have hT' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ fun z : surface v => T z := fun z =>
    contMDiffAt_subtype_iff.2 (hT.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds z.2))
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (surfaceMetric hX).volume).symm)
  refine isDiracSymbol_surface.ae_eq_zero_of_integral_eq_zero (isLocalFrameOn_surfaceFrame hX) hT'
    (Lp.memLp η) (fun ψ hψ hψc => ?_) hU hU0 ?_
  · obtain ⟨K, hK⟩ := (MetricBundle.isSmooth_trivial (T := surfaceMetric hX).2 hψ).exists_isJet hψc
    obtain ⟨f, hf, hfψ⟩ := exists_mem_surfaceTests hψ hψc
    obtain rfl : (fun z : surface v => f z) = ψ := funext hfψ
    rw [← h K, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [surfaceMap_ae_eq hX (hT.memLp hX) hK] with z hz
    rw [hz, surfaceOperator_eq_frameDeriv (hψ z), Fin.sum_univ_two]
    rfl
  · exact MetricBundle.ae_eq_zero_of_integral_inner
      (F := MetricBundle.trivial (surfaceMetric hX) ℂ) hU
      (((Lp.memLp η).locallyIntegrable one_le_two).locallyIntegrableOn _) fun ψ hψ hψc hψU =>
        h0 ψ (MetricBundle.isSmooth_trivial.1 hψ) hψc hψU

/-- The square integrable functions that are smooth functions with support in an open set. -/
def supportedFields (U : Set v.Domain) : Submodule ℝ (SquareField hX) where
  carrier := {G | ∃ Y : v.Domain → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Y ∧ tsupport Y ⊆ U ∧
    G =ᵐ[(surfaceMetric hX).volume] fun z => Y z}
  add_mem' := by
    rintro G G' ⟨Y, h1, h2, h3⟩ ⟨Y', h1', h2', h3'⟩
    exact ⟨Y + Y', h1.add h1', (tsupport_add Y Y').trans (union_subset h2 h2'),
      (Lp.coeFn_add G G').trans (h3.add h3')⟩
  zero_mem' := ⟨0, contMDiff_const, by simp, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c G ⟨Y, h1, h2, h3⟩
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun _ : v.Domain => c := contMDiff_const
    exact ⟨c • Y, hc.smul h1, (closure_mono (Function.support_const_smul_subset c Y)).trans h2,
      (Lp.coeFn_smul c G).trans (h3.const_smul c)⟩

/-- **Functions with support in an open set** represent the cokernel. -/
theorem IsSurfacePotential.exists_forall_surfaceMap_add [PreconnectedSpace v.Domain]
    (hT : IsSurfacePotential v σ l T A) (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    {U : Set v.Domain} (hU : IsOpen U) (hU0 : U.Nonempty) (hUv : U ⊆ v.interior) :
    ∃ (q : ℕ) (Y : Fin q → v.Domain → ℂ),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y i) ∧ tsupport (Y i) ⊆ U) ∧
      ∀ G : SquareField hX, ∃ (K : SobolevField hX) (c : Fin q → ℝ),
        (fun z => surfaceMap hX (hT.memLp hX) K z + ∑ i, c i • Y i z)
          =ᵐ[(surfaceMetric hX).volume] G := by
  obtain ⟨z₀, hz₀⟩ := hU0
  obtain ⟨q, y, h⟩ := exists_forall_add_sum (hT.isFredholm_surfaceMap hX hA)
    (S := supportedFields hX U) fun η h1 h2 => by
      refine hT.eq_zero_of_inner_eq_zero hX h1 (U := Subtype.val ⁻¹' U)
        (hU.preimage continuous_subtype_val) ⟨⟨z₀, hUv hz₀⟩, hz₀⟩ fun ψ hψ hψc hψU => ?_
      have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_surfaceFrame hX)
      have h3 : MemLp ψ 2 (surfaceMetric hX).volume :=
        hψ.continuous.memLp_of_hasCompactSupport hψc
      have h4 (z : surface v) : Function.extend Subtype.val ψ 0 (z : v.Domain) = ψ z :=
        Subtype.val_injective.extend_apply _ _ _
      rw [← h2 h3.toLp ⟨_, (contMDiff_extend_zero (S := surface v) hψ hψc).1, ?_,
        h3.coeFn_toLp.trans (.of_eq (funext h4).symm)⟩, L2.inner_def]
      · refine integral_congr_ae ?_
        filter_upwards [h3.coeFn_toLp] with z hz
        rw [hz]
      · refine (closure_minimal (fun z hz => ?_)
          (hψc.isCompact.image continuous_subtype_val).isClosed).trans (image_subset_iff.2 hψU)
        by_contra h5
        refine hz ?_
        by_cases hzv : z ∈ v.interior
        · exact (h4 ⟨z, hzv⟩).trans (image_eq_zero_of_notMem_tsupport fun h => h5 ⟨_, h, rfl⟩)
        · exact Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hzv (hw ▸ w.2)
  choose Y hY using fun i => (y i).2
  refine ⟨q, Y, fun i => ⟨(hY i).1, (hY i).2.1⟩, fun G => ?_⟩
  obtain ⟨K, c, rfl⟩ := h G
  refine ⟨K, c, ?_⟩
  filter_upwards [Lp.coeFn_add (surfaceMap hX (hT.memLp hX) K) (∑ i, c i • (y i : SquareField hX)),
    Lp.coeFn_finsetSum Finset.univ fun i => c i • (y i : SquareField hX),
    eventually_countable_forall.2 fun i => Lp.coeFn_smul (c i) (y i : SquareField hX),
    eventually_countable_forall.2 fun i => (hY i).2.2] with z h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [h3, Pi.smul_apply, h4])

end FarFloer.Taubes
