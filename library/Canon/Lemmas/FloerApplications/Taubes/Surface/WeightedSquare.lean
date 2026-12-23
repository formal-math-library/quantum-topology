/-
Functions with exponential weights on a punctured surface, in L².
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareSpaces
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceScale

/-!
# Exponential weights in `L²`

The product with the exponential of a height carries the functions on a punctured surface that decay
fast at the positive ends to functions that decay at all punctures.  So an operator of
Cauchy-Riemann type on these functions is realised by a bounded operator from `L²_1` to `L²`, whose
limits at the ends are shifted by the slope of the height.

## Main result

* `FarFloer.Taubes.exists_weightedSquareSpaces`
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {f : v.Domain → ℂ} {G : v.Domain → ℝ} {r δ : ℝ}

/-- The product of a decaying function with the exponential of a height decays at all punctures. -/
theorem expWeight_mem_surfaceSpace_one [T1Space v.Domain] (hG : IsHeight v σ (fun _ => -r) G)
    (hr : 0 < r) (hrδ : r < δ) (hf : f ∈ decayingSpace v σ δ) :
    expWeight G f ∈ surfaceSpace v 1 := by
  refine (mem_surfaceSpace_one σ).2 ⟨fun p hp => ?_,
    (Real.contDiff_exp.contMDiff.comp_contMDiffOn hG.contMDiffOn.neg).smul hf.1.2.1, fun p hp => ?_⟩
  · rw [expWeight_apply, hf.1.1 p hp, smul_zero]
  · obtain ⟨b, hb, h1⟩ : ∃ b, 0 < (σ p : ℤ) * (b - r) ∧
        f =O[𝓝[≠] p] fun z => Real.exp (-b * (endCoordinate v p (σ p) z).re) := by
      rcases Int.units_eq_one_or (σ p) with h | h
      · exact ⟨δ, by simpa [h] using hrδ, hf.2 p hp h⟩
      · exact ⟨r / 2, by simp [h]; linarith, (hf.1.2.2 p hp).2 h _ (half_pos hr)⟩
    have h2 : ((σ p : ℤ) : ℝ) * (σ p * (b - r)) = b - r := by
      rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    refine ⟨_, hb, ((isBigO_refl (fun z => Real.exp (r * (endCoordinate v p (σ p) z).re)) _).smul
      h1).congr' ?_ (.trans (.of_eq (funext fun z => ?_)) (eventuallyEq_exp_abs_re p (σ p) _))⟩
    · filter_upwards [hG.eventually_eq p hp] with z hz
      rw [expWeight_apply, hz, neg_mul, neg_neg]
    · rw [h2, smul_eq_mul, ← Real.exp_add]
      ring_nf

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

omit [CompactSpace v.Domain] in
include hX in
/-- Solutions that grow slowly at the negative ends grow less than every exponential there. -/
theorem mem_surfaceSpace_of_isBigO (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 r, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hr : 0 < r) (h0 : ∀ p ∈ v.punctures, f p = 0) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior)
    (hfr : ∀ p ∈ v.punctures,
      f =O[𝓝[≠] p] fun z => Real.exp (-r * (endCoordinate v p (σ p) z).re))
    (hg : surfaceOperator v X T f ∈ surfaceSpace v σ) : f ∈ surfaceSpace v σ := by
  refine ⟨h0, hf, fun p hp => ⟨fun h => ⟨r, hr, hfr p hp⟩, fun h ε hε => ?_⟩⟩
  rcases le_total r ε with h3 | h3
  · exact (hfr p hp).trans (isBigO_exp_exp (by simpa [h] using h3))
  · refine isBigO_exp_of_surfaceOperator hX hp (hT.isSymmetricLoop p hp) (hT.tendsto p hp)
      (by simpa [h] using h3) (fun c hc => hA p hp c ?_) hf (hfr p hp) ((hg.2.2 p hp).2 h ε hε)
    rw [uIcc_of_ge h3] at hc
    exact ⟨hε.trans_le hc.1, hc.2⟩

/-- The potential of the products with the exponential of a height. -/
theorem IsSurfacePotential.weighted (hT : IsSurfacePotential v σ l T A)
    (hG : IsHeight v σ (fun _ => -r) G) :
    IsSurfacePotential v σ l (weightedPotential hX hG T) fun p t => A p t - r • .id ℝ ℂ := by
  have h1 : (fun p t => A p t - r • ContinuousLinearMap.id ℝ ℂ) = fun p t => A p t + -r • .id ℝ ℂ :=
    funext₂ fun p t => ContinuousLinearMap.ext fun z => by simp [sub_eq_add_neg]
  rw [weightedPotential_eq hX hG hT, h1]
  exact hT.add_height hX hG

/-- **Exponential weights in `L²`.** -/
theorem exists_weightedSquareSpaces (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ) :
    ∃ W : WeakSpaces (decayingSpace v σ δ) (SobolevField hX) (SquareField hX),
      (∀ f, W.value f =ᵐ[(surfaceMetric hX).volume] fun z => Real.exp (-G z) * f.1 z) ∧
      (∀ K, W.incl K = (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K) ∧
      ∀ {T A}, IsSurfacePotential v σ l T A →
        (∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
          IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ) →
        ∃ hT' : IsSurfacePotential v σ l (weightedPotential hX hG T) fun p t => A p t - r • .id ℝ ℂ,
          W.Realises (surfaceOperator v X T) (surfaceMap hX (hT'.memLp hX)) := by
  let E : decayingSpace v σ δ →ₗ[ℝ] surfaceSpace v 1 := (expWeight G).toLinearMap.restrict
    fun f hf => expWeight_mem_surfaceSpace_one hG hr hrδ hf
  have hE (f) : (E f : v.Domain → ℂ) = expWeight G f := rfl
  let W : WeakSpaces (decayingSpace v σ δ) (SobolevField hX) (SquareField hX) :=
    { value := (squareSpaces hX).value ∘ₗ E
      incl := (squareSpaces hX).incl
      value_injective := (squareSpaces hX).value_injective.comp fun f g h =>
        Subtype.ext ((expWeight G).injective (congrArg Subtype.val h))
      incl_injective := (squareSpaces hX).incl_injective
      denseRange_value := by
        set F := MetricBundle.trivial (surfaceMetric hX) ℂ
        refine fun K => closure_minimal (range_subset_iff.2 fun J => ?_) isClosed_closure
          (F.denseRange_jetValue K)
        refine MetricBundle.jets_induction (isClosed_closure.preimage F.jetValue.continuous)
          (fun J u hu hJ => subset_closure ?_) J
        obtain ⟨g, hg, hgu⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth)
          hu
        have h1 : (fun z => Real.exp (G z) • g z) ∈ surfaceTests v :=
          ⟨(Real.contDiff_exp.contMDiff.comp_contMDiffOn hG.contMDiffOn).smul hg.1,
            fun p hp => (hg.2 p hp).mono fun z hz => by simp only [hz, Pi.zero_apply, smul_zero]⟩
        refine ⟨⟨_, mem_decayingSpace_of_mem_surfaceTests h1⟩, Lp.ext
          ((coeFn_value_squareSpaces hX _).trans (.trans (.of_eq (funext fun z => ?_))
            hJ.fst_ae_eq.symm))⟩
        rw [hE, expWeight_exp_smul, hgu] }
  refine ⟨W, fun f => coeFn_value_squareSpaces hX (E f), fun K => rfl, fun {T A} hT hA => ?_⟩
  have hT' := hT.weighted hX hG
  have hR := realises_surfaceMap hX hT' fun p hp => hA p hp r ⟨hr, hrδ.le⟩
  have hD {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
      surfaceOperator v X (weightedPotential hX hG T) (expWeight G f) =
        expWeight G (surfaceOperator v X T f) := by
    rw [weightedPotential_eq hX hG hT]
    exact surfaceOperator_expWeight hG.contMDiffOn hf
  refine ⟨hT', isLinearMap_surfaceOperator fun _ hf => hf.1.2.1,
    fun u f h => hR.exists_weak (E u) (E f) (by rw [hE, hE, hD u.2.1.2.1, h]), fun x f h => ?_⟩
  obtain ⟨w, hw, h1⟩ := hR.exists_good x (E f) h
  have h2 := (mem_surfaceSpace_one σ).1 w.2
  set u : v.Domain → ℂ := fun z => Real.exp (G z) • w.1 z
  have hu : expWeight G u = w := expWeight_exp_smul G _
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u v.interior :=
    (Real.contDiff_exp.contMDiff.comp_contMDiffOn hG.contMDiffOn).smul h2.2.1
  have h3 : surfaceOperator v X T u = f := (expWeight G).injective (by rw [← hD hs, hu, h1, hE])
  have h4 : u ∈ surfaceSpace v σ := by
    refine mem_surfaceSpace_of_isBigO hX hT
      (fun p hp c hc => hA p hp c ⟨hc.1, hc.2.trans hrδ.le⟩) hr
      (fun p hp => by simp only [u, h2.1 p hp, smul_zero]) hs (fun p hp => ?_) (h3 ▸ f.2.1)
    obtain ⟨d, hd, h5⟩ := h2.2.2 p hp
    have h6 : w.1 =O[𝓝[≠] p] fun _ => (1 : ℝ) := h5.trans (.of_bound 1 (.of_forall fun z => by
      simp
      positivity))
    refine ((isBigO_refl _ _).smul h6).congr' .rfl ?_
    filter_upwards [hG.eventually_eq p hp] with z hz
    rw [hz, smul_eq_mul, mul_one]
  exact ⟨⟨u, mem_decayingSpace hX hT hA (hr.trans hrδ) h4 (h3 ▸ f.2)⟩,
    hw.trans (congrArg (squareSpaces hX).value (Subtype.ext hu.symm)), h3⟩

end FarFloer.Taubes
