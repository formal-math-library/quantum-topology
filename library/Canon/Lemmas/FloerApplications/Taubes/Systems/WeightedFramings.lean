/-
Framings of operators on decaying functions, in terms of equations with exponential weights.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermBound
import Canon.Lemmas.EmbeddedContact.Nearby.TermFredholm
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSquare
import Canon.Lemmas.FloerApplications.Taubes.Systems.IntegralForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns

/-!
# Framings and equations with exponential weights

The operators on functions that decay at the positive ends of a punctured surface, and may grow
slowly at the negative ones, act on square integrable functions after the product with an
exponential. So further unknowns and equations frame such an operator if and only if the equation
with an exponential weight is uniquely solvable.

## Main results

* `FarFloer.Taubes.reads_weightedSystem`: the operator of the equation reads the border.
* `FarFloer.Taubes.eq_zero_of_integralForms`: decaying functions are zero if their integrals are.
* `FarFloer.Taubes.exists_isRegular_weightedSystem`: **framings** and uniquely solvable equations.
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open SingularInstanton (Border)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {r δ : ℝ} {G : v.Domain → ℝ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
  (hG : IsHeight v σ (fun _ => -r) G) {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {b : ValueBorder v.Domain}

section Term

/-- The operator of the equation. -/
theorem termOperator_weightedSystem (hT : IsSurfacePotential v σ l T A) :
    termOperator hX (isBoundedTerm_weightedSystem hX hG hT A b) =
      surfaceMap hX ((hT.weighted hX hG).memLp hX) := by
  refine ContinuousLinearMap.ext fun K => (termOperator_eq_iff _).2 ?_
  filter_upwards [surfaceMap_weakJet_ae ((hT.weighted hX hG).memLp hX) K] with z hz
  rw [hz]
  exact (neg_add_cancel_comm_assoc _ _).symm

end Term

section Spaces

variable {hX} {W : WeakSpaces (decayingSpace v σ δ) (SobolevField hX) (SquareField hX)}
  (hW : ∀ f, W.value f =ᵐ[(surfaceMetric hX).volume] fun z => Real.exp (-G z) * f.1 z)
  (hW' : ∀ K, W.incl K = (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K)
  (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v)

include hW

private theorem squareVector_eq {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v)
    (hf' : (fun z => Real.exp (G z) * f z) ∈ decayingSpace v σ δ) :
    squareVector hX f = W.value ⟨_, hf'⟩ := by
  have h : MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume :=
    memLp_of_tsupport_subset hX (continuous_of_mem_surfaceTests hf)
      (fun z hz hzp => notMem_tsupport_iff_eventuallyEq.2 (hf.2 z hzp) hz) 2
  rw [squareVector, dif_pos h]
  refine Lp.ext (h.coeFn_toLp.trans ?_)
  filter_upwards [hW ⟨_, hf'⟩] with z hz
  rw [hz, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
    one_mul]

include hW' in
/-- Integrals of products with test functions as continuous linear forms. -/
theorem squareForm_eq_integral {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) {x : SobolevField hX}
    {u : decayingSpace v σ δ} (hx : W.incl x = W.value u) : squareForm hX f x =
      ∫ z : surface v, ⟪f z, Real.exp (-G z) * u.1 z⟫ ∂(surfaceMetric hX).volume := by
  have h : MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume :=
    memLp_of_tsupport_subset hX (continuous_of_mem_surfaceTests hf)
      (fun z hz hzp => notMem_tsupport_iff_eventuallyEq.2 (hf.2 z hzp) hz) 2
  have h1 : squareVector hX f = h.toLp _ := dif_pos h
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  rw [h1]
  filter_upwards [h.coeFn_toLp, hW u] with z k1 k2
  exact congrArg₂ _ k1 ((congrArg (fun g : SquareField hX => g z) ((hW' x).symm.trans hx)).trans k2)

include hG hb

/-- The operator of the equation has the unknowns of the border. -/
private theorem hasVectors (h : IsBoundedTerm v (weightedSystem hX hG T A b).term) :
    W.HasVectors (termOperator hX h) (b.weighted hX G).ψ
      ((weightedSystem hX hG T A b).operator hX h) := by
  have h1 (i : Fin b.m) : b.unknown i ∈ surfaceTests v := hb _ (.inl (mem_range_self i))
  refine ⟨fun i => mem_decayingSpace_of_mem_surfaceTests (exp_smul_mem_surfaceTests hG (h1 i)),
    fun x p => ?_⟩
  have h2 : ((weightedSystem hX hG T A b).operator hX h (x, p)).1 =
    termOperator hX h x + ∑ i, p i • squareVector hX (b.unknown i) := rfl
  exact h2.trans (congrArg (termOperator hX h x + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (p i • ·) (squareVector_eq hW (h1 i) _)))

include hW'

/-- The equations of the border are the last components of the operator. -/
private theorem snd_operator_eq (h : IsBoundedTerm v (weightedSystem hX hG T A b).term)
    {x : SobolevField hX} {u : decayingSpace v σ δ} (hx : W.incl x = W.value u)
    (p : Fin b.m → ℝ) : ((weightedSystem hX hG T A b).operator hX h (x, p)).2 =
      (b.weighted hX G).Q u := by
  refine funext fun i => ?_
  have h1 : ((weightedSystem hX hG T A b).operator hX h (x, p)).2 i =
      squareForm hX (b.equation i) x + (0 : Matrix (Fin b.n) (Fin b.m) ℝ).mulVec p i := rfl
  rw [h1, squareForm_eq_integral hW hW' (hb _ (.inr (mem_range_self i))) hx]
  exact (congrArg (_ + ·) (congrFun (Matrix.zero_mulVec p) i)).trans (add_zero _)

/-- The operator of the equation reads the border. -/
theorem reads_weightedSystem (h : IsBoundedTerm v (weightedSystem hX hG T A b).term)
    (hi : ((weightedSystem hX hG T A b).operator hX h).IsInvertible) :
    W.Reads (termOperator hX h) (b.weighted hX G).ψ (b.weighted hX G).Q (b.weighted hX G).M
      ((weightedSystem hX hG T A b).operator hX h) where
  __ := hasVectors hG hW hb h
  isInvertible := hi
  exists_lastMap := ⟨.id ℝ _, by simp [ContinuousLinearMap.det], fun z u y hu hz => by
    have h1 : (b.weighted hX G).Q u = y :=
      (snd_operator_eq hG hW hW' hb h hu z.2).symm.trans (congrArg Prod.snd hz)
    rw [h1]
    exact (congrArg (y + ·) (Matrix.zero_mulVec z.2)).trans (add_zero y)⟩

end Spaces

omit [CompactSpace v.Domain] in
include hG in
/-- The equations of a border are integrals of products with test functions. -/
theorem mem_integralForms_weighted
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) (i : Fin b.n) :
    (fun f => (b.weighted hX G).Q f i) ∈ integralForms hX := by
  have h := hb _ (.inr (mem_range_self i))
  refine ⟨fun z => Real.exp (-G z) • b.equation i z,
    ⟨(Real.contDiff_exp.contMDiff.comp_contMDiffOn hG.contMDiffOn.neg).smul h.1, fun p hp =>
      (h.2 p hp).mono fun z hz => by simp only [hz, Pi.zero_apply, smul_zero]⟩, funext fun f => ?_⟩
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [real_inner_smul_left, ← real_inner_smul_right]
  rfl

/-- Decaying functions are zero if their integrals are. -/
theorem eq_zero_of_integralForms {f : v.Domain → ℂ} (hf : f ∈ decayingSpace v σ δ)
    (h : ∀ q ∈ integralForms hX, q f = 0) : f = 0 := by
  have h1 : Continuous fun z : surface v => f z := hf.1.2.1.continuousOn.domRestrict
  have h2 : ∀ᵐ z : surface v ∂(surfaceMetric hX).volume, f z = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, ℂ) h1.locallyIntegrable
      fun g hg hgc => ext_inner_left ℝ fun a => ?_
    obtain ⟨w, hw, hwg⟩ := exists_mem_surfaceTests (hg.smul contMDiff_const) (hgc.smul_right
      (f' := fun _ => a))
    have h3 : Integrable (fun z : surface v => g z • f z) (surfaceMetric hX).volume :=
      (hg.continuous.smul h1).integrable_of_hasCompactSupport hgc.smul_right
    rw [inner_zero_right, ← integral_inner h3, ← h _ ⟨w, hw, rfl⟩]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [hwg]
    exact (real_inner_smul_right _ _ _).trans (real_inner_smul_left _ _ _).symm
  refine funext fun z => ?_
  by_cases hz : z ∈ v.punctures
  · exact hf.1.1 z hz
  · exact congrFun ((h1.ae_eq_iff_eq _ continuous_zero).1 h2) ⟨z, hz⟩

variable (hr : 0 < r) (hrδ : r < δ)

include hr hrδ

/-- **Framings** of an operator on decaying functions are those for which the equation with an
exponential weight is uniquely solvable. -/
theorem exists_isRegular_weightedSystem (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) (hbm : Even b.m) :
    (∃ κ, (weightedSystem hX hG T A b).IsRegular hX κ) ↔ (b.weighted hX G).IsFraming
      (surfaceOperator v X T) (decayingSpace v σ δ) (decayingSpace v σ δ) (integralForms hX) := by
  obtain ⟨W, hW, hW', hR⟩ := exists_weightedSquareSpaces hX hG hr hrδ
  obtain ⟨hT', hR⟩ := hR hT hA
  have h := isBoundedTerm_weightedSystem hX hG hT A b
  rw [← termOperator_weightedSystem hX hG hT (b := b)] at hR
  constructor
  · rintro ⟨κ, hκ⟩
    refine WeakSpaces.HasSign.isFraming (σ := ⟨fun _ => 1⟩)
      ⟨_, reads_weightedSystem hG hW hW' hb h hκ.isInvertible, rfl⟩ hR
        (mem_integralForms_weighted hX hG hb) fun q hq => ?_
    obtain ⟨w, hw⟩ := exists_testIntegral_eq hX hG hr hrδ hq
    exact funext hw ▸
      ((testIntegral hX w).toLinearMap ∘ₗ (weightedSpaces hX hG hr hrδ).value).isLinear
  · intro hf
    have hu : Border.IsUniquelySolvable (surfaceOperator v X T) (decayingSpace v σ δ)
        (decayingSpace v σ δ) (b.weighted hX G).ψ (b.weighted hX G).Q (b.weighted hX G).M :=
      ⟨hf.1, ⟨fun u v => hf.2.2.1 u u.2 v v.2, fun c u => hf.2.2.2.1 c u u.2⟩, hf.2.2.2.2⟩
    have hL : (termOperator hX h).IsFredholm := by
      rw [termOperator_weightedSystem hX hG hT (b := b)]
      exact (hT.weighted hX hG).isFredholm_surfaceMap hX fun p hp => hA p hp r ⟨hr, hrδ.le⟩
    let V : Submodule ℝ (decayingSpace v σ δ) :=
      .span ℝ (range fun j => ⟨(b.weighted hX G).ψ j, hu.mem j⟩)
    have hV : FiniteDimensional ℝ V := .span_of_finite ℝ (finite_range _)
    obtain ⟨S', hS', -⟩ := hR.exists_reads hL hu V fun j => Submodule.subset_span (mem_range_self j)
    obtain ⟨B, hB, hBQ⟩ := hS'.exists_lastMap
    set S := (weightedSystem hX hG T A b).operator hX h with hSdef
    have h1 (z : SobolevField hX × (Fin b.m → ℝ)) : (S z).1 = (S' z).1 :=
      ((hasVectors hG hW hb h).fst_eq z.1 z.2).trans (hS'.fst_eq z.1 z.2).symm
    have h2 (z : SobolevField hX × (Fin b.m → ℝ)) (y) (hz : S' z = (0, y)) : S z = (0, B y) := by
      have h3 : (S' z).1 = 0 := congrArg Prod.fst hz
      obtain ⟨u, hu, -⟩ := hS'.exists_good hR (x := z.1) (p := z.2) (f := 0)
        (h3.trans (map_zero _).symm)
      refine Prod.ext ((h1 z).trans h3) ?_
      refine (snd_operator_eq hG hW hW' hb h hu z.2).trans (Eq.trans ?_ (hBQ z u y hu hz))
      exact ((congrArg ((b.weighted hX G).Q u + ·) (Matrix.zero_mulVec z.2)).trans
        (add_zero _)).symm
    let e := B.toContinuousLinearEquivOfDetNeZero hB.ne'
    have hi : Function.Bijective S := by
      refine ⟨(injective_iff_map_eq_zero S).2 fun z hz => ?_, fun w => ?_⟩
      · have h0 : (S z).1 = 0 := congrArg Prod.fst hz
        have h3 : S' z = (0, (S' z).2) := Prod.ext ((h1 z).symm.trans h0) rfl
        have h4 : e (S' z).2 = 0 := congrArg Prod.snd ((h2 z _ h3).symm.trans hz)
        rw [e.map_eq_zero_iff.1 h4] at h3
        exact hS'.isInvertible.injective (h3.trans (map_zero _).symm)
      · obtain ⟨z, hz⟩ := hS'.isInvertible.surjective w
        obtain ⟨z', hz'⟩ := hS'.isInvertible.surjective (0, e.symm (w.2 - (S z).2))
        refine ⟨z + z', (map_add S z z').trans ((congrArg (S z + ·) (h2 z' _ hz')).trans ?_)⟩
        refine Prod.ext ((add_zero _).trans ((h1 z).trans (congrArg Prod.fst hz))) ?_
        exact (congrArg ((S z).2 + ·) (e.apply_symm_apply _)).trans (add_sub_cancel _ _)
    have hi : S.IsInvertible := ⟨.ofBijective S (LinearMap.ker_eq_bot.2 hi.1)
      (LinearMap.range_eq_top.2 hi.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    have h3 : 0 < ‖S.inverse‖ + 1 := by positivity
    exact ⟨(‖S.inverse‖ + 1)⁻¹, {
      isBoundedTerm := h
      norm_le := fun z P _ => by
        have h4 : (weightedSystem hX hG T A b).term z (0, P) = 0 := by simp [weightedSystem]
        rw [h4, norm_zero]
        positivity
      isSymmetricLoop := (hT.weighted hX hG).isSymmetricLoop
      isNondegeneratePotential := fun p hp => hA p hp r ⟨hr, hrδ.le⟩
      hasEndLoops := hasEndLoops_weightedSystem hX hG hT b
      even := hbm
      isInvertible := hi
      pos := inv_pos.2 h3
      le_norm := fun x => by
        rw [inv_mul_le_iff₀ h3]
        have h4 := S.inverse.le_opNorm (S x)
        rw [hi.inverse_apply_self] at h4
        exact h4.trans (by gcongr; linarith) }⟩

end FarFloer.Taubes
