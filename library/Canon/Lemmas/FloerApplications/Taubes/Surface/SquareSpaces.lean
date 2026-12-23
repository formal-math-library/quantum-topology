/-
The index of an operator on a punctured surface in L².
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.RealisedIndex
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIndex
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The index in `L²`

The functions on a punctured surface that decay exponentially at all punctures are square
integrable.  If the limits at the punctures are nondegenerate, an operator of Cauchy-Riemann type
has the same index on them as on the functions that may grow at the negative ends.  So its index is
that of the operator from `L²_1` to `L²`.

## Main definition

* `FarFloer.Taubes.squareSpaces hX`: the decaying functions in `L²`.

## Main results

* `FarFloer.Taubes.mem_surfaceSpace_one`: the decaying functions.
* `FarFloer.Taubes.realises_surfaceMap`: the operator on them.
* `FarFloer.Taubes.hasSurfaceIndex_iff_index_surfaceMap`: the index.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ}

/-- The distance along an end does not depend on the sign of the end. -/
theorem abs_re_endCoordinate (p : v.Domain) (s s' : ℤˣ) (z : v.Domain) :
    |(endCoordinate v p s z).re| = |(endCoordinate v p s' z).re| := by
  have h (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  simp only [re_endCoordinate, abs_mul, abs_neg, abs_div, h]

/-- **Functions that decay at all punctures.** -/
theorem mem_surfaceSpace_one [T1Space v.Domain] (σ : v.Domain → ℤˣ) : f ∈ surfaceSpace v 1 ↔
    (∀ p ∈ v.punctures, f p = 0) ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
      ∀ p ∈ v.punctures, ∃ δ > 0, f =O[𝓝[≠] p]
        fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun p _ => ?_
  have h (δ : ℝ) : (fun z => Real.exp (-δ * (endCoordinate v p 1 z).re)) =ᶠ[𝓝[≠] p]
      fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by
    simpa [abs_re_endCoordinate p (σ p) 1] using eventuallyEq_exp_abs_re p 1 δ
  simp only [Pi.one_apply, forall_const, isBigO_congr .rfl (h _)]
  simp

/-- Functions that decay at all punctures are among those on which the operators act. -/
theorem surfaceSpace_one_le [T1Space v.Domain] (σ : v.Domain → ℤˣ) :
    surfaceSpace v 1 ≤ surfaceSpace v σ := fun f hf => by
  obtain ⟨h0, h1, h2⟩ := (mem_surfaceSpace_one σ).1 hf
  refine ⟨h0, h1, fun p hp => ?_⟩
  obtain ⟨δ, hδ, h3⟩ := h2 p hp
  refine ⟨fun h => ⟨δ, hδ, h3.congr' .rfl ?_⟩, fun h ε hε => ?_⟩
  · simpa [h] using (eventuallyEq_exp_abs_re p (σ p) δ).symm
  · have h4 : (fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|)) =O[𝓝[≠] p]
        fun z => Real.exp (- -ε * |(endCoordinate v p (σ p) z).re|) := .of_bound 1 <|
      .of_forall fun z => by
        rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (neg_le_neg (neg_le_iff_add_nonneg.2 (add_nonneg hδ.le hε.le))) (abs_nonneg _))
    exact (h3.trans h4).congr' .rfl
      (by simpa [h] using (eventuallyEq_exp_abs_re p (σ p) (-ε)).symm)

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

theorem memLp_of_mem_surfaceSpace_one (hf : f ∈ surfaceSpace v 1) :
    MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume :=
  memLp_of_isBigO hX hf.2.1.continuousOn ((mem_surfaceSpace_one σ).1 hf).2.2

/-- The functions that decay at all punctures, in `L²`. -/
def squareSpaces : WeakSpaces (surfaceSpace v 1) (SobolevField hX) (SquareField hX) where
  value := {
    toFun f := (memLp_of_mem_surfaceSpace_one hX f.2).toLp _
    map_add' _ _ := MemLp.toLp_add _ _
    map_smul' _ _ := MemLp.toLp_const_smul _ _ }
  incl := (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue
  value_injective := (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext <| funext fun z => by
    have h1 : (fun z : surface v => f.1 z) = 0 := by
      refine (Continuous.ae_eq_iff_eq (surfaceMetric hX).volume ?_ continuous_zero).1
        (((memLp_of_mem_surfaceSpace_one hX f.2).toLp_eq_toLp_iff .zero).1
          (hf.trans (MemLp.toLp_zero _).symm))
      exact f.2.2.1.continuousOn.domRestrict
    by_cases hz : z ∈ v.punctures
    · exact f.2.1 z hz
    · exact congrFun h1 ⟨z, hz⟩
  incl_injective := MetricBundle.injective_jetValue _
  denseRange_value := by
    set F := MetricBundle.trivial (surfaceMetric hX) ℂ
    refine fun G => closure_minimal (range_subset_iff.2 fun J => ?_) isClosed_closure
      (F.denseRange_jetValue G)
    refine MetricBundle.jets_induction (isClosed_closure.preimage F.jetValue.continuous)
      (fun J u hu hJ => subset_closure ?_) J
    obtain ⟨g, hg, hgu⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hu
    have h := surfaceTests_le_surfaceSpace 1 hg
    exact ⟨⟨g, h⟩, Lp.ext ((memLp_of_mem_surfaceSpace_one hX h).coeFn_toLp.trans
      (hJ.fst_ae_eq.trans (.of_eq (funext hgu).symm)).symm)⟩

theorem coeFn_value_squareSpaces (f : surfaceSpace v 1) :
    (squareSpaces hX).value f =ᵐ[(surfaceMetric hX).volume] fun z => f.1 z :=
  (memLp_of_mem_surfaceSpace_one hX f.2).coeFn_toLp

variable (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
include hA

/-- **The operator in `L²`.** -/
theorem realises_surfaceMap :
    (squareSpaces hX).Realises (surfaceOperator v X T) (surfaceMap hX (hT.memLp hX)) where
  isLinearMap := isLinearMap_surfaceOperator fun _ hf => hf.2.1
  exists_weak u f h := by
    obtain ⟨K, hK⟩ := hT.exists_isJet hX hA (surfaceSpace_one_le σ u.2) fun p hp =>
      h ▸ ((mem_surfaceSpace_one σ).1 f.2).2.2 p hp
    exact ⟨K, Lp.ext (hK.fst_ae_eq.trans (coeFn_value_squareSpaces hX u).symm),
      Lp.ext ((surfaceMap_ae_eq hX (hT.memLp hX) hK).trans
        (h ▸ (coeFn_value_squareSpaces hX f).symm))⟩
  exists_good K f h := by
    obtain ⟨u, hu, hf, hK⟩ := hT.exists_mem_surfaceFields hX hA (surfaceSpace_one_le σ f.2)
      (h ▸ coeFn_value_squareSpaces hX f)
    have h1 : u ∈ surfaceSpace v 1 := (mem_surfaceSpace_one σ).2 ⟨hu.1, hu.2.1, fun p hp =>
      hT.exists_isBigO hX hp (hA p hp) hu.2.1 (fun _ => isBigO_exp_abs_of_mem_surfaceFields hu hp)
        (hf ▸ ((mem_surfaceSpace_one σ).1 f.2).2.2 p hp)⟩
    exact ⟨⟨u, h1⟩, Lp.ext (hK.trans (coeFn_value_squareSpaces hX ⟨u, h1⟩).symm), hf⟩

/-- **The index in `L²`.** -/
theorem hasSurfaceIndex_iff_index_surfaceMap {n : ℤ} : HasSurfaceIndex v σ X T n ↔
    (surfaceMap hX (hT.memLp hX)).toLinearMap.index = n := by
  have h1 := hasIndexOn_of_realises (realises_surfaceMap hX hT hA) (hT.isFredholm_surfaceMap hX hA)
  rw [hasSurfaceIndex_iff, hasIndexOn_iff_of_le (surfaceSpace_one_le σ)
    (isLinearMap_surfaceOperator (X := X) (T := T) (W := surfaceSpace v σ) fun _ hf => hf.2.1)
    (fun g hg => ?_) fun f hf hf' => (mem_surfaceSpace_one σ).2 ⟨hf.1, hf.2.1, fun p hp =>
      hT.exists_isBigO hX hp (hA p hp) hf.2.1 (fun _ => isBigO_exp_abs_of_mem_surfaceFields hf hp)
        (((mem_surfaceSpace_one σ).1 hf').2.2 p hp)⟩]
  · exact ⟨fun ⟨_, h2⟩ => h1.elim fun _ h3 => h3.2.2.symm.trans h2.2.2, fun h2 => h2 ▸ h1⟩
  · obtain ⟨f, hf, h2⟩ := exists_sub_mem_surfaceTests hX hT hg
    have h3 := surfaceTests_le_surfaceSpace 1 h2
    exact ⟨f, hf, by simpa using sub_mem hg (surfaceSpace_one_le σ h3), h3⟩

end FarFloer.Taubes
