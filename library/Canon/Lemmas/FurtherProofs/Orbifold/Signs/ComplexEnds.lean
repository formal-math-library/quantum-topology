/-
Operators of first order which are complex linear on the ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Change
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.BoundedSection

/-!
# Operators with complex ends

On an orbifold a section `w` of a bundle acts on the sections of another one.  Off a compact set its
square is `-1`.  Operators of first order with a common principal part, which commute with `w` up to
limits of operators of finite rank, are complex linear in pairs.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsLocallyNear F D L`: over compact sets the operators
  `L` and `D` agree up to limits of operators of finite rank.
* `FurtherProofs.Orbifold.IsEndStructure F₀ B w σ`: the action of `w` is a complex structure
  off a compact set.

## Main result

* `FurtherProofs.Orbifold.IsEndStructure.isAlmostComplex`: pairs of operators.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (isAlmostComplex_pairStructure pairStructure pairStructure_comp_self)
open FurtherProofs.PropertyP (IsAlmostComplex approximable lpSmul coeFn_lpSmul
  mem_approximable_of_isCompactOperator)
open FurtherProofs.Orbifold.MetricBundle (pairJets coeFn_jetValue_pairJets
  coeFn_jetValue_jetSmul diracOperator_jetSmul)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Over compact sets the operators `L` and `D` agree up to limits of operators of finite rank. -/
structure MetricBundle.IsLocallyNear (F : MetricBundle T V)
    (D L : F.jets →L[ℝ] Lp W 2 T.volume) : Prop where
  sub_comp_jetSmul {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ) : HasCompactSupport θ →
    (L - D) ∘L F.jetSmul hθ ∈ approximable F.jets (Lp W 2 T.volume)
  lpSmul_comp_sub {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ) : HasCompactSupport θ →
    lpSmul W hθ ∘L (L - D) ∈ approximable F.jets (Lp W 2 T.volume)

/-- The action of the section `w` is a complex structure off the support of `σ`. -/
structure IsEndStructure (F₀ : MetricBundle T U) (B : U →ₗ[ℝ] V →ₗ[ℝ] V) (w : M → U)
    (σ : M → ℝ) : Prop where
  isBounded : F₀.IsBounded w
  isBoundedCutoff : T.IsBoundedCutoff σ
  hasCompactSupport : HasCompactSupport σ
  apply_apply (x : M) (v : V) : B (w x) (B (w x) v) = (σ x ^ 2 - 1) • v

variable [FiniteDimensional ℝ U] {F₀ : MetricBundle T U} {F : MetricBundle T V}
  {B : U →ₗ[ℝ] V →ₗ[ℝ] V} {B' : U →ₗ[ℝ] W →ₗ[ℝ] W} {γ : Fin n → V →L[ℝ] W} {w : M → U} {σ : M → ℝ}
  {L L' : F.jets →L[ℝ] Lp W 2 T.volume}

namespace IsEndStructure

/-- The complex structure of pairs of sections of class `L²_1`. -/
def pairJ (h : IsEndStructure F₀ B w σ) (hB : IsParallelPairing F₀ F F B) :
    F.jets × F.jets →L[ℝ] F.jets × F.jets :=
  pairStructure (MetricBundle.pairJets hB h.isBounded) (F.jetSmul h.isBoundedCutoff)

/-- The complex structure of pairs of square integrable sections. -/
def pairLp (h : IsEndStructure F₀ B w σ) :
    Lp V 2 T.volume × Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume × Lp V 2 T.volume :=
  pairStructure (fieldMulL T.volume _ (h.isBounded.memLp B)) (lpSmul V h.isBoundedCutoff)

theorem pairJ_comp_pairJ [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (h : IsEndStructure F₀ B w σ) (hB : IsParallelPairing F₀ F F B) :
    h.pairJ hB ∘L h.pairJ hB = -.id ℝ (F.jets × F.jets) := by
  have hv (u : F.jets) := coeFn_jetValue_pairJets hB h.isBounded u
  have hs (u : F.jets) := coeFn_jetValue_jetSmul h.isBoundedCutoff u
  refine pairStructure_comp_self (fun u => F.injective_jetValue (Lp.ext ?_)) fun u =>
    F.injective_jetValue (Lp.ext ?_)
  · filter_upwards [hv (F.jetSmul h.isBoundedCutoff u), hs u, hs (pairJets hB h.isBounded u), hv u]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_smul]
  · have h0 := Lp.coeFn_sub (F.jetValue (F.jetSmul h.isBoundedCutoff
      (F.jetSmul h.isBoundedCutoff u))) (F.jetValue u)
    rw [← map_sub] at h0
    filter_upwards [hv (pairJets hB h.isBounded u), hv u, h0,
      hs (F.jetSmul h.isBoundedCutoff u), hs u] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.sub_apply, h4, h5, h.apply_apply]
    module

theorem pairLp_comp_pairLp (h : IsEndStructure F₀ B w σ) :
    h.pairLp ∘L h.pairLp = -.id ℝ (Lp V 2 T.volume × Lp V 2 T.volume) := by
  have hv (u : Lp V 2 T.volume) := coeFn_fieldMulL (h.isBounded.memLp B) u
  have hs (u : Lp V 2 T.volume) := coeFn_lpSmul h.isBoundedCutoff u
  refine pairStructure_comp_self (fun u => Lp.ext ?_) fun u => Lp.ext ?_
  · filter_upwards [hv (lpSmul V h.isBoundedCutoff u), hs u,
      hs (fieldMulL T.volume _ (h.isBounded.memLp B) u), hv u] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_smul]
  · filter_upwards [hv (fieldMulL T.volume _ (h.isBounded.memLp B) u), hv u,
      Lp.coeFn_sub (lpSmul V h.isBoundedCutoff (lpSmul V h.isBoundedCutoff u)) u,
      hs (lpSmul V h.isBoundedCutoff u), hs u] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.sub_apply, h4, h5]
    refine (h.apply_apply x (u x)).trans ?_
    module

/-- **Operators which are complex linear on the ends** are complex linear in pairs. -/
theorem isAlmostComplex [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (h : IsEndStructure F₀ B w σ) (h' : IsEndStructure F₀ B' w σ)
    (hB : IsParallelPairing F₀ F F B) (hL : F.IsLocallyNear (F.diracOperator γ 0) L)
    (hL' : F.IsLocallyNear (F.diracOperator γ 0) L')
    (hc : IsAlmostComplex (pairJets hB h.isBounded)
      (fieldMulL T.volume _ (h'.isBounded.memLp B')) L)
    (hc' : IsAlmostComplex (pairJets hB h.isBounded)
      (fieldMulL T.volume _ (h'.isBounded.memLp B')) L') :
    IsAlmostComplex (h.pairJ hB) h'.pairLp (L.prodMap L') := by
  have h0 {K K' : F.jets →L[ℝ] Lp W 2 T.volume} (hK : F.IsLocallyNear (F.diracOperator γ 0) K)
      (hK' : F.IsLocallyNear (F.diracOperator γ 0) K') :
      K ∘L F.jetSmul h.isBoundedCutoff - lpSmul W h'.isBoundedCutoff ∘L K' ∈
        approximable F.jets (Lp W 2 T.volume) := by
    have h1 : T.lpSymbol γ h.isBoundedCutoff ∘L F.jetValue ∈ approximable F.jets _ :=
      mem_approximable_of_isCompactOperator (F.isCompactOperator_fieldMulL
        (T.memLp_top_symbolAt h.isBoundedCutoff γ) h.hasCompactSupport fun x hx =>
          Finset.sum_eq_zero fun i _ => by
            rw [T.frameDeriv_eq_zero_of_notMem_tsupport i hx, zero_smul])
    have h2 := add_mem (sub_mem (hK.sub_comp_jetSmul h.isBoundedCutoff h.hasCompactSupport)
      (hK'.lpSmul_comp_sub h.isBoundedCutoff h.hasCompactSupport)) h1
    refine (congrArg (· ∈ approximable F.jets _) (ContinuousLinearMap.ext fun u => ?_)).mp h2
    have h3 := diracOperator_jetSmul (γ := γ) (B := 0) h.isBoundedCutoff u (by simp)
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub, h3]
    abel
  exact isAlmostComplex_pairStructure hc hc' (h0 hL hL') (h0 hL' hL)

end IsEndStructure

end FurtherProofs.Orbifold
