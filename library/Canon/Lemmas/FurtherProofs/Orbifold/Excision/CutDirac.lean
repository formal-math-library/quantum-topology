/-
Operators of Dirac type over orbifolds which agree far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.CutCompact
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Operator

/-!
# Operators over orbifolds which agree far out

Let two manifolds with bundles have a part in common, and let a cut-off on it be constant far out.
Operators of Dirac type with the same symbol commute with the cut-off up to a compact operator if
their terms of order zero, which need not be local, agree on the sections which vanish on a compact
set.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isCompactOperator_of_forall_eq_zero`: operators which
  vanish far out are compact on the sections of class `L²_1`.
* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.isCompactOperator_diracOperator_sub`:
  the operators of Dirac type.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (symbolMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {K Q : Set M}

/-- **Operators which vanish far out** are compact on the sections of class `L²_1`. -/
theorem MetricBundle.isCompactOperator_of_forall_eq_zero [I.Boundaryless] [T2Space M]
    (F : MetricBundle T V) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Lp V 2 T.volume →L[ℝ] Y} (hQ : IsCompact Q)
    (hC : ∀ (J : F.jets) (w : M → V), F.IsJet J.1 w → (∀ x ∈ Q, w x = 0) → C (F.jetValue J) = 0) :
    IsCompactOperator (C ∘L F.jetValue) := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨L, hL, hQL, -⟩ := exists_compact_between hQ isOpen_univ (subset_univ Q)
  obtain ⟨θ, hθs, hθ1, hθ0, -⟩ :=
    exists_isSmoothFunction_one_nhds I hQ.isClosed hQL
  have hc : HasCompactSupport θ := HasCompactSupport.intro hL hθ0
  have hθ := isBoundedCutoff_of_hasCompactSupport T hθs hc
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    ((F.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp C)
  refine jets_induction (P := fun J => C (F.jetValue (F.jetSmul hθ J)) = C (F.jetValue J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  refine sub_eq_zero.1 ?_
  rw [← map_sub, ← map_sub]
  refine hC _ _ ((hJ.smulJet hθ).sub hJ) fun x hx => ?_
  rw [(hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul, sub_self]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
  {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {γ : Fin n → V →L[ℝ] W}
  {A : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {A' : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume}

/-- **Operators of Dirac type which agree far out** commute with a cut-off which is constant far
out, up to a compact operator. -/
theorem MetricFrame.IsSharedCutoff.isCompactOperator_diracOperator_sub [T2Space M] [T2Space N]
    [I'.Boundaryless] [I.Boundaryless] (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : IsCompact K)
    (hχ : ∀ y ∉ K, ∀ i, T.frameDeriv i χ' y = 0) (hQ : IsCompact Q)
    (hA : ∀ (J : F.jets) (w : M → V), F.IsJet J.1 w → (∀ x ∈ Q, w x = 0) →
      A' (h.cutLp V (F.jetValue J)) = h.cutLp W (A (F.jetValue J))) :
    IsCompactOperator (F'.diracOperator γ A' ∘L h.cutJets hF -
      h.cutLp W ∘L F.diracOperator γ A) := by
  refine h.isCompactOperator_comp_cutJets_sub (σ := symbolMap γ) (b := A ∘L F.jetValue)
    (b' := A' ∘L F'.jetValue) hF hK hχ rfl rfl ?_
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    (F.isCompactOperator_of_forall_eq_zero (C := A' ∘L h.cutLp V - h.cutLp W ∘L A) hQ
      fun J w hJ hw => sub_eq_zero.2 (hA J w hJ hw))
  exact congrArg (fun f => A' f - h.cutLp W (A (F.jetValue J))) (h.jetValue_cutJets hF J).symm

end FurtherProofs.Orbifold
