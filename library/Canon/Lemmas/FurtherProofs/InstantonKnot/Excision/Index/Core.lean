/-
The index of operators over manifolds which consist of the same parts.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.CutCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic

/-!
# Terms which agree on a common part

* `FurtherProofs.InstantonKnot.frameDeriv_neckLeft_comp`: the derivatives of a cut-off vanish off
  the neck.
* `FurtherProofs.InstantonKnot.CommuteCut`: terms of order zero over two manifolds agree on a
  common part, up to compact operators: they commute with a cut-off on this part.
* `FurtherProofs.InstantonKnot.commuteCut_fieldMulL`: fields of linear maps which agree on the
  common part.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero neckLeft_eq_one contDiff_neckLeft
  neckLeft_mul_self_add)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {h : M → ℝ} {h' : N → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The derivatives of a cut-off vanish off the neck. -/
theorem frameDeriv_neckLeft_comp (hh : Continuous h) {y : M} (hy : 1 / 2 < |h y|) (i : Fin n) :
    frameDeriv T.frame i (neckLeft ∘ h) y = 0 := by
  have h1 : ∃ c, neckLeft ∘ h =ᶠ[𝓝 y] fun _ => c := by
    rcases lt_abs.1 hy with h1 | h1
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hh).mem_nhds h1] with z hz
      exact neckLeft_eq_zero (le_of_lt hz)
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hh.neg).mem_nhds h1] with z hz
      have hz' : 1 / 2 < -h z := hz
      exact neckLeft_eq_one (by linarith)
  obtain ⟨c, hc⟩ := h1
  exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.frame i y)) hc.mfderiv_eq).trans
    (frameDeriv_fun_const _ _ _ _)

section Terms

variable [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T' V} (hF : F'.IsIdentification F j) {χ : N → ℝ} {χ' : M → ℝ}
  {b c : F.jets →L[ℝ] Lp W 2 T.volume} {b' c' : F'.jets →L[ℝ] Lp W 2 T'.volume}

/-- Terms of order zero over two manifolds agree on a common part, up to compact operators: they
commute with a cut-off on this part. -/
def CommuteCut (χ : N → ℝ) (χ' : M → ℝ) (b : F.jets →L[ℝ] Lp W 2 T.volume)
    (b' : F'.jets →L[ℝ] Lp W 2 T'.volume) : Prop :=
  ∀ ⦃δ⦄ (s : T'.IsSharedCutoff T j δ χ χ'),
    IsCompactOperator (b' ∘L s.cutJets hF - s.cutLp W ∘L b)

variable {hF}

/-- **Fields of linear maps** which agree on the common part. -/
theorem commuteCut_fieldMulL {β : M → V →L[ℝ] W} {β' : N → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume)
    (hβ' : MemLp β' ∞ T'.volume) (h : ∀ x ∈ j.source, β' x = β (j x)) :
    CommuteCut hF χ χ' (fieldMulL T.volume β hβ ∘L F.jetValue)
      (fieldMulL T'.volume β' hβ' ∘L F'.jetValue) := fun δ s => by
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    (isCompactOperator_zero : IsCompactOperator (0 : F.jets → Lp W 2 T'.volume))
  refine (sub_eq_zero.2 (Lp.ext ?_)).symm
  show fieldMulL T'.volume β' hβ' (F'.jetValue (s.cutJets hF J)) =ᵐ[T'.volume]
    s.cutLp W (fieldMulL T.volume β hβ (F.jetValue J))
  rw [s.jetValue_cutJets hF]
  filter_upwards [coeFn_fieldMulL hβ' (s.cutLp V (F.jetValue J)), s.coeFn_cutLp (F.jetValue J),
    s.coeFn_cutLp (fieldMulL T.volume β hβ (F.jetValue J)),
    s.toIsIdentification.ae_comp (coeFn_fieldMulL hβ (F.jetValue J))] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hx : x ∈ j.source
  · rw [h4 hx, h x hx, map_smul]
  · rw [s.eq_zero hx, zero_smul, zero_smul, map_zero]

end Terms

end Pair

end FurtherProofs.InstantonKnot
