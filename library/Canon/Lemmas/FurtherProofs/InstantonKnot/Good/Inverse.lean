/-
The linearised equation with finitely many terms as parameters has a bounded right inverse.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Fredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Obstructions
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ParameterOperator

/-!
# Right inverses of the linearised equation

Let an instanton be regular together with finitely many terms.  Then the linearised equation is onto
if multiples of these terms are added, with a bounded right inverse.

## Main results

* `ContinuousLinearMap.IsFredholm.exists_preimage`: Fredholm operators with finitely many
  parameters.
* `FurtherProofs.InstantonKnot.SliceTerm.IsInstanton.exists_preimage`: the right inverse.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

/-- A Fredholm operator to a Hilbert space is onto together with finitely many vectors `q i`, if no
vector is orthogonal to its range and to them.  Then there is a bounded right inverse. -/
theorem ContinuousLinearMap.IsFredholm.exists_preimage {X Y ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [Fintype ι] {D : X →L[ℝ] Y} (hD : D.IsFredholm) {q : ι → Y}
    (h : ∀ p, (∀ x, ⟪p, D x⟫ = 0) → (∀ i, ⟪p, q i⟫ = 0) → p = 0) : ∃ K > 0, ∀ y, ∃ x,
      ∃ r : ι → ℝ, D x + ∑ i, r i • q i = y ∧ ‖x‖ ≤ K * ‖y‖ ∧ ∀ i, |r i| ≤ K * ‖y‖ := by
  classical
  let L : (ι → ℝ) × X →L[ℝ] Y := (∑ i, (ContinuousLinearMap.proj i).smulRight (q i)).coprod D
  have hL (r : ι → ℝ) (x) : L (r, x) = ∑ i, r i • q i + D x := by simp [L]
  have hF : L.IsFredholm := (FurtherProofs.PropertyP.isFredholm_of_comp_inr (by
    rwa [ContinuousLinearMap.coprod_comp_inr])).1
  have : CompleteSpace L.range := hF.isClosed_range.completeSpace_coe
  have hs : Function.Surjective L := by
    refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
      ((Submodule.eq_bot_iff _).2 fun p hp => ?_))
    have hp' (r : ι → ℝ) (x) : ⟪p, L (r, x)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hp
    refine h p (fun x => by simpa [hL] using hp' 0 x) fun i => ?_
    simpa [hL, Pi.single_apply, ite_smul] using hp' (Pi.single i 1) 0
  obtain ⟨K, hK, h⟩ := L.exists_preimage_norm_le hs
  refine ⟨K, hK, fun y => ?_⟩
  obtain ⟨⟨r, x⟩, rfl, hy⟩ := h y
  exact ⟨x, r, by rw [hL, add_comm], (_root_.norm_snd_le (r, x)).trans hy, fun i =>
    ((norm_le_pi_norm r i).trans (_root_.norm_fst_le (r, x))).trans hy⟩

namespace FurtherProofs.InstantonKnot.SliceTerm.IsInstanton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {B : ℝ × N → FormSpace}

/-- **The linearised equation is onto with finitely many parameters**, and has a bounded right
inverse. -/
theorem exists_preimage (hS : S.IsRegular) (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) {𝓢 : Set (SliceTerm F)} [Fintype 𝓢]
    (hB𝓢 : S.IsRegularWith 𝓢 B) {q : 𝓢 → Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (hq : ∀ Q, ∀ᵐ x ∂T.cylinder.volume, toForm (q Q x) = Q.1.line.toFun B x) :
    ∃ K > 0, ∀ y, ∃ J, ∃ r : 𝓢 → ℝ,
      S.line.sliceDeriv hB.isConnection hb hC 0 J + ∑ Q, r Q • q Q = y ∧
        ‖J‖ ≤ K * ‖y‖ ∧ ∀ Q, |r Q| ≤ K * ‖y‖ := by
  refine (hB.isFredholm_sliceDeriv hS hb hC).exists_preimage fun p hp hpq => ?_
  obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hB.isConnection hb hC hp
  have hψ0 : ψ = 0 := hB𝓢 ψ hψ fun Q hQ => by
    rw [← hpq ⟨Q, hQ⟩, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hpψ, hq ⟨Q, hQ⟩] with x h2 h3
    rw [← h2, ← h3, toForm.inner_map_map]
  refine Lp.ext ?_
  filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
  rw [h2]
  exact toForm.injective (by rw [h1, hψ0, Pi.zero_apply, Pi.zero_apply, map_zero])

end FurtherProofs.InstantonKnot.SliceTerm.IsInstanton
