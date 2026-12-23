/-
The singular points of an orbifold whose local groups have order at most two are thin.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Image
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double

/-!
# The singular points are thin

The singular points of an orbifold whose local groups have order at most two, such as the quotient
of a closed manifold by involutions, have codimension two, so there are cutoff functions with small
energy.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isThin_compl_regular_of_isLocallyDouble`
* `FurtherProofs.Orbifold.MetricFrame.isThin_compl_regular`: closed orbifolds of dimension three.
-/

open scoped Manifold ContDiff
open Set Module

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- **The singular points are thin** if the local groups have at most two elements. -/
theorem MetricFrame.isThin_compl_regular_of_isLocallyDouble {n : ℕ} (T : MetricFrame I X n)
    (h : IsLocallyDouble I X) (hs : IsSharp I X) :
    InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ := by
  have hc : IsClosed (regular : Set (Cover I X))ᶜ := isOpen_regular.isClosed_compl
  rcases (regular : Set (Cover I X))ᶜ.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact InstantonKnot.isThin_of_countable (A := fun i : Empty => i.elim) (fun i => i.elim) hc
      (h0.subset.trans (empty_subset _))
  have hE : 2 ≤ finrank ℝ E := by
    obtain ⟨-, -, -, K, -, -, -, -, hK⟩ := T.exists_image_of_isDoubleAt hs hx (h x)
    omega
  have hF : finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = finrank ℝ E - 2 := by simp
  refine InstantonKnot.isThin_of_image (Fin (finrank ℝ E - 2) → ℝ) (by omega) hc fun y hy => ?_
  obtain ⟨W, hW, O, K, g, hO, hg, hWK, hK⟩ := T.exists_image_of_isDoubleAt hs hy (h y)
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.1
    (show finrank ℝ K ≤ finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) by omega)
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have h1 : ContDiff ℝ 1 fun t => (f' t : E) :=
    (K.subtype ∘ₗ f').toContinuousLinearMap.contDiff
  refine ⟨W, hW, fun t => g (f' t), _, hO.preimage h1.continuous,
    hg.comp h1.contMDiff.contMDiffOn fun t ht => ht, fun z hz => ?_⟩
  obtain ⟨u, ⟨huO, huK⟩, rfl⟩ := hWK ⟨hz.2, hz.1⟩
  have h2 : (f' (f ⟨u, huK⟩) : E) = u := congrArg Subtype.val (LinearMap.congr_fun hf' ⟨u, huK⟩)
  exact ⟨f ⟨u, huK⟩, (congrArg (· ∈ O) h2).mpr huO, congrArg g h2⟩

/-- **The singular points are thin** in a quotient of a closed manifold of dimension three by
involutions. -/
theorem MetricFrame.isThin_compl_regular [IsInvolutive I X] (T : MetricFrame I X 3) :
    InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ :=
  T.isThin_compl_regular_of_isLocallyDouble IsInvolutive.isLocallyDouble IsInvolutive.isSharp

end FurtherProofs.Orbifold
