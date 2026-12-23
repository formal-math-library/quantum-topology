import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Exists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.End
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Ends
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Braids

/-!
# Regular pairs in the fibres of the slice

## Main results

* `SeidelSmith.exists_isPairOf_fibre`: regular pairs exist.
* `SeidelSmith.IsPairOf.isSame_fibre`: they are connected over paths of fibres.
-/

open Set Function Module EmbeddedKahler HeegaardFloer FurtherTheory.SymplecticKhovanov
open SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff Manifold

namespace SeidelSmith

variable {n : ℕ} {A B A' B' : Set (Slice n)} {a b a' b' : Slice n → ℝ}

/-- Regular pairs exist in the fibres. -/
theorem exists_isPairOf_fibre {T : Type} (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    (hA : IsExactPath (2 * n) (fun _ => fibre n μ) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) (hsA : IsSpherePower n A)
    (hB : IsExactPath (2 * n) (fun _ => fibre n μ) B fun _ => id)
    (hb : IsGrading (fibreVolume n) B b) (hsB : IsSpherePower n B) (v : Slice n → T) :
    ∃ P, IsPairOf n (fibreVolume n) (fibre n μ) A a B b v P := by
  obtain ⟨M, _, _, _, _, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre hn hμ
  exact exists_isPairOf (isRegularFibre_fibre hn hμ) (finrank_slice_eq_add n) rfl hι hr
    (isVolumeFormOn_fibre hn hμ) (isGradedLagrangian_of_isExactPath hA ha)
    (isGradedLagrangian_of_isExactPath hB hb) hsA hsB v

/-- **Regular pairs over a path of fibres** are the same. -/
theorem IsPairOf.isSame_fibre {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {S : Set T}
    {P Q : MarkedPair T} (hn : 1 ≤ n) {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r))
    (hA : AreJoined (fibreVolume n) (fun r => fibre n (c r)) A a A' a')
    (hB : AreJoined (fibreVolume n) (fun r => fibre n (c r)) B b B' b') {v : ℝ × Slice n → T}
    (hv : ContDiff ℝ ∞ v) (hS : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ fibre n (c r), v (r, y) ∈ S)
    (hP : IsPairOf n (fibreVolume n) (fibre n (c 0)) A a B b (fun y => v (0, y)) P)
    (hQ : IsPairOf n (fibreVolume n) (fibre n (c 1)) A' a' B' b' (fun y => v (1, y)) Q) :
    P.IsSame S Q 0 := by
  simp only [← level_fibreEquation hn] at hP hQ hA hB hS
  exact hP.isSame (isTameFamily_fibreEquation hn) (isVolumeFamily_fibreEquation hn)
    (finrank_slice_eq_add n) hc hi hA hB hv hS hQ

end SeidelSmith
