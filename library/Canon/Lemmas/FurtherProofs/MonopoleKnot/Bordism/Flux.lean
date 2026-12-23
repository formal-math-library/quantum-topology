/-
The values of the first Chern class of a spin-c structure at the ends of a bordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Exact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Flux
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# Values of the first Chern class at the ends of a bordism

Let a map of a bordism to the unit circle be constant in time far out on the ends.  The values of
the first Chern class of a spin-c structure on the duals of its restrictions add up to the same
number over the incoming and over the outgoing ends.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.sum_degree_eq`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SeibergWitten

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}

/-- **The values of the first Chern class** at the incoming and the outgoing ends. -/
theorem sum_degree_eq {X : Bordism Y Y'} {S : SpincStructure X.frame}
    {v : ∀ i, (y : (Y i).Slice) → TangentSpace (𝓡 3) y}
    {w : ∀ i, (y : (Y' i).Slice) → TangentSpace (𝓡 3) y}
    (hv : ∀ i, S.bundle.HasField (X.incoming i).map (v i))
    (hw : ∀ i, S.bundle.HasField (X.outgoing i).map (w i))
    {θ : X.Space → ℂ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1)
    {η : ∀ i, (Y i).Slice → ℂ} {ζ : ∀ i, (Y' i).Slice → ℂ} {r : ℝ}
    (hη : ∀ i p, p.1 < -r → θ ((X.incoming i).map p) = η i p.2)
    (hζ : ∀ i p, r < p.1 → θ ((X.outgoing i).map p) = ζ i p.2)
    {o : ∀ i, Manifold.Orientation (𝓡 3) (Y i).Slice}
    {o' : ∀ i, Manifold.Orientation (𝓡 3) (Y' i).Slice} (ho : ∀ i, (Y i).metric.IsOriented (o i))
    (ho' : ∀ i, (Y' i).metric.IsOriented (o' i)) :
    ∑ i, IsTuraevClass.degree (o i) (Y i).isLocalFrameOn (η i) (v i) =
      ∑ i, IsTuraevClass.degree (o' i) (Y' i).isLocalFrameOn (ζ i) (w i) := by
  choose hv1 hv0 g hg using hv
  choose hw1 hw0 g' hg' using hw
  have hR : r < max r 0 + 1 := (le_max_left r 0).trans_lt (lt_add_one _)
  obtain ⟨S₁, -, W, -, -, -, h2, h3⟩ := exists_cobordism S
    (N := fun i => ⟨v i, hv1 i, hv0 i, 0, FramedSlice.isTame_zero (hv1 i) (hv0 i)⟩)
    (N' := fun i => ⟨w i, hw1 i, hw0 i, 0, FramedSlice.isTame_zero (hw1 i) (hw0 i)⟩)
    hg hg' (r := max r 0 + 1) (by positivity)
  have := W.sigmaCompactSpace
  have h4 := sum_sign_mul_degree_eq_zero (Φ := W.toEnd) W.isEndSystem hθ h1 (η := Sum.rec η ζ)
    (by
      rintro (i | i) p hp
      · have hp : p.1 < 0 := neg_pos.1 (((W.mem_source_map _ p).1 hp).trans_eq (neg_one_mul p.1))
        exact (congrArg θ (h2 i p hp)).trans (hη i _ (by linarith))
      · have hp : 0 < p.1 := ((W.mem_source_map _ p).1 hp).trans_eq (one_mul p.1)
        exact (congrArg θ (h3 i p hp)).trans (hζ i _ (by linarith))) (Sum.rec o o') (by
      rintro (i | i) y
      exacts [FramedSlice.orientation_toBasisAt (ho i) y,
        FramedSlice.orientation_toBasisAt (ho' i) y])
  rw [Fintype.sum_sum_type] at h4
  rw [← neg_add_eq_zero, ← Finset.sum_neg_distrib]
  exact (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (neg_one_mul _).symm)
    (Finset.sum_congr rfl fun i _ => (one_mul _).symm)).trans h4

end Bordism

end FurtherProofs.MonopoleKnot
