/-
The tori over one circle of a surface are removed from several necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Holes
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandPairing

/-!
# Holes over a circle

Necks over a surface are cut open along the tori over a given circle of the surface.

## Main definitions

* `FurtherProofs.PropertyP.HasBandHoles n`: odd tori over given circles may be removed.

## Main results

* `FurtherProofs.PropertyP.HasBandHoles.exists_isHoled`: they are removed from several necks.
-/

open scoped Manifold
open Set Manifold TopologicalSpace
open Canon (IsAnnularBand)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The torus over a circle in the middle of the neck is removed** if it is odd. -/
def HasBandHoles (n : Counting) : Prop :=
  ∀ ⦃K : SurfaceNeck⦄ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄ ⦃e : ℝ × ℝ → K⦄ ⦃d : ℤ⦄,
    K.IsIn X k → X.IsConnected → IsAnnularBand (𝓡 2) e → Odd d →
    HasDegree K.right (fun t => e (t, 0)) d →
    ∃ (Y : TwistedSpace) (U : Opens X.toPiece) (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
      (h : X.toPiece.restrict U hU → Y.toPiece), Y.IsConnected ∧ K.IsHole n k h ∧
        ∀ x, x ∈ U ↔ ∀ y t, ‖K.plane y‖ = 1 → (K.base y).2 = e (t, 0) → k y ≠ x

/-- **The tori over one circle are removed from several necks.** -/
theorem HasBandHoles.exists_isHoled {n : Counting} (hH : HasBandHoles n) (hn : IsInvariant n)
    {K : SurfaceNeck} {X : TwistedSpace} (hX : X.IsConnected) {e : ℝ × ℝ → K}
    (he : IsAnnularBand (𝓡 2) e) {d : ℤ} (hd : Odd d)
    (hed : HasDegree K.right (fun t => e (t, 0)) d) {L : List (K.piece → X.toPiece)}
    (hL : ∀ k ∈ L, K.IsIn X k) (hLd : L.Pairwise fun k k' => Disjoint (range k) (range k')) :
    ∃ (Y : TwistedSpace) (f : Y.toPiece → X.toPiece), Y.IsConnected ∧
      IsHoled n (L.map (Sigma.mk (β := fun K : SurfaceNeck => K.piece → X.toPiece) K)) f ∧
      ∀ x, x ∈ range f ↔
        ∀ k ∈ L, ∀ y t, ‖K.plane y‖ = 1 → (K.base y).2 = e (t, 0) → k y ≠ x := by
  induction L with
  | nil => exact ⟨X, id, hX, isHoled_nil hn hX, fun x => by simp⟩
  | cons k L ih =>
    obtain ⟨hk, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨hkL, hLd⟩ := List.pairwise_cons.1 hLd
    obtain ⟨Y, f, hY, hf, hr⟩ := ih hL hLd
    have hkL' : ∀ κ ∈ L.map (Sigma.mk (β := fun K : SurfaceNeck => K.piece → X.toPiece) K),
        Disjoint (range k) (range κ.2) := List.forall_mem_map.2 hkL
    obtain ⟨k', hk', hkY⟩ := hf.exists_isIn hk hkL'
    obtain ⟨Z, U, hU, h, hZ, hh, hUk⟩ := hH hkY hY he hd hed
    obtain ⟨f', hf', hr'⟩ := hh.exists_isHoled
    refine ⟨Z, f ∘ f', hZ, hf.cons hk' hf' hkL', fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨z, rfl⟩
      exact List.forall_mem_cons.2 ⟨fun y t hy ht h1 => (hUk _).1 ((hr' _).1 ⟨z, rfl⟩) y t hy ht
        (hf.isPart.injective ((hk' y).trans h1)), (hr _).1 ⟨f' z, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
      obtain ⟨y, rfl⟩ := (hr x).2 h2
      obtain ⟨z, rfl⟩ := (hr' y).2 ((hUk y).2 fun w t hw ht h3 =>
        h1 w t hw ht ((hk' w).symm.trans (congrArg f h3)))
      exact ⟨z, rfl⟩

end FurtherProofs.PropertyP

end
