/-
The numbers of unions do not change if an odd torus is removed from a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusRemoval
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.ProportionalHalves

/-!
# The numbers of halves with a hole

An odd torus is removed from a half.  The new half has a torus end, and the numbers of its unions
without insertions are those of the old half.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_hasNumber`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A piece which is the whole space with the same metric far out has the same number. -/
theorem Piece.IsPart.abs_number_eq {X Y : TwistedSpace} (hX : X.IsConnected)
    {f : X.toPiece → Y.toPiece} (hf : Piece.IsPart f) (hs : Function.Surjective f)
    {K : Set X.toPiece} (hK : IsCompact K) (hfK : ∀ x ∉ K, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) f x (X.toPiece.frame i x) = Y.toPiece.frame i (f x)) :
    |number Y []| = |number X []| := by
  obtain ⟨ε, hε⟩ := isInvariant_number.part hX hf hs ⟨K, hK, fun x hx => ⟨1, one_mem _, fun i =>
    (hfK x hx i).trans (by simp [Matrix.one_apply])⟩⟩
  rw [hε [] [] .nil .nil, abs_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **An odd torus is removed** from a half without torus ends.  The new half has one torus end, and
its unions have the same numbers. -/
theorem TwistedHalf.exists_forall_hasNumber [Nonempty N] {R : TwistedHalf f A c} (hR : R.card = 0)
    {m : Fin 2 → ℤ} {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece} (hφ : Piece.IsPart φ)
    (hφc : Piece.CarriesField φ (fun _ => unitI) R.complexField)
    (hφR : ∀ x, R.neckTime (φ x) = -1) :
    ∃ L : TwistedHalf f A c, 0 < L.card ∧
      ∀ {Q : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} {n : ℤ},
        R.HasNumber Q n → L.HasNumber Q n := by
  obtain ⟨L, j, ψ, h⟩ := exists_isHoled hR .punctured hφ hφc hφR
  refine ⟨L, h.card_eq.trans_gt one_pos, ?_⟩
  rintro Q n ⟨X, i, k, T, hX, hXc, hn⟩
  obtain ⟨Y, i', k', hY⟩ := L.exists_isUnion Q hX.one_le
  -- the torus is cut out
  have hφX := hX.isPart_comp hφ fun x => (hφR x).trans_lt (by norm_num)
  obtain ⟨C, l, hC⟩ := X.exists_isComplement_torusHalf hφX.1 (hφX.2 hφc)
  obtain ⟨X', G, i₁, k₁, hX', ⟨hG, hGs, -, K, hK, hGK⟩, -⟩ := hC.exists_isUnion 1 le_rfl
  obtain ⟨Y', i₂, k₂, hY'⟩ := C.exists_isUnion (torusHalf .punctured m) le_rfl
  have hXc' := (hG.isConnected_iff hGs).2 hXc
  have hYc' := hC.isConnected_torusHalf hφX.1 hY' hXc
  obtain ⟨ε, hε⟩ := exists_forall_number_torusHalf_eq hX' hY' hXc' hYc'
  -- the spaces are the same
  obtain ⟨F, hF, hFr, hFψ, K', hK', hFK⟩ :=
    h.exists_isPart hR (isNeckPart_torusFill _ m) hφ hφR hX hY
  obtain ⟨ι, hι, hιs, hιK⟩ := hC.exists_surjective hφX.1 hY' (isNeckPart_torusFill _ m) hF hFr
    (hY.isPart_comp h.isPart_end fun x => by
      rw [h.neckTime_eq, h.apply_end, hφR]
      norm_num).1 hFψ hFK
  have hYc := (hι.isConnected_iff hιs).2 hYc'
  refine ⟨Y, i', k', T, hY, hYc, ?_⟩
  rw [← hn, hG.abs_number_eq hXc' hGs hK hGK, ← hι.abs_number_eq hYc hιs hK' hιK,
    hε [] [] [] (by simp) .nil .nil .nil, abs_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

end FurtherProofs.PropertyP
