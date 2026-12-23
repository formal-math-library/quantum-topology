/-
Crossed pairs of maps of closed surfaces to the circle differ by a diffeomorphism and squares.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.CrossedPair
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.OddPairs
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingParity

/-!
# Crossed pairs of maps to the circle

The pairing of a crossed pair is odd.  So any two crossed pairs, of two closed oriented surfaces of
one genus, differ by a diffeomorphism and by squares.

## Main results

* `FurtherProofs.PropertyP.IsCrossedPair.exists_odd_circlePairing_eq`
* `FurtherProofs.PropertyP.IsCrossedPair.exists_diffeomorph`
-/

open scoped ContDiff Manifold
open Module Set Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The pairing of a crossed pair is odd.** -/
theorem IsCrossedPair.exists_odd_circlePairing_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {a b : S → ℂ} (h : IsCrossedPair (𝓡 2) a b) (o : Manifold.Orientation (𝓡 2) S) :
    ∃ m : ℤ, Odd m ∧ circlePairing o a b = m := by
  obtain ⟨m, hm⟩ := exists_int_circlePairing_eq o h.contMDiff_left h.norm_left h.contMDiff_right
    h.norm_right
  obtain ⟨s₀, h0, h1⟩ := h.exists_iff
  have h2 := even_ncard_add_of_circlePairing_eq o h.contMDiff_left h.norm_left h.contMDiff_right
    h.norm_right (fun s hs hs' => (h0 s).1 ⟨hs, hs'⟩ ▸ h1) hm
  rw [show {s | a s = -1 ∧ b s = -1} = {s₀} from Set.ext h0, ncard_singleton] at h2
  exact ⟨m, by simpa [Int.even_add_one, add_comm] using h2, hm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type} [TopologicalSpace R] [ChartedSpace H R]
  [IsManifold I ∞ R] [BoundarylessManifold I R] [T2Space R] [CompactSpace R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {R' : Type} [TopologicalSpace R'] [ChartedSpace H' R']
  [IsManifold I' ∞ R'] [BoundarylessManifold I' R'] [T2Space R'] [CompactSpace R']

/-- **Crossed pairs** of two closed oriented surfaces of one genus differ by a diffeomorphism and by
squares. -/
theorem IsCrossedPair.exists_diffeomorph {g : ℕ} (o : Manifold.Orientation I R)
    (o' : Manifold.Orientation I' R') (hE : finrank ℝ E = 2) (hE' : finrank ℝ E' = 2)
    (hR : Surface.IsOfType R g 0 0) (hR' : Surface.IsOfType R' g 0 0) {a b : R → ℂ} {a' b' : R' → ℂ}
    (h : IsCrossedPair I a b) (h' : IsCrossedPair I' a' b') :
    ∃ (Φ : R ≃ₘ^∞⟮I, I'⟯ R') (r t : R → ℂ), ContMDiff I 𝓘(ℝ, ℂ) ∞ r ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ t ∧
      ∀ x, r x ^ 2 * a x = a' (Φ x) ∧ t x ^ 2 * b x = b' (Φ x) := by
  have := FiniteDimensional.of_finrank_eq_succ hE
  have := FiniteDimensional.of_finrank_eq_succ hE'
  obtain ⟨S, _, _, _, oS, Ψ, -⟩ := o.exists_overEuclidean hE
  obtain ⟨S', _, _, _, oS', Ψ', -⟩ := o'.exists_overEuclidean hE'
  have := Ψ.toHomeomorph.t2Space
  have := Ψ.toHomeomorph.compactSpace
  have := Ψ'.toHomeomorph.t2Space
  have := Ψ'.toHomeomorph.compactSpace
  have h1 := h.comp_diffeomorph Ψ.symm
  have h1' := h'.comp_diffeomorph Ψ'.symm
  obtain ⟨m, hm, hm'⟩ := h1.exists_odd_circlePairing_eq oS
  obtain ⟨n, hn, hn'⟩ := h1'.exists_odd_circlePairing_eq oS'
  obtain ⟨Φ, r, t, hr, ht, hΦ⟩ := exists_diffeomorph_sq_mul_eq oS oS'
    (hR.of_homeomorph Ψ.toHomeomorph) (hR'.of_homeomorph Ψ'.toHomeomorph) h1.contMDiff_left
    h1.norm_left h1.contMDiff_right h1.norm_right h1'.contMDiff_left h1'.norm_left
    h1'.contMDiff_right h1'.norm_right hm hn hm' hn'
  refine ⟨(Ψ.trans Φ).trans Ψ'.symm, r ∘ Ψ, t ∘ Ψ, hr.comp Ψ.contMDiff, ht.comp Ψ.contMDiff,
    fun x => ?_⟩
  have h2 := hΦ (Ψ x)
  simp only [comp_apply, Ψ.symm_apply_apply] at h2
  exact h2

end FurtherProofs.PropertyP
