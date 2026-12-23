import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkGradings

/-!
# Links from paths of submanifolds

## Main results

* `SeidelSmith.IsPotentialPath.exists_linkedAlong`: a path of submanifolds that are exact for
  potentials links its beginning, with any grading, to its end.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov
open FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff

namespace SeidelSmith

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x y}
  {c : ℝ → Fin (2 * m) → ℂ} {Φ : ℝ → Slice m → ℝ} {K : Set (Slice m)} {e : ℝ → Slice m → Slice m}

/-- **Links from paths of submanifolds** that are exact for potentials. -/
theorem IsPotentialPath.exists_linkedAlong (hm : 1 ≤ m) (hc : ContDiff ℝ ∞ c) (hp : HasTrace c p)
    (hΦ : IsPotentialFamily (fibreEquation m) c (Icc 0 1) 1 Φ)
    (he : IsPotentialPath (2 * m) (fun s => fibre m (c s)) Φ K e) {b : Slice m → ℝ}
    (hb : IsGrading (fibreVolume m) K b) :
    ∃ (θ : Slice m → ℝ → ℝ) (b' : Slice m → ℝ),
      IsGradedPotentialPath (fibreVolume m) (fun s => fibre m (c s)) Φ K e θ ∧
      (∀ y ∈ K, θ y 0 = b y) ∧ (∀ y ∈ K, b' (e 1 y) = θ y 1) ∧
      LinkedAlong p K b (e 1 '' K) b' := by
  have h1 : (fun s => fibre m (c s)) = fun s => level (fibreEquation m) (c s) :=
    funext fun s => (level_fibreEquation hm (c s)).symm
  rw [h1] at he
  obtain ⟨θ, hθ, h0⟩ := he.exists_isGradedPotentialPath (isTameFamily_fibreEquation hm)
    (isVolumeFamily_fibreEquation hm) (fun r hr => (hp ⟨r, hr⟩).1) hΦ hb
  rw [← h1] at hθ
  have h2 : ∀ y ∈ K, θ (invFunOn (e 1) K (e 1 y)) 1 = θ y 1 := fun y hy => by
    rw [(hθ.injOn 1 (right_mem_Icc.2 zero_le_one)).leftInvOn_invFunOn hy]
  exact ⟨θ, fun y => θ (invFunOn (e 1) K y) 1, hθ, h0, h2, c, p, Φ, e, θ, hc, hp, .refl p, hΦ, hθ,
    h0, rfl, h2⟩

end SeidelSmith
