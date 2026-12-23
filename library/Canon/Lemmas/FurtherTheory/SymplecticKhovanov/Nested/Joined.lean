import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Joined
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian

/-!
# Lagrangians of nested matchings at different points

A smooth path of increasing points joins the Lagrangians of the nested matchings at its ends, with
any gradings, up to the addition of an integer.

## Main result

* `FurtherTheory.SymplecticKhovanov.exists_areJoined_of_isNested`
-/

open Set EmbeddedKahler SymplecticKhovanov
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ} {t : ℝ → Fin (2 * n) → ℝ}

/-- The nested matchings of moving points are a smooth family. -/
theorem isMatchingFamily_nestedArcs (ht : ContDiff ℝ ∞ t)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono (t r)) :
    IsMatchingFamily (1 / 4) fun r => nestedArcs (t r) where
  contDiff k := by
    have h1 : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => t p.1 j := fun j =>
      (contDiff_pi.1 ht j).comp contDiff_fst
    have h2 : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (t p.1 j : ℂ) := fun j =>
      Complex.ofRealCLM.contDiff.comp (h1 j)
    exact (h2 _).add (((h2 _).sub (h2 _)).mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_arch.comp contDiff_snd)).mul contDiff_const)))
  isCrossinglessMatching r hr := isCrossinglessMatching_nestedArcs (hm r hr)
  pos := by norm_num
  straight r _ k := ⟨_, fun _ => nestedArcs_middle (t r) k⟩

/-- **Lagrangians of nested matchings at different points are joined.**  A smooth path of increasing
points joins the Lagrangians at its ends, with any gradings, up to the addition of an integer. -/
theorem exists_areJoined_of_isNested (hn : 1 ≤ n) (ht : ContDiff ℝ ∞ t)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono (t r)) {L L' : Set (Slice n)}
    (hL : IsNestedMatchingLagrangian n (t 0) L) (hL' : IsNestedMatchingLagrangian n (t 1) L')
    {a a' : Slice n → ℝ} (ha : IsGrading (fibreVolume n) L a)
    (ha' : IsGrading (fibreVolume n) L' a') :
    ∃ m : ℤ, AreJoined (fibreVolume n) (fun r => fibre n fun k => (t r k : ℂ)) L a L'
      fun y => a' y + m := by
  simpa only [fibre_endpoints_nestedArcs] using
    (isMatchingFamily_nestedArcs ht hm).exists_areJoined hn hL.2 hL'.2 ha ha'

end FurtherTheory.SymplecticKhovanov
