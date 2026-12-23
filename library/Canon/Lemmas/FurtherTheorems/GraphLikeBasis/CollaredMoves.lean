/-
Isotopic relative framed links with collared ends are moved to each other.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFamilies
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.StandingEnds

/-!
# Isotopic links with collared ends

Two isotopic relative framed links of a three-manifold, all of whose ends are collared, are carried
to each other by a diffeomorphism with compact support in the inside of the manifold.

An isotopy whose ends are collared throughout stands still near the ends, so the isotopy extends
(`FurtherTheorems.GraphLikeBasis.isMoved_of_isRelFamily`); and the ends of an isotopy can be collared
(`FurtherTheorems.GraphLikeBasis.eq_of_isCollaredBelow`).

## Main results

* `FurtherTheorems.GraphLikeBasis.isMoved_of_isCollaredBelow`.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- The rectangles of a family all of whose ends are collared stand still near the ends. -/
theorem eq_zero_of_isCollaredBelow {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a) (hξ : IsFramedPoints I univ ξ)
    {κ : Fin k → ℝ × ℝ → W} {ε : ℝ}
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, IsCollaredBelow ξ κ k ε m (a u)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsε : s ≤ ε ∨ 1 - ε ≤ s) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : a u j (s, t) = a 0 j (s, t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hend : ∀ (e : Bool), ∀ σ ∈ Icc (0 : ℝ) ε, ∀ τ ∈ Icc (-1 : ℝ) 1,
      endGerm (a u j) e (σ, τ) = endGerm (a 0 j) e (σ, τ) := by
    intro e σ hσ τ hτ
    obtain ⟨i, hi⟩ := (hba.2.2 0 h0).exists_endGerm_zero_eq j e
    rw [hc u hu i i.2 j e (hba.endGerm_zero_eq hξ h0 hu hi) σ hσ τ hτ,
      hc 0 h0 i i.2 j e hi σ hσ τ hτ]
  rcases hsε with h | h
  · have h1 := hend false s ⟨hs.1, h⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [endGerm_false, endGerm_false, neg_neg] at h1
  · have h1 := hend true (1 - s) ⟨by linarith [hs.2], by linarith⟩ t ht
    rwa [endGerm_true, endGerm_true, sub_sub_cancel] at h1

/-- **Isotopic links with collared ends are moved to each other.**  Let every framed point of a
three-manifold have a collar, read in a chart.  Of two isotopic relative framed links all of whose
ends are these collars, the first is carried to the second by a diffeomorphism with compact support
in the inside of the manifold. -/
theorem isMoved_of_isCollaredBelow (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hξ : IsFramedPoints I univ ξ) {x₀ : Fin k → W} {G : Fin k → ℝ × ℝ → E}
    (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i))
    {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}
    {a' : Fin m' → ℝ × ℝ → W} {ε : ℝ} (hε : 0 < ε) (hp : IsRelLinkParam I univ ξ b a)
    (hc : IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) k ε m a)
    (hp' : IsRelLinkParam I univ ξ b' a')
    (hc' : IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) k ε m' a')
    (h : Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) (bandSet b ∪ arcSet a)
      (bandSet b' ∪ arcSet a')) :
    IsMoved o {x | I.IsInteriorPoint x} (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') := by
  have key := eq_of_isCollaredBelow hξ hG
    (fun L => {L' | IsMoved o {x | I.IsInteriorPoint x} L L'})
    (fun ε hε n m b a hba hc => ?_) hε hp hc hp' hc' h
  · have h1 : bandSet b' ∪ arcSet a' ∈
        {L' | IsMoved o {x | I.IsInteriorPoint x} (bandSet b' ∪ arcSet a') L'} :=
      IsMoved.refl o _ _
    exact key.ge h1
  · have h1 := isMoved_of_isRelFamily hE o hba hε fun u hu j s hs hsε t ht =>
      eq_zero_of_isCollaredBelow hba hξ hc hu j hs hsε ht
    exact Subset.antisymm (fun L' hL' => h1.symm.trans hL') fun L' hL' => h1.trans hL'

end FurtherTheorems.GraphLikeBasis
