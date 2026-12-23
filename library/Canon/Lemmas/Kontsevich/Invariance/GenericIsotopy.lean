/-
An isotopy between Morse knots can be replaced by a generic one: finitely many simple births
and deaths of pairs of critical points, Morse knots otherwise, pairwise distinct critical values
off a finite set of times.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs
import Canon.Lemmas.Kontsevich.Invariance.PertFamily
import Canon.Lemmas.Kontsevich.Invariance.PertFlat
import Canon.Lemmas.Kontsevich.Invariance.PertUnique
import Canon.Lemmas.Kontsevich.Invariance.PertLevel
import Canon.Lemmas.Kontsevich.Invariance.PertPair
import Canon.Lemmas.Kontsevich.Invariance.PertEnds
import Canon.Lemmas.Analysis.FamilyEvents
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy

/-!
# Generic isotopies of Morse knots

Let `K` and `K'` be isotopic Morse knots in `ℝ³` and let `F` be an isotopy between them.  The
heights of the knots `F u` are perturbed by the second coordinate of a polynomial field evaluated
along the knots, damped by a function of the time that vanishes at the times `0` and `1`, with
nonzero derivative there (`Kontsevich.Invariance.pertHeight`).  For small coefficients the
perturbed curves are knots again.  For almost every coefficient vector

* the critical points of the height with vanishing second derivative are cubic and unfold at
  nonzero speed, there is at most one of them at a time, and no other critical point lies on
  its level;
* two critical values that coincide at a time cross at nonzero relative speed there, also at
  the times `0` and `1`.

A family of periodic functions with these properties has finitely many times with a degenerate
critical point and finitely many times with two critical points on one level
(`Analysis.exists_events_of_generic_height`).

## Main result

* `Kontsevich.Invariance.exists_generic_isotopy`: isotopic Morse knots are joined by a smooth
  family with finitely many simple births and deaths, Morse otherwise, whose critical values are
  pairwise distinct off a finite set of times.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The members of an isotopy of knots in `ℝ³` form a jointly smooth family. -/
theorem isSmoothFamily_of_contMDiff {F : ℝ → Knot3}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ => F p.1 i p.2) : IsSmoothFamily F := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ => F p.1 0 p.2 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF 0
  exact contMDiff_iff_contDiff.1 h

/-- The height of a knot whose curve is that of the family `F` moved vertically by the damped
polynomial field is the perturbed height. -/
theorem height_eq_pertHeight {F G : ℝ → Knot3} {S D : ℕ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ u s, G u 0 s = F u 0 s + (timeCut u * (pertField S D p (F u 0 s)) 1) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (u : ℝ) :
    (G u).height 0 = pertHeight S D p F u := by
  funext s
  simp [Knot.Link.height, pertHeight, hG u s]

/-- **Generic isotopies.**  Two isotopic Morse knots are joined by a smooth family of knots that
has finitely many simple births and deaths of pairs of critical points of the height, at times
strictly between `0` and `1`, consists of Morse knots at all other times between `0` and `1`,
and whose critical values are pairwise distinct except at finitely many times. -/
theorem exists_generic_isotopy {K K' : Knot3} (hK : K.IsMorse) (hK' : K'.IsMorse)
    (h : K.IsotopicB K') :
    ∃ G : ℝ → Knot3, IsSmoothFamily G ∧ G 0 = K ∧ G 1 = K' ∧
      ∃ (B S : Finset ℝ) (σ : ℝ → ℝ),
        (∀ e ∈ B, 0 < e ∧ e < 1 ∧ IsBirthDeathAt G e (σ e)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)) := by
  obtain ⟨F, hFs, rfl, rfl⟩ := h
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2 := isSmoothFamily_of_contMDiff hFs
  obtain ⟨S, hS⟩ : ∃ S : ℕ, 42 < S := ⟨43, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 23 ≤ D := ⟨23, le_refl _⟩
  -- a small coefficient vector with all the generic properties
  have hae := (((((ae_pertHeight_flat hF hS hD Measure.addHaar).and
    (ae_pertHeight_unique hF hS hD Measure.addHaar)).and
    (ae_pertHeight_level hF hS hD Measure.addHaar)).and
    (ae_pertHeight_pair hF hS hD Measure.addHaar)).and
    (ae_pertHeight_pair_end hF hS hD Measure.addHaar (Or.inl rfl) hK)).and
    (ae_pertHeight_pair_end hF hS hD Measure.addHaar (Or.inr rfl) hK')
  obtain ⟨p, ⟨G, hGs, hG⟩, ⟨⟨⟨⟨⟨hflat, huniq⟩, hlevel⟩, hpair⟩, hend0⟩, hend1⟩⟩ :=
    exists_and_of_eventually_of_ae Measure.addHaar _ (eventually_exists_pertFamily hF S D) hae
  have hht : ∀ u, (G u).height 0 = pertHeight S D p F u := height_eq_pertHeight hG
  have hG0 : G 0 = F 0 := by
    ext i s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hG 0 s, timeCut_zero]
    simp
  have hG1 : G 1 = F 1 := by
    ext i s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hG 1 s, timeCut_one]
    simp
  -- the two ends are Morse
  have h0 : ∀ s, deriv (pertHeight S D p F 0) s = 0 →
      deriv (deriv (pertHeight S D p F 0)) s ≠ 0 := by
    rw [← hht 0, hG0]
    exact fun s => hK 0 s
  have h1 : ∀ s, deriv (pertHeight S D p F 1) s = 0 →
      deriv (deriv (pertHeight S D p F 1)) s ≠ 0 := by
    rw [← hht 1, hG1]
    exact fun s => hK' 0 s
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, u = 0 ∨ u = 1 ∨ u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hu.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  -- the events of the perturbed height
  obtain ⟨B, T, σ, hB, hMorse, hT⟩ := Analysis.exists_events_of_generic_height
    (h := pertHeight S D p F) (contDiff_pertHeight hF S D p) (periodic_pertHeight F S D p) h0 h1
    (fun u hu s hs1 hs2 => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact absurd (by rw [← h2]; exact hs2) (h0 s hs1)
      · exact absurd (by rw [← h2]; exact hs2) (h1 s hs1)
      · exact hflat u hu' s hs1 hs2)
    (fun u hu s s' hs1 hs2 hs1' hs2' => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact absurd (by rw [← h2]; exact hs2) (h0 s hs1)
      · exact absurd (by rw [← h2]; exact hs2) (h1 s hs1)
      · exact huniq u hu' s s' hs1 hs2 hs1' hs2')
    (fun u hu s s' hs1 hs2 hs1' heq => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact absurd (by rw [← h2]; exact hs2) (h0 s hs1)
      · exact absurd (by rw [← h2]; exact hs2) (h1 s hs1)
      · exact hlevel u hu' s s' hs1 hs2 hs1' heq)
    (fun u hu s s' hs hs' heq hne => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact hend0 s s' hs hs' heq hne
      · exact hend1 s s' hs hs' heq hne
      · exact hpair u hu' s s' hs hs' heq hne)
  refine ⟨G, hGs, hG0, hG1, B, T, σ, fun e he => ?_, fun u hu hnot => ?_, fun u hu hnot => ?_⟩
  · obtain ⟨he0, he1, hc, hf, hcub, hsp, hun, hlev⟩ := hB e he
    refine ⟨he0, he1, ?_⟩
    constructor
    · rw [hht]
      exact hc
    · rw [hht]
      exact hf
    · rw [hht]
      exact hcub
    · have hfun : (fun u => deriv ((G u).height 0) (σ e)) =
          fun u => deriv (pertHeight S D p F u) (σ e) := by
        funext u
        rw [hht]
      rw [hfun]
      exact hsp
    · rw [hht]
      exact hun
    · rw [hht]
      exact hlev
  · intro i s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hht]
    exact hMorse u hu hnot s
  · unfold HasDistinctCriticalValues
    rw [hht]
    exact hT u hu hnot

end Invariance

end Kontsevich

end
