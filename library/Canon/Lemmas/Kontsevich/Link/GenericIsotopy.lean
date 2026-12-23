/-
An isotopy between Morse links can be replaced by a generic one: finitely many simple births
and deaths of pairs of critical points, Morse links otherwise, pairwise distinct critical values
off a finite set of times.
-/
import Canon.Lemmas.Kontsevich.Link.PertFamily
import Canon.Lemmas.Kontsevich.Link.PertFlat
import Canon.Lemmas.Kontsevich.Link.PertPair
import Canon.Lemmas.Kontsevich.Invariance.GenericIsotopy
import Canon.Lemmas.Analysis.FamilyEventsMulti

/-!
# Generic isotopies of Morse links

Let `L` and `L'` be isotopic Morse links in `ℝ³` and let `F` be an isotopy between them.  The
heights of all the components of the links `F u` are perturbed by the second coordinate of one
polynomial field evaluated along the components, damped by a function of the time that vanishes
at the times `0` and `1`, with nonzero derivative there.  For small coefficients the perturbed
curves are the components of links again (`Kontsevich.LinkInvariance.eventually_exists_pertFamily`).
For almost every coefficient vector

* the critical points of the height with vanishing second derivative are cubic and unfold at
  nonzero speed, there is at most one of them at a time on all the components together, and no
  other critical point of the link lies on its level;
* two critical values of the link that coincide at a time, on one component or on two, cross at
  nonzero relative speed there, also at the times `0` and `1`.

A finite collection of families of periodic functions with these properties has finitely many
times with a degenerate critical point and finitely many times with two critical points on one
level (`Analysis.exists_events_of_generic_heights`).

## Main result

* `Kontsevich.LinkInvariance.exists_generic_isotopy`: isotopic Morse links are joined by a
  smooth family with finitely many simple births and deaths, Morse otherwise, whose critical
  values are pairwise distinct off a finite set of times.  For knots this is
  `Kontsevich.Invariance.exists_generic_isotopy`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The members of an isotopy of links in `ℝ³` form a jointly smooth family. -/
theorem isSmoothFamily_of_contMDiff {F : ℝ → Link3 k}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ => F p.1 i p.2) : IsSmoothFamily F := fun i =>
  Invariance.isSmoothFamily_of_contMDiff (F := fun u => (F u).component i) fun _ => hF i

/-- The height of a component of a link whose curves are those of the family `F` moved
vertically by the damped polynomial field is the perturbed height of that component. -/
theorem height_eq_pertHeight {F G : ℝ → Link3 k} {S D : ℕ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ u i s, G u i s = F u i s + (timeCut u * (pertField S D p (F u i s)) 1) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (u : ℝ) (i : Fin k) :
    (G u).height i = pertHeight S D p (fun v => (F v).component i) u :=
  Invariance.height_eq_pertHeight (F := fun v => (F v).component i)
    (G := fun v => (G v).component i) (fun v s => hG v i s) u

/-- **Generic isotopies.**  Two isotopic Morse links are joined by a smooth family of links that
has finitely many simple births and deaths of pairs of critical points of the height, at times
strictly between `0` and `1`, consists of Morse links at all other times between `0` and `1`,
and whose critical values are pairwise distinct except at finitely many times. -/
theorem exists_generic_isotopy {L L' : Link3 k} (hL : L.IsMorse) (hL' : L'.IsMorse)
    (h : L.IsotopicB L') :
    ∃ G : ℝ → Link3 k, IsSmoothFamily G ∧ G 0 = L ∧ G 1 = L' ∧
      ∃ B S : Finset ℝ,
        (∀ e ∈ B, 0 < e ∧ e < 1 ∧ ∃ (i : Fin k) (s : ℝ), IsBirthDeathAt G e i s) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, u ∉ B → (G u).IsMorse) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → HasDistinctCriticalValues (G u)) := by
  obtain ⟨F, hFs, rfl, rfl⟩ := h
  have hF : IsSmoothFamily F := isSmoothFamily_of_contMDiff hFs
  obtain ⟨S, hS⟩ : ∃ S : ℕ, 42 < S := ⟨43, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 23 ≤ D := ⟨23, le_refl _⟩
  -- a small coefficient vector with all the generic properties
  have hae := (((((ae_pertHeight_flat hF hS hD Measure.addHaar).and
    (ae_pertHeight_unique hF hS hD Measure.addHaar)).and
    (ae_pertHeight_level hF hS hD Measure.addHaar)).and
    (ae_pertHeight_pair hF hS hD Measure.addHaar)).and
    (ae_pertHeight_pair_end hF hS hD Measure.addHaar (Or.inl rfl) hL)).and
    (ae_pertHeight_pair_end hF hS hD Measure.addHaar (Or.inr rfl) hL')
  obtain ⟨p, ⟨G, hGs, hG⟩, ⟨⟨⟨⟨⟨hflat, huniq⟩, hlevel⟩, hpair⟩, hend0⟩, hend1⟩⟩ :=
    exists_and_of_eventually_of_ae Measure.addHaar _ (eventually_exists_pertFamily hF S D) hae
  have hht : ∀ u i, (G u).height i = pertHeight S D p (fun v => (F v).component i) u :=
    height_eq_pertHeight hG
  have hG0 : G 0 = F 0 := by
    ext i s
    rw [hG 0 i s, timeCut_zero]
    simp
  have hG1 : G 1 = F 1 := by
    ext i s
    rw [hG 1 i s, timeCut_one]
    simp
  -- the two ends are Morse
  have h0 : ∀ i s, deriv (pertHeight S D p (fun v => (F v).component i) 0) s = 0 →
      deriv (deriv (pertHeight S D p (fun v => (F v).component i) 0)) s ≠ 0 := by
    intro i
    rw [← hht 0 i, hG0]
    exact fun s => hL i s
  have h1 : ∀ i s, deriv (pertHeight S D p (fun v => (F v).component i) 1) s = 0 →
      deriv (deriv (pertHeight S D p (fun v => (F v).component i) 1)) s ≠ 0 := by
    intro i
    rw [← hht 1 i, hG1]
    exact fun s => hL' i s
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, u = 0 ∨ u = 1 ∨ u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hu.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  -- the events of the perturbed heights
  obtain ⟨B, T, hB, hMorse, hT⟩ := Analysis.exists_events_of_generic_heights
    (h := fun i => pertHeight S D p (fun v => (F v).component i))
    (fun i => contDiff_pertHeight (F := fun v => (F v).component i) (hF i) S D p)
    (fun i => periodic_pertHeight (fun v => (F v).component i) S D p) h0 h1
    (fun u hu i s hs1 hs2 => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact absurd (by rw [← h2]; exact hs2) (h0 i s hs1)
      · exact absurd (by rw [← h2]; exact hs2) (h1 i s hs1)
      · exact hflat u hu' i s hs1 hs2)
    (fun u hu i j s s' hs1 hs2 hs1' hs2' => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact absurd (by rw [← h2]; exact hs2) (h0 i s hs1)
      · exact absurd (by rw [← h2]; exact hs2) (h1 i s hs1)
      · exact huniq u hu' i j s s' hs1 hs2 hs1' hs2')
    (fun u hu i j s s' hs1 hs2 hs1' heq => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact absurd (by rw [← h2]; exact hs2) (h0 i s hs1)
      · exact absurd (by rw [← h2]; exact hs2) (h1 i s hs1)
      · exact hlevel u hu' i j s s' hs1 hs2 hs1' heq)
    (fun u hu i j s s' hs hs' heq hne => by
      rcases hmem u hu with rfl | rfl | hu'
      · exact hend0 i j s s' hs hs' heq hne
      · exact hend1 i j s s' hs hs' heq hne
      · exact hpair u hu' i j s s' hs hs' heq hne)
  refine ⟨G, hGs, hG0, hG1, B, T, fun e he => ?_, fun u hu hnot => ?_, fun u hu hnot => ?_⟩
  · obtain ⟨he0, he1, i₀, s₀, hc, hf, hcub, hsp, hun, hlev⟩ := hB e he
    refine ⟨he0, he1, i₀, s₀, ?_⟩
    constructor
    · rw [hht]
      exact hc
    · rw [hht]
      exact hf
    · rw [hht]
      exact hcub
    · have hfun : (fun u => deriv ((G u).height i₀) s₀) =
          fun u => deriv (pertHeight S D p (fun v => (F v).component i₀) u) s₀ := by
        funext u
        rw [hht]
      rw [hfun]
      exact hsp
    · intro j s
      rw [hht]
      exact hun j s
    · intro j s
      rw [hht, hht]
      exact hlev j s
  · intro i s
    rw [hht]
    exact hMorse u hu hnot i s
  · intro i j s s'
    rw [hht, hht]
    exact hT u hu hnot i j s s'

end LinkInvariance

end Kontsevich

end
