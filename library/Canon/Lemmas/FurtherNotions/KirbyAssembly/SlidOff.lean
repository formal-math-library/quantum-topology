/-
A foot of a standing 1-handle slides off the next one.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Squeeze
import Canon.Lemmas.FurtherNotions.KirbySlideOff.StandardSets
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Tangles
import Canon.Lemmas.FurtherNotions.KirbySlideOff.TubeSlide

/-!
# A foot slides off the next 1-handle

The strands on the right foot of the last standing 1-handle but one run through the last one, beside
other strands.  The foot slides along them.  Afterwards these strands run in front of the last
1-handle, and only the other strands run through it.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.alike_slideOff`: the step between normal forms.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.AdjoinedStates FurtherNotions.KirbySlideOff FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open Undotted

variable {s t : ℕ}

/-- **The last standing 1-handle but one slides off the last one.** -/
theorem alike_slideOff (l : List ℕ) (m n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
    (bundle n ⊗ bundle m ⊗ bundle (n + m)) ⟶ bundle (2 * t)) :
    Alike (joined l m n T) (crossed l m n T) := by
  obtain ⟨f, w, hf⟩ := exists_isSqueeze (s + l.length + 1) n m
  obtain ⟨a, b, a', b', S, S', P, F, hD, hD', hpl, hpl', hhS, h7, hF, hP, hSF, hSF'⟩ :=
    exists_slidTangles l m n T rfl hf.isIncrDiffeo hf.eq_self hf.apply_offset
  obtain ⟨ε₁, hε₁, h1⟩ := exists_isThin hpl.hasBlackboardEnds
  obtain ⟨ε₂, hε₂, h2⟩ := exists_isThin hpl'.hasBlackboardEnds
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.eventually_nhds_iff.1 hF
  obtain ⟨ε, hε, he⟩ : ∃ ε > 0, (ε ≤ ε₁ ∧ ε ≤ ε₂) ∧ ε ≤ ε₃ / 2 ∧ ε ≤ 1 / 4 :=
    ⟨min (min ε₁ ε₂) (min (ε₃ / 2) (1 / 4)), by positivity, by simp, by simp, by simp⟩
  have hF' : ∀ p ∈ segments ε F, 6 ≤ p.2.2 := by
    rintro _ ⟨q, hq, r, hr, rfl⟩
    refine h3 ?_ q hq
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [he.2.1]
  have hk : ∀ i ≤ l.length, (crossed l m n T).legNumber i = (joined l m n T).legNumber i :=
    fun i hi => (legNumber_of_lt m (n :: l) _ (Nat.lt_succ_of_le hi)).trans
      (legNumber_of_lt (n + m) (n :: l) _ (Nat.lt_succ_of_le hi)).symm
  obtain ⟨Z, hZ, e1, e2⟩ := exists_standardSets (t := t) rfl
    ((legNumber_of_lt (n + m) (n :: l) _ l.length.lt_succ_self).trans (getD_reverse_cons l n))
    (legNumber_length (n + m) (n :: l) _) hk (legNumber_length m (n :: l) _) hhS h7 hF'
    (fun x hx => ((hP x).1 hx).1) hSF hSF'
  have hh : 2 < S.height + 2 := by linarith
  have key : ∀ V : OneHandlebody s t, V.height = S.height + 2 →
      V.handles = standingFeet s (l.length + 2) → V = standingBase s (l.length + 2) t hh := by
    rintro ⟨_, _, _, _, _⟩ rfl rfl
    rfl
  obtain ⟨⟨V, L⟩, hW, htr⟩ := hpl.exists_isBuiltFrom (h1 ε hε he.1.1)
  obtain rfl := key V hW.height_eq hW.handles_eq
  obtain ⟨⟨V, L'⟩, hW', htr'⟩ := hpl'.exists_isBuiltFrom (h2 ε hε he.1.2)
  obtain rfl := key V (hW'.height_eq.trans (by rw [hhS])) hW'.handles_eq
  refine ⟨_, _, ⟨a, b, S, hD, hW⟩, ⟨a', b', S', hD', hW'⟩, twoEquivalent_of_strips rfl hh
    (by linarith) hf he.2.2 hZ (fun q hq => ?_) fun q hq => ?_⟩
  · rw [← e1]
    exact (Set.ext_iff.1 htr q).trans (and_iff_right hq)
  · rw [← e2, standardSet, hhS]
    exact (Set.ext_iff.1 htr' q).trans (and_iff_right hq)

end FurtherNotions.KirbyHandles.NormalForm
