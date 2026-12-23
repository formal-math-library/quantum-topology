/-
Curls at the eight ends in the code of a turned pair in general position.
-/
import Canon.Lemmas.Khovanov.Mutation.GeneralPositionCurl
import Canon.Lemmas.Khovanov.Mutation.TurnedPairCodes
import Canon.Lemmas.LinkPoly.Mutation.Disc

/-!
# Curls at the ends

When the diagram of the first link of a turned pair is curled at the wall, each of the eight ends
of the arcs through the circle lies at a curl of the code.

## Main results

* `Knot.TurnedPair.exists_discMutation_curled`: codes that differ by turning over a disc with
  curls at its ends.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {D : PlaneDiagram n} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- An end at the wall of a diagram that is curled there lies at a curl. -/
theorem IsWallEnd.isCurlAt (hD : D.IsProjectionOf L) (hcurl : IsCurledAtWall D)
    (h : P.IsMarking o D comp par) {e : P.Dart} {k : ZMod 4}
    (he : IsWallEnd L o D comp par e k) : P.IsCurlAt e.1 := by
  obtain ⟨i, a₀, s, hs, hp, hne, ho, hfree⟩ := he
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (a₀ - s) := by
    rcases hne.lt_or_gt with hh | hh
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨a, b, ha, hab, heq, hnab, hcf, -⟩ :=
    hcurl i s (by rw [hD.1, hs, norm_vertProj_wallPoint]) σ hσ
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hA : D i (s + σ * a) ∈ D.crossings := D.mem_crossings heq hnab
  have ha₀ : D i a₀ ∈ D.crossings := D.apply_eq_of_sameParam hp ▸ h.mem_crossings e
  have hfirst : a₀ = s + σ * a := by
    rcases lt_trichotomy (σ * (a₀ - s)) a with hlt | heq' | hgt
    · refine absurd ha₀ ?_
      have := hcf (σ * (a₀ - s)) ⟨hσ', hlt.trans hab⟩ hlt.ne
      rwa [← mul_assoc, hσσ, one_mul, add_sub_cancel] at this
    · rw [← heq', ← mul_assoc, hσσ, one_mul, add_sub_cancel]
    · refine absurd hA (hfree _ ?_)
      simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff]
      rcases hσ with rfl | rfl
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
  subst hfirst
  obtain ⟨f, ⟨hf, hfo⟩, -⟩ := h.existsUnique_dart (heq ▸ hA)
    (decide (s + σ * b < s + σ * a))
  have hfree' : ∀ t ∈ uIoo (s + σ * a) (s + σ * b), D i t ∉ D.crossings := by
    intro t ht
    simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at ht
    have hθ : a < σ * (t - s) ∧ σ * (t - s) < b := by
      rcases hσ with rfl | rfl <;> constructor <;> rcases ht with ⟨h1 | h1, h2 | h2⟩ <;> linarith
    have := hcf (σ * (t - s)) ⟨ha.trans hθ.1, hθ.2⟩ hθ.1.ne'
    rwa [← mul_assoc, hσσ, one_mul, add_sub_cancel] at this
  have hAB : s + σ * a ≠ s + σ * b := by
    rcases hσ with rfl | rfl <;> intro hh <;> linarith
  have hedge : P.edge (P.opp e) = f := by
    refine h.edge_eq_of_reaches ⟨by rw [h.comp_opp, h.par_opp]; exact hp, hAB, ?_, hfree'⟩
      ⟨hf, hAB.symm, by rw [hfo, decide_eq_true_iff], uIoo_comm (s + σ * a) (s + σ * b) ▸ hfree'⟩
    rw [o.out_opp]
    cases hoe : o.out e <;> rw [hoe] at ho <;> simp only [Bool.not_false, Bool.not_true]
    · have : ¬ s + σ * a < s := fun hh => Bool.false_ne_true (ho.2 hh)
      rcases hσ with rfl | rfl <;> simp only [true_iff] <;> linarith
    · have : s + σ * a < s := ho.1 rfl
      rcases hσ with rfl | rfl <;> simp only [Bool.false_eq_true, false_iff, not_lt] <;> linarith
  have hfst : f.1 = e.1 := by
    rw [h.fst_eq_iff, D.apply_eq_of_sameParam hf, D.apply_eq_of_sameParam hp]
    exact heq.symm
  obtain ⟨c, j⟩ := e
  obtain ⟨c', l⟩ := f
  obtain rfl : c' = c := hfst
  have hl : l = j ∨ l = j + 2 ∨ l = j + 2 + 1 ∨ j + 2 = l + 1 :=
    (by decide : ∀ j l : ZMod 4, l = j ∨ l = j + 2 ∨ l = j + 2 + 1 ∨ j + 2 = l + 1) j l
  rcases hl with rfl | rfl | rfl | hl
  · exact absurd (hp.symm.trans hf) hnab
  · exact absurd hedge (P.edge_ne _)
  · exact ⟨j + 2, hedge⟩
  · refine ⟨l, ?_⟩
    rw [← hedge, P.edge_edge, ← hl]
    rfl

/-- **Codes of a curled turned pair**: they differ by turning over a disc whose eight ends are
curls, the orientation is carried, reversed or not inside the disc, and corresponding crossings
have the same sign. -/
theorem TurnedPair.exists_discMutation_curled (hM : TurnedPair L L') (hD : D.IsProjectionOf L)
    (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings)
    (hcurl : IsCurledAtWall D) :
    ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation) (μ : PD.DiscMutation P P'),
      P.IsDiagramOf o L ∧ P'.IsDiagramOf o' L' ∧ μ.cutDisc.IsCurled ∧
        (∃ flip : Bool, ∀ d, o'.out (μ.dart d) = (o.out d != (μ.inside d.1 && flip))) ∧
        ∀ c, P'.sign o' (μ.crossing c) = P.sign o c := by
  obtain ⟨D', hD'⟩ := hM.exists_isProjectionOf hD
  obtain ⟨P, o, comp, par, h⟩ := PD.exists_presents D
  obtain ⟨P', o', comp', par', h'⟩ := PD.exists_presents D'
  obtain ⟨μ, hin, hout, hflip, hs⟩ := hM.exists_discMutation_of_markings hD hD' hcross h h'
  refine ⟨P, o, P', o', μ, PD.Presents.isDiagramOf ⟨comp, par, h⟩ hD,
    PD.Presents.isDiagramOf ⟨comp', par', h'⟩ hD', ?_, hflip, hs⟩
  rintro c ⟨k, hk | hk⟩
  · exact hk ▸ (hin k).isCurlAt hD hcurl h
  · exact hk ▸ (hout k).isCurlAt hD hcurl h

end Knot
