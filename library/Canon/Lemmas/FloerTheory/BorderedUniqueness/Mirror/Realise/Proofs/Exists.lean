/-
Realisation of nice codes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Nice
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.ReadOff

/-!
# Realisation of nice codes

A realisable code is read off a nice admissible bordered diagram for the reversed torus circle,
whose chart at the puncture is the chart of the extra point turned by an eighth of a turn.

## Main results

* `FloerTheory.BorderedUniqueness.exists_realisation`: the diagram.
-/

noncomputable section

open Set Metric HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.AnalyticDiagramTest

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- **Realisation of a nice code.**  The code is read off a nice admissible diagram, with the base
point in its region and every other region a disc with a corner. -/
theorem exists_realisation (h : IsRealisableCode p₀ edge low up P) :
    ∃ (L : AnalyticBorderedDiagram torusCircle.reverse) (hg : g = L.alphaCount)
      (pt : Fin m → L.Surface) (c : Fin m → OpenPartialHomeomorph (univ : Set L.Surface) ℂ)
      (w : L.Surface),
      IsNiceBordered L ∧ L.IsAdmissible ∧
      (L.baseRay ⊆ region univ (L.alphaSet ∪ L.betaSet) w) ∧
      IsBorderedCodeAt univ (fun i => L.alpha (Fin.cast hg i))
        (fun j => L.beta (Fin.cast (by omega) j)) (fun s : Fin 2 => L.arc s.rev)
        p₀ edge low up P pt c w ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (((c p₀).symm z : (univ : Set L.Surface)) : L.Surface) =
        L.endChart.symm (Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) * z)) ∧
      ∀ y, y ∉ L.alphaSet ∪ L.betaSet → w ∉ region univ (L.alphaSet ∪ L.betaSet) y →
        Nonempty (region univ (L.alphaSet ∪ L.betaSet) y ≃ₜ Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin m × ZMod 4,
            cornerSet (c d.1) d.2 ⊆ region univ (L.alphaSet ∪ L.betaSet) y := by
  obtain ⟨ρ, hρ⟩ := Realise.exists_slit h
  refine ⟨Realise.diagram h ρ hρ, rfl, Realise.codePoint h ρ, Realise.codeChart h ρ,
    Realise.baseMiddle h, Realise.isNiceBordered_diagram h hρ,
    isAdmissible_of_isNiceBordered _ (Realise.isNiceBordered_diagram h hρ),
    ?_, Realise.isBorderedCodeAt_diagram h hρ, fun z _ => ?_, fun y hy hw => ?_⟩
  · rw [Realise.region_baseMiddle h hρ]
    exact Realise.baseRay_subset_regionSet h hρ
  · show _ = (Realise.endChartOf h ρ).symm (Realise.eighthTurn z)
    rw [Realise.endChartOf_symm, Homeomorph.symm_apply_apply]
    rfl
  · obtain ⟨d, -, hreg⟩ := Realise.exists_region_eq h hρ hy
    rw [hreg] at hw ⊢
    have hd : d ∉ P := fun hd => hw ((Realise.mem_regionSet_iff h hρ
      (by simp [Realise.bigSquare])).2
        ⟨by simp [Realise.faceKey, hd, h.base_mem], by simp, by simp⟩)
    exact ⟨Realise.nonempty_regionSet_homeomorph h hρ hd, d,
      (Realise.cornerSet_subset_regionSet_iff h hρ d d).2 rfl⟩

end FloerTheory.BorderedUniqueness

end
