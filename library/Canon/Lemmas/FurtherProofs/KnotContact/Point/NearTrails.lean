/-
The words of discs for structures near the model as lists of letters at their places.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductTrails
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.MixedStructures

/-!
# Discs near the model as buildings

The letters of a disc for a structure near the model are those of a building of discs of the model,
at the same places.

## Main result

* `KnotContact.StructureTendsto.eventually_isModelTrail`
-/

open Filter

noncomputable section

namespace KnotContact

open Thin LinkCoordinates

/-- **The discs of near structures are buildings of discs of the model**: their letters, at their
places, are those of such a building. -/
theorem StructureTendsto.eventually_isModelTrail {n : ℕ} {K : SpaceKnot}
    {S : LinkCoordinates K 0} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    (hJ : StructureTendsto 3 J modelStructure) (hJn : ∀ j, IsCylindrical (J j))
    (hK : HasMorseLinkChords K 0) (hR : ∀ s, ‖K 0 s‖ ≤ 3) {Θ : (Fin 3 → ℝ) → ℝ}
    (hΘ : Continuous Θ)
    (hΘ' : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2)
    {F : LinkChord K 0 → S.FramedChord} (hF : ∀ c, (F c).IsOver (c.cylinder false)) :
    ∀ᶠ j in atTop, ∀ (c : LinkChord K 0 × Bool) (k : ℕ) (e : Fin k → LinkChord K 0 × Bool)
      (A : Fin (k + 1) → Fin 3 → ℤ), HasLastHead e → S.IsLinkClass (J j) F c k e A →
        IsModelTrail n Θ F c (List.ofFn fun i => (∑ j ∈ Finset.Iic i.castSucc,
          arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
            (fun x => (endFraming F x).right) c e A j, e i))
          (∑ j, arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
            (fun x => (endFraming F x).right) c e A j) := by
  have hR' : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ hR s
    · rw [hx.1, norm_zero]
      norm_num
  obtain ⟨φ, hφ, -⟩ := exists_periods_prod S.isSeifertNormal hΘ hΘ'
  filter_upwards [hJ.eventually_isBuildingWord_link hJn isCylindrical_modelStructure
    (fun x hx h => modelStructure_apply hx h.le) hR' hK hF (linkWordClass_fibre _) chordLetter]
    with j hj c k e A he hA using (hj c k e A he hA).isBuildingTrail hφ

end KnotContact

end
