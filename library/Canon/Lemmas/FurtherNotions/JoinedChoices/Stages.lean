/-
The stages of a path of regular choices.
-/
import Canon.Lemmas.FurtherNotions.JoinedChoices.Equivalence

/-!
# Stages of a path of regular choices

A smooth path of regular choices, run up to any time, is such a path.  So each of its stages is
joined to its start.

## Main result

* `FurtherNotions.exists_stages_areJoinedByRegularChoices`.
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis

namespace FurtherNotions

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **Joined choices are the ends of a smooth path whose stages are all joined to its start.** -/
theorem exists_stages_areJoinedByRegularChoices {J : D.StructurePath} {J' : D'.StructurePath}
    (H : AreJoinedByRegularChoices s D J D' J') :
    ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
      (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct),
      (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
      (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t) ∧
        AreJoinedByRegularChoices s D J (E t) (K t)) ∧
      DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
        (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ ∧
      DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
        (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
        (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ := by
  obtain ⟨ha, E, K, h, F, h0, h1, hc, hl, hj, hK⟩ := H
  refine ⟨E, K, h, F, h0, h1, fun t ht => ⟨(hc t ht).1, ha, ?_⟩, hj, hK⟩
  have hI : MapsTo (fun r : ℝ => t * r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨mul_nonneg ht.1 hr.1, mul_le_one₀ ht.2 hr.1 hr.2⟩
  have key : ∀ r u : ℝ, r = u →
      (⟨E r, K r⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨E u, K u⟩ := by
    rintro r _ rfl
    rfl
  exact ⟨fun r => E (t * r), fun r => K (t * r), fun r => h (t * r), fun r => F (t * r),
    (key _ _ (mul_zero t)).trans h0, key _ _ (mul_one t), fun r hr => hc _ (hI hr),
    fun r hr => hl _ (hI hr), hj.comp_param (contDiff_const.mul contDiff_id) hI,
    hK.comp_param (φ := fun q : ℝ × ℝ => (t * q.1, q.2))
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd) fun q hq => ⟨hI hq.1, hq.2⟩⟩

end FurtherNotions
