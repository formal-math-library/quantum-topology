/-
A link cobordism translated in space.
-/
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Knot.Translate

/-!
# Translated cobordisms

A cobordism moved by a translation of space is one between the translated links.

## Main definitions

* `FloerLinks.MorseFlat.translated`: the translated cobordism.
-/

open Set Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}

/-- The cobordism translated by `v` in space. -/
def translated (P : LinkCobordism K₀ K₁) (v : R3) :
    LinkCobordism (K₀.translate v) (K₁.translate v) where
  carrier := Homeomorph.addRight ((v, 0) : R3 × ℝ) '' P.carrier
  coframe p := P.coframe (p - (v, 0))
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := P.exists_chart' p hp
    refine ⟨V, _, hφ.comp_homeomorph (Homeomorph.addRight ((v, 0) : R3 × ℝ))
      (contDiff_id.add contDiff_const) fun q' hq' => ?_, q, hq, rfl⟩
    have hd : fderiv ℝ (⇑(Homeomorph.addRight ((v, 0) : R3 × ℝ))) (φ q') =
        ContinuousLinearMap.id ℝ (R3 × ℝ) := by
      show fderiv ℝ (fun p : R3 × ℝ => p + (v, 0)) (φ q') = _
      rw [fderiv_add_const, fderiv_fun_id]
    rw [hd]
    simpa using hφ.wedge_pos hq'
  isCompact' := by
    convert P.isCompact'.image (Homeomorph.addRight ((v, 0) : R3 × ℝ)).continuous using 1
    ext ⟨x, z⟩
    simp [Prod.ext_iff]
  bottom' := by
    obtain ⟨ε, hε, h⟩ := P.bottom'
    refine ⟨ε, hε, fun z hz => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [Link.mem_carrier_translate, ← (h z hz).1]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · show P.coframe ((K₀ i s + v, z) - (v, 0)) = collarCoframe (deriv (fun u => K₀ i u + v) s)
      rw [deriv_add_const, ← (h z hz).2 i s]
      simp
  top' := by
    obtain ⟨ε, hε, h⟩ := P.top'
    refine ⟨ε, hε, fun z hz => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [Link.mem_carrier_translate, ← (h z hz).1]
      simp [Prod.ext_iff, sub_eq_add_neg]
    · show P.coframe ((K₁ i s + v, z) - (v, 0)) = collarCoframe (deriv (fun u => K₁ i u + v) s)
      rw [deriv_add_const, ← (h z hz).2 i s]
      simp

/-- The points of a translated cobordism. -/
theorem mem_carrier_translated (P : LinkCobordism K₀ K₁) (v x : R3) (z : ℝ) :
    (x, z) ∈ (translated P v).carrier ↔ (x - v, z) ∈ P.carrier := by
  show (x, z) ∈ Homeomorph.addRight ((v, 0) : R3 × ℝ) '' P.carrier ↔ _
  simp [Prod.ext_iff, sub_eq_add_neg]

end FloerLinks.MorseFlat

end
