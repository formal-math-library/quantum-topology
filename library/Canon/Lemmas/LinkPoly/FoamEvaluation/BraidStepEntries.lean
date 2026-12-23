/-
The colour matrices of the unit and the counit as placed local coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylPlaced

/-!
# The steps as local coefficients

Against the rational gauges the colour matrix of a membrane between two resolutions has the local
coefficients of the thick edge that appears or disappears below the letters before it.

* `GlFoam.BraidDrawing.entries_unit`, `GlFoam.BraidDrawing.entries_counit`.
-/

namespace GlFoam

open Triangulation MvPolynomial

set_option maxSynthPendingDepth 3

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {s t : (diagram w).State}
  {c : Fin w.length} {P : Fin 4 → ℝ × ℝ}
  {hs : IsSquareStep ((diagram w).resolution s) ((diagram w).resolution t) P}
  (hP : (diagram w).IsSquareOf c P) (hoff : ∀ d, d ≠ c → wide w t d = wide w s d)
  (hΓ : ∀ a : LevelColouring w N s, FoamBetween.IsFillable (levelColouringEquiv w N s a).1)
  (hΓ' : ∀ b : LevelColouring w N t, FoamBetween.IsFillable (levelColouringEquiv w N t b).1)

/-- The rational difference of two variables. -/
theorem ratFunMap_sub (x y : Fin N) :
    ratFunMap N ℚ (algebraMap (MvPolynomial (Fin N) ℤ) _ (X x - X y)) =
      algebraMap (MvPolynomial (Fin N) ℚ) _ (X x) -
        algebraMap (MvPolynomial (Fin N) ℚ) _ (X y) := by
  rw [ratFunMap, IsLocalization.map_eq, map_sub, map_X, map_X, map_sub]

variable {U : List ℕ} (a : LevelColouring w N s) (b : LevelColouring w N t)

include hP hoff hΓ hΓ' in
/-- **The unit as coefficients.** -/
theorem entries_unit (hu : wide w s c = false) (hv : wide w t c = true) {V : List ℕ}
    (hlen : U.length = (Finset.univ.filter fun d => d < c ∧ wide w s d = true).card)
    (hU : wideWord w t = U ++ V) :
    ratFunMap N ℚ (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab
        (levelColouringEquiv w N s a).1 (levelColouringEquiv w N t b).1 * colouringGauge a) =
      if a.1 0 = b.1 0 then ratFunMap N ℚ (colouringGauge b) *
        prefixMatrix U (fun y bs' bs => if bs'.headD false = false ∧ bs = bs'.tail then
            levelPoint y (lo w c) - levelPoint y (hi w c) else 0)
          (b.1 0) (choicesOf (wide w t) b.1) (choicesOf (wide w s) a.1)
      else 0 := by
  obtain ⟨U', V', e, e', q, q', x, hlen', -, hU', he, he', ea, eb, hlev, hiff⟩ :=
    exists_step_choices hoff hu hv a b
  obtain ⟨rfl, -⟩ := List.append_inj (hU'.symm.trans hU) (hlen'.trans hlen.symm)
  rw [mul_comm, colourMatrix_unit hP hoff (by simp [hu, hv]) a b (hΓ a) (hΓ' b) hu, ea, eb,
    prefixMatrix_append _ _ _ _ _ _ _ he' he, List.headD_cons, List.tail_cons, map_mul]
  by_cases hab : b.1 = a.1
  · obtain ⟨h₀, rfl, rfl, rfl⟩ := hiff.1 hab
    rw [if_pos hab, if_pos h₀, if_pos rfl, if_pos ⟨rfl, rfl⟩, ratFunMap_sub, hlev hab, hab]
    rfl
  · rw [if_neg hab, map_zero, mul_zero]
    split_ifs with h₀ h₁ h₂
    · exact absurd (hiff.2 ⟨h₀, h₁, h₂.1, h₂.2⟩) hab
    all_goals simp

include hP hoff hΓ hΓ' in
/-- **The counit as coefficients.** -/
theorem entries_counit (hu : wide w t c = false) (hv : wide w s c = true) {V : List ℕ}
    (hlen : U.length = (Finset.univ.filter fun d => d < c ∧ wide w t d = true).card)
    (hU : wideWord w s = U ++ V) :
    ratFunMap N ℚ (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab
        (levelColouringEquiv w N s a).1 (levelColouringEquiv w N t b).1 * colouringGauge a) =
      if a.1 0 = b.1 0 then ratFunMap N ℚ (colouringGauge b) *
        prefixMatrix U (fun _ bs' bs => if bs = false :: bs' then 1 else 0)
          (b.1 0) (choicesOf (wide w t) b.1) (choicesOf (wide w s) a.1)
      else 0 := by
  obtain ⟨U', V', e, e', q, q', x, hlen', -, hU', he, he', eb, ea, -, hiff⟩ :=
    exists_step_choices (fun d hd => (hoff d hd).symm) hu hv b a
  obtain ⟨rfl, -⟩ := List.append_inj (hU'.symm.trans hU) (hlen'.trans hlen.symm)
  rw [mul_comm, colourMatrix_counit hP hoff (by simp [hu, hv]) a b (hΓ a) (hΓ' b) hu, ea, eb,
    prefixMatrix_append _ _ _ _ _ _ _ he he', map_mul]
  by_cases hab : b.1 = a.1
  · obtain ⟨h₀, rfl, rfl, rfl⟩ := hiff.1 hab.symm
    rw [if_pos hab, if_pos h₀.symm, if_pos rfl, if_pos rfl, map_one]
  · rw [if_neg hab, map_zero, mul_zero]
    split_ifs with h₀ h₁ h₂
    · obtain ⟨hx, hq⟩ := List.cons.inj h₂
      exact absurd (hiff.2 ⟨h₀.symm, h₁.symm, hx, hq.symm⟩).symm hab
    all_goals simp

end BraidDrawing

end GlFoam
