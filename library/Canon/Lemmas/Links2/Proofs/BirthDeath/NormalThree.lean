import Canon.Lemmas.Links2.Proofs.BirthDeath.Normal
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthLimit

/-!
# Births in normal coordinates of dimension three

`Canon.BirthModel.IsNormalBirth h T s s'` is the case of three coordinates and the coefficients `s`
and `s'` of `HandleCalculus.BirthModel.IsNormalBirth`. So the birth–death points of a smooth family
of functions on a three-dimensional manifold are the points at which it has this form in a chart,
with `s` and `s'` not zero, after a change of the units of time and of the values.

## Main results

* `Published2.Links.BirthDeath.isNormalBirth_three_iff`
* `Published2.Links.BirthDeath.isBirthDeathPoint_iff_exists_isNormalBirth_three`
-/

open Published2.BirthDeath Canon.BirthModel
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BirthDeath

/-- A family of functions of three coordinates is normal with the coefficients `s` and `s'` exactly
when it is normal with this pair of coefficients in the sense of all dimensions. -/
theorem isNormalBirth_three_iff {h : ℝ × Space → ℝ} {T : Set Space} {s s' : ℝ} :
    IsNormalBirth h T s s' ↔ HandleCalculus.BirthModel.IsNormalBirth h T ![s, s'] := by
  have e : ∀ i, ![0, 2 * s, 2 * s'] i = HandleCalculus.BirthModel.diag ![s, s'] 0 i := fun i => by
    fin_cases i <;> rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, fun i j => (h5 i j).trans (by rw [e]), h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, fun i j => (h5 i j).trans (by rw [e]), h6, h7⟩

/-- **A family in normal coordinates of dimension three has a birth–death point at the origin
exactly when both coefficients are not zero.** -/
theorem isBirthDeathPoint_iff_of_isNormalBirth_three {h : ℝ × Space → ℝ} {T : Set Space} {s s' : ℝ}
    (hh : IsNormalBirth h T s s') :
    IsBirthDeathPoint (𝓡 3) (fun t p => h (t, p)) 0 0 ↔ s ≠ 0 ∧ s' ≠ 0 :=
  (isBirthDeathPoint_iff_of_isNormalBirth (isNormalBirth_three_iff.1 hh)).trans
    (by simp [Fin.forall_fin_two])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The birth–death points of a smooth family on a three-dimensional manifold are the points at
which it is normal with non-zero coefficients** in some chart, after a change of the units of time
and of the values. -/
theorem isBirthDeathPoint_iff_exists_isNormalBirth_three {F : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) :
    IsBirthDeathPoint (𝓡 3) F t x ↔
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, x ∈ φ.source ∧ φ x = 0 ∧
        ∃ c κ : ℝ, c ≠ 0 ∧ κ ≠ 0 ∧ ∃ s s' : ℝ, s ≠ 0 ∧ s' ≠ 0 ∧
          IsNormalBirth (fun q => c * F (t + κ * q.1) (φ.symm q.2)) φ.target s s' := by
  rw [isBirthDeathPoint_iff_exists_isNormalBirth hF]
  simp only [isNormalBirth_three_iff]
  refine exists_congr fun φ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun c => exists_congr fun κ => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s 0, s 1, hs 0, hs 1, ?_⟩
    rwa [show ![s 0, s 1] = s from (List.ofFn_inj.1 rfl)]
  · rintro ⟨s, s', hs, hs', h⟩
    exact ⟨![s, s'], by simp [Fin.forall_fin_two, hs, hs'], h⟩

end Published2.Links.BirthDeath
