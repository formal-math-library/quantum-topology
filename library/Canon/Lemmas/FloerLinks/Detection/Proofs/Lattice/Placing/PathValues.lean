/-
Lemmas only: the values of two paths of sheets run one after the other.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# Joined paths of sheets

Two paths of sheets that meet are run one after the other: every stage of the joined path is a stage
of one of them, so what holds of all their stages holds of its stages.

## Main results

* `FloerLinks.Lattice.exists_joinedPath`
-/

noncomputable section

open Set Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- **Two paths of sheets joined**: every stage is a stage of one of the paths. -/
theorem exists_joinedPath {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} {Φ Ψ : ℝ → N → ℂ}
    (hΦ : P.IsSheetPath Φ) (hΨ : P.IsSheetPath Ψ) (h : Φ 1 = Ψ 0) :
    ∃ Θ : ℝ → N → ℂ, P.IsSheetPath Θ ∧ Θ 0 = Φ 0 ∧ Θ 1 = Ψ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, Θ u = Φ v ∨ Θ u = Ψ v := by
  set a : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  set b : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  have hab : ∀ u, a u ∈ Icc (0 : ℝ) 1 ∧ b u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  have hsm : ∀ {c : ℝ → ℝ}, ContDiff ℝ ∞ c → ∀ {X : ℝ → N → ℂ}, P.IsSheetPath X →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => X (c p.1) p.2 :=
    fun hc _ hX => hX.contMDiff.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  set Θ : ℝ → N → ℂ := fun u x => Φ (a u) x + Ψ (b u) x - Φ 1 x with hΘ
  have hstage : ∀ u, Θ u = Φ (a u) ∨ Θ u = Ψ (b u) := fun u => by
    rcases le_total u (1 / 2) with hu | hu
    · refine .inl (funext fun x => ?_)
      simp [Θ, show b u = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), ← h]
    · refine .inr (funext fun x => ?_)
      simp [Θ, show a u = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
  refine ⟨Θ, ⟨((hsm (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)) hΦ).add
    (hsm (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
      hΨ)).sub ((hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩).contMDiff.comp contMDiff_snd),
    fun u _ => ?_⟩, funext fun x => ?_, funext fun x => ?_, fun u _ => ?_⟩
  · rcases hstage u with e | e <;> rw [e]
    exacts [hΦ.isSheet _ (hab u).1, hΨ.isSheet _ (hab u).2]
  · simp [Θ, a, b, Real.smoothTransition.zero_of_nonpos, ← h]
  · norm_num [Θ, a, b, Real.smoothTransition.one_of_one_le]
  · rcases hstage u with e | e
    exacts [⟨_, (hab u).1, .inl e⟩, ⟨_, (hab u).2, .inr e⟩]

end FloerLinks.Lattice

end
