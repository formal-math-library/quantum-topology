/-
The figure-eight knot is fibred and has genus one.
-/
import Canon.KnotFloer.Proofs.Fibred.TopGroup
import Canon.KnotFloer.Proofs.GenusDetection
import Canon.KnotFloer.Proofs.GenusOne.TopStates
import Canon.Lemmas.KnotFloer.GenusOneTop.SingleState

/-!
# The figure-eight knot is fibred

A knot with a grid diagram that has one state of Alexander grading one, which no counted rectangle
leaves, and no other state of this or a greater grading has genus one and is fibred.  The
figure-eight knot has such a diagram.

## Main results

* `FurtherTheorems.ZeroSurgery.genus_figureEight`
* `FurtherTheorems.ZeroSurgery.isFibred_figureEight`
-/

open scoped DirectSum Manifold
open Metric Grid

namespace FurtherTheorems.ZeroSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ} {G : Diagram n}
  {x₀ : Equiv.Perm (Fin n)} {i : Fin n}

/-- A grid diagram without states of Alexander grading above one has no homology there. -/
theorem le_one_of_nontrivial (hA : ∀ x c, G.alexander x c ≤ 1) (S : SignAssignment n) {s : ℤ}
    (hs : Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ))) : s ≤ 1 := by
  by_contra! hlt
  have hsub (d : ℤ) : Subsingleton (G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
    rw [G.gridHomology_eq ℤ S.sign {i} (S.isSignFunction ℤ)]
    refine G.blockedHomology_subsingleton_of_forall_ne ℤ S.sign {i} d _ fun ⟨x, m⟩ _ hg => ?_
    have h1 := congrFun (congrArg Prod.snd hg) (G.comp i)
    simp only [Diagram.generatorDegree] at h1
    have h2 := hA x (G.comp i)
    have h3 : (0 : ℚ) ≤ ∑ j ∈ G.columns (G.comp i), (m j : ℚ) :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    have h4 : (1 : ℚ) < s := by exact_mod_cast hlt
    linarith
  obtain ⟨a, b, hab⟩ := hs
  exact hab (DFinsupp.ext fun d => Subsingleton.elim _ _)

/-- **A knot with a diagram with one top state in grading one** has genus one and is fibred. -/
theorem genus_eq_one_and_isFibred_of_single (hK : G.Presents K) {d₀ : ℤ} (hd : G.maslov x₀ = d₀)
    (hA₀ : ∀ c, G.alexander x₀ c = 1) (hA : ∀ x c, x ≠ x₀ → G.alexander x c < 1)
    (h0 : ∀ a c, ¬ G.RectAllowed {i} x₀ a c) : Knot.genus K = 1 ∧ Knot.IsFibred K := by
  obtain ⟨S⟩ := nonempty_signAssignment n
  obtain ⟨e⟩ := Diagram.nonempty_directSum_one_addEquiv_int_of_single hK hd hA₀ hA h0 G hK S i
  have h1 := KnotFloer.isGreatest_genus_proved K G hK S i
  have hle : (Knot.genus K : ℤ) ≤ 1 := le_one_of_nontrivial
    (fun x c => (eq_or_ne x x₀).elim (fun h => (h ▸ hA₀ c).le) fun h => (hA x c h).le) S h1.1
  have hge : 1 ≤ (Knot.genus K : ℤ) := h1.2 (by simpa using e.toEquiv.nontrivial)
  have hg : Knot.genus K = 1 := by omega
  refine ⟨hg, KnotFloer.isFibred_of_top hK S i ?_⟩
  rw [hg, Nat.cast_one]
  exact ⟨e⟩

/-- The figure-eight knot has genus one. -/
theorem genus_figureEight : Knot.genus Knot.figureEight.toSphere = 1 := by
  obtain ⟨G, x₀, hG, hd, hA₀, hA, h0⟩ := KnotFloer.GenusOne.figureEight_topState
  exact (genus_eq_one_and_isFibred_of_single hG hd hA₀ hA h0).1

/-- **The figure-eight knot is fibred.** -/
theorem isFibred_figureEight : Knot.IsFibred Knot.figureEight.toSphere := by
  obtain ⟨G, x₀, hG, hd, hA₀, hA, h0⟩ := KnotFloer.GenusOne.figureEight_topState
  exact (genus_eq_one_and_isFibred_of_single hG hd hA₀ hA h0).2

end FurtherTheorems.ZeroSurgery
