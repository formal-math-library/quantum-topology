/-
Families of links joined by straight interpolation.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.PoleLoops

/-!
# Straight homotopies of paths of links

Two paths of links with the same ends have one value when at each time the straight interpolation
of their links runs through links.

## Main results

* `FloerLinks.SphereLoops.segTo_eq_of_straight`.
-/

open scoped Manifold ContDiff
open Knot Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {C : Type*} [Category C]

/-- **Straightly homotopic paths of links have one value.** -/
theorem segTo_eq_of_straight (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C) {P Q : ℝ → Link (𝓡 3) E₃ n}
    (hP : Link.IsLinkFamily P) (hQ : Link.IsLinkFamily Q) {M M' : Link (𝓡 3) E₃ n}
    (hP0 : P 0 = M) (hP1 : P 1 = M') (hQ0 : Q 0 = M) (hQ1 : Q 1 = M')
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∃ N : Link (𝓡 3) E₃ n,
      ∀ j θ, N j θ = (1 - u) • P t j θ + u • Q t j θ) :
    Ψ.segTo hP 0 1 hP0 hP1 = Ψ.segTo hQ 0 1 hQ0 hQ1 := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  choose N hN using fun q : ℝ × ℝ => h _ (hσI q.1) _ (hσI q.2)
  have hfam : Link.IsLinkFamily N := fun j => by
    have ht : ∀ {R : ℝ → Link (𝓡 3) E₃ n}, Link.IsLinkFamily R →
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
          fun x : (ℝ × ℝ) × ℝ => R (σ x.1.2) j x.2 := fun hR =>
      (Link.IsLinkFamily.comp hR (hσ.comp contDiff_snd)) j
    have hu : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun x : (ℝ × ℝ) × ℝ => σ x.1.1 :=
      (hσ.comp contDiff_fst).contMDiff.comp contMDiff_fst
    exact (((contMDiff_const.sub hu).smul (ht hP)).add (hu.smul (ht hQ))).congr fun x => hN _ j _
  have σ0 : σ 0 = 0 := Real.smoothTransition.zero
  have σ1 : σ 1 = 1 := Real.smoothTransition.one
  have e0 : ∀ s, N (s, 0) = M := fun s => Link.ext fun j θ => by
    rw [hN, σ0, hP0, hQ0, ← add_smul, sub_add_cancel, one_smul]
  have e1 : ∀ s, N (s, 1) = M' := fun s => Link.ext fun j θ => by
    rw [hN, σ1, hP1, hQ1, ← add_smul, sub_add_cancel, one_smul]
  have eP : ∀ t, N (0, t) = P (σ t) := fun t => Link.ext fun j θ => by simp [hN, σ0]
  have eQ : ∀ t, N (1, t) = Q (σ t) := fun t => Link.ext fun j θ => by simp [hN, σ1]
  rw [← Ball.segTo_reparam (Ψ := Ψ) hP (Link.IsLinkFamily.comp hP hσ) hσ (fun _ => rfl) σ0 σ1
      hP0 hP1 (σ0.symm ▸ hP0) (σ1.symm ▸ hP1),
    ← Ball.segTo_reparam (Ψ := Ψ) hQ (Link.IsLinkFamily.comp hQ hσ) hσ (fun _ => rfl) σ0 σ1
      hQ0 hQ1 (σ0.symm ▸ hQ0) (σ1.symm ▸ hQ1)]
  calc _ = Ψ.segTo hfam (0, 0) (0, 1) (e0 0) (e1 0) :=
        Ψ.segTo_congr _ _ (fun s => by simp [eP]) _ _ _ _
    _ = Ψ.segTo hfam (1, 0) (1, 1) (e0 1) (e1 1) := Ψ.segTo_square hfam e0 e1
    _ = _ := Ψ.segTo_congr _ _ (fun s => by simp [eQ]) _ _ _ _

end FloerLinks.SphereLoops

end
