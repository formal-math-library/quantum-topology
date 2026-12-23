/-
Families of braided links, and the number of turns of a braided link about the axis.
-/
import Canon.Lemmas.Braid.Braided
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Knot.FamilyThrough

/-!
# Families of braided links

A braided link is deformed through braided links to the closed braid of a word, and the total
number of turns about the axis is unchanged by such deformations; on the closed braid of a word on
`n` strands it is `n`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid
open ClosedBraid

variable {n m : ℕ}

/-- A curve through braided links over the unit interval joins its ends through braided links. -/
theorem joinedThrough_braided_of_curveFamily
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (Γ : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi))
    (hbr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < Γ u i t 0 * deriv (Γ u i) t 1 - Γ u i t 1 * deriv (Γ u i) t 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ i t, Γ 0 i t = L i t) (h1 : ∀ i t, Γ 1 i t = L' i t) :
    Knot.Link.JoinedThrough IsBraided L L' := by
  refine Knot.Link.joinedThrough_of_curveFamily L L' Γ hΓ hper (fun u hu i t h => ?_) hinj
    (fun u hu K hK i t => ?_) h0 h1
  · have := hbr u hu i t
    rw [h] at this
    simp at this
  · rw [show (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = Γ u i from funext (hK i)]
    exact hbr u hu i t

/-- Homotopic loops of configurations close up to links joined through braided links. -/
theorem joinedThrough_braided_of_confHomotopic {ρ : Equiv.Perm (Fin n)}
    {r z r' z' : Fin n → ℝ → ℝ} (hh : ConfHomotopic ρ r z r' z') (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (r' (f c) (Function.minimalPeriod ρ (f c) * t),
      z' (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    Knot.Link.JoinedThrough IsBraided L L' := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := hh
  have hc : ∀ u k, ContDiff ℝ ∞ fun θ => (R u k θ, Z u k θ) := fun u k =>
    ((hR k).prodMk (hZ k)).comp (contDiff_const.prodMk contDiff_id)
  refine joinedThrough_braided_of_curveFamily L L'
    (fun u c t => cyl (R u (f c) (Function.minimalPeriod ρ (f c) * t),
      Z u (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t))
    ?_ ?_ ?_ ?_ (fun c t => (hL c t).symm) (fun c t => (hL' c t).symm)
  · intro c
    exact contDiff_cyl (((hR (f c)).prodMk (hZ (f c))).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) (contDiff_const.mul contDiff_snd)
  · intro u hu c
    exact periodic_strandCurve ρ (fun k θ => (R u k θ, Z u k θ))
      (fun k θ => Prod.ext ((h1 u hu).shift_r k θ) ((h1 u hu).shift_z k θ)) (f c)
  · intro u hu c t
    rw [cyl_mul_deriv_sub (hc u (f c))]
    exact mul_pos (pow_pos ((h1 u hu).pos _ _) 2) (Nat.cast_pos.2 (minimalPeriod_pos ρ (f c)))
  · intro u hu c c' s t hst
    exact strandCurve_eq_imp ρ (fun k θ => (R u k θ, Z u k θ))
      (fun k θ => Prod.ext ((h1 u hu).shift_r k θ) ((h1 u hu).shift_z k θ))
      (fun θ k l hkl => (h1 u hu).inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
      (fun k θ => (h1 u hu).pos k θ) hf hst

end FurtherProofs.RationalSurgery.Braid
