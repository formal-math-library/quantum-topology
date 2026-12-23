/-
The parallels of a cable move to other places.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PairStages
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Links

/-!
# Motions of the parallels

The parallels of a cable can move along the tube from any places to any other ones.

## Main results

* `FoamCat.KirbyColour.exists_isPlaceMotion`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}

/-- Between two increasing sequences of places lie increasing ones. -/
theorem ArePlaces.convex {x x' : Parallel m → ℝ} (hx : ArePlaces x) (hx' : ArePlaces x') {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : ArePlaces fun a => (1 - s) * x a + s * x' a := fun a b h h' => by
  have hp := hx a b h h'
  have hp' := hx' a b h h'
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hp
  · nlinarith [mul_pos h0 (sub_pos.2 hp'), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hp).le]

theorem placedCable_apply (T : Knot.Tube L) {x : Parallel m → ℝ} (hx : ArePlaces x)
    (l : Fin (Fintype.card (Parallel m))) (θ : ℝ) :
    placedCable T hx l θ = T ((Fintype.equivFin (Parallel m)).symm l).1
      (parallelSign ((Fintype.equivFin (Parallel m)).symm l).2 * θ,
        (x ((Fintype.equivFin (Parallel m)).symm l) : ℂ)) :=
  rfl

/-- **The parallels of a cable can move to any other places.** -/
theorem exists_isPlaceMotion (T : Knot.Tube L) {x x' : Parallel m → ℝ} (hx : ArePlaces x)
    (hx' : ArePlaces x') : ∃ R : Knot.LinkCobordism (placedCable T hx) (placedCable T hx'),
      IsPlaceMotion T R := by
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 {t : ℝ} (ht : t < 1 / 3) : σ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 {t : ℝ} (ht : t > 1 - 1 / 3) : σ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  let γ (a : Parallel m) (t : ℝ) : ℝ := (1 - σ t) * x a + σ t * x' a
  have hγ (a : Parallel m) : ContDiff ℝ ∞ (γ a) :=
    ((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)
  have hp (t : ℝ) : ArePlaces fun a => γ a t :=
    hx.convex hx' (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  refine ⟨Knot.LinkCobordism.ofFamilyBetween (fun t => placedCable T (hp t)) (fun i => ?_)
    (ε := 1 / 3) (by norm_num) (fun t ht => Knot.Link.ext fun i θ => ?_)
    (fun t ht => Knot.Link.ext fun i θ => ?_) (Equiv.refl _) (Equiv.refl _) (fun i θ => ?_)
    fun i θ => ?_, γ, hγ, hp, fun t p => mem_carrier_placedCable⟩
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (γ ((Fintype.equivFin (Parallel m)).symm i) p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((hγ _).comp contDiff_fst)
    exact Knot.Link.contMDiff_prod_iff_contDiff.1 ((T.contMDiff _).comp
      ((Knot.Link.contMDiff_prod_iff_contDiff.2
        (contDiff_const (c := parallelSign ((Fintype.equivFin (Parallel m)).symm i).2).mul
          contDiff_snd)).prodMk (Knot.Link.contMDiff_prod_iff_contDiff.2 h2)))
  · simp only [placedCable_apply, γ, h0 ht, h0 (show (0 : ℝ) < 1 / 3 by norm_num)]
  · simp only [placedCable_apply, γ, h1 ht, h1 (show (1 : ℝ) > 1 - 1 / 3 by norm_num)]
  · simp only [placedCable_apply, γ, h0 (show (0 : ℝ) < 1 / 3 by norm_num), Equiv.refl_apply]
    simp
  · simp only [placedCable_apply, γ, h1 (show (1 : ℝ) > 1 - 1 / 3 by norm_num), Equiv.refl_apply]
    simp

end FoamCat.KirbyColour

end
