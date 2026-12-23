/-
Twists in a collar and twists spread over the whole turn.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.TwistMap

/-!
# A twist spread over the whole height

Turning every level disc by `N` times its height gives the same twist of the solid torus as `N`
turns in a collar, up to isotopy: the phases are joined linearly.  So the two twisted links are
annularly isotopic.

## Main definitions

* `FloerLinks.GrigsbyNi.Seam.turn`: the twist by `N` times the height.

## Main results

* `FloerLinks.GrigsbyNi.Seam.IsTubeLift.exists_turned`: the isotopic link.
-/

open Knot Set
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

/-- The phase between the collar twist at `u = 0` and the spread twist at `u = 1`. -/
def phase (δ u h : ℝ) : ℝ := (1 - u) * stair δ h + u * h

/-- Over a whole number the phase rises by that number. -/
theorem phase_add_int (δ u h : ℝ) (k : ℤ) : phase δ u (h + k) = phase δ u h + k := by
  rw [phase, phase, stair_add_int]
  ring

/-- The twist by `N` times the height. -/
def turn (N : ℤ) (p : ℂ × ℝ) : ℂ × ℝ := rotate (2 * Real.pi * N * p.2) p

/-- The motion by the phase. -/
def phaseTwist (N : ℤ) (δ u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  rotate (2 * Real.pi * N * phase δ u p.2) p

/-- The motion begins at the collar twist. -/
theorem phaseTwist_zero (N : ℤ) (δ : ℝ) : phaseTwist N δ 0 = twist N δ := by
  funext p
  rw [phaseTwist, phase, twist, sub_zero, one_mul, zero_mul, add_zero]

/-- The motion ends at the spread twist. -/
theorem phaseTwist_one (N : ℤ) (δ : ℝ) : phaseTwist N δ 1 = turn N := by
  funext p
  simp [phaseTwist, phase, turn]

/-- The opposite motion undoes the motion. -/
theorem phaseTwist_neg (N : ℤ) (δ u : ℝ) (p : ℂ × ℝ) :
    phaseTwist (-N) δ u (phaseTwist N δ u p) = p := by
  rw [phaseTwist, phaseTwist, rotate_rotate]
  refine (congrArg (rotate · p) ?_).trans (rotate_zero p)
  push_cast [rotate]
  ring

/-- Over whole heights the motion turns the disc equally. -/
theorem phaseTwist_fst_eq (N : ℤ) (δ u : ℝ) {p q : ℂ × ℝ} (h1 : p.1 = q.1) {k : ℤ}
    (h2 : p.2 = q.2 + k) : (phaseTwist N δ u p).1 = (phaseTwist N δ u q).1 := by
  have h : 2 * Real.pi * N * phase δ u p.2 =
      2 * Real.pi * N * phase δ u q.2 + 2 * Real.pi * ((N * k : ℤ) : ℝ) := by
    rw [h2, phase_add_int]
    push_cast
    ring
  have hp : p = (q.1, q.2 + k) := Prod.ext h1 h2
  rw [phaseTwist, h, ← rotate_rotate, rotate_two_pi_mul, phaseTwist, hp]
  rfl

/-- The motion is smooth in the parameter and the point. -/
theorem contDiff_phaseTwist {δ : ℝ} (hδ : 0 < δ) (hδ' : 2 * δ < 1) (N : ℤ) :
    ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => phaseTwist N δ x.1 x.2 := by
  have hh : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  exact contDiff_rotate.comp ((contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul
    ((contDiff_stair hδ hδ').comp hh)).add (contDiff_fst.mul hh))).prodMk contDiff_snd)

/-- The motion keeps the distance from the centre. -/
theorem norm_phaseTwist (N : ℤ) (δ u : ℝ) (p : ℂ × ℝ) : ‖(phaseTwist N δ u p).1‖ = ‖p.1‖ :=
  norm_rotate _ _

/-- The motion keeps the height. -/
theorem snd_phaseTwist (N : ℤ) (δ u : ℝ) (p : ℂ × ℝ) : (phaseTwist N δ u p).2 = p.2 := rfl

variable {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {e : Fin m → ℝ → ℂ × ℝ} {δ : ℝ}
  {N : ℤ}

/-- The links lifted along a smooth family of invertible fibred motions of the solid torus are
annularly isotopic. -/
theorem IsTubeLift.exists_motion (h : IsTubeLift L e) {Φ Ψ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hΦ : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => Φ x.1 x.2) (hΨ : ∀ u, ContDiff ℝ ∞ (Ψ u))
    (hinv : ∀ u p, Ψ u (Φ u p) = p) (hnorm : ∀ u p, ‖(Φ u p).1‖ = ‖p.1‖)
    (hsnd : ∀ u p, (Φ u p).2 = p.2)
    (hper : ∀ u (p q : ℂ × ℝ) (k : ℤ), p.1 = q.1 → p.2 = q.2 + k → (Φ u p).1 = (Φ u q).1)
    (hper' : ∀ u (p q : ℂ × ℝ) (k : ℤ), p.1 = q.1 → p.2 = q.2 + k → (Ψ u p).1 = (Ψ u q).1)
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL' : IsTubeLift L' fun j t => Φ 0 (e j t)) :
    ∃ L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsTubeLift L'' (fun j t => Φ 1 (e j t)) ∧ L'.AnnularIsotopic L'' := by
  have hfix : ∀ u : ℝ, ContDiff ℝ ∞ (Φ u) := fun u => by
    have hpair : ContDiff ℝ ∞ fun p : ℂ × ℝ => (u, p) := contDiff_prodMk_right u
    have hc := ContDiff.comp hΦ hpair
    simpa only [Function.comp_def] using hc
  have hex : ∀ u : ℝ, ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsTubeLift K fun j t => Φ u (e j t) := fun u =>
    h.exists_map (hfix u) (hΨ u) (hinv u) (hnorm u) (hsnd u) (hper u) (hper' u)
  choose F hF using hex
  refine ⟨F 1, hF 1, Equiv.refl _, F, fun j => ?_, ?_, rfl, fun u => (hF u).isAnnular⟩
  · refine Link.contMDiff_prod_iff_contDiff.2 ?_
    rw [show (fun p : ℝ × ℝ => F p.1 j p.2) = fun p => closureMap (Φ p.1 (e j p.2)) from
      funext fun p => (hF p.1).apply_eq j p.2]
    exact contDiff_closureMap.comp
      (hΦ.comp (contDiff_fst.prodMk ((h.contDiff j).comp contDiff_snd)))
  · ext i t
    rw [(hF 0).apply_eq, ← hL'.apply_eq]
    rfl

/-- **The collar twist is the spread twist up to annular isotopy.** -/
theorem IsTubeLift.exists_turned (h : IsTubeLift L e) (hδ : 0 < δ) (hδ' : 2 * δ < 1)
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL' : IsTubeLift L' fun j t => twist N δ (e j t)) :
    ∃ L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsTubeLift L'' (fun j t => turn N (e j t)) ∧ L'.AnnularIsotopic L'' := by
  have hfix : ∀ u : ℝ, ContDiff ℝ ∞ (phaseTwist (-N) δ u) := fun u => by
    have hpair : ContDiff ℝ ∞ fun p : ℂ × ℝ => (u, p) := contDiff_prodMk_right u
    have hc := ContDiff.comp (contDiff_phaseTwist hδ hδ' (-N)) hpair
    simpa only [Function.comp_def] using hc
  have := h.exists_motion (contDiff_phaseTwist hδ hδ' N) hfix (phaseTwist_neg N δ)
    (norm_phaseTwist N δ) (snd_phaseTwist N δ)
    (fun u _ _ _ h1 h2 => phaseTwist_fst_eq N δ u h1 h2)
    (fun u _ _ _ h1 h2 => phaseTwist_fst_eq (-N) δ u h1 h2)
    (by simpa only [phaseTwist_zero] using hL')
  simpa only [phaseTwist_one] using this

end FloerLinks.GrigsbyNi.Seam
