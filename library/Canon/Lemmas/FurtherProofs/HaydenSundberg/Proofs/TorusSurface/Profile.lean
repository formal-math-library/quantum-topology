/-
Torus knots with two strands around the axis, along any closed curve of the half-plane.
-/
import Canon.Knot.LinkIsotopy
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# Knots that wind twice around the axis

While a point winds twice around the third axis, let its radius and height run an odd number of
times through a closed curve whose opposite points differ.  This is a knot, and its isotopy class
does not depend on the closed curve as long as the segments between two such curves keep opposite
points apart.  On the stereographic image of the Clifford torus it is a torus knot.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsProfile`: the closed curves.
* `FurtherProofs.HaydenSundberg.profileKnot`: the knots.

## Main results

* `FurtherProofs.HaydenSundberg.isotopicB_profileKnot`;
* `FurtherProofs.HaydenSundberg.toSphere_profileKnot_track`.
-/

open scoped ContDiff Manifold
open Set Real
open Braid.ClosedBraid

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A closed curve of the half-plane of radius and height whose opposite points differ. -/
structure IsProfile (P : ℝ → ℝ × ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ P
  /-- It is closed. -/
  periodic : ∀ ψ, P (ψ + 2 * π) = P ψ
  /-- It avoids the axis. -/
  pos : ∀ ψ, 0 < (P ψ).1
  /-- Opposite points differ. -/
  ne_add_pi : ∀ ψ, P (ψ + π) ≠ P ψ

variable {k : ℕ} {P Q : ℝ → ℝ × ℝ}

theorem IsProfile.periodic_int (hP : IsProfile P) (ψ : ℝ) (m : ℤ) : P (ψ + m * (2 * π)) = P ψ :=
  Function.Periodic.int_mul hP.periodic m ψ

/-- The knot whose radius and height run `k` times through the profile while it winds twice around
the axis. -/
def profileKnot (hk : Odd k) (hP : IsProfile P) : Knot.Link 𝓘(ℝ, E3) E3 1 :=
  Knot.Link.ofContDiff (fun _ t => cyl (P (k * t)) (2 * t))
    (fun _ => contDiff_cyl (hP.contDiff.comp (contDiff_const.mul contDiff_id))
      (contDiff_const.mul contDiff_id))
    (fun _ t => by
      show cyl (P (k * (t + 2 * π))) (2 * (t + 2 * π)) = cyl (P (k * t)) (2 * t)
      have h1 := hP.periodic_int (k * t) k
      have h2 := cyl_add_int_mul_two_pi (P (k * t)) (2 * t) 2
      push_cast at h1 h2
      rw [mul_add, mul_add, h1, h2])
    (fun _ t => by
      have h := deriv_cyl_ne_zero (P := fun θ => P (k * (θ / 2)))
        (hP.contDiff.comp (contDiff_const.mul (contDiff_id.div_const 2))) (fun θ => hP.pos _)
        two_pos t
      simpa using h)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim _ _, ?_⟩
      obtain ⟨h1, m, hm⟩ := cyl_eq_cyl (hP.pos _) (hP.pos _) h
      have hm' : s = t + m * π := by linarith
      rcases m.even_or_odd with ⟨j, rfl⟩ | hodd
      · refine ⟨j, ?_⟩
        rw [hm']
        push_cast
        ring
      · exfalso
        obtain ⟨a, ha⟩ := hodd.mul (hk.natCast (R := ℤ))
        have ha' : (m : ℝ) * k = 2 * a + 1 := by exact_mod_cast ha
        refine hP.ne_add_pi (k * t) ?_
        rw [← h1, hm', ← hP.periodic_int (k * t + π) a]
        congr 1
        linear_combination -π * ha')

theorem profileKnot_apply (hk : Odd k) (hP : IsProfile P) (i : Fin 1) (t : ℝ) :
    profileKnot hk hP i t = cyl (P (k * t)) (2 * t) := rfl

/-- Profiles with the segments between them in the profiles give isotopic knots. -/
theorem isotopicB_profileKnot (hk : Odd k) (hP : IsProfile P) (hQ : IsProfile Q)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ ψ,
      (1 - a) • P (ψ + π) + a • Q (ψ + π) ≠ (1 - a) • P ψ + a • Q ψ) :
    (profileKnot hk hP).IsotopicB (profileKnot hk hQ) := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hR : ∀ u : ℝ, IsProfile fun ψ =>
      (1 - Real.smoothTransition u) • P ψ + Real.smoothTransition u • Q ψ := fun u =>
    { contDiff := (hP.contDiff.const_smul _).add (hQ.contDiff.const_smul _)
      periodic := fun ψ => by rw [hP.periodic, hQ.periodic]
      pos := fun ψ => by
        have h1 := hP.pos ψ
        have h2 := hQ.pos ψ
        show 0 < (1 - Real.smoothTransition u) * (P ψ).1 + Real.smoothTransition u * (Q ψ).1
        rcases (hσ u).1.eq_or_lt with h0 | h0
        · rw [← h0]
          simpa using h1
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [(hσ u).2]) h1.le)
            (mul_pos h0 h2)
      ne_add_pi := h _ (hσ u) }
  refine ⟨fun u => profileKnot hk (hR u), fun i => Knot.Link.contMDiff_prod_of_contDiff ?_, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => (k : ℝ) * p.2 := contDiff_const.mul contDiff_snd
    exact contDiff_cyl (((contDiff_const.sub hs).smul (hP.contDiff.comp hl)).add
      (hs.smul (hQ.contDiff.comp hl))) (contDiff_const.mul contDiff_snd)
  · ext i t : 3
    simp [profileKnot_apply]
  · ext i t : 3
    simp [profileKnot_apply]

/-- The section of the stereographic image of the Clifford torus. -/
theorem isProfile_track : IsProfile fun ψ => (trackRadius 0 ψ, trackHeight 0 ψ) where
  contDiff := (contDiff_trackRadius contDiff_const contDiff_id (fun _ => le_rfl)
    fun _ => zero_lt_one).prodMk (contDiff_trackHeight contDiff_const contDiff_id (fun _ => le_rfl)
      fun _ => zero_lt_one)
  periodic ψ := by
    have h1 := trackRadius_add_int_mul_two_pi 0 ψ 1
    have h2 := trackHeight_add_int_mul_two_pi 0 ψ 1
    rw [Int.cast_one, one_mul] at h1 h2
    rw [h1, h2]
  pos ψ := trackRadius_pos le_rfl zero_lt_one ψ
  ne_add_pi ψ h := by
    obtain ⟨m, hm⟩ := exists_int_of_track_eq le_rfl zero_lt_one (congrArg Prod.fst h)
      (congrArg Prod.snd h)
    have h1 : (2 * m : ℝ) = 1 := mul_left_cancel₀ pi_pos.ne' (by linear_combination -hm)
    have h2 : 2 * m = 1 := by exact_mod_cast h1
    omega

/-- **The torus knot** on the stereographic image of the Clifford torus. -/
theorem toSphere_profileKnot_track (hk : Odd k) (h : Int.gcd k 2 = 1) :
    (profileKnot hk isProfile_track).toSphere = Knot.torusKnot k 2 h := by
  refine Knot.Link.ext fun i t => Subtype.ext ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Knot.Link.toSphere_apply, profileKnot_apply, stereoInv_cyl_track, Knot.coe_torusKnot]
  norm_cast

end FurtherProofs.HaydenSundberg

end
