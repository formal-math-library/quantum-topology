/-
The hyperelliptic curve of the proofs is an official one.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModelForms
import Canon.Lemmas.Links2.Proofs.Hyperelliptic.Model

/-!
# The hyperelliptic curve of the proofs

The proofs use one hyperelliptic curve of each genus `g`, a subset of a Euclidean space, whose
equation has the `2 g + 2` real roots `a_j`.  It is isomorphic to the official hyperelliptic curve
with the equation `y ^ 2 = -∏ (x - a_j)`.

## Main statements

* `Published2.Links.Hyperelliptic.exists_biholomorph_curve`
-/

open Polynomial Set FloerAnalysis.Diag.Hyperelliptic

open Published2.Hyperelliptic (affineCurve Equation IsModel)

noncomputable section

namespace Published2.Links.Hyperelliptic

/-- The two affine coordinates map a piece of the curve of the proofs bijectively to the affine
curve. -/
theorem bijOn_coords {g : ℕ} {k : Bool} {p : ℂ[X]} (hp : ∀ z, poly g k z = p.eval z) :
    BijOn (fun r : Curve g => ((coords k r).1, (coords k r).2)) (piece k) (affineCurve p) := by
  refine ⟨fun r hr => (coords_spec hr).1.trans (hp _), fun r hr s hs h => val_injective ?_,
    fun c hc => ?_⟩
  · rw [← (coords_spec hr).2, ← (coords_spec hs).2, show coords k r = coords k s from h]
  · obtain ⟨r, -, hr, hrc⟩ := exists_point (g := g) (k := k) (c := c) (hc.trans (hp _).symm)
    exact ⟨r, hr, hrc⟩

/-- The affine coordinates of the curve of the proofs are official hyperelliptic coordinates. -/
theorem exists_isModel (g : ℕ) : ∃ E : Equation g, E.1 = -∏ j, (X - C (root g j : ℂ)) ∧
    IsModel E (piece false) (piece true) (fun r : Curve g => (coords false r).1)
      (fun r => (coords false r).2) (fun r => (coords true r).1) (fun r => (coords true r).2) := by
  obtain ⟨p, q, h⟩ := exists_isHyperellipticModel g
  have key : ∀ {k : Bool} {P : ℂ[X]} (_ : FloerAnalysis.Diag.IsAffinePiece P
      (fun r : Curve g => (coords k r).1) (fun r => (coords k r).2) (piece k)) (z : ℂ),
      poly g k z = P.eval z := fun {k P} hP z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (poly g k z) two_pos
    obtain ⟨r, -, hr, hc⟩ := exists_point (g := g) (k := k) (c := (z, w)) hw
    have h1 := hP.sq_eq r hr
    rw [hc] at h1
    exact hw.symm.trans h1
  obtain ⟨E, rfl, rfl⟩ := exists_equation h
  refine ⟨E, Polynomial.funext fun z => ?_, isModel_iff.2 ⟨h, bijOn_coords (key h.left),
    bijOn_coords (key h.right), fun r hr hx => ?_⟩⟩
  · rw [← key h.left]
    simp [poly, form, eval_prod]
  · obtain ⟨a, b, Y, hab, -, hr'⟩ := exists_enc r
    obtain ⟨hf, ht, hcf, -⟩ := coords_of_eq_enc hab hr'
    refine ht.2 fun ha => hx ?_
    simp [hcf (hf.1 hr), ha]

/-- **The hyperelliptic curve of the proofs** (`FloerAnalysis.Diag.Hyperelliptic.Curve`) of each
genus is isomorphic to the official hyperelliptic curve of the equation `y ^ 2 = -∏ (x - a_j)`, by
an isomorphism that preserves the affine coordinates `x` and `y`. -/
theorem exists_biholomorph_curve (g : ℕ) :
    ∃ E : Equation g, E.1 = -∏ j, (X - C (root g j : ℂ)) ∧
      ∃ e : RiemannSurface.Biholomorph (Curve g) (Published2.Hyperelliptic.Curve E),
        ∀ r ∈ piece false, ∃ h, e.toEquiv r =
          Published2.Hyperelliptic.Curve.ofAffine E ⟨coords false r, h⟩ := by
  obtain ⟨E, hE, h⟩ := exists_isModel g
  obtain ⟨e, he, -⟩ := h.exists_biholomorph
  exact ⟨E, hE, e, fun r hr => ⟨_, he r hr⟩⟩

end Published2.Links.Hyperelliptic
