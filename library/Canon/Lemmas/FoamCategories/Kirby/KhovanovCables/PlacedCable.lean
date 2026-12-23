/-
Cables with parallels at arbitrary places of the discs.
-/
import Canon.FoamCategories.Kirby.AnnularCobordism

/-!
# Cables at places

The parallels of the alternating cables of a framed link lie at fixed real places of the discs of
the tube.  Here they lie at any increasing real places, with the same directions.

## Main definitions

* `FoamCat.KirbyColour.ArePlaces x`: the places `x` increase with the numbers of the parallels.
* `FoamCat.KirbyColour.placedCable T hx`: the cable at these places.
-/

open scoped Manifold ContDiff
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}

/-- Real places of the parallels that increase with their numbers. -/
def ArePlaces (x : Parallel m → ℝ) : Prop :=
  ∀ a b : Parallel m, a.1 = b.1 → (a.2 : ℕ) < b.2 → x a < x b

/-- Different parallels of one component have different places. -/
theorem ArePlaces.eq_of_eq {x : Parallel m → ℝ} (hx : ArePlaces x) {a b : Parallel m}
    (h : a.1 = b.1) (h' : x a = x b) : a = b := by
  rcases lt_trichotomy (a.2 : ℕ) b.2 with h2 | h2 | h2
  · exact absurd h' (hx a b h h2).ne
  · exact Sigma.ext h ((Fin.heq_ext_iff (congrArg m h)).2 h2)
  · exact absurd h'.symm (hx b a h.symm h2).ne

theorem ArePlaces.strictMono {x : Parallel m → ℝ} (hx : ArePlaces x) (j : Fin n) :
    StrictMono fun l => x ⟨j, l⟩ :=
  fun _ _ hl => hx _ _ rfl hl

/-- The cable with the parallel `a` at the real place `x a`, directed as in the alternating
cable. -/
def placedCable (T : Knot.Tube L) {x : Parallel m → ℝ} (hx : ArePlaces x) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fintype.card (Parallel m)) where
  toFun l t := T ((Fintype.equivFin (Parallel m)).symm l).1
    (parallelSign ((Fintype.equivFin (Parallel m)).symm l).2 * t,
      (x ((Fintype.equivFin (Parallel m)).symm l) : ℂ))
  contMDiff' l := Knot.Tube.contMDiff_comp_curve
    (c₁ := fun t => parallelSign ((Fintype.equivFin (Parallel m)).symm l).2 * t) (T.contMDiff _)
    (contDiff_const.mul contDiff_id) contDiff_const
  periodic' l t := by
    set a := (Fintype.equivFin (Parallel m)).symm l
    have h : Function.Periodic (fun u : ℝ => T a.1 (u, (x a : ℂ))) (2 * Real.pi) :=
      fun u => T.periodic _ u _
    rcases neg_one_pow_eq_or ℝ (a.2 : ℕ) with hd | hd <;> simp only [parallelSign, hd]
    · simpa using h t
    · simpa [sub_eq_add_neg, add_comm] using h.sub_eq (-t)
  mfderiv_ne_zero' l t :=
    Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _)
      ((hasDerivAt_id t).const_mul (parallelSign ((Fintype.equivFin (Parallel m)).symm l).2))
      (hasDerivAt_const t _) (Or.inl (by simpa using parallelSign_ne_zero _))
      (T.mfderiv_injective _ _)
  injective' l l' s t h := by
    obtain ⟨h1, h2, z, hz⟩ := T.injective h
    have e := hx.eq_of_eq h1 (Complex.ofReal_injective h2)
    refine ⟨(Fintype.equivFin (Parallel m)).symm.injective e, ?_⟩
    rw [e] at hz
    rcases neg_one_pow_eq_or ℝ (((Fintype.equivFin (Parallel m)).symm l').2 : ℕ) with hd | hd <;>
      simp only [parallelSign, hd] at hz
    · exact ⟨z, by linarith⟩
    · exact ⟨-z, by push_cast; linarith⟩

/-- The places of the alternating cable. -/
theorem arePlaces_copyRadius : ArePlaces fun a : Parallel m => copyRadius a.2 := by
  intro a b _ h
  show copyRadius a.2 < copyRadius b.2
  unfold Lasagna.copyRadius
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : ((a.2 : ℕ) : ℝ) < (b.2 : ℕ) := Nat.cast_lt.2 h
  nlinarith

/-- The points of a cable. -/
theorem mem_carrier_placedCable {T : Knot.Tube L} {x : Parallel m → ℝ} {hx : ArePlaces x}
    {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ (placedCable T hx).carrier ↔ ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (x a : ℂ)) = y := by
  constructor
  · intro h
    obtain ⟨l, t, rfl⟩ := Set.mem_iUnion.1 h
    exact ⟨_, _, rfl⟩
  · rintro ⟨a, θ, rfl⟩
    refine Set.mem_iUnion.2 ⟨Fintype.equivFin _ a, parallelSign a.2 * θ, ?_⟩
    show T ((Fintype.equivFin (Parallel m)).symm (Fintype.equivFin _ a)).1 _ = _
    rw [Equiv.symm_apply_apply, ← mul_assoc, parallelSign_mul_self, one_mul]

end FoamCat.KirbyColour

end
