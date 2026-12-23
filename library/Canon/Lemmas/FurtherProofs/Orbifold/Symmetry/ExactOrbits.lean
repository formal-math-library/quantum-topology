/-
Exact complexes of slices have an even number of orbits of generators.
-/
import Mathlib.LinearAlgebra.Trace
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ChangedLimits

/-!
# Orbits of generators of exact complexes

An exact complex has as many generators of even as of odd degree.  A group of automorphisms which
acts freely on the generators keeps their degrees, so this is also true for the orbits.  Hence their
number is even.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.even_natCard_orbit`
-/

open scoped Quaternion
open Matrix

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum (orbit)

private theorem degreeSign_add_one (p : ZMod 2) : degreeSign (p + 1) = -degreeSign p := by
  fin_cases p <;> rfl

/-- If the complex with the differential `D` is exact, then it has as many generators of even as of
odd degree. -/
private theorem sum_degreeSign_eq_zero {S : Type*} [Fintype S] {D : Matrix S S ℤ} {d : S → ZMod 2}
    (h0 : D * D = 0) (hd : ∀ s t, D s t ≠ 0 → d t = d s + 1)
    (h : ∀ a : S → ℂ, a ᵥ* D.map (↑) = 0 → ∃ b, a = b ᵥ* D.map (↑)) :
    ∑ s, degreeSign (d s) = 0 := by
  classical
  let f : Module.End ℂ (S → ℂ) := (D.map (↑)).vecMulLinear
  have hf (v : S → ℂ) : f (f v) = 0 := by
    have h1 := (Matrix.map_mul (L := D) (M := D) (f := Int.castRingHom ℂ)).symm
    rw [h0, Matrix.map_zero _ (map_zero _)] at h1
    exact (vecMul_vecMul _ _ _).trans ((congrArg _ h1).trans (vecMul_zero v))
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hg' (v) : f (g v) = v := congrArg Subtype.val (LinearMap.congr_fun hg v)
  -- a homotopy between the identity and zero
  let k : Module.End ℂ (S → ℂ) := g ∘ₗ .codRestrict f.range (.id - g ∘ₗ f.rangeRestrict) fun v => by
    obtain ⟨b, hb⟩ := h (v - g (f.rangeRestrict v)) (by
      change f _ = 0
      rw [map_sub, hg']
      exact sub_self _)
    exact ⟨b, hb.symm⟩
  have hk : f * k + k * f = 1 := LinearMap.ext fun v => by
    have h1 : f.rangeRestrict (f v) = 0 := Subtype.ext (hf v)
    have h2 : f (k v) = v - g (f.rangeRestrict v) := hg' _
    have h3 : k (f v) = g (f.rangeRestrict v) := congrArg g (Subtype.ext (by
      change f v - g (f.rangeRestrict (f v)) = f v
      rw [h1, map_zero, sub_zero]))
    change f (k v) + k (f v) = v
    rw [h2, h3, sub_add_cancel]
  -- it gives the trace of the signs of the degrees
  let e : Module.End ℂ (S → ℂ) := toLin' (diagonal fun s => (degreeSign (d s) : ℂ))
  have he : e * f + f * e = 0 := LinearMap.ext fun v => funext fun t => by
    simp only [e, f, Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, toLin'_apply,
      mulVec_diagonal, vecMulLinear_apply, vecMul, dotProduct, map_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : D s t = 0
    · simp [hs]
    · rw [hd s t hs, degreeSign_add_one]
      push_cast
      ring
  have h1 : LinearMap.trace ℂ (S → ℂ) e = 0 := by
    rw [← mul_one e, ← hk, mul_add, map_add, ← mul_assoc, ← mul_assoc,
      LinearMap.trace_mul_comm ℂ (e * k), ← mul_assoc, ← map_add, ← add_mul, he, zero_mul, map_zero]
  rw [Matrix.trace_toLin'_eq, trace_diagonal] at h1
  exact_mod_cast h1

/-- **The number of orbits is even** if the complex is exact. -/
theorem FloerSlice.even_natCard_orbit {N : FloerSlice}
    {G : Subgroup (N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : N.datum.IsSymmetryGroup G)
    (h : ∀ a : N.Generator → ℂ, a ᵥ* N.differential.map (↑) = 0 →
      ∃ b, a = b ᵥ* N.differential.map (↑)) : Even (Nat.card (N.datum.Orbit G)) := by
  classical
  have : Finite (N.datum.Orbit G) := Quot.finite _
  have := Fintype.ofFinite (N.datum.Orbit G)
  have := Fintype.ofFinite (N.datum.permutations G)
  have h1 := sum_degreeSign_eq_zero N.differential_mul_self
    (fun _ _ => N.degree_of_differential_ne_zero) h
  -- all generators in an orbit have the same degree
  let d : N.datum.Orbit G → ZMod 2 := Quot.lift N.degree fun _ _ ⟨_, hu, _, h, hxy⟩ =>
    (hG.isFreeSymmetry h hu).degree_eq N.isRegular N.unitForm N.hasParity_cylinder hxy
  -- all orbits have the same size
  have h3 (o : N.datum.Orbit G) : ∑ x with orbit G x = o, degreeSign (d o) =
      Fintype.card (N.datum.permutations G) * degreeSign (d o) := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep o
    rw [Finset.sum_filter]
    refine (sum_orbit (fun b hb x => hG.eq_one_of_apply_eq hb) (fun x y => hG.orbit_eq_iff) x
      fun _ => degreeSign (d (orbit G x))).trans ?_
    simp [orbit]
  change ∑ x, degreeSign (d (orbit G x)) = 0 at h1
  rw [← Finset.sum_fiberwise' _ (orbit G) fun o => degreeSign (d o)] at h1
  simp only [h3, ← Finset.mul_sum] at h1
  have h4 := (mul_eq_zero.1 h1).resolve_left (by simp)
  have h5 := congrArg (Int.cast : ℤ → ZMod 2) h4
  have h6 (p : ZMod 2) : (degreeSign p : ZMod 2) = 1 := by fin_cases p <;> rfl
  rw [Int.cast_sum] at h5
  simp only [h6, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Int.cast_zero] at h5
  rw [Nat.card_eq_fintype_card]
  exact (ZMod.natCast_eq_zero_iff_even).1 h5

end FurtherProofs.Orbifold
