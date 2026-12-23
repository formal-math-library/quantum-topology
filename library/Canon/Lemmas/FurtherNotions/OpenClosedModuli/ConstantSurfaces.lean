/-
Gluing families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SingleSurfaces
import Canon.Lemmas.FurtherNotions.CircleCapping.InjectiveChains

/-!
# Gluing families of surfaces

The composite of a family of surfaces with a surface that does not vary is the chain of the glued
family, up to a sign.  For two families over intervals the square is cut into two triangles.

## Main results

* `FurtherNotions.OpenClosedModuli.comp_surfaceChain_const`
* `FurtherNotions.OpenClosedModuli.comp_surfaceChain_one_one`
-/

open CategoryTheory Opposite Simplicial ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions OrientedSimplicialSet SurfaceChains

variable {L K : Type u} [CommRing K] {d e e' : ℤ} {n : ℕ} {α α' β β' γ γ' : OpenClosedBoundary L}

theorem IsCompatible.cross_toChain_const
    {P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
      ((surfaceCategory L).hom γ γ')}
    {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
    (hR : IsCompatible P R) {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') n e'} {z : TwistedSimplex (det K d γ γ') n (e + e')}
    (h : R (x.comap fun _ => 0) y z) :
    P.cross K d (toChain x) (toChain y) = (((e * n).negOnePow : ℤ) : K) • toChain z := by
  obtain ⟨o, r, hr⟩ := exists_line_eq x
  obtain ⟨o', r', hr'⟩ := exists_line_eq y
  obtain ⟨o'', hz, ho⟩ := hR.2 h (line_comap (fun _ => 0) hr) hr'
  rw [toChain_eq hr, toChain_eq hr', map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    CircleCapping.cross_vertex _ _ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), OrientedFamily.map_cls,
    OrientedFamily.degree_cls, toChain_eq hz, Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  by_cases he : e = d * x.1.degree
  · rw [smul_comm, mul_comm r' r]
    exact congrArg₂ (fun k c => (((k * n : ℤ).negOnePow : ℤ) : K) • (r * r') • chain K d c)
      he.symm ho
  · rw [eq_zero_of_ne hr he, mul_zero, zero_mul, zero_smul, zero_smul, smul_zero]

/-- The composite of a family of surfaces with a later surface that does not vary. -/
theorem comp_surfaceChain_const {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β γ) 0 e'} {z : TwistedSimplex (det K d α γ) n (e' + e)}
    (h : IsComposite (y.comap fun _ => 0) x z) :
    comp K d α β γ (surfaceChain y) (surfaceChain x) =
      (((e' * n).negOnePow : ℤ) : K) • surfaceChain z :=
  (classEquiv K d α γ).injective (by
    rw [classEquiv_comp, map_smul, classEquiv_surfaceChain, classEquiv_surfaceChain,
      classEquiv_surfaceChain]
    exact (isCompatible_isComposite α β γ).cross_toChain_const h)

/-- The composite of two families over intervals: their square is cut into two triangles. -/
theorem comp_surfaceChain_one_one {x : TwistedSimplex (det K d α β) 1 e}
    {y : TwistedSimplex (det K d β γ) 1 e'} {z z' : TwistedSimplex (det K d α γ) 2 (e' + e)}
    (h : IsComposite (y.comap (Fin.predAbove 1)) (x.comap (Fin.predAbove 0)) z)
    (h' : IsComposite (y.comap (Fin.predAbove 0)) (x.comap (Fin.predAbove 1)) z') :
    comp K d α β γ (surfaceChain y) (surfaceChain x) =
      ((e'.negOnePow : ℤ) : K) • (surfaceChain z - surfaceChain z') := by
  have h0 : pathVertex 1 {0} = Fin.predAbove (n := 2) 1 := by decide
  have h1 : pathVertex 1 {1} = Fin.predAbove (n := 2) 0 := by decide
  have hS : (Finset.range (1 + 1)).powersetCard 1 = {{0}, {1}} := by decide
  have hc0 : Finset.range (1 + 1) \ {0} = {1} := by decide
  have hc1 : Finset.range (1 + 1) \ {1} = {0} := by decide
  have s0 : EilenbergZilber.EZ.sgn 1 {0} = 1 := by decide
  have s1 : EilenbergZilber.EZ.sgn 1 {1} = -1 := by decide
  have H := (existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1 y x
    (fun S => if S = {0} then z else z') (by
      rw [hS]
      intro S hS
      obtain rfl | rfl : S = {0} ∨ S = {1} := by simpa using hS
      · rw [if_pos rfl, hc0]
        exact (congrArg₂ (fun θ θ' => IsComposite (y.comap θ) (x.comap θ') z) h0 h1).mpr h
      · rw [if_neg (by decide), hc1]
        exact (congrArg₂ (fun θ θ' => IsComposite (y.comap θ) (x.comap θ') z') h1 h0).mpr h')
  rwa [hS, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), s0, s1, Int.cast_one,
    one_smul, Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg, Nat.cast_one,
    mul_one] at H

end FurtherNotions.OpenClosedModuli

end
