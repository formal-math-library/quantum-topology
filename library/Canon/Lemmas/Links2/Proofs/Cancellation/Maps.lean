/-
The cancellation of two generators: the maps of the proofs and the official ones.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Cancellation
import Canon.Published2.GaussianElimination

/-!
# Cancellation of two generators

The proofs cancel two generators `x` and `y` of a complex over the field with two elements, where
`y` occurs in the differential of `x`.  The official notions are over any ring, with the inverse of
the coefficient of `y`.  The reduced differentials agree for every map and every two generators.
The projections and the inclusions agree whenever `y` occurs in the differential of `x`, and
otherwise only in the trivial case that the correction term vanishes.

## Main statements

* `Published2.Links.Cancellation.reduced_eq`: the reduced differentials agree.
* `Published2.Links.Cancellation.proj_eq_iff`: when the projections agree.
* `Published2.Links.Cancellation.incl_eq_iff`: when the inclusions agree.
-/

open FloerAnalysis.Cancellation

noncomputable section

namespace Published2.Links.Cancellation

variable {G : Type*} (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (x y : G)

/-- The two descriptions of the generators other than `x` and `y`. -/
def restEquiv : Rest x y ≃ ({x, y}ᶜ : Set G) :=
  Equiv.subtypeEquivRight fun z => by simp

/-- The two descriptions of the combinations of the generators other than `x` and `y`. -/
def restCongr : (Rest x y →₀ ZMod 2) ≃ₗ[ZMod 2] (({x, y}ᶜ : Set G) →₀ ZMod 2) :=
  Finsupp.domLCongr (restEquiv x y)

/-- The official homotopy is the one of the proofs times the coefficient of `y` in `d x`. -/
theorem homotopy_eq :
    GaussianElimination.homotopy d x y = d (Finsupp.single x 1) y • homotopy x y := by
  have h : ∀ a : ZMod 2, Ring.inverse a = a := fun a => by
    obtain rfl | rfl := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a
    exacts [Ring.inverse_zero _, Ring.inverse_one _]
  refine LinearMap.ext fun v => ?_
  simp [GaussianElimination.homotopy, homotopy_apply, h, mul_comm]

/-- The coordinates at the other generators, in both descriptions. -/
theorem restCongr_restProj (v : G →₀ ZMod 2) :
    restCongr x y (restProj x y v) =
      Finsupp.lsubtypeDomain (M := ZMod 2) (R := ZMod 2) {x, y}ᶜ v := by
  ext z
  simp only [restCongr, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, restProj_apply]
  rfl

/-- The inclusion of the combinations of the other generators, in both descriptions. -/
theorem lmapDomain_restCongr (u : Rest x y →₀ ZMod 2) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (↑) (restCongr x y u) = restIncl x y u := by
  simp only [restCongr, restIncl, Finsupp.lmapDomain_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- The official projection on a vector. -/
theorem projection_apply (v : G →₀ ZMod 2) :
    GaussianElimination.projection d x y v = restCongr x y
      (restProj x y (v + (d (Finsupp.single x 1) y * v y) • d (Finsupp.single x 1))) := by
  rw [restCongr_restProj, GaussianElimination.projection, homotopy_eq]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    homotopy_apply, map_smul, ZModModule.sub_eq_add, mul_smul]

/-- The official inclusion on a vector. -/
theorem inclusion_restCongr_apply (u : Rest x y →₀ ZMod 2) :
    GaussianElimination.inclusion d x y (restCongr x y u) = restIncl x y u +
      (d (Finsupp.single x 1) y * d (restIncl x y u) y) • Finsupp.single x 1 := by
  rw [GaussianElimination.inclusion, homotopy_eq, LinearMap.comp_apply, lmapDomain_restCongr]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    homotopy_apply, ZModModule.sub_eq_add, mul_smul]

/-- **The reduced differentials agree.**  For every map and every two generators the differential
that remains after the cancellation in the proofs is the official one. -/
theorem reduced_eq : restCongr x y ∘ₗ reduced d x y =
    GaussianElimination.reducedDifferential d x y ∘ₗ restCongr x y := by
  refine LinearMap.ext fun u => ?_
  simp only [reduced, GaussianElimination.reducedDifferential, homotopy_eq, LinearMap.comp_apply,
    LinearEquiv.coe_coe, lmapDomain_restCongr, proj_apply, incl_apply, restCongr_restProj]
  congr 1
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, homotopy_apply,
    map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_smul,
    ZModModule.sub_eq_add]
  rw [add_assoc, ← add_assoc (_ • d (Finsupp.single x 1)), ZModModule.add_self, zero_add, mul_comm,
    mul_smul]

/-- **The projections agree** exactly when `y` occurs in the differential of `x`, so that the two
can be cancelled, or when no other generator than `x` and `y` occurs in it. -/
theorem proj_eq_iff : restCongr x y ∘ₗ proj d x y = GaussianElimination.projection d x y ↔
    d (Finsupp.single x 1) y = 1 ∨ restProj x y (d (Finsupp.single x 1)) = 0 := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h (Finsupp.single y 1)
    rw [projection_apply, LinearMap.comp_apply, proj_apply] at h1
    have h2 := (restCongr x y).injective h1
    simp only [map_add, map_smul, Finsupp.single_eq_same, one_smul, mul_one, add_right_inj] at h2
    obtain h0 | h0 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (d (Finsupp.single x 1) y)
    exacts [Or.inr (by rw [h2, h0, zero_smul]), Or.inl h0]
  · refine fun h => LinearMap.ext fun v => ?_
    rw [projection_apply, LinearMap.comp_apply, proj_apply]
    rcases h with h | h
    · rw [h, one_mul]
      rfl
    · simp only [map_add, map_smul, h, smul_zero]
      rfl

/-- **The inclusions agree** exactly when `y` occurs in the differential of `x`, so that the two can
be cancelled, or when `y` does not occur in the differential of the other generators. -/
theorem incl_eq_iff : incl d x y = GaussianElimination.inclusion d x y ∘ₗ restCongr x y ↔
    d (Finsupp.single x 1) y = 1 ∨ ∀ u, d (restIncl x y u) y = 0 := by
  constructor
  · intro h
    obtain h0 | h0 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (d (Finsupp.single x 1) y)
    · refine Or.inr fun u => ?_
      have h1 := LinearMap.congr_fun h u
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, inclusion_restCongr_apply, incl_apply, h0,
        zero_mul, zero_smul, add_right_inj] at h1
      simpa using DFunLike.congr_fun h1 x
    · exact Or.inl h0
  · refine fun h => LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, inclusion_restCongr_apply, incl_apply]
    rcases h with h | h
    · rw [h, one_mul]
    · rw [h u, mul_zero]

end Published2.Links.Cancellation

end
