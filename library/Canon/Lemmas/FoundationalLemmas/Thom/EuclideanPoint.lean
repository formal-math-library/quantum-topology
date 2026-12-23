/-
The Thom isomorphism of the bundle of rank `n` over a point.
-/
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.ThomMap

/-!
# The Thom isomorphism of the bundle of rank `n` over a point

Over a point the inclusion of the fibre is a homeomorphism of pairs
`(ℝ^n, ℝ^n ∖ 0) → (E, E₀)`, and `H^n(ℝ^n, ℝ^n ∖ 0; ℤ/2)` has one class other than zero, the
canonical generator `e_n`.  So in every rank the bundle has exactly one fundamental cohomology
class `u`, the class read as `e_n` on the fibre, the map `x ↦ π^* x ∪ u` is the Thom isomorphism
and it is bijective in degree `0`.

## Main results

* `FoundationalLemmas.Thom.existsUnique_isModTwoFundamentalClass_point`
* `FoundationalLemmas.Thom.exists_isModTwoThomMap_point`
* `FoundationalLemmas.Thom.bijective_of_isModTwoThomMap_point`
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology Bundle

namespace FoundationalLemmas.Thom

variable (n : ℕ)

/-- The inclusion of the fibre of a trivial bundle over a point induces a bijection in relative
cohomology, in every degree. -/
theorem bijective_map_fiberInclusion_point (m : ℕ) :
    Function.Bijective (map (ZMod 2) (ZMod 2) m
      (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
      (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())) :=
  bijective_map_of_inverse (ZMod 2) (ZMod 2) m _
    (⟨fun p => (Trivial.homeomorphProd Unit (Fin n → ℝ) p).2,
      continuous_snd.comp (Trivial.homeomorphProd Unit (Fin n → ℝ)).continuous⟩ :
      C(TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)), Fin n → ℝ))
    _ (fun _ hp => hp) (ContinuousMap.ext fun _ => rfl)
    (ContinuousMap.ext fun p => by obtain ⟨⟨⟩, v⟩ := p; rfl)

/-- Over a point a class is a fundamental cohomology class exactly when it is the canonical
generator on the fibre. -/
theorem isModTwoFundamentalClass_point_iff
    (v : relativeCohomology (ZMod 2) (TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) (ZMod 2)
      (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) n) :
    IsModTwoFundamentalClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) v ↔
      map (ZMod 2) (ZMod 2) n (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
        (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ()) v =
      euclideanGenerator (ZMod 2) n := by
  constructor
  · intro hv
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_euclideanGenerator (ZMod 2) n
      (map (ZMod 2) (ZMod 2) n (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
        (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ()) v)
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · exact absurd (hr.trans (zero_smul _ _)) (hv ())
    · exact hr.trans (one_smul _ _)
  · intro hv b
    exact hv.trans_ne (euclideanGenerator_ne_zero (ZMod 2) n)

/-- **Rank `n` over a point.**  There is exactly one fundamental cohomology class. -/
theorem existsUnique_isModTwoFundamentalClass_point :
    ∃! u, IsModTwoFundamentalClass n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) u := by
  obtain ⟨u, hu⟩ := (bijective_map_fiberInclusion_point n n).2 (euclideanGenerator (ZMod 2) n)
  exact ⟨u, (isModTwoFundamentalClass_point_iff n u).2 hu, fun v hv =>
    (bijective_map_fiberInclusion_point n n).1
      (((isModTwoFundamentalClass_point_iff n v).1 hv).trans hu.symm)⟩

/-- **Rank `n` over a point.**  In every degree some map is the Thom isomorphism. -/
theorem exists_isModTwoThomMap_point (k : ℕ) :
    ∃ φ, IsModTwoThomMap n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) k φ := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isModTwoFundamentalClass_point n
  exact ⟨_, inferInstance, Module.finrank_fin_fun ℝ, u, hu, huniq, rfl⟩

/-- **Rank `n` over a point.**  The Thom isomorphism `H^0(pt) → H^n(E, E₀)` is bijective. -/
theorem bijective_of_isModTwoThomMap_point
    {φ : relativeCohomology (ZMod 2) Unit (ZMod 2) ∅ 0 →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) (ZMod 2)
        (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) (0 + n)}
    (h : IsModTwoThomMap n (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) 0 φ) :
    Function.Bijective φ := by
  obtain ⟨-, -, u, hu, -, rfl⟩ := h
  refine ⟨injective_modTwoCupMap_zero n _ _ hu, fun c => ?_⟩
  have hsq : ∀ (m : ℕ) (hm : n + 0 = m), Function.Surjective
      (steenrodSq 0 (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) hm) := by
    intro m hm
    obtain rfl : n = m := hm
    rw [steenrodSq_zero]
    exact Function.surjective_id
  obtain ⟨c', rfl⟩ := hsq (0 + n) (Nat.add_comm n 0) c
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_euclideanGenerator (ZMod 2) n
    (map (ZMod 2) (ZMod 2) n (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
      (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ()) c')
  have hc : c' = r • u := (bijective_map_fiberInclusion_point n n).1
    (hr.trans ((congrArg (r • ·) ((isModTwoFundamentalClass_point_iff n u).1 hu).symm).trans
      (map_smul _ r u).symm))
  exact ⟨r • unitClass (ZMod 2) rfl, by rw [map_smul, modTwoCupMap_zero_unitClass, hc, map_smul]⟩

end FoundationalLemmas.Thom
