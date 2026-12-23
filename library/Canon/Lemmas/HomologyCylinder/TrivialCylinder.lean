/-
The trivial cylinder retracts onto its surface, and a class of genus one.
-/
import Canon.Lemmas.HomologyCylinder.HoledTorusExample
import Canon.Lemmas.HomologyCylinder.JohnsonHom
import Canon.Lemmas.HomologyCylinder.MappingCylinder
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.KernelCovering

/-!
# The trivial cylinder and the holed torus

The projection `Σ × [0, 1] → Σ` descends to the trivial cylinder and inverts both ends.  On the
holed torus a homomorphism of the first homology to `ℤ` takes the value one, so the projection
shows that the ends of the trivial cylinder carry non-trivial classes.

## Main results

* `HomologyCylinder.exists_projection_of_isMappingCylinder_one`.
* `HomologyCylinder.HoledTorus.exists_linearMap_eq_one`.
-/

open CategoryTheory AlgebraicTopology TopManifold Set

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- The trivial cylinder projects onto the surface, inverting both ends. -/
theorem exists_projection_of_isMappingCylinder_one (M : HomologyCylinder S)
    (hM : IsMappingCylinder 1 M) :
    ∃ r : C(M.carrier, S.carrier), ∀ x, r (M.plus x) = x ∧ r (M.minus x) = x := by
  obtain ⟨q, hs, hq, hp, hm⟩ := hM
  have := S.isOfType.compactSpace
  let f : M.carrier → S.carrier := fun m => (hs m).choose.1
  have hf : ∀ a, f (q a) = a.1 := fun a => ((hq _ _ _ _).1 (hs (q a)).choose_spec).1
  have hfc : Continuous f :=
    (q.continuous.isClosedMap.isQuotientMap q.continuous hs).continuous_iff.2
      (continuous_fst.congr fun a => (hf a).symm)
  refine ⟨⟨f, hfc⟩, fun x => ⟨?_, ?_⟩⟩
  · rw [ContinuousMap.coe_mk, hp, hf]
    rfl
  · rw [ContinuousMap.coe_mk, hm, hf]

/-- There is a surface of genus one with a homomorphism of its first homology to `ℤ` that takes
the value one. -/
theorem HoledTorus.exists_linearMap_eq_one : ∃ (S : Surface.OneBoundary 1)
    (φ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)
    (h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)), φ h = 1 := by
  obtain ⟨S, f, hf⟩ := exists_oneBoundary
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  choose v hv using S.homologyClass_surjective
  have hwd : ∀ x y, S.homologyClass x = S.homologyClass y → f x = f y := fun x y h => by
    have h' := (Hurewicz.loopClass_eq_iff _ _ _ _).1 h
    simpa using congrArg (Abelianization.lift f) h'
  let φ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+ ℤ :=
    AddMonoidHom.mk' (fun y => (f (v y)).toAdd) fun y z => by
      rw [hwd (v (y + z)) (v y * v z) (by
        rw [hv, Surface.OneBoundary.homologyClass, ofMul_mul, map_add]
        exact congrArg₂ (· + ·) (hv y).symm (hv z).symm), map_mul, toAdd_mul]
  obtain ⟨γ, hγ⟩ := hf (Multiplicative.ofAdd 1)
  refine ⟨S, { toFun := φ, map_add' := map_add φ, map_smul' := fun c y => ?_ },
    S.homologyClass γ, ?_⟩
  · refine (congrArg φ (int_smul_eq_zsmul _ c y)).trans ((map_zsmul φ c y).trans ?_)
    rfl
  change (f (v (S.homologyClass γ))).toAdd = 1
  rw [hwd _ γ (hv _), hγ, toAdd_ofAdd]

end HomologyCylinder
