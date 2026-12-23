import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupTheory.SurfaceWordAutomorphisms
import Mathlib.Tactic.FindSyntax

/-!
# Readings of homeomorphisms that fix a rim

The homeomorphisms of a surface that fix a marked point and every point of a rim around it act on
the fundamental group of the punctured surface.  A marking that reads the rim as the surface word
turns them into elements of the stabiliser of that word.

## Main definitions

* `FloerTheory.AbsoluteGrading.rimFixing z rim`: the group of the homeomorphisms.
* `FloerTheory.AbsoluteGrading.reading E hrel`: their readings.
-/

open Set Function Topology FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S]

/-- The induced map at a fixed point is the change of base point along the constant path. -/
theorem mapOfEq_eq_mulEquivOfPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (a : FundamentalGroup X x) :
    mapOfEq f h a =
      fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl) (map f x a) := by
  subst h
  rw [mapOfEq_rfl_apply]
  exact (fundamentalGroupMulEquivOfPath_refl _).symm

/-- The homeomorphisms that fix the point `z` and every point of the rim. -/
def rimFixing (z : S) (rim : C(Circle, ↥({z}ᶜ : Set S))) : Subgroup (S ≃ₜ S) where
  carrier := {Φ | Φ z = z ∧ ∀ u, Φ (rim u) = rim u}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' {Φ Ψ} hΦ hΨ := ⟨by rw [Homeomorph.mul_apply, hΨ.1, hΦ.1],
    fun u => by rw [Homeomorph.mul_apply, hΨ.2, hΦ.2]⟩
  inv_mem' {Φ} hΦ := ⟨Φ.symm_apply_eq.2 hΦ.1.symm, fun u => Φ.symm_apply_eq.2 (hΦ.2 u).symm⟩

variable {z : S} {rim : C(Circle, ↥({z}ᶜ : Set S))}

/-- A homeomorphism that fixes the rim and the point, on the punctured surface. -/
def punctured (Φ : rimFixing z rim) : ↥({z}ᶜ : Set S) ≃ₜ ↥({z}ᶜ : Set S) :=
  (Φ : S ≃ₜ S).sets (by
    ext x
    exact ((Φ : S ≃ₜ S).injective.eq_iff' Φ.2.1).not.symm)

/-- The rim is fixed. -/
theorem punctured_rim (Φ : rimFixing z rim) (u : Circle) :
    punctured Φ (rim u) = rim u :=
  Subtype.ext (Φ.2.2 u)

/-- The action on the fundamental group at the rim. -/
def rimAction (z : S) (rim : C(Circle, ↥({z}ᶜ : Set S))) :
    rimFixing z rim →* Monoid.End (FundamentalGroup ↥({z}ᶜ : Set S) (rim 1)) where
  toFun Φ := mapOfEq ⟨punctured Φ, (punctured Φ).continuous⟩ (punctured_rim Φ 1)
  map_one' := mapOfEq_eq_id_of_homotopicRel
    ((show (⟨punctured (1 : rimFixing z rim), (punctured _).continuous⟩ :
      C(↥({z}ᶜ : Set S), ↥({z}ᶜ : Set S))) = ContinuousMap.id _ from rfl) ▸
        ContinuousMap.HomotopicRel.refl _) _
  map_mul' Φ Ψ := (mapOfEq_comp ⟨punctured Ψ, (punctured Ψ).continuous⟩
    ⟨punctured Φ, (punctured Φ).continuous⟩ (punctured_rim Ψ 1) (punctured_rim Φ 1) _).symm

/-- The action fixes the class of the rim. -/
theorem rimAction_circleClass (Φ : rimFixing z rim) :
    rimAction z rim Φ (circleClass rim) = circleClass rim := by
  show mapOfEq ⟨punctured Φ, (punctured Φ).continuous⟩ (punctured_rim Φ 1) (circleClass rim) = _
  rw [mapOfEq_apply, circleClass]
  show ((Path.Homotopic.Quotient.mk (circleLoop rim)).map _).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => punctured_rim Φ _))

variable {g : ℕ} (E : FundamentalGroup ↥({z}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin g ⊕ Fin g))
  (hrel : E (circleClass rim) = Surface.surfaceRelator g)

/-- The automorphism read in the marking. -/
private def readingAut : rimFixing z rim →* MulAut (FreeGroup (Fin g ⊕ Fin g)) where
  toFun Φ := MonoidHom.toMulEquiv
    (E.toMonoidHom.comp ((rimAction z rim Φ).comp E.symm.toMonoidHom))
    (E.toMonoidHom.comp ((rimAction z rim Φ⁻¹).comp E.symm.toMonoidHom))
    (MonoidHom.ext fun w => by
      show E (rimAction z rim Φ⁻¹ (E.symm (E (rimAction z rim Φ (E.symm w))))) = w
      rw [E.symm_apply_apply]
      show E ((rimAction z rim Φ⁻¹ * rimAction z rim Φ) (E.symm w)) = w
      rw [← map_mul (rimAction z rim), inv_mul_cancel, map_one (rimAction z rim)]
      exact E.apply_symm_apply w)
    (MonoidHom.ext fun w => by
      show E (rimAction z rim Φ (E.symm (E (rimAction z rim Φ⁻¹ (E.symm w))))) = w
      rw [E.symm_apply_apply]
      show E ((rimAction z rim Φ * rimAction z rim Φ⁻¹) (E.symm w)) = w
      rw [← map_mul (rimAction z rim), mul_inv_cancel, map_one (rimAction z rim)]
      exact E.apply_symm_apply w)
  map_one' := MulEquiv.ext fun w => by
    show E (rimAction z rim 1 (E.symm w)) = w
    rw [map_one (rimAction z rim)]
    exact E.apply_symm_apply w
  map_mul' Φ Ψ := MulEquiv.ext fun w => by
    show E (rimAction z rim (Φ * Ψ) (E.symm w)) =
      E (rimAction z rim Φ (E.symm (E (rimAction z rim Ψ (E.symm w)))))
    rw [E.symm_apply_apply, map_mul (rimAction z rim)]
    rfl

/-- **The reading** of the homeomorphisms in a marking that reads the rim as the surface word. -/
def reading : rimFixing z rim →* wordStabilizer g :=
  (readingAut E).codRestrict _ fun Φ => MulAction.mem_stabilizer_iff.2 <| by
    show E (rimAction z rim Φ (E.symm (Surface.surfaceRelator g))) = _
    rw [← hrel, E.symm_apply_apply, rimAction_circleClass]

/-- The reading at a word. -/
theorem reading_apply (Φ : rimFixing z rim) (a : FundamentalGroup ↥({z}ᶜ : Set S) (rim 1)) :
    (reading E hrel Φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) (E a) =
      E (mapOfEq ⟨punctured Φ, (punctured Φ).continuous⟩ (punctured_rim Φ 1) a) := by
  show E (rimAction z rim Φ (E.symm (E a))) = _
  rw [E.symm_apply_apply]
  rfl

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
