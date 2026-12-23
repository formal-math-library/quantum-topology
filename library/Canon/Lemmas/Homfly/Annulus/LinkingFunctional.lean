/-
Values in the plane of closed braids with circles linked around them.
-/
import Canon.Lemmas.Homfly.Annulus.LinkingMap
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.TuraevGeneric

/-!
# The functionals of parallel circles linked around the skein of the annulus

Evaluating in the plane the link of an element of the skein of the annulus with `j` circles linked
around it, and mapping the result to a field, gives linear functionals with the values
`Homfly.skeinTrace` of the linking braids.

## Main results

* `Homfly.Annulus.exists_linkingFunctional`: the functionals.
-/

noncomputable section

namespace Homfly.Annulus

open Set
open Braid (BraidGroup)

variable {R : Type*} [CommRing R] {x v s : Rˣ} {z : R} (hz : IsUnit z)
  {K : Type*} [Field K] (φ : R →+* K) {x' v' s' : Kˣ} (hx : φ (x : R) = (x' : K))
  (hv : φ (v : R) = (v' : K)) (hzz : φ z = (s' : K) - (s' : K)⁻¹) (hv2 : (v' : K) ^ 2 ≠ 1)
  (V : ClosedSkein univ x v z →ₗ[R] R)
  (hV : ∀ L, V (ClosedSkein.mk x v z L) = planeInvariant x v hz L)

include hzz hv2 hx hv hV in
/-- The value in the plane of a closed braid, in the field. -/
theorem map_value_braidClass {n : ℕ} (β : BraidGroup n) :
    φ (V (ClosedSkein.proj univ x v z (Finsupp.single
      (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp) β) 1))) =
      skeinTrace x' v' s' n (SkeinAlgebra.ofBraid _ _ β) := by
  obtain ⟨L, hL⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp) β)
  have hz' : IsUnit ((s' : K) - (s' : K)⁻¹) := hzz ▸ hz.map φ
  rw [← hL, show ClosedSkein.proj univ x v z (Finsupp.single (Quot.mk _ L) 1) =
      ClosedSkein.mk x v z L from rfl, hV, map_planeInvariant x v hz φ hz' hx hv hzz]
  exact planeInvariant_of_mk_eq_braidClass x' v' s' hz' hv2 _ β hL

include hzz hv2 hx hv hV in
/-- **The functionals with the values of the linking braids.** -/
theorem exists_linkingFunctional :
    ∃ g : ℕ → ClosedSkein region x v z →ₛₗ[φ] K,
      (∀ j, g j (ClosedSkein.mk x v z (ClosedLink.empty region)) = circleValue v' s' ^ j) ∧
      ∀ (m j : ℕ) (β : BraidGroup (m + 1)), g j (braidClosure x v z β) =
        skeinTrace x' v' s' (m + j + 1) (SkeinAlgebra.ofBraid _ _
          (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
            linkingBraid m j)) := by
  choose G hG0 hG using exists_linkingMap x v z
  let φ' : R →ₛₗ[φ] K := { φ.toAddMonoidHom with map_smul' := fun r a => map_mul φ r a }
  refine ⟨fun j => φ'.comp (V ∘ₗ G j), fun j => ?_, fun m j β => ?_⟩
  · show φ (V (G j _)) = _
    rw [hG0, map_value_braidClass hz φ hx hv hzz hv2 V hV, map_one, skeinTrace_apply, map_one,
      HeckeAlgebraB.Induced.family_one, mul_one]
  · show φ (V (G j _)) = _
    rw [hG, map_value_braidClass hz φ hx hv hzz hv2 V hV]

end Homfly.Annulus
