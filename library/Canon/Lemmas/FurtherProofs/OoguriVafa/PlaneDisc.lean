/-
The unit disc in the plane as a bare map.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscCycle
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscMaps
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereGenerator

/-!
# The unit disc in the plane

## Main results

* `FurtherProofs.OoguriVafa.planeDisc`: the unit disc, with boundary away from zero.
* `FurtherProofs.OoguriVafa.hasClass_planeDisc_iff`: its class.
* `FurtherProofs.OoguriVafa.exists_apply_discClass_eq`: homomorphisms with any value on this
  class.
-/

open AlgebraicTopology Canon.Models.CayleyDisc JHolomorphic Metric Set SkeinCount

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The unit disc in the plane, with boundary away from zero, as a bare map. -/
def planeDisc : BareMap ({0}ᶜ : Set ℂ) where
  carrier := Surface
  toFun := val
  continuous_toFun := continuous_val
  mapsTo_boundary p hp h := one_ne_zero
    (((mem_boundary_iff p).1 hp).symm.trans (norm_eq_zero.2 (mem_singleton_iff.1 h)))
  isBare p := (DiscMaps.exists_val_ne (val p)).imp fun _ hq =>
    ⟨PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _, hq⟩

/-- The unit disc has no closed components. -/
theorem planeDisc_mem_reduced : planeDisc ∈ BareMap.reduced _ := fun p =>
  ⟨pole true, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
    (mem_boundary_iff _).2 (by rw [val_pole, norm_centre])⟩

/-- The class of the unit disc. -/
theorem hasClass_planeDisc_iff {A : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2} :
    HasClass {0}ᶜ planeDisc.toFun A ↔ A = discClass {0}ᶜ fun z => z := by
  obtain ⟨B, hB, hu⟩ := existsUnique_hasClass planeDisc.continuous_toFun planeDisc.mapsTo_boundary
  obtain ⟨_, _, z, hz, rfl⟩ := hasClass_iff.1 hB
  have h := relChainClass_push_disc (L := ({0}ᶜ : Set ℂ)) (u := fun z => z) continuous_val
    (fun _ hz => ne_of_mem_sphere hz one_ne_zero) hz
  exact ⟨fun hA => (hu A hA).trans h, fun hA => (hA.trans h.symm) ▸ hB⟩

/-- There are homomorphisms with any value on the class of the unit disc. -/
theorem exists_apply_discClass_eq {G : Type*} [AddCommGroup G] (g : G) :
    ∃ d : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2 →+ G,
      d (discClass {0}ᶜ fun z => z) = g := by
  let f := AddEquiv.ofBijective ((zmultiplesHom _) (discClass ({0}ᶜ : Set ℂ) fun z => z))
    bijective_zsmul_discClass
  refine ⟨(zmultiplesHom G g).comp f.symm.toAddMonoidHom, ?_⟩
  have h : f.symm (discClass {0}ᶜ fun z => z) = 1 := (AddEquiv.symm_apply_eq f).2 (one_zsmul _).symm
  exact (congrArg (zmultiplesHom G g) h).trans (one_zsmul g)

end FurtherProofs.OoguriVafa
