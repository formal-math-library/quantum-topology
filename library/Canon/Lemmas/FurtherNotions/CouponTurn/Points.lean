import Canon.Lemmas.FurtherNotions.CouponTurn.Parameters

/-!
# The points and the colours of coupons without their parameters

The points of the coupons of a figure, and their colours, do not depend on the parameters of the
coupons.
-/

open Set RibbonGraphB

namespace FurtherNotions.CouponTurn

variable {P X Y : Type*} (T : Set P × Set ((unitSquare → X) × Y))

/-- The points of the coupons do not depend on their parameters. -/
theorem iUnion_range_forgetParameters :
    ⋃ w ∈ (forgetParameters T).2, range w.1 = ⋃ w ∈ T.2, range w.1 := by
  refine Subset.antisymm (iUnion₂_subset ?_) (biUnion_mono (fun w hw => ⟨_, keepsBases_refl, hw⟩)
    fun _ _ => Subset.rfl)
  rintro w ⟨ρ, -, hw⟩
  rw [← ρ.surjective.range_comp w.1]
  exact subset_biUnion_of_mem (u := fun w : (unitSquare → X) × Y => range w.1) hw

/-- The colours of the coupons do not depend on their parameters. -/
theorem image_snd_forgetParameters : Prod.snd '' (forgetParameters T).2 = Prod.snd '' T.2 := by
  refine Subset.antisymm ?_ (image_mono fun w hw => ⟨_, keepsBases_refl, hw⟩)
  rintro _ ⟨w, ⟨ρ, -, hw⟩, rfl⟩
  exact ⟨_, hw, rfl⟩

end FurtherNotions.CouponTurn
