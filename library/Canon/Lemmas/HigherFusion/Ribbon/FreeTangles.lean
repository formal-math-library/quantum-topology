import Canon.HigherFusion.Ribbon.FreeRibbon
import Canon.Lemmas.HigherFusion.Ribbon.MonoidalIso
import Canon.Lemmas.Tangle.Ribbon.UpStrand

/-!
# The category of framed tangles is free on either strand

The universal property of the category of framed tangles, stated at functors with equal values at
a strand, is moved to functors with isomorphic values there.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace HigherFusion

/-- The category of framed tangles is the free ribbon category on the strand directed upwards. -/
theorem isFreeRibbonOn_strand_false :
    IsFreeRibbonOn.{v, u} TangleB.FT.twist (TangleB.FT.of [false]) := by
  refine ⟨TangleB.FT.isRibbon_twist, fun E _ _ _ _ θE hθE => ⟨fun X => ?_, ?_⟩⟩
  · obtain ⟨F, hF, h, hX⟩ := TangleB.FT.exists_isRibbonFunctor_up θE hθE X
    exact ⟨F, hF, h, ⟨eqToIso hX⟩⟩
  · intro F G _ _ hF hG e
    obtain ⟨G', _, j, h, hj, hjP, hG'⟩ :=
      exists_braided_iso_with_value G hG.2.2 (TangleB.FT.of [false]) e.symm
    refine existsUnique_iso_of_iso j e ?_
    rw [hjP]
    simpa using
      TangleB.FT.existsUnique_monoidal_iso_up θE F G' rfl h hF.2.2 hG'

/-- The category of framed tangles is the free ribbon category on the strand directed
downwards. -/
theorem isFreeRibbonOn_strand_true :
    IsFreeRibbonOn.{v, u} TangleB.FT.twist (TangleB.FT.of [true]) := by
  refine ⟨TangleB.FT.isRibbon_twist, fun E _ _ _ _ θE hθE => ⟨fun X => ?_, ?_⟩⟩
  · obtain ⟨F, hF, h, hX⟩ := TangleB.FT.exists_isRibbonFunctor θE hθE X
    exact ⟨F, hF, h, ⟨eqToIso hX⟩⟩
  · intro F G _ _ hF hG e
    obtain ⟨G', _, j, h, hj, hjP, hG'⟩ :=
      exists_braided_iso_with_value G hG.2.2 (TangleB.FT.of [true]) e.symm
    refine existsUnique_iso_of_iso j e ?_
    rw [hjP]
    simpa using
      TangleB.FT.existsUnique_monoidal_iso θE hθE F G' rfl h hF.2.2 hG'

end HigherFusion
