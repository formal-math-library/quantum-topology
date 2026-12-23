import Canon.Lemmas.HigherCat.HoPullbackSegal

/-!
# Homotopy fibre products of homotopy pullback squares

A levelwise homotopy fibre product of homotopy pullback squares of Kan complexes is a homotopy
pullback square.

## Main results

* `HigherCat.IsHomotopyPullback.hoPullback_map`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- **Homotopy fibre products of homotopy pullback squares.** For maps `f`, `g` of a square on the
`X`-s and of a square on the `Y`-s into a square on the `Z`-s, all three of which are homotopy
pullback squares of Kan complexes, the square of their homotopy fibre products is one. -/
theorem IsHomotopyPullback.hoPullback_map
    {X X₁ X₂ X₀ Y Y₁ Y₂ Y₀ Z Z₁ Z₂ Z₀ : SSet.{u}}
    {pX : X ⟶ X₁} {qX : X ⟶ X₂} {iX : X₁ ⟶ X₀} {jX : X₂ ⟶ X₀}
    {pY : Y ⟶ Y₁} {qY : Y ⟶ Y₂} {iY : Y₁ ⟶ Y₀} {jY : Y₂ ⟶ Y₀}
    {pZ : Z ⟶ Z₁} {qZ : Z ⟶ Z₂} {iZ : Z₁ ⟶ Z₀} {jZ : Z₂ ⟶ Z₀}
    (sX : IsHomotopyPullback pX qX iX jX) (sY : IsHomotopyPullback pY qY iY jY)
    (sZ : IsHomotopyPullback pZ qZ iZ jZ)
    {f : X ⟶ Z} {f₁ : X₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {f₀ : X₀ ⟶ Z₀}
    {g : Y ⟶ Z} {g₁ : Y₁ ⟶ Z₁} {g₂ : Y₂ ⟶ Z₂} {g₀ : Y₀ ⟶ Z₀}
    (hfp : f ≫ pZ = pX ≫ f₁) (hfq : f ≫ qZ = qX ≫ f₂) (hfi : f₁ ≫ iZ = iX ≫ f₀)
    (hfj : f₂ ≫ jZ = jX ≫ f₀) (hgp : g ≫ pZ = pY ≫ g₁) (hgq : g ≫ qZ = qY ≫ g₂)
    (hgi : g₁ ≫ iZ = iY ≫ g₀) (hgj : g₂ ≫ jZ = jY ≫ g₀)
    [SSet.KanComplex X] [SSet.KanComplex X₁] [SSet.KanComplex X₂] [SSet.KanComplex X₀]
    [SSet.KanComplex Y] [SSet.KanComplex Y₁] [SSet.KanComplex Y₂] [SSet.KanComplex Y₀]
    [SSet.KanComplex Z] [SSet.KanComplex Z₁] [SSet.KanComplex Z₂] [SSet.KanComplex Z₀] :
    IsHomotopyPullback (hoPullback.map pX pY pZ hfp hgp) (hoPullback.map qX qY qZ hfq hgq)
      (hoPullback.map iX iY iZ hfi hgi) (hoPullback.map jX jY jZ hfj hgj) := by
  have w : hoPullback.map pX pY pZ hfp hgp ≫ hoPullback.map iX iY iZ hfi hgi =
      hoPullback.map qX qY qZ hfq hgq ≫ hoPullback.map jX jY jZ hfj hgj := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [sX.w]
    · simp [sY.w]
    · simp [← Functor.map_comp, sZ.w]
  have h₁ : f ≫ hoPullback.lift sZ.w =
      hoPullback.lift sX.w ≫ hoPullback.map f₁ f₂ f₀ hfi.symm hfj.symm := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ hfp hfq
  have h₂ : g ≫ hoPullback.lift sZ.w =
      hoPullback.lift sY.w ≫ hoPullback.map g₁ g₂ g₀ hgi.symm hgj.symm := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ hgp hgq
  have e := hoPullback.lift_interchange (hp₁ := hfp) (hq₁ := hgp) (hp₂ := hfq) (hq₂ := hgq)
    hfi hgi hfj hgj hfi.symm hfj.symm hgi.symm hgj.symm (wX := sX.w) (wY := sY.w) (wZ := sZ.w)
    w h₁ h₂
  have := kanComplex_hoPullback iX jX
  have := kanComplex_hoPullback iY jY
  have := kanComplex_hoPullback iZ jZ
  have := kanComplex_hoPullback f₁ g₁
  have := kanComplex_hoPullback f₂ g₂
  have := kanComplex_hoPullback f₀ g₀
  refine .of_isWeakEquivalence_lift w ?_
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence sX.isWeakEquivalence_lift
    sY.isWeakEquivalence_lift sZ.isWeakEquivalence_lift h₁ h₂
  rw [← e] at hM
  exact IsWeakEquivalence.of_comp_right
    (@isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_interchange _ _ _ _ _ _ _ _)) hM

end HigherCat
