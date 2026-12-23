/-
Images of half-braidings along equivalent monoidal homomorphisms.
-/
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.Bicategory.TransformedEnds
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PastedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SquaresAlong

/-!
# Images of half-braided objects along equivalent homomorphisms

The images of a half-braided object along two monoidal homomorphisms that are equivalent with their
tensor products are the same.

## Main definition

* `FurtherProofs.EmergentFermions.SquaresAlong`: the squares of a half-braiding along two
  homomorphisms correspond to one another.

## Main results

* `FurtherProofs.EmergentFermions.exists_squaresAlong`: the squares along the second homomorphism.
* `FurtherProofs.EmergentFermions.BraidingCells.IsImage.of_areTensorEquivalent`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H H' : MonoidalHomomorphismData U U'} {θ : MonoidalTransformationData H H'} {P : M'} {X : M}
  {e : P ⟶ H.obj X} {e' : P ⟶ H'.obj X} {hA : BraidFamily S X} {hD : BraidFamily S' P}

variable (θ) in
/-- The squares of a half-braiding along two homomorphisms correspond to one another along a
transformation. -/
def SquaresAlong (c₀ : e ≫ θ.app X ≅ e') (sq : BraidSquares H e hA hD)
    (sq' : BraidSquares H' e' hA hD) : Prop :=
  ∀ ⦃z : M'⦄ ⦃x : M⦄ ⦃i : z ⟶ H.obj x⦄ ⦃i' : z ⟶ H'.obj x⦄ (c : i ≫ θ.app x ≅ i'),
    Bicategory.IsEquivalence i →
      SquareComm (pasteNat (sq i) (θ.naturality (hA x))) (sq' i') (θ.tensorEndIso c₀ c).hom
        (θ.tensorEndIso c c₀).hom

/-- **The squares along an equivalent homomorphism.** -/
theorem exists_squaresAlong (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) (hω : θ.AssocCube)
    {sq : BraidSquares H e hA hD} {nA : FamilySquares S hA} {nD : FamilySquares S' hD}
    (hn : SquaresNatural sq nA nD) {RA : ∀ x y, MonoidalityCell S hA x y}
    {RD : ∀ z w, MonoidalityCell S' hD z w} (hm : SquaresMonoidal sq RA RD) :
    ∃ sq' : BraidSquares H' (e ≫ θ.app X) hA hD, SquaresAlong θ (Iso.refl _) sq sq' ∧
      SquaresNatural sq' nA nD ∧ SquaresMonoidal sq' RA RD := by
  choose r η ε using hθ
  let k {w : M'} {x : M} (i : w ⟶ H'.obj x) : w ⟶ H.obj x := i ≫ r x
  let c {w : M'} {x : M} (i : w ⟶ H'.obj x) : k i ≫ θ.app x ≅ i :=
    α_ _ _ _ ≪≫ whiskerLeftIso i (ε x).some ≪≫ ρ_ i
  have hk {w : M'} {x : M} {i : w ⟶ H'.obj x} (hi : Bicategory.IsEquivalence i) :
      Bicategory.IsEquivalence (k i) :=
    hi.comp ⟨θ.app x, ⟨(ε x).some.symm⟩, ⟨(η x).some.symm⟩⟩
  let c₀ : e ≫ θ.app X ≅ e ≫ θ.app X := Iso.refl _
  let sq' : BraidSquares H' (e ≫ θ.app X) hA hD := fun w x i =>
    conjSquare (pasteNat (sq (k i)) (θ.naturality (hA x))) (θ.tensorEndIso c₀ (c i))
      (θ.tensorEndIso (c i) c₀)
  have hsq {w : M'} {x : M} (i : w ⟶ H'.obj x) :
      SquareComm (pasteNat (sq (k i)) (θ.naturality (hA x))) (sq' i)
        (θ.tensorEndIso c₀ (c i)).hom (θ.tensorEndIso (c i) c₀).hom :=
    conjSquare_squareComm _ _ _
  have hs : SquaresAlong θ c₀ sq sq' := fun w x i i' d hi => by
    have hθ : Bicategory.IsEquivalence (θ.app x) := ⟨r x, η x, ε x⟩
    obtain ⟨t, ht⟩ := (whiskerRightIsoEquiv (η x).some (ε x).some i (k i')).surjective
      (d ≪≫ (c i').symm)
    have ht : whiskerRightIso t (θ.app x) ≪≫ c i' = d :=
      (congrArg (· ≪≫ c i') ht).trans (by simp)
    have h₀ : whiskerRightIso (Iso.refl e) (θ.app X) ≪≫ c₀ = c₀ := by ext; simp
    have h₁ := ((hn.squareComm hi t).whiskerRight (θ.naturality (hA x))).comp (hsq i')
    rwa [θ.tensorEndIso_congr, θ.tensorEndIso_congr, ht, h₀] at h₁
  refine ⟨sq', hs, ?_, ?_⟩
  · intro w w' x x' i i' hi u g n'
    obtain ⟨n, h⟩ := exists_pasteNat_right (x := k i) (x' := k i') ⟨r x', η x', ε x'⟩
      (θ.naturality g) (conjSquare n' (c i).symm (c i').symm)
    have h : SquareComm (pasteNat n (θ.naturality g)) n' (c i).hom (c i').hom :=
      h ▸ SquareComm.inv _ _ (conjSquare_squareComm n' (c i).symm (c i').symm)
    exact θ.overCell_map
      (θ.compOver_squareComm (θ.tensorSquare_squareComm (θ.idOver_squareComm c₀) h) (hsq i'))
      (θ.compOver_squareComm (hsq i) (θ.tensorSquare_squareComm h (θ.idOver_squareComm c₀)))
      (hn (k i) (k i') (hk hi) n)
  · intro w w' x y i j hi hj
    have h := hs (θ.tensorEndIso (c i) (c j)) (isEquivalence_tensorEnd (hk hi) (hk hj))
    exact θ.overCell_map
      (θ.compOver_squareComm (θ.ωSquareAt_squareComm hω c₀ (c i) (c j))
        (θ.compOver_squareComm h (θ.ωSquareAt_squareComm hω (c i) (c j) c₀)))
      (θ.compOver_squareComm (θ.tensorSquare_squareComm (hsq i) (θ.idOver_squareComm (c j)))
        (θ.compOver_squareComm (θ.ωSquareAt_squareComm hω (c i) c₀ (c j))
          (θ.tensorSquare_squareComm (θ.idOver_squareComm (c i)) (hsq j))))
      (hm (k i) (k j) (hk hi) (hk hj))

/-- **Images along equivalent homomorphisms.** -/
theorem BraidingCells.IsImage.of_areTensorEquivalent {a : M} {z : M'} {X : BraidingCells S a}
    {Z : BraidingCells S' z} (h : X.IsImage H Z) (hH : AreTensorEquivalent H H') :
    X.IsImage H' Z := by
  obtain ⟨e, sq, he, hn, hm⟩ := h
  obtain ⟨θ, hθ, hω⟩ := hH
  obtain ⟨sq', -, hn', hm'⟩ := exists_squaresAlong hθ (θ.mbta1_iff_assocCube.1 hω) hn hm
  exact ⟨_, sq', he.comp (hθ a), hn', hm'⟩

end FurtherProofs.EmergentFermions
