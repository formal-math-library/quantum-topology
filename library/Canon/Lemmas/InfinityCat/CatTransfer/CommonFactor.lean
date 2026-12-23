import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# A common factor of two equivalences over a base

Two equivalences over a base into the same coCartesian fibration differ by an equivalence over it,
and identifications of composites with them descend to it.

## Main results

* `InfinityCat.CatTransfer.exists_equivalence_factor`;
* `InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_of_factor`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.CatTransfer

variable {X Y Z V M N S : SSet.{u}} {pX : X ⟶ S} {pY : Y ⟶ S} {pZ : Z ⟶ S}

/-- Two equivalences over the base into one fibration differ by an equivalence over it. -/
theorem exists_equivalence_factor [Quasicategory S]
    (hY : IsCoCartesianFibration pY) (hZ : IsCoCartesianFibration pZ) {R : X ⟶ Z} {G : Y ⟶ Z}
    (hR : IsEquivalence R) (hRp : R ≫ pZ = pX)
    (hRc : ∀ a, IsCoCartesianEdge pX a → IsCoCartesianEdge pZ (R.app _ a))
    (hG : IsEquivalence G) (hGp : G ≫ pZ = pY) :
    ∃ F : X ⟶ Y, F ≫ pY = pX ∧ (∀ a, IsCoCartesianEdge pX a → IsCoCartesianEdge pY (F.app _ a)) ∧
      IsEquivalence F ∧ AreNaturallyEquivalentOver pZ (F ≫ G) R := by
  have := hZ.1
  obtain ⟨F, hF, hFc, hFG⟩ := exists_factor hY hZ (hG.isEquivalenceOver hY hZ hGp) R hRp hRc
  refine ⟨F, hF, hFc, IsEquivalence.of_comp_right hG (hR.of_areNaturallyEquivalent ?_), hFG⟩
  exact (areNaturallyEquivalentOver_symm hZ hFG).areNaturallyEquivalent

/-- A composite identified in the common target is identified in the factor. -/
theorem areNaturallyEquivalentOver_of_factor [Quasicategory S] (hY : IsCoCartesianFibration pY)
    (hZ : IsCoCartesianFibration pZ) {R : X ⟶ Z} {G : Y ⟶ Z} {F : X ⟶ Y}
    (hG : IsEquivalence G) (hGp : G ≫ pZ = pY)
    (hFG : AreNaturallyEquivalentOver pZ (F ≫ G) R) {a : V ⟶ X} {b : V ⟶ Y}
    (h : AreNaturallyEquivalentOver pZ (a ≫ R) (b ≫ G)) :
    AreNaturallyEquivalentOver pY (a ≫ F) b := by
  refine areNaturallyEquivalentOver_of_comp hY hZ (hG.isEquivalenceOver hY hZ hGp) ?_
  have h₁ := areNaturallyEquivalentOver_comp_left a hFG
  rw [← Category.assoc] at h₁
  exact areNaturallyEquivalentOver_trans hZ h₁ h

variable {pM : M ⟶ S} {pN : N ⟶ S} {pV : V ⟶ S}

/-- A functor out of the factor that agrees after an equivalence with a functor out of the common
target is identified on the first equivalence's source. -/
theorem areNaturallyEquivalentOver_comp_of_factor [Quasicategory S]
    (hV : IsCoCartesianFibration pV) (hM : IsCoCartesianFibration pM)
    (hN : IsCoCartesianFibration pN) {R : X ⟶ Z} {G : Y ⟶ Z} {F : X ⟶ Y}
    (hFG : AreNaturallyEquivalentOver pZ (F ≫ G) R) {v : Z ⟶ M} (hv : v ≫ pM = pZ)
    {B : V ⟶ M} (hB : IsEquivalence B) (hBp : B ≫ pM = pV) {J : V ⟶ N} (hJp : J ≫ pN = pV)
    {a : X ⟶ V} {K : Y ⟶ V} {Φ : Y ⟶ N}
    (hK : AreNaturallyEquivalentOver pN (K ≫ J) Φ)
    (hGv : AreNaturallyEquivalentOver pM (G ≫ v) (K ≫ B))
    (hRv : AreNaturallyEquivalentOver pM (R ≫ v) (a ≫ B)) :
    AreNaturallyEquivalentOver pN (F ≫ Φ) (a ≫ J) := by
  have := hM.1
  have := hN.1
  have h₁ : AreNaturallyEquivalentOver pM ((F ≫ K) ≫ B) (a ≫ B) := by
    have e₁ := areNaturallyEquivalentOver_comp_left F hGv
    have e₂ := areNaturallyEquivalentOver_comp_right v hv hFG
    rw [Category.assoc] at e₂
    rw [Category.assoc]
    exact areNaturallyEquivalentOver_trans hM (areNaturallyEquivalentOver_symm hM e₁)
      (areNaturallyEquivalentOver_trans hM e₂ hRv)
  have h₂ := areNaturallyEquivalentOver_comp_right J hJp
    (areNaturallyEquivalentOver_of_comp hV hM (hB.isEquivalenceOver hV hM hBp) h₁)
  rw [Category.assoc] at h₂
  exact areNaturallyEquivalentOver_trans hN
    (areNaturallyEquivalentOver_symm hN (areNaturallyEquivalentOver_comp_left F hK)) h₂

end InfinityCat.CatTransfer
