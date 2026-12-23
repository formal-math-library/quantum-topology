/-
Images of half-braidings along essentially surjective monoidal homomorphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# Images along essentially surjective homomorphisms

Let `H` be a monoidal homomorphism that is an equivalence on every category of 1-morphisms, and let
every object be equivalent to a value of `H`. Then natural and monoidal cells between two
half-braidings of the source lie over such cells between their images. The cells need
not satisfy the laws of half-braidings.

## Main results

* `FurtherProofs.EmergentFermions.exists_cellsOver_of_surjective`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (hH : ∀ z : D, ∃ (x : B) (i : z ⟶ H.obj x), Bicategory.IsEquivalence i)

include hH

/-- **Natural and monoidal cells under given ones**, if every object is equivalent to a value. -/
theorem exists_cellsOver_of_surjective {z z' : D} {a a' : B} {e : z ⟶ H.obj a} {e' : z' ⟶ H.obj a'}
    {X : BraidingCells S a} {X' : BraidingCells S a'} {Z : BraidingCells S' z}
    {Z' : BraidingCells S' z'} {sq : BraidSquares H e X.app Z.app}
    {sq' : BraidSquares H e' X'.app Z'.app} {f : z ⟶ z'} {p : a ⟶ a'}
    (he' : Bicategory.IsEquivalence e') (hn : SquaresNatural sq X.squares Z.squares)
    (hm : SquaresMonoidal sq X.monoidality Z.monoidality)
    (hn' : SquaresNatural sq' X'.squares Z'.squares)
    (hm' : SquaresMonoidal sq' X'.monoidality Z'.monoidality) (nf : f ≫ e' ≅ e ≫ H.map p)
    {γ : CellOver S X.app X'.app p} (hγ : CellNatural X.squares X'.squares γ)
    (hγ' : CellMonoidal X.monoidality X'.monoidality γ) :
    ∃ δ : CellOver S' Z.app Z'.app f, CellNatural Z.squares Z'.squares δ ∧
      CellMonoidal Z.monoidality Z'.monoidality δ ∧ CellsOver sq sq' nf γ δ := by
  choose x i hi using hH
  choose δ hδ using fun z => exists_cellAtOver sq sq' nf he' (hi z) (γ (x z))
  have h₁ {z w : D} {x y : B} {i : z ⟶ H.obj x} {j : w ⟶ H.obj y} (hi : Bicategory.IsEquivalence i)
      (hj : Bicategory.IsEquivalence j) {c : CellAt Z.app Z'.app f z} {d : CellAt Z.app Z'.app f w}
      (hc : CellAtOver sq sq' nf i c (γ x)) (hd : CellAtOver sq sq' nf j d (γ y)) (u : z ⟶ w) :
      CellsCommute Z.squares Z'.squares u c d := by
    obtain ⟨g, ⟨n⟩⟩ := H.toPseudofunctor.exists_over hi u j
    exact hc.cellsCommute he' hn hn' hi hj n hd (hγ g)
  have h₂ {z : D} {y : B} {j : z ⟶ H.obj y} (hj : Bicategory.IsEquivalence j) :
      CellAtOver sq sq' nf j (δ z) (γ y) := by
    obtain ⟨c, hc⟩ := exists_cellAtOver sq sq' nf he' hj (γ y)
    have h := (cancel_epi _).1 ((h₁ hj hj hc hc (𝟙 z)).symm.trans (h₁ (hi z) hj (hδ z) hc (𝟙 z)))
    have h' := (SymBicatGeneral.isEquivalence_tensorHom S' (.id z) (.id _)).whiskerRight_injective h
    exact Iso.ext h' ▸ hc
  exact ⟨δ, fun u => h₁ (hi _) (hi _) (hδ _) (hδ _) u, fun z w => (hδ z).cellsPaste he' hm hm'
    (hi z) (hi w) (hδ w) (h₂ (isEquivalence_tensorEnd (hi z) (hi w))) (hγ' (x z) (x w)),
    fun _ _ _ hj => h₂ hj⟩

end FurtherProofs.EmergentFermions
