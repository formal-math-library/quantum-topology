/-
The good pairings of the proofs and the official nondegenerate pairings.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Equivalence
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.Links2.Proofs.CobordismLow.PairingPath
import Canon.Lemmas.Links2.Proofs.CobordismLow.PairingSpace

/-!
# The good pairings are the nondegenerate ones

The proofs use pairings in a symmetric monoidal complete Segal space `C` that are coherent maps out
of a diagram `dualBase`, and call such a pairing good when its first object is dualizable and its
arrow is universal.  The official pairings of `C` are the points of a homotopy pullback, and the
nondegenerate ones span a part of it.  Both map to the official pairings of an injectively fibrant
replacement `model C`.  These maps are weak equivalences, also between the spaces of good and of
nondegenerate pairings.

## Main definitions

* `Published2.Links.CobordismLow.toModelPairing C`: the official pairing in `model C` of a coherent
  map out of `dualBase`.

## Main results

* `Published2.Links.CobordismLow.isGoodPairing_iff`
* `Published2.Links.CobordismLow.goodPairings_equivalence`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne CobordismLow.DualLink CobordismLow.Local
open Published2.NondegeneratePairing

namespace Published2.Links.CobordismLow

section Components

universe u

variable {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] {P : Set (X _⦋0⦌)}
  {Q : Set (Y _⦋0⦌)}

/-- A weak equivalence of Kan complexes restricts to one between matching unions of components. -/
theorem exists_isWeakEquivalence_fullSubcomplex {f : X ⟶ Y} (hf : IsWeakEquivalence f)
    (hQ : ∀ y y', SSet.π₀.mk y = SSet.π₀.mk y' → y ∈ Q → y' ∈ Q)
    (hP : ∀ x, x ∈ P ↔ f.app _ x ∈ Q) :
    ∃ φ : (InfinityCat.fullSubcomplex X P : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex Y Q : SSet.{u}),
      φ ≫ (InfinityCat.fullSubcomplex Y Q).ι = (InfinityCat.fullSubcomplex X P).ι ≫ f ∧
        IsWeakEquivalence φ := by
  have hj := isComponentInclusion_fullSubcomplex Q hQ
  have hi := isComponentInclusion_fullSubcomplex P fun x y h hx => (hP y).2
    (hQ _ _ (by rw [← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk]) ((hP x).1 hx))
  obtain ⟨φ, hφ⟩ := hj.exists_lift ((InfinityCat.fullSubcomplex X P).ι ≫ f) fun x =>
    ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      ((hP _).1 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2))⟩, rfl⟩
  refine ⟨φ, hφ, hi.isWeakEquivalence hj hφ ?_ hf⟩
  rintro x ⟨⟨y, hy⟩, rfl : y = _⟩
  exact ⟨⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ((hP x).2 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy))⟩, rfl⟩

end Components

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The map from the pairings of the proofs in `C` to the official pairings in the injectively
fibrant replacement `model C`. -/
noncomputable def toModelPairing (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :
    coherentNat dualBase (Functor.uncurry.obj C) ⟶ pairingSpace (levelsOf (model C)) :=
  (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom ≫ toPairingSpace (model C)

/-- **Good pairings**: a pairing is good exactly when the official pairing in `model C` that it
gives is nondegenerate. -/
theorem isGoodPairing_iff (hC : IsSymmetricMonoidalComplete C)
    [MonoidalCategory (hoCat ((levelsOf (model C)).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((levelsOf (model C)).obj (1 : ℕ)))]
    (c : InducedComparisons (levelsOf (model C)))
    (Z : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌) :
    IsGoodPairing hC Z ↔ IsNondegenerate c ((toModelPairing C).app _ Z) := by
  rw [isNondegenerate_iff]
  let p := (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app _ Z
  refine and_congr ?_ ?_
  · obtain ⟨i⟩ := nonempty_iso_pairingPoints Z
    have e : (object (levelsOf (model C)) 0).app (op ⦋0⦌) ((toModelPairing C).app (op ⦋0⦌) Z) =
        objMap ((levelsOf (model C)).map (SegalGamma.segalMorphism 2 0)) (pairingPoints p) :=
      congrArg (objMap ((levelsOf (model C)).map (SegalGamma.segalMorphism 2 0)))
        (pairOf_toPairingSpace p)
    rw [e]
    exact (isDualizable_iff_map_modelUnit hC c).trans
      ((_root_.CobordismLow.nonempty_hasRightDual_congr i).trans
        (_root_.CobordismLow.nonempty_hasRightDual_iff_hasLeftDual _))
  · have h := pairingClass_toPairingSpace p
    refine Iff.trans ?_ (Iff.of_eq (congrArg (IsUniversalArrow (levelsOf (model C))) h)).symm
    exact (isUniversalArrow_eqToHom_iff _ _ _).symm

/-- The space of good pairings is the full simplicial subset on the good ones. -/
theorem goodPairings_eq (hC : IsSymmetricMonoidalComplete C) :
    goodPairings hC = InfinityCat.fullSubcomplex _ {Z | IsGoodPairing hC Z} := by
  ext Δ s
  refine ⟨fun h v => ?_, fun h i => h _⟩
  rw [SimplexCategory.eq_const_of_zero v]
  exact h _

/-- **The space of good pairings** in `C` is equivalent to the space of nondegenerate pairings in
`model C`, which is equivalent to the space of nondegenerate pairings in `C`. -/
theorem goodPairings_equivalence (hC : IsSymmetricMonoidalComplete C)
    [MonoidalCategory (hoCat (C.obj (1 : ℕ)))] [SymmetricCategory (hoCat (C.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat ((levelsOf (model C)).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((levelsOf (model C)).obj (1 : ℕ)))]
    (c : InducedComparisons C) (c' : InducedComparisons (levelsOf (model C))) :
    (∃ φ : (goodPairings hC : SSet.{0}) ⟶ (nondegeneratePairings c' : SSet.{0}),
      φ ≫ (nondegeneratePairings c').ι = (goodPairings hC).ι ≫ toModelPairing C ∧
        IsWeakEquivalence φ) ∧
    ∃ ψ : (nondegeneratePairings c : SSet.{0}) ⟶ (nondegeneratePairings c' : SSet.{0}),
      ψ ≫ (nondegeneratePairings c').ι = (nondegeneratePairings c).ι ≫ pairingMap (modelUnit C) ∧
        IsWeakEquivalence ψ := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hG := isInjectivelyFibrant_model hT
  have hK : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => hT.kan (m, K)
  have hK' : ∀ m K, SSet.KanComplex (((levelsOf (model C)).obj m).obj K) := fun m K =>
    hG.kanComplex_obj (m, K)
  have := Bridge.kanComplex_coherentNat dualBase hT.kan
  have := kanComplex_pairingSpace C
  have := kanComplex_pairingSpace (levelsOf (model C))
  have := isEquivalence_hoCat_map_modelUnit hC
  have hQ : ∀ v w : (pairingSpace (levelsOf (model C))) _⦋0⦌, SSet.π₀.mk v = SSet.π₀.mk w →
      v ∈ {v | IsNondegenerate c' v} → w ∈ {v | IsNondegenerate c' v} := fun v w h =>
    (isNondegenerate_iff_of_π₀_eq c' h).1
  constructor
  · rw [goodPairings_eq]
    refine exists_isWeakEquivalence_fullSubcomplex ?_ hQ (isGoodPairing_iff hC c')
    exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_toPairingSpace _ hG)
  · exact exists_isWeakEquivalence_fullSubcomplex
      (isWeakEquivalence_pairingMap _ (isWeakEquivalence_modelUnit C)) hQ
      fun v => (isNondegenerate_pairingMap_iff c c' (modelUnit C) v).symm

end Published2.Links.CobordismLow
