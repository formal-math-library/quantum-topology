/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou, Jack McKoen
-/
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting

/-!
# Left anodyne maps and internal homs of left fibrations

The class of maps lifting against all left fibrations is stable under pushout-products with
monomorphisms. Hence the map induced on internal homs by a monomorphism and a left fibration is a
left fibration, and it is a trivial fibration if the monomorphism is left anodyne.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits MorphismProperty

namespace SSet

/-- Left anodyne maps: the maps with the left lifting property against left fibrations. -/
abbrev leftAnodyne : MorphismProperty SSet.{u} := leftFibrations.{u}.llp

/-- Left horn inclusions are left anodyne. -/
lemma leftHornInclusions_le_leftAnodyne : leftHornInclusions.{u} ≤ leftAnodyne :=
  le_llp_rlp _

/-- The prism on a left horn relative to its boundary is left anodyne. -/
lemma leftAnodyne_unionProd_horn {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    leftAnodyne.{u} (Subcomplex.unionProd.{u} Λ[m + 1, k.castSucc] ∂Δ[n]).ι :=
  llp_leftFibrations_of_pairing (prodStdSimplex.pairingCore k n).pairing
    (prodStdSimplex.indexNeLast_pairingCore k n)

section

variable {X₁ X₂ Y₁ Y₂ E B : SSet.{u}} {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂} {p : E ⟶ B}

/-- The map on internal homs induced by a monomorphism and a left fibration is a left
fibration. -/
theorem leftFibrations_pullbackObjObjπ [Mono i] (hp : leftFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) : leftFibrations sq₁₃.π := by
  intro _ _ _ ⟨k, hk⟩
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hk)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    Λ[_, k.castSucc].ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  suffices leftAnodyne sq₁₂.ι from this _ hp
  intro E B p hp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[_, k.castSucc].ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact leftAnodyne_unionProd_horn k n _ hp

/-- The pushout-product of a monomorphism with a left anodyne map is left anodyne. -/
theorem leftAnodyne_pushoutObjObjι [Mono i]
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i j) (hj : leftAnodyne j) :
    leftAnodyne sq₁₂.ι := by
  intro E B p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃]
  exact hj _ (leftFibrations_pullbackObjObjπ hp sq₁₃)

/-- The pushout-product of a left anodyne map with a monomorphism is left anodyne. -/
theorem leftAnodyne_pushoutObjObjι' [Mono j]
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i j) (hi : leftAnodyne i) :
    leftAnodyne sq₁₂.ι :=
  (leftAnodyne.arrow_mk_iso_iff
    (show Arrow.mk sq₁₂.flipTensor.ι ≅ Arrow.mk sq₁₂.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))).1
    (leftAnodyne_pushoutObjObjι sq₁₂.flipTensor hi)

/-- The map on internal homs induced by a left anodyne map and a left fibration lifts against
every monomorphism. -/
theorem rlp_monomorphisms_pullbackObjObjπ (hi : leftAnodyne i) (hp : leftFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp sq₁₃.π := by
  intro A B' j hj
  have : Mono j := hj
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  exact leftAnodyne_pushoutObjObjι' sq₁₂ hi _ hp

end

end SSet
