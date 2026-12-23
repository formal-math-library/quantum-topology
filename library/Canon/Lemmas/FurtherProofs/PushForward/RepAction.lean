/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.PeriodicityRestrict
import Canon.Lemmas.KTheory.FHT.PointWeights
import Canon.Lemmas.KTheory.UnitalRestriction
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits

/-!
# The representation ring acts on twisted classes

Restriction along a homomorphism and exterior products are linear over the representation ring.

## Main definitions

* `KTheory.repRestrict`: the restriction of classes of representations.

## Main results

* `KTheory.CompactOperatorBundle.alongK0_repAct`: restriction is linear.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.repAct_repAct`: so are exterior products.
-/

noncomputable section

namespace KTheory

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]

/-- The restriction of classes of representations along a homomorphism. -/
def repRestrict {φ : K →* G} (hφ : Continuous φ) :
    equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)) :=
  restrictMap (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) hφ

/-- Changes of the algebra and the group are linear over the representation ring. -/
theorem restrictMap_repAct {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
    {σ : G →* (R →ₐ[ℂ] R)} {σ' : K →* (S →ₐ[ℂ] S)} {φ : K →* G} (hφ : Continuous φ) {f : R →ₐ[ℂ] S}
    (hf : ∀ k r, f (σ (φ k) r) = σ' k (f r)) (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (z : equivariantK0 σ) :
    restrictMap hf hφ (repAct r z) = repAct (repRestrict hφ r) (restrictMap hf hφ z) :=
  restrictMap_k0Product hφ hf _ hf (fun a => f.commutes a) (fun _ => rfl) r z

/-- The action on the first factor of a product. -/
theorem repAct_k0Product_left {A B R : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
    [Semiring R] [Algebra ℂ R] {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)}
    {σR : G →* (R →ₐ[ℂ] R)} {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} (h : IsCommutingPair σA σB σR f g)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (a : equivariantK0 σA) (b : equivariantK0 σB) :
    k0Product h (repAct r a) b = repAct r (k0Product h a b) :=
  k0Product_assoc (isCommutingPair_numbers σA) h h (isCommutingPair_numbers σR)
    (fun x => f.commutes x) (fun _ => rfl) (fun _ => rfl) r a b

/-- Products of commuting maps are linear over the representation ring. -/
theorem CommutingMaps.cross_repAct {R S D : Type*} [Semiring R] [Algebra ℂ R] [Semiring S]
    [Algebra ℂ S] [Semiring D] [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}
    {δ : G →* (D →ₐ[ℂ] D)} (i : CommutingMaps α β δ)
    (r s : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (x : equivariantK0 α) (y : equivariantK0 β) :
    equivariantK0.cross i (repAct r x) (repAct s y) =
      repAct (repAct r s) (equivariantK0.cross i x y) := by
  rw [i.cross_eq_k0Product, i.cross_eq_k0Product, repAct_k0Product_left, ← repAct_repAct]
  exact congrArg _ (k0Product_scalars_left i.isCommutingPair (isCommutingPair_numbers δ)
    (isCommutingPair_numbers β) s x y).symm

/-- The character of a restriction is the character at the image. -/
theorem character_repRestrict {φ : K →* G} (hφ : Continuous φ) (k : K)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character k (repRestrict hφ r) = equivariantK0.character (φ k) r :=
  equivariantK0.character_restrictMap hφ k r

/-- Characters are multiplicative. -/
theorem character_repAct (g : G) (r r' : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character g (repAct r r') =
      equivariantK0.character g r * equivariantK0.character g r' :=
  FurtherProofs.CoherentStates.character_k0Product _ g r r'

namespace CompactOperatorBundle

/-- **Restriction along a homomorphism** is linear over the representation ring. -/
theorem alongK0_repAct {X H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (φ : K →ₜ* G)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 τ.action) :
    τ.alongK0 φ (repAct r z) = repAct (repRestrict (map_continuous φ) r) (τ.alongK0 φ z) := by
  have h : ∀ y, τ.alongK0 φ y = restrictMap (τ.alongUnit_action φ) (map_continuous φ) y :=
    DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := τ.alongK0 φ)
      (ψ := restrictMap (τ.alongUnit_action φ) (map_continuous φ)) fun Q => rfl)
  rw [h, h]
  exact restrictMap_repAct _ _ r z

variable {X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- **Exterior products** are linear over the representation ring in both factors. -/
theorem Pairing.IsProduct.repAct_repAct {μ : Pairing τ₁ τ₂ τ f} {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action} (h : μ.IsProduct x y z)
    (r s : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    μ.IsProduct (KTheory.repAct r x) (KTheory.repAct s y)
      (KTheory.repAct (KTheory.repAct r s) z) := by
  refine ⟨h.isHomeomorph, ?_, ?_, ?_, (map_repAct μ.targetMap μ.targetMap_action _ z).trans
    ((congrArg _ h.map_eq_cross).trans (μ.commutingMaps.cross_repAct r s x y).symm)⟩
  · exact (map_repAct _ _ r x).trans ((congrArg _ h.augmentation_left).trans (map_zero _))
  · exact (map_repAct _ _ s y).trans ((congrArg _ h.augmentation_right).trans (map_zero _))
  · exact (map_repAct _ _ _ z).trans ((congrArg _ h.augmentation_product).trans (map_zero _))

end CompactOperatorBundle

end KTheory
