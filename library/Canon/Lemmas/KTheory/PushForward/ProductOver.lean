/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct
import Canon.Lemmas.KTheory.PushForward.MoritaTube
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding

/-!
# Exterior products over a map

A pairing of twistings of `X₁` and `X₂` over a map `f` of `X₁ × X₂` gives exterior products for the
pull-back of the third twisting along `f`, in all degrees.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.productOver`: the exterior product.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isProduct_push_productOver`: the exterior product in other
  coordinates.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

section target

variable {G X₁ X₂ X X' H₁ H₂ H P₁ P₂ P P' : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁] [T2Space X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [T2Space X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] [T2Space X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : EquivariantMap G (X₁ × X₂) X} {f' : EquivariantMap G (X₁ × X₂) X'} {h : X → X'} {F : P → P'}

/-- A map of the target of a pairing takes products to products for a pairing with the corresponding
frames. -/
theorem CompactOperatorBundle.Pairing.IsProduct.pushTarget {μ : Pairing τ₁ τ₂ τ f}
    {ν : Pairing τ₁ τ₂ τ' f'} (hb : IsBundleMap τ τ' h F) (hh : IsOpenEmbedding h)
    (hl : ν.left = μ.left) (hr : ν.right = μ.right) (hF : ∀ p q, ν.frame p q = F (μ.frame p q))
    (hf' : IsHomeomorph f'.1) (hf : ∀ q, f'.1 q = h (f.1 q))
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (hz : μ.IsProduct x y z) : ν.IsProduct x y (hb.push hh z) := by
  have h₁ : IsBundleMap τ₁ τ₁ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMap τ₂ τ₂ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e := hz.push (μ' := ν) h₁ h₂ hb .id .id hh hl hr hF hf' hf
  rwa [h₁.push_eq_self _ (fun _ => rfl), h₂.push_eq_self _ (fun _ => rfl)] at e

end target

section product

variable {G X₁ X₂ : Type*} [Group G] [TopologicalSpace X₁] [MulAction G X₁]
  [TopologicalSpace X₂] [MulAction G X₂]

variable (G X₁ X₂) in
/-- The coordinates of `X₁ × X₂ × ℝ^(a + b)` in `(X₁ × ℝ^a) × (X₂ × ℝ^b)`. -/
def splitSuspended (a b : ℕ) :
    EquivariantMap G (Suspended G (X₁ × X₂) (a + b)) (Suspended G X₁ a × Suspended G X₂ b) :=
  ⟨⟨fun z => ((z.1.1, .mk (EuclideanSpace.finAddEquivProd z.2.out).1),
      (z.1.2, .mk (EuclideanSpace.finAddEquivProd z.2.out).2)), by
        have h : Continuous fun z : Suspended G (X₁ × X₂) (a + b) =>
            EuclideanSpace.finAddEquivProd z.2.out :=
          EuclideanSpace.finAddEquivProd.continuous.comp continuous_snd
        exact ((continuous_fst.fst).prodMk h.fst).prodMk ((continuous_fst.snd).prodMk h.snd)⟩,
    fun _ _ => rfl⟩

/-- They are a homeomorphism. -/
theorem isHomeomorph_splitSuspended (a b : ℕ) :
    IsHomeomorph (splitSuspended G X₁ X₂ a b).1 :=
  (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph.comp
    (IsHomeomorph.id.prodMap EuclideanSpace.finAddEquivProd.toHomeomorph.isHomeomorph)

variable {X H₁ H₂ H P₁ P₂ P : Type*} [TopologicalSpace G] [ContinuousSMul G X₁]
  [ContinuousSMul G X₂] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [IsTopologicalGroup G] [CompactSpace G]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X}

/-- **The exterior product** of classes of degrees `-a` and `-b`, as a class of degree `-(a + b)`
for the pull-back of a twisting along a map `f` of the product, for a pairing over `f`. -/
def CompactOperatorBundle.Pairing.productOver (μ : Pairing τ₁ τ₂ τ f) (a b : ℕ) :
    τ₁.TwistedKDegree a →+ τ₂.TwistedKDegree b →+ (τ.pullback f).TwistedKDegree (a + b) :=
  ((μ.toPullback f ⟨.id _, fun _ _ => rfl⟩ fun _ => rfl).suspended a b).exteriorProduct
    ((IsHomeomorph.id.prodMap EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
      (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph)

variable [T2Space X₁] [T2Space X₂]

/-- In the coordinates `(X₁ × ℝ^a) × (X₂ × ℝ^b)` this is the exterior product. -/
theorem CompactOperatorBundle.Pairing.isProduct_push_productOver (μ : Pairing τ₁ τ₂ τ f) {a b : ℕ}
    {c : EquivariantMap G (Suspended G X₁ a × Suspended G X₂ b) X}
    (hc : ∀ z, c.1 ((splitSuspended G X₁ X₂ a b).1 z) = f.1 z.1)
    {ν : Pairing (τ₁.suspension a) (τ₂.suspension b) (τ.pullback c) ⟨.id _, fun _ _ => rfl⟩}
    (hl : ν.left = μ.left) (hr : ν.right = μ.right)
    (hν : ∀ p q, (ν.frame p q).1.2 = μ.frame p.1.2 q.1.2) (x : τ₁.TwistedKDegree a)
    (y : τ₂.TwistedKDegree b) :
    ν.IsProduct x.1 y.1 ((isBundleMap_pullbackFrames (isBundleMap_pullback τ f) EquivariantMap.fst c
      (splitSuspended G X₁ X₂ a b) hc).push (isHomeomorph_splitSuspended a b).isOpenEmbedding
        (μ.productOver a b x y).1) := by
  have hs (z : Suspended G X₁ a × Suspended G X₂ b) : (splitSuspended G X₁ X₂ a b).1
      ((z.1.1, z.2.1), .mk (EuclideanSpace.finAddEquivProd.symm (z.1.2.out, z.2.2.out))) = z := by
    have e := EuclideanSpace.finAddEquivProd.apply_symm_apply (z.1.2.out, z.2.2.out)
    exact Prod.ext
      (Prod.ext rfl (congrArg (fun w : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        (.mk w.1 : WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) e))
      (Prod.ext rfl (congrArg (fun w : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        (.mk w.2 : WithTrivialAction G (EuclideanSpace ℝ (Fin b)))) e))
  let μ' := (μ.toPullback f ⟨.id _, fun _ _ => rfl⟩ fun _ => rfl).suspended a b
  have h : μ'.IsProduct x.1 y.1 (μ.productOver a b x y).1 :=
    Pairing.isProduct_exteriorProduct _ _ x y
  have hb := isBundleMap_pullbackFrames (isBundleMap_pullback τ f) (EquivariantMap.fst :
    EquivariantMap G (Suspended G (X₁ × X₂) (a + b)) (X₁ × X₂)) c (splitSuspended G X₁ X₂ a b) hc
  have hF (p q) : ν.frame p q = pullbackFrames (isBundleMap_pullback τ f) EquivariantMap.fst c
      (splitSuspended G X₁ X₂ a b) hc (μ'.frame p q) :=
    Subtype.ext (Prod.ext ((ν.proj_frame p q).trans (hs (p.1.1, q.1.1)).symm) (hν p q))
  exact h.pushTarget hb (isHomeomorph_splitSuspended a b).isOpenEmbedding hl hr hF IsHomeomorph.id
    fun z => (hs z).symm

end product

end KTheory
