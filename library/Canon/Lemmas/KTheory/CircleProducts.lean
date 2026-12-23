/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct
import Canon.Lemmas.KTheory.CircleUnit
import Canon.Lemmas.KTheory.PushForward.PulledProducts

/-!
# Exterior products with the unit of the circle group

The exterior product of a class in degree `-n` with the unit of the circle group, which is in degree
`-1`, is zero only if the class is.

## Main results

* `KTheory.CompactOperatorBundle.isProduct_zero_of_degreeProduct`: products that are zero.
* `KTheory.ConjugationTwisting.eq_zero_of_degreeProduct_circle`: the injectivity.
-/

noncomputable section

open Topology

namespace KTheory

namespace CompactOperatorBundle

open FurtherNotions.TwistedDegree

variable {G Y₁ Y₂ Y P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ₁ : CompactOperatorBundle G Y₁ ℂ P₁} {σ₂ : CompactOperatorBundle G Y₂ ℂ P₂}
  {f : EquivariantMap G (Along (.id G) Y₁ × Along (.id G) Y₂) Y} {a b : ℕ}

/-- If the product of two classes in degree `-(a + b)` is zero, then so is that of the classes over
`Y₁ × ℝ^a` and `Y₂ × ℝ^b`. -/
theorem isProduct_zero_of_degreeProduct (hf : IsHomeomorph f.1) {x : σ₁.TwistedKDegree a}
    {y : σ₂.TwistedKDegree b}
    (h : (scalarPairingTo (σ₁.along (.id G)) (σ₂.along (.id G)) f).degreeProduct hf a b x y = 0) :
    (scalarPairingTo (σ₁.suspension a) (σ₂.suspension b) ⟨.id _, fun _ _ => rfl⟩).IsProduct
      x.1 y.1 0 := by
  have hs : IsHomeomorph (f.suspended a b).1 :=
    (hf.prodMap EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
      (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph
  have h₀ : IsBundleMap (trivialTwisting G (Suspended G Y₁ a × Suspended G Y₂ b) ℂ)
      (((trivialTwisting G Y ℂ).suspension (a + b)).along (.id G))
      (fun q => Along.mk _ ((f.suspended a b).1 q))
      (fun q => Along.mk _ ⟨((f.suspended a b).1 q.1, (((f.suspended a b).1 q.1).1, q.2)), rfl⟩) :=
    ⟨Continuous.subtype_mk ((hs.continuous.comp continuous_fst).prodMk
      ((continuous_fst.comp (hs.continuous.comp continuous_fst)).prodMk continuous_snd)) _,
        fun _ => rfl, fun _ _ => rfl, fun g q => Subtype.ext (Prod.ext ((f.suspended a b).2 g q.1)
          (Prod.ext (congrArg Prod.fst ((f.suspended a b).2 g q.1) :) rfl))⟩
  have h₁ : IsBundleMap (σ₁.suspension a) ((σ₁.suspension a).along (.id G)) (Along.mk _)
    (Along.mk _) := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMap (σ₂.suspension b) ((σ₂.suspension b).along (.id G)) (Along.mk _)
    (Along.mk _) := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := (Pairing.exteriorProduct_eq_iff ((scalarPairingTo (σ₁.along (.id G))
    (σ₂.along (.id G)) f).suspended a b) hs
    (σ₁.alongClass (.id G) a x) (σ₂.alongClass (.id G) b y) 0).1 h
  have h₃ := hp.k0Map (μ' := scalarPairingTo (σ₁.suspension a) (σ₂.suspension b)
    ⟨.id _, fun _ _ => rfl⟩) IsHomeomorph.id h₁ isProperMap_id h₂ isProperMap_id h₀
    hs.isProperMap rfl rfl fun p q => Subtype.ext (Prod.ext rfl (Prod.ext
      (congrArg f.1 (Prod.ext p.2 q.2)) rfl))
  refine (congr (congrArg₂ (fun u w => Pairing.IsProduct _ u w) ?_ ?_) (map_zero _)).mp h₃
  · exact (k0Map_id _ _).trans (congrArg Subtype.val (alongClass_id a x))
  · exact (k0Map_id _ _).trans (congrArg Subtype.val (alongClass_id b y))

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {Y Z P : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction CircleMatrices Y]
  [ContinuousSMul CircleMatrices Y] [TopologicalSpace P] [MulAction CircleMatrices P]
  [TopologicalSpace Z] [MulAction CircleMatrices Z] [ContinuousSMul CircleMatrices Z]
  {σ : CompactOperatorBundle CircleMatrices Y ℂ P}
  {f : EquivariantMap CircleMatrices (Along (.id CircleMatrices) Y × Along (.id CircleMatrices)
    (Conjugation CircleMatrices)) Z} {μ : MultiplicationIso circleTwisting}
  {S : SpinOrientation CircleMatrices 1} {x : circleTwisting.TwistedKDegree 1} {n : ℕ}

/-- **The exterior product with the unit of the circle is injective** in every degree. -/
theorem eq_zero_of_degreeProduct_circle (hf : IsHomeomorph f.1)
    (hx : IsPushforwardFromOne μ S (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x)
    {z : σ.TwistedKDegree n} (h : (scalarPairingTo (σ.along (.id CircleMatrices))
      (circleTwisting.along (.id CircleMatrices)) f).degreeProduct hf n 1 z x = 0) : z = 0 :=
  eq_zero_of_isProduct_isThomImage_one σ (EquivariantMap.fst : EquivariantMap
    CircleMatrices (Suspended CircleMatrices Y n) Y) (isThomImage_one_circle hx)
      (isBundleMap_polar.isProduct_push isOpenEmbedding_polarMap
        (isProduct_zero_of_degreeProduct hf h))

end ConjugationTwisting

end KTheory
