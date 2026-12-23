/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct
import Canon.Lemmas.KTheory.CoordinateSigns
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.LinearAlgebra.Orientation.Prod

/-!
# Graded commutativity of the exterior product

The exterior product of classes of degrees `-a` and `-b` has the coordinates of the first class
first.  Exchanging the factors moves `a` coordinates behind `b` others, so the product changes by
the sign `(-1)^(a b)`.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.degreeProduct_exchange`
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section blocks

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The coordinates in another order, in the range of another number that is the same. -/
theorem push_reindex {m n : ℕ} (e : m = n) (π : Fin m ≃ Fin n)
    {S : EquivariantMap G (Suspended G X m) (Suspended G X n)}
    (hS : ∀ y, S.1 y = (y.1, WithTrivialAction.mk
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π y.2.out)))
    (hab : ∀ y, (EquivariantMap.fst : EquivariantMap G (Suspended G X n) X).1 (S.1 y) =
      (EquivariantMap.fst : EquivariantMap G (Suspended G X m) X).1 y)
    (hj : IsOpenEmbedding S.1) (z : τ.TwistedKDegree m) :
    (τ.isBundleMap_frameMap EquivariantMap.fst EquivariantMap.fst S hab).push hj z.val =
      (Equiv.Perm.sign (π.trans (finCongr e.symm)) : ℤ) •
        (cast (congrArg τ.TwistedKDegree e) z).val := by
  subst e
  exact (pushOpen_congr τ _ _ (fun y => hS y) hab (fun _ => rfl) hj
    (isHomeomorph_permuteCoordinates π).isOpenEmbedding z.val).trans
      (τ.pushOpen_permuteCoordinates π z.2)

end blocks

namespace Pairing

section exchange

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁] [T2Space X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [T2Space X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {f' : EquivariantMap G (X₂ × X₁) X} {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₂ τ₁ τ f'}

/-- The coordinates of two vectors in the other order. -/
theorem finAddEquivProd_symm_exchange {a b : ℕ} (v : EuclideanSpace ℝ (Fin a))
    (w : EuclideanSpace ℝ (Fin b)) : EuclideanSpace.finAddEquivProd.symm (w, v) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
        (EuclideanSpace.finAddEquivProd.symm (v, w)) := by
  ext i
  induction i using Fin.addCases <;> simp [EuclideanSpace.sumEquivProd]

/-- **Products of suspended classes** in the other order. -/
theorem IsProduct.suspended_comm (hframe : ∀ p q, μ'.frame q p = μ.frame p q)
    (hl : μ'.left = μ.right) (hr : μ'.right = μ.left) {a b : ℕ}
    {x : equivariantK0 (τ₁.suspension a).action} {y : equivariantK0 (τ₂.suspension b).action}
    {z : τ.TwistedKDegree (a + b)}
    (h : (μ.suspended a b).IsProduct x y z.val) :
    (μ'.suspended b a).IsProduct y x
      ((-1 : ℤ) ^ (a * b) • (cast (congrArg τ.TwistedKDegree (Nat.add_comm a b)) z).val) := by
  let π : Fin (a + b) ≃ Fin (b + a) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let S : EquivariantMap G (Suspended G X (a + b)) (Suspended G X (b + a)) :=
    ⟨⟨fun y => (y.1, WithTrivialAction.mk (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π y.2.out)),
      continuous_fst.prodMk
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).continuous.comp continuous_snd)⟩,
      fun _ _ => rfl⟩
  have hS : IsHomeomorph S.1 := ((Homeomorph.refl X).prodCongr
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toHomeomorph).isHomeomorph
  have hπ : Equiv.Perm.sign (π.trans (finCongr (Nat.add_comm a b).symm)) = (-1) ^ (a * b) :=
    sign_finSumFinEquiv_sumComm rfl (Nat.add_comm b a) rfl
  have hab : ∀ y, (EquivariantMap.fst : EquivariantMap G (Suspended G X (b + a)) X).1 (S.1 y) =
    (EquivariantMap.fst : EquivariantMap G (Suspended G X (a + b)) X).1 y := fun _ => rfl
  have h₁ := h.mapTarget (f' := ⟨S.1.comp (f.suspended a b).1, fun g q =>
    (congrArg S.1 ((f.suspended a b).2 g q)).trans (S.2 g _)⟩)
    (τ.isBundleMap_frameMap EquivariantMap.fst EquivariantMap.fst S hab) (fun _ => rfl)
    hS.isOpenEmbedding (hS.comp h.isHomeomorph)
  rw [τ.push_reindex (Nat.add_comm a b) π (fun _ => rfl) hab hS.isOpenEmbedding z, hπ] at h₁
  have h₂ := h₁.comm (μ' := μ'.suspended b a) (fun p q => ?_) hl hr
  · simpa using h₂
  · have h₃ := congrArg τ.proj (hframe p.1.2 q.1.2)
    rw [μ'.proj_frame, μ.proj_frame, ← show p.1.1.1 = τ₁.proj p.1.2 from p.2,
      ← show q.1.1.1 = τ₂.proj q.1.2 from q.2] at h₃
    refine Subtype.ext (Prod.ext (Prod.ext h₃ ?_) (hframe _ _))
    exact finAddEquivProd_symm_exchange _ _

end exchange

variable {G G₁ G₂ X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁] [T2Space X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂] [T2Space X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
  [TopologicalSpace P] [MulAction G P] {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂}
  {τ₁ : CompactOperatorBundle G₁ X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G₂ X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}
  {f' : EquivariantMap G (Along φ₂ X₂ × Along φ₁ X₁) X}

/-- **Graded commutativity**: the exterior product of classes of degrees `-a` and `-b` changes by
the sign `(-1)^(a b)` when its factors are exchanged. -/
theorem degreeProduct_exchange (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f)
    (μ' : Pairing (τ₂.along φ₂) (τ₁.along φ₁) τ f') (hframe : ∀ p q, μ'.frame q p = μ.frame p q)
    (hl : μ'.left = μ.right) (hr : μ'.right = μ.left) (hf : IsHomeomorph f.1)
    (hf' : IsHomeomorph f'.1) {a b : ℕ} (x : τ₁.TwistedKDegree a) (y : τ₂.TwistedKDegree b) :
    μ'.degreeProduct hf' b a y x = (-1 : ℤ) ^ (a * b) •
      cast (congrArg τ.TwistedKDegree (Nat.add_comm a b)) (μ.degreeProduct hf a b x y) :=
  (exteriorProduct_eq_iff (μ'.suspended b a) _ (τ₂.alongClass φ₂ b y) (τ₁.alongClass φ₁ a x)
    _).2 (((exteriorProduct_eq_iff (μ.suspended a b) _ (τ₁.alongClass φ₁ a x)
      (τ₂.alongClass φ₂ b y) _).1 rfl).suspended_comm hframe hl hr)

end Pairing

end KTheory.CompactOperatorBundle
