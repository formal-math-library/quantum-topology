/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.CoordinateProduct
import Canon.Lemmas.HQFT.StateSum.Kernel

/-!
# The spaces of a state sum

The space of an X-manifold in a state sum on marked manifolds is the range of the idempotent
matrix of the identity at a chosen mark.  It is read in coordinates indexed by the colours of
that mark, and X-homeomorphisms and X-cobordisms act on it through their matrices.
-/

open scoped Manifold ContDiff Kronecker TensorProduct
open Matrix

universe u v w s t

noncomputable section

namespace HQFT.StateSum.MatrixKernel

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [Field K]
  (Z : MatrixKernel.{u, v, w, s, t} X x n K)

/-- The chosen mark of an X-manifold. -/
def mark (M : XManifold.{u} X x n) : Z.Mark M :=
  Classical.choice (Z.nonempty M)

/-- Composites act by the products of the matrices. -/
theorem act_mulVec_act {M N L : XManifold.{u} X x n} (f : M.XHomeomorph N) (g : N.XHomeomorph L)
    (h : M.XHomeomorph L) (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (a : Z.Mark M) (b : Z.Mark N) (c : Z.Mark L) (v : Z.Col a → K) :
    Z.act g b c *ᵥ (Z.act f a b *ᵥ v) = Z.act h a c *ᵥ v := by
  rw [mulVec_mulVec, Z.act_comp f g h hh]

/-- The identity before an X-homeomorphism changes only the mark of the source. -/
theorem act_mulVec_refl {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (a b : Z.Mark M)
    (c : Z.Mark N) (v : Z.Col a → K) :
    Z.act f b c *ᵥ (Z.act (XManifold.XHomeomorph.refl M) a b *ᵥ v) = Z.act f a c *ᵥ v :=
  Z.act_mulVec_act (XManifold.XHomeomorph.refl M) f f (fun _ => rfl) a b c v

/-- The identity after an X-homeomorphism changes only the mark of the target. -/
theorem refl_mulVec_act {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) (a : Z.Mark M)
    (b c : Z.Mark N) (v : Z.Col a → K) :
    Z.act (XManifold.XHomeomorph.refl N) b c *ᵥ (Z.act f a b *ᵥ v) = Z.act f a c *ᵥ v :=
  Z.act_mulVec_act f (XManifold.XHomeomorph.refl N) f (fun _ => rfl) a b c v

/-- The number of colours of the chosen mark. -/
def rank (M : XManifold.{u} X x n) : ℕ :=
  Fintype.card (Z.Col (Z.mark M))

/-- A numbering of the colours of the chosen mark. -/
def numbering (M : XManifold.{u} X x n) : Z.Col (Z.mark M) ≃ Fin (Z.rank M) :=
  Fintype.equivFin _

/-- The idempotent of the chosen mark. -/
def idem (M : XManifold.{u} X x n) : Matrix (Z.Col (Z.mark M)) (Z.Col (Z.mark M)) K :=
  Z.act (XManifold.XHomeomorph.refl M) (Z.mark M) (Z.mark M)

/-- The space of an X-manifold: the range of its idempotent. -/
def spaceRange (M : XManifold.{u} X x n) : Submodule K (Fin (Z.rank M) → K) :=
  LinearMap.range ((Z.idem M).submatrix (Z.numbering M).symm (Z.numbering M).symm).mulVecLin

/-- The coordinates of a vector of the space. -/
def coord (M : XManifold.{u} X x n) : Z.spaceRange M →ₗ[K] (Z.Col (Z.mark M) → K) :=
  (LinearMap.funLeft K K (Z.numbering M)).comp (Z.spaceRange M).subtype

/-- The projection of the coordinate vectors to the space. -/
def proj (M : XManifold.{u} X x n) : (Z.Col (Z.mark M) → K) →ₗ[K] Z.spaceRange M :=
  (((Z.idem M).submatrix (Z.numbering M).symm (Z.numbering M).symm).mulVecLin.rangeRestrict).comp
    (LinearMap.funLeft K K (Z.numbering M).symm)

/-- The coordinates of a projection are given by the idempotent. -/
theorem coord_proj (M : XManifold.{u} X x n) (v : Z.Col (Z.mark M) → K) :
    Z.coord M (Z.proj M v) = Z.idem M *ᵥ v := by
  ext a
  change ((Z.idem M).submatrix (Z.numbering M).symm (Z.numbering M).symm *ᵥ
    (v ∘ (Z.numbering M).symm)) (Z.numbering M a) = _
  rw [submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- The coordinates determine a vector of the space. -/
theorem coord_injective (M : XManifold.{u} X x n) : Function.Injective (Z.coord M) := by
  intro a b h
  refine Subtype.ext (funext fun i => ?_)
  have := congrFun h ((Z.numbering M).symm i)
  simpa [coord] using this

/-- The idempotent fixes the coordinates of the vectors of the space. -/
theorem idem_mulVec_coord {M : XManifold.{u} X x n} (y : Z.spaceRange M) :
    Z.idem M *ᵥ Z.coord M y = Z.coord M y := by
  obtain ⟨v, hv⟩ : ∃ v, Z.proj M v = y := by
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 y.2
    refine ⟨w ∘ Z.numbering M, Subtype.ext ?_⟩
    rw [← hw]
    change (Z.idem M).submatrix (Z.numbering M).symm (Z.numbering M).symm *ᵥ
      ((w ∘ Z.numbering M) ∘ (Z.numbering M).symm) = _
    simp [Function.comp_def]
  rw [← hv, coord_proj]
  exact Z.act_mulVec_refl _ _ _ _ _

/-- The projection undoes the coordinates. -/
theorem proj_coord {M : XManifold.{u} X x n} (y : Z.spaceRange M) :
    Z.proj M (Z.coord M y) = y :=
  Z.coord_injective M ((Z.coord_proj M _).trans (Z.idem_mulVec_coord y))

/-- An X-homeomorphism on coordinates. -/
def actLinear {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) :
    Z.spaceRange M →ₗ[K] Z.spaceRange N :=
  (Z.proj N).comp ((Z.act f (Z.mark M) (Z.mark N)).mulVecLin.comp (Z.coord M))

/-- The coordinates of the image under an X-homeomorphism. -/
theorem coord_actLinear {M N : XManifold.{u} X x n} (f : M.XHomeomorph N)
    (y : Z.spaceRange M) :
    Z.coord N (Z.actLinear f y) = Z.act f (Z.mark M) (Z.mark N) *ᵥ Z.coord M y :=
  (Z.coord_proj N _).trans (Z.refl_mulVec_act f _ _ _ _)

/-- The isomorphism of the spaces given by an X-homeomorphism. -/
def actEquiv {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) :
    Z.spaceRange M ≃ₗ[K] Z.spaceRange N :=
  LinearEquiv.ofLinearMap (Z.actLinear f) (Z.actLinear f.symm)
    (LinearMap.ext fun y => Z.coord_injective N <| by
      rw [LinearMap.comp_apply, coord_actLinear, coord_actLinear,
        Z.act_mulVec_act f.symm f (XManifold.XHomeomorph.refl N)
          (fun a => (f.toDiffeomorph.apply_symm_apply a).symm)]
      exact Z.idem_mulVec_coord y)
    (LinearMap.ext fun y => Z.coord_injective M <| by
      rw [LinearMap.comp_apply, coord_actLinear, coord_actLinear,
        Z.act_mulVec_act f f.symm (XManifold.XHomeomorph.refl M)
          (fun a => (f.toDiffeomorph.symm_apply_apply a).symm)]
      exact Z.idem_mulVec_coord y)

/-- The coordinates of the image under the isomorphism of an X-homeomorphism. -/
theorem coord_actEquiv {M N : XManifold.{u} X x n} (f : M.XHomeomorph N)
    (y : Z.spaceRange M) :
    Z.coord N (Z.actEquiv f y) = Z.act f (Z.mark M) (Z.mark N) *ᵥ Z.coord M y :=
  Z.coord_actLinear f y

/-- The matrix of an X-cobordism commutes with changes of marks. -/
theorem mat_mulVec_refl {W : XCobordism.{u} X x n} (a a' : Z.Mark W.xBase₀)
    (b b' : Z.Mark W.xBase₁) (v : Z.Col a → K) :
    Z.mat W a' b' *ᵥ (Z.act (XManifold.XHomeomorph.refl W.xBase₀) a a' *ᵥ v) =
      Z.act (XManifold.XHomeomorph.refl W.xBase₁) b b' *ᵥ (Z.mat W a b *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ v) (Z.mat_natural (XCobordism.XHomeomorph.refl W) a b a' b')

/-- The map of the spaces given by an X-cobordism. -/
def cobMap (W : XCobordism.{u} X x n) : Z.spaceRange W.xBase₀ →ₗ[K] Z.spaceRange W.xBase₁ :=
  (Z.proj W.xBase₁).comp
    ((Z.mat W (Z.mark W.xBase₀) (Z.mark W.xBase₁)).mulVecLin.comp (Z.coord W.xBase₀))

/-- The coordinates of the image under an X-cobordism. -/
theorem coord_cobMap (W : XCobordism.{u} X x n) (y : Z.spaceRange W.xBase₀) :
    Z.coord W.xBase₁ (Z.cobMap W y) =
      Z.mat W (Z.mark W.xBase₀) (Z.mark W.xBase₁) *ᵥ Z.coord W.xBase₀ y := by
  refine (Z.coord_proj _ _).trans ?_
  change Z.act _ _ _ *ᵥ (Z.mat W _ _ *ᵥ Z.coord W.xBase₀ y) = _
  rw [← Z.mat_mulVec_refl]
  exact congrArg _ (Z.idem_mulVec_coord y)

end HQFT.StateSum.MatrixKernel

end
