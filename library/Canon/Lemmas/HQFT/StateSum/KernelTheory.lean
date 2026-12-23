/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.KernelTensor

/-!
# The homotopy quantum field theory of a state sum

The spaces and matrices of a state sum on marked manifolds form a homotopy quantum field theory,
whose value on an X-cobordism with empty bases is the entry of its matrix at any marks.

## Main definitions

* `HQFT.StateSum.MatrixKernel.theory`: the theory.

## Main statements

* `HQFT.StateSum.MatrixKernel.theory_closed_value`: its value on a closed X-cobordism.
-/

open scoped Manifold ContDiff Kronecker TensorProduct
open Matrix

universe u v w s t

noncomputable section

namespace HQFT.StateSum.MatrixKernel

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [Field K]
  (Z : MatrixKernel.{u, v, w, s, t} X x n K)

/-- The one colour of the chosen mark of an empty X-manifold. -/
def emptyCol {M : XManifold.{u} X x n} (hM : IsEmpty M.M) : Z.Col (Z.mark M) :=
  (Z.unique_col hM (Z.mark M)).some.default

/-- A change of marks of an empty X-manifold keeps the one coordinate. -/
theorem refl_mulVec_empty {M : XManifold.{u} X x n} (hM : IsEmpty M.M) (a b : Z.Mark M)
    (v : Z.Col a → K) (i : Z.Col a) (j : Z.Col b) :
    (Z.act (XManifold.XHomeomorph.refl M) a b *ᵥ v) j = v i := by
  have := (Z.unique_col hM a).some
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_eq_single i fun k hk => absurd (Subsingleton.elim k i) hk, Z.act_empty hM,
    one_mul]

/-- The space of an empty X-manifold is the ground field. -/
def emptyEquiv (M : XManifold.{u} X x n) (hM : IsEmpty M.M) : Z.spaceRange M ≃ₗ[K] K :=
  LinearEquiv.ofLinearMap ((LinearMap.proj (Z.emptyCol hM)).comp (Z.coord M))
    ((Z.proj M).comp (LinearMap.pi fun _ => LinearMap.id))
    (LinearMap.ext fun c => by
      change Z.coord M (Z.proj M fun _ => c) (Z.emptyCol hM) = c
      rw [coord_proj]
      exact Z.refl_mulVec_empty hM _ _ _ (Z.emptyCol hM) _)
    (LinearMap.ext fun y => Z.coord_injective M <| funext fun j => by
      change Z.coord M (Z.proj M fun _ => Z.coord M y (Z.emptyCol hM)) j = Z.coord M y j
      rw [coord_proj]
      refine (Z.refl_mulVec_empty hM _ _ _ (Z.emptyCol hM) _).trans ?_
      have := (Z.unique_col hM (Z.mark M)).some
      exact congrArg _ (Subsingleton.elim _ _))

/-- The coordinates after removing an empty second factor. -/
theorem coord_rid {M N : XManifold.{u} X x n} (hN : IsEmpty N.M)
    (z : Z.spaceRange M ⊗[K] Z.spaceRange N) (i : Z.Col (Z.mark M)) :
    Z.coord M (TensorProduct.rid K (Z.spaceRange M)
        (TensorProduct.map LinearMap.id (Z.emptyEquiv N hN).toLinearMap z)) i =
      Z.pairCoord M N z (i, Z.emptyCol hN) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul,
      Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _

/-- The identification with an empty second piece undoes the X-homeomorphism of the inclusion of
the first. -/
theorem splitEquiv_empty_right {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.M) (e : M.XHomeomorph L) (he : ∀ a, e.toDiffeomorph a = D.i a)
    (y : Z.spaceRange L) :
    TensorProduct.rid K (Z.spaceRange M)
        (TensorProduct.map LinearMap.id (Z.emptyEquiv N hN).toLinearMap (Z.splitEquiv D y)) =
      (Z.actEquiv e).symm y := by
  obtain ⟨y, rfl⟩ := (Z.actEquiv e).surjective y
  rw [LinearEquiv.symm_apply_apply]
  refine Z.coord_injective M (funext fun i => ?_)
  rw [coord_rid, pairCoord_splitEquiv, coord_actEquiv, Z.refl_mulVec_act,
    Z.act_union_empty D hN e he]
  change (Z.idem M *ᵥ Z.coord M y)
    ((Z.colUnion D _ _ ((Z.colUnion D _ _).symm (i, Z.emptyCol hN))).1) = _
  rw [idem_mulVec_coord, Equiv.apply_symm_apply]

/-- The identification with an empty first piece undoes the X-homeomorphism of the inclusion of
the second. -/
theorem splitEquiv_empty_left {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.M) (e : N.XHomeomorph L) (he : ∀ a, e.toDiffeomorph a = D.j a)
    (y : Z.spaceRange L) :
    TensorProduct.lid K (Z.spaceRange N)
        (TensorProduct.map (Z.emptyEquiv M hM).toLinearMap LinearMap.id (Z.splitEquiv D y)) =
      (Z.actEquiv e).symm y := by
  rw [← Z.splitEquiv_empty_right D.symm hM e he y,
    Z.splitEquiv_swap D D.symm (fun _ => rfl) (fun _ => rfl)]
  generalize Z.splitEquiv D y = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

/-- The maps of a disjoint union of X-cobordisms are the tensor products of those of the
pieces. -/
theorem splitEquiv_cobMap {W₁ W₂ W : XCobordism.{u} X x n} (D : W₁.DisjointUnion W₂ W)
    (y : Z.spaceRange W.xBase₀) :
    Z.splitEquiv D.base₁ (Z.cobMap W y) =
      TensorProduct.map (Z.cobMap W₁) (Z.cobMap W₂) (Z.splitEquiv D.base₀ y) := by
  refine Z.pairCoord_injective _ _ ?_
  rw [pairCoord_splitEquiv, coord_cobMap,
    ← Z.mat_mulVec_refl _ (Z.unionMark D.base₀) _ (Z.unionMark D.base₁)]
  refine Eq.trans ?_ (coordProd_map (Z.coord _) (Z.coord _) _ _ _ _ _ _ (Z.coord_cobMap W₁)
    (Z.coord_cobMap W₂) _).symm
  rw [show coordProd (Z.coord _) (Z.coord _) (Z.splitEquiv D.base₀ y) = _ from
    Z.pairCoord_splitEquiv D.base₀ y, ← Z.mat_union D, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- The theory of a state sum on marked manifolds. -/
def theory : HQFT.{u} X x n K where
  space M := ModuleCat.of K (Z.spaceRange M)
  act f := Z.actEquiv f
  τ W := Z.cobMap W
  projective M := inferInstanceAs (Module.Projective K (Z.spaceRange M))
  finite M := inferInstanceAs (Module.Finite K (Z.spaceRange M))
  act_comp {_ _ L} f g h hh := LinearEquiv.ext fun y => Z.coord_injective L <| by
    change Z.coord L (Z.actEquiv h y) = Z.coord L (Z.actEquiv g (Z.actEquiv f y))
    rw [coord_actEquiv, coord_actEquiv, coord_actEquiv, Z.act_mulVec_act f g h hh]
  act_isotopic {_ N} f g hfg := LinearEquiv.ext fun y => Z.coord_injective N <| by
    rw [coord_actEquiv, coord_actEquiv, Z.act_isotopic f g hfg]
  tensorIso D := Z.splitEquiv D
  tensorIso_natural D D' f g h hi hj := LinearMap.ext (Z.splitEquiv_natural D D' f g h hi hj)
  tensorIso_swap D D' hi hj := LinearMap.ext (Z.splitEquiv_swap D D' hi hj)
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ :=
    LinearMap.ext (Z.splitEquiv_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃)
  unitIso M hM := Z.emptyEquiv M hM
  tensorIso_unit_right D hN e he := LinearMap.ext (Z.splitEquiv_empty_right D hN e he)
  tensorIso_unit_left D hM e he := LinearMap.ext (Z.splitEquiv_empty_left D hM e he)
  τ_natural {W W'} F := LinearMap.ext fun y => Z.coord_injective W'.xBase₁ <| by
    change Z.coord _ (Z.cobMap W' (Z.actEquiv F.base₀ y)) =
      Z.coord _ (Z.actEquiv F.base₁ (Z.cobMap W y))
    rw [coord_cobMap, coord_actEquiv, coord_actEquiv, coord_cobMap, mulVec_mulVec, mulVec_mulVec,
      Z.mat_natural F]
  τ_disjointUnion D := LinearMap.ext (Z.splitEquiv_cobMap D)
  τ_gluing {W₀ W₁ W} f G := LinearMap.ext fun y => Z.coord_injective W.xBase₁ <| by
    change Z.coord _ (Z.cobMap W (Z.actEquiv G.base₀ y)) =
      Z.coord _ (Z.actEquiv G.base₁ (Z.cobMap W₁ (Z.actEquiv f (Z.cobMap W₀ y))))
    rw [coord_cobMap, coord_actEquiv, coord_actEquiv, coord_cobMap, coord_actEquiv, coord_cobMap,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      Z.mat_gluing f G _ (Z.mark W₀.xBase₁) (Z.mark W₁.xBase₀) (Z.mark W₁.xBase₁)]
    simp only [Matrix.mul_assoc]
  τ_cylinder {M W} C := LinearMap.ext fun y => Z.coord_injective W.xBase₁ <| by
    change Z.coord _ (Z.cobMap W (Z.actEquiv C.base₀ y)) = Z.coord _ (Z.actEquiv C.base₁ y)
    rw [coord_cobMap, coord_actEquiv, coord_actEquiv, mulVec_mulVec, Z.mat_cylinder C]
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := LinearMap.ext fun y =>
    Z.coord_injective (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁ <| by
      change Z.coord _ (Z.cobMap (XCobordism.mk W.toCobordism g h₀ h₁) (Z.actEquiv e₀ y)) =
        Z.coord _ (Z.actEquiv e₁ (Z.cobMap W y))
      rw [coord_cobMap, coord_actEquiv, coord_actEquiv, coord_cobMap, mulVec_mulVec,
        mulVec_mulVec, Z.mat_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁]

/-- The value of the theory on an X-cobordism with empty bases is the entry of its matrix at any
marks of the bases. -/
theorem theory_closed_value (W : XCobordism.{u} X x n) (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) (a : Z.Mark W.xBase₀) (b : Z.Mark W.xBase₁) (i : Z.Col a)
    (j : Z.Col b) :
    Z.theory.unitIso _ h₁ (Z.theory.τ W ((Z.theory.unitIso _ h₀).symm 1)) = Z.mat W a b j i := by
  classical
  have := (Z.unique_col h₀ a).some
  have := (Z.unique_col h₁ b).some
  have := (Z.unique_col h₀ (Z.mark W.xBase₀)).some
  change Z.coord W.xBase₁ (Z.cobMap W (Z.proj W.xBase₀ fun _ => 1)) (Z.emptyCol h₁) = _
  rw [coord_cobMap, coord_proj]
  have hconst : Z.idem W.xBase₀ *ᵥ (fun _ => (1 : K)) =
      Z.act (XManifold.XHomeomorph.refl W.xBase₀) a (Z.mark W.xBase₀) *ᵥ Pi.single i 1 := by
    ext k
    rw [Z.refl_mulVec_empty h₀ a _ _ i, Pi.single_eq_same]
    exact Z.refl_mulVec_empty h₀ _ _ _ k _
  rw [hconst, Z.mat_mulVec_refl _ _ b, Z.refl_mulVec_empty h₁ b _ _ j, mulVec_single]
  simp

end HQFT.StateSum.MatrixKernel

end
