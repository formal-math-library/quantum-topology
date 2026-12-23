/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FibreProduct
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.RingRearrange
import Canon.Lemmas.KTheory.FHT.RingRelation

/-!
# The Pontryagin product of the push-forwards of two representations

The push-forwards from the identity of two representations have the push-forward of their tensor
product as Pontryagin product: all three come from one tube near the unit, the product of the
classes at the unit is the class of the tensor product, and the exchange of the Thom classes is
the rearrangement.

## Main results

* `KTheory.ConjugationTwisting.IsFrameSection.isTubeProduct_kronecker`: the product.
-/

open Topology Metric Set
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

variable (G d) in
/-- The exchange of the factors at the unit, which forgets one copy of the point. -/
def exchangeHomeomorph :
    RingSource G d ≃ₜ RingTarget G d where
  toFun q := (((q.1.1.1, q.1.1.2), q.2), q.1.2.2)
  invFun y := ((y.1.1, (y.1.1.1, y.2)), y.1.2)
  left_inv _ := Prod.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)) rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1600000 in
/-- **The product of two classes times Thom classes and the Thom class of the matrices** is, up
to the order of the coordinates, the product of the two classes times the three Thom classes. -/
private theorem pushOpen_rearrange (μ : MultiplicationIso τ) (S : SpinOrientation G d)
    {cV cW cU : equivariantK0 (τ.pullback (Conjugation.oneMap (FixedPoint G))).action}
    {cP : equivariantK0 (τ.pullback (Conjugation.oneMap (FixedPoint G × FixedPoint G))).action}
    (hP : (constSquare (FixedPoint G) (FixedPoint G) μ).IsProduct cV cW cP)
    (e : EquivariantMap G (FixedPoint G × FixedPoint G) (FixedPoint G)) (he : IsOpenEmbedding e.1)
    (hU : τ.pushOpen _ (Conjugation.oneMap (FixedPoint G)) e (fun _ => rfl) he cP = cU)
    {zV zW zU : equivariantK0
      (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d))).action}
    (hzV : (constScalar τ (FixedPoint G) (ThomSpace G d)).IsProduct cV S.lie.thomClass zV)
    (hzW : (constScalar τ (FixedPoint G) (ThomSpace G d)).IsProduct cW S.lie.thomClass zW)
    (hzU : (constScalar τ (FixedPoint G) (ThomSpace G d)).IsProduct cU S.lie.thomClass zU)
    {zP : equivariantK0 (τ.pullback (Conjugation.oneMap
      ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d)))).action}
    (hzP : (constSquare (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d) μ).IsProduct
      zV zW zP)
    {zE : equivariantK0 (τ.pullback (Conjugation.oneMap
      (((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d)) × MatrixConj G))).action}
    (hzE : (constScalar τ _ (MatrixConj G)).IsProduct zP S.matrices.thomClass zE)
    {zM : equivariantK0 (τ.pullback (Conjugation.oneMap
      ((FixedPoint G × ThomSpace G d) × MatrixConj G))).action}
    (hzM : (constScalar τ _ (MatrixConj G)).IsProduct zU S.matrices.thomClass zM)
    {zF : equivariantK0 (τ.pullback (Conjugation.oneMap
      (((FixedPoint G × ThomSpace G d) × MatrixConj G) × ThomSpace G d))).action}
    (hzF : (constScalar τ _ (ThomSpace G d)).IsProduct zM S.lie.thomClass zF)
    (X : EquivariantMap G
      (((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d)) × MatrixConj G)
      (((FixedPoint G × ThomSpace G d) × MatrixConj G) × ThomSpace G d))
    (hX : IsOpenEmbedding X.1)
    (hXv : ∀ q, X.1 q = (((q.1.1.1, q.1.1.2), q.2), q.1.2.2)) :
    τ.pushOpen (Conjugation.oneMap _) (Conjugation.oneMap _) X (fun _ => rfl) hX zE = zF := by
  subst hU
  exact pushOpen_rearrange_of_map μ hP e he hzV hzW hzU hzP hzE hzM hzF X hX fun q => by
    rw [hXv, Subsingleton.elim (e.1 (q.1.1.1, q.1.2.1)) q.1.1.1]

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The push-forwards of two representations have the push-forward of their tensor product as
Pontryagin product**, for a section of frames near the unit and a group without non-trivial
continuous characters. -/
theorem IsFrameSection.isTubeProduct_kronecker (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (ball 0 r))
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) (μ : MultiplicationIso τ)
    (S : SpinOrientation G d) {k l : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ)
    (W : G →* Matrix (Fin l) (Fin l) ℂ) (U : G →* Matrix (Fin (k * l)) (Fin (k * l)) ℂ)
    (hV : Continuous V) (hW : Continuous W)
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    {u v w : τ.TwistedKDegree d} (hu : IsPushforwardOfSplitClass τ S V u)
    (hv : IsPushforwardOfSplitClass τ S W v) (hw : IsPushforwardOfSplitClass τ S U w) :
    IsTubeProduct τ μ S u v w := by
  have hUc : Continuous U := by
    refine continuous_matrix fun i j => ?_
    simp only [hU, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact (hV.matrix_elem _ _).mul (hW.matrix_elem _ _)
  refine Exists.elim (isTubeProduct_of_exchange (d := d) hs hr hinj μ S) fun ε₀ hε₀ => ?_
  have hr' : ε₀ ≤ r := hε₀.2.1
  refine Exists.elim (hs.exists_isPushforwardOfSplitClass hr hchar hπc hinj hε₀.1 hr' S V hV)
    fun cV hcV => ?_
  refine Exists.elim (hs.exists_isPushforwardOfSplitClass hr hchar hπc hinj hε₀.1 hr' S W hW)
    fun cW hcW => ?_
  refine Exists.elim (hs.exists_isPushforwardOfSplitClass hr hchar hπc hinj hε₀.1 hr' S U hUc)
    fun cU hcU => ?_
  have hjeV := hcV.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hjeW := hcW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hjeU := hcU.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let je := hcV.choose
  let hje : IsOpenEmbedding je.1 := hcV.choose_spec.choose
  have hF := hcV.choose_spec.choose_spec.choose_spec.choose
  have hjev := hjeV.2.1
  have hFv := hjeV.2.2.1
  have hWj : hcW.choose.1 = hcV.choose.1 := ContinuousMap.ext fun y =>
    (hjeW.2.1 y).trans (hjeV.2.1 y).symm
  have hUj : hcU.choose.1 = hcV.choose.1 := ContinuousMap.ext fun y =>
    (hjeU.2.1 y).trans (hjeV.2.1 y).symm
  have hxV := IsPushforwardOfSplitClass.unique hchar hu hjeV.2.2.2.2.2
  have hxW := IsPushforwardOfSplitClass.unique hchar hv hjeW.2.2.2.2.2
  have hxU := IsPushforwardOfSplitClass.unique hchar hw hjeU.2.2.2.2.2
  let e : EquivariantMap G (FixedPoint G × FixedPoint G) (FixedPoint G) := EquivariantMap.fst
  have he : IsOpenEmbedding e.1 := IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_fst (fun a b _ => Subsingleton.elim a b) isOpenMap_fst
  refine Exists.elim (exists_isProduct_constSquare μ hU hjeV.1 hjeW.1 e he) fun cP hcP => ?_
  have hcU' := IsSplitRepresentationClass.unique hchar hcP.2 hjeU.1
  have hth := S.lie.augmentation_thomClass_eq_zero
  have hM := S.matrices.augmentation_thomClass_eq_zero
  refine Exists.elim ((constSquare (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d)
    μ).existsUnique_isProduct IsHomeomorph.id
      (Pairing.IsProduct.augmentation_product hjeV.2.2.2.1)
      (Pairing.IsProduct.augmentation_product hjeW.2.2.2.1)).exists fun zP hzP => ?_
  refine Exists.elim ((constScalar τ
    ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d))
      (MatrixConj G)).existsUnique_isProduct IsHomeomorph.id
      hzP.augmentation_product hM).exists fun zE hzE => ?_
  refine Exists.elim ((constScalar τ (FixedPoint G × ThomSpace G d)
    (MatrixConj G)).existsUnique_isProduct IsHomeomorph.id
      (Pairing.IsProduct.augmentation_product hjeU.2.2.2.1) hM).exists fun zM hzM => ?_
  refine Exists.elim ((constScalar τ ((FixedPoint G × ThomSpace G d) × MatrixConj G)
    (ThomSpace G d)).existsUnique_isProduct IsHomeomorph.id
      hzM.augmentation_product hth).exists fun zF hzF => ?_
  let X : EquivariantMap G (RingSource G d) (RingTarget G d) :=
    ⟨⟨exchangeHomeomorph G d, (exchangeHomeomorph G d).continuous⟩, fun _ _ => rfl⟩
  have hX : IsOpenEmbedding X.1 := (exchangeHomeomorph G d).isOpenEmbedding
  have hpush := pushOpen_rearrange μ S hcP.1 e he hcU' hjeV.2.2.2.1 hjeW.2.2.2.1 hjeU.2.2.2.1 hzP
    hzE hzM hzF X hX fun _ => rfl
  have hWF := hcW.choose_spec.choose_spec.choose_spec.choose
  have hWe : ∀ q, hcW.choose_spec.choose_spec.choose q = hcV.choose_spec.choose_spec.choose q :=
    hs.bundleMap_ext hr fun q u hu => by
      refine ((hjeW.2.2.1 q u hu).trans ?_).trans (hFv q u hu).symm
      exact Prod.ext (congrArg (fun f : C(_, _) => f q.1.1) hWj) rfl
  have hWp := IsBundleMap.push_congr hWF hcW.choose_spec.choose hF hje hWe
    hcW.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hUF := hcU.choose_spec.choose_spec.choose_spec.choose
  have hUe : ∀ q, hcU.choose_spec.choose_spec.choose q = hcV.choose_spec.choose_spec.choose q :=
    hs.bundleMap_ext hr fun q u hu => by
      refine ((hjeU.2.2.1 q u hu).trans ?_).trans (hFv q u hu).symm
      exact Prod.ext (congrArg (fun f : C(_, _) => f q.1.1) hUj) rfl
  have hUp := IsBundleMap.push_congr hUF hcU.choose_spec.choose hF hje hUe
    hcU.choose_spec.choose_spec.choose_spec.choose_spec.choose
  refine hε₀.2.2 ε₀ hε₀.1 le_rfl je hje hjev _ hF hFv _ _ _ zP zE zM zF hzP hzE hzM hzF X hX
    (fun _ => rfl) hpush u v w ?_ ?_ ?_
  · exact (congrArg TwistedKDegree.val hxV).trans hjeV.2.2.2.2.1
  · exact ((congrArg TwistedKDegree.val hxW).trans hjeW.2.2.2.2.1).trans hWp
  · exact ((congrArg TwistedKDegree.val hxU).trans hjeU.2.2.2.2.1).trans hUp

end KTheory.ConjugationTwisting
