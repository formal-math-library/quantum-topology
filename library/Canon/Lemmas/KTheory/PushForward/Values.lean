/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.TrivialBundle

/-!
# Values of push-forwards
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G X Y H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q} {f : Y → X} {F : Q → P}

/-- **The push-forward along a homeomorphism** is inverse to pull-back. -/
theorem IsBundleMap.push_k0Map (hF : IsBundleMap σ τ f F) (hf : IsHomeomorph f)
    {f' : Y → Along (.id G) X} {F' : Q → Along (.id G) P}
    (hF' : IsBundleMap σ (τ.along (.id G)) f' F') (hf' : IsProperMap f') (e : ∀ q, (F' q).out = F q)
    (z : equivariantK0 τ.action) :
    hF.push hf.isOpenEmbedding (hF'.k0Map hf' z) = z := by
  have hs : Function.Surjective F := fun p => by
    have h := hF.range_eq
    rw [hf.surjective.range_eq, Set.preimage_univ] at h
    exact Set.range_eq_univ.1 h p
  have hi := (hF.isOpenEmbedding hf.isOpenEmbedding).injective
  have hunit (r : Unitization ℂ τ.sectionAlgebra) :
      sectionUnitMap (hF.extendSection hf.isOpenEmbedding) (hF'.unitMap hf' r) = r := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [IsBundleMap.unitMap, Unitization.algebraMap_eq_inl, sectionUnitMap]
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨q, rfl⟩ := hs p
    rw [hF.extendSection_val, hi.extend_apply]
    exact congrArg s.1 (e q)
  refine DFunLike.congr_fun (equivariantK0.hom_ext
    (φ := (hF.push hf.isOpenEmbedding).comp (hF'.k0Map hf'))
    (ψ := AddMonoidHom.id _) fun P => ?_) z
  simp only [IsBundleMap.k0Map, IsBundleMap.push, AddMonoidHom.comp_apply,
    equivariantK0.restrict_of, equivariantK0.map_of]
  exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
    (Matrix.ext fun i j => hunit (P.matrix i j)))

/-- The push-forward along the composite of an open embedding with a homeomorphism, after pull-back
along the homeomorphism. -/
theorem IsBundleMap.push_push_k0Map {Z Z' R R' : Type*} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] [T2Space Z] [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
    [T2Space Z'] [TopologicalSpace R] [MulAction G R] [TopologicalSpace R'] [MulAction G R']
    {ρ : CompactOperatorBundle G Z H R} {ρ' : CompactOperatorBundle G Z' H R'}
    {i : Y → Z'} {t : Z' → Z} {j : X → Z} {I : Q → R'} {M : R' → R} {J : P → R}
    (hM : IsBundleMap ρ' ρ t M) (ht : IsOpenEmbedding t) (hI : IsBundleMap σ ρ' i I)
    (hi : IsOpenEmbedding i) (hJ : IsBundleMap τ ρ j J) (hj : IsOpenEmbedding j)
    (hF : IsBundleMap σ τ f F) (hf : IsHomeomorph f) (h : ∀ q, M (I q) = J (F q))
    {f' : Y → Along (.id G) X} {F' : Q → Along (.id G) P}
    (hF' : IsBundleMap σ (τ.along (.id G)) f' F') (hf' : IsProperMap f') (e : ∀ q, (F' q).out = F q)
    (z : equivariantK0 τ.action) :
    hM.push ht (hI.push hi (hF'.k0Map hf' z)) = hJ.push hj z :=
  (hM.push_push ht hI hi _).trans (((hM.comp hI).push_congr (ht.comp hi) (hJ.comp hF)
    (hj.comp hf.isOpenEmbedding) h _).trans ((hJ.push_push hj hF hf.isOpenEmbedding _).symm.trans
      (congrArg _ (hF.push_k0Map hf hF' hf' e z))))

end KTheory.CompactOperatorBundle
