/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductRestrict
import Canon.Lemmas.KTheory.Spinors.ThomSymbol

/-!
# The Thom class pulled back along a proper map and a homomorphism

For a homomorphism `ψ : K → G` and a proper map `v` from a space of `K` to the representation
that commutes with the actions along `ψ`, composition with `v` takes the functions of `G` to
those of `K`, and the Thom class to the class of the symbol of spinors along `v`.

## Main definitions

* `KTheory.CompactOperatorBundle.scalarsComp`: composition of sections of no twisting with a map.

## Main results

* `KTheory.SpinorModule.map_scalarValues_restrictMap_thomClass`: the pulled back Thom class.
-/

noncomputable section

open Matrix Topology
open scoped OnePoint

namespace KTheory

namespace CompactOperatorBundle

variable {G K V W : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W] {v : W → V}

/-- Composition of sections of no twisting with a proper map. -/
def scalarsComp (hv : IsProperMap v) :
    (trivialTwisting G V ℂ).sectionAlgebra →ₙₐ[ℂ] (trivialTwisting K W ℂ).sectionAlgebra :=
  (trivialTwisting G V ℂ).sectionsComp (trivialTwisting K W ℂ) hv (fun r => (v r.1, r.2))
    ((hv.continuous.comp continuous_fst).prodMk continuous_snd) (fun _ => rfl) fun _ _ => rfl

variable {ψ : K →* G} (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w)

include hvg in
/-- The composition commutes with the translations along the homomorphism. -/
theorem scalarsComp_translate (k : K) (a : (trivialTwisting G V ℂ).sectionAlgebra) :
    scalarsComp hv ((trivialTwisting G V ℂ).translate (ψ k) a) =
      (trivialTwisting K W ℂ).translate k (scalarsComp hv a) :=
  sectionsComp_translate _ _ _ _ _ _ _
    (fun k r => (congrArg (fun r : W × Frame ℂ => (v r.1, r.2)) (smul_trivialTwisting k r)).trans
      ((Prod.ext (hvg k r.1) rfl : (v (k • r.1), r.2) = (ψ k • v r.1, r.2)).trans
        (smul_trivialTwisting (ψ k) (v r.1, r.2)).symm)) k a

variable [T2Space V] [T2Space W]

/-- The functions of a composite are the functions composed with the map. -/
theorem scalarValues_scalarsComp (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra)
    (z : OnePoint W) :
    scalarValues K W (sectionUnitMap (scalarsComp hv) a) z =
      scalarValues G V a (Option.map v z) := by
  induction z using OnePoint.rec with
  | infty =>
    rw [scalarValues_infty]
    show (sectionUnitMap (scalarsComp (K := K) hv) a).fst = a.fst
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  | coe w =>
    refine (scalarValues_coe _ w).trans (Eq.trans ?_ (scalarValues_coe a (v w)).symm)
    simp [sectionUnitMap, SpinorModule.evalAt, Unitization.lift_apply, scalarsComp, unitFrame,
      Unitization.algebraMap_eq_inl]
    rfl

end CompactOperatorBundle

namespace SpinorModule

open CompactOperatorBundle

variable {G K V W : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [TopologicalSpace W] [T2Space W] [MulAction K W] [ContinuousSMul K W]
  {q : V → ℝ} (S : SpinorModule G V q) {ψ : K →* G} (hψ : Continuous ψ) {v : W → V}
  (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w)

/-- **The functions of the pulled back Thom class are the class of the symbol along the map.** -/
theorem map_scalarValues_restrictMap_thomClass
    (hs : IsProperSymbol (S.evenRep.comp ψ) (S.oddRep.comp ψ) (fun w => S.halfClifford (v w))
      fun w => q (v w)) :
    equivariantK0.map (scalarValues K W) scalarValues_action
        (restrictMap (sectionUnitMap_action_along _ (scalarsComp_translate hv hvg)) hψ
          S.thomClass) =
      hs.symbolClass (S.continuous_evenRep.comp hψ) (S.continuous_oddRep.comp hψ) := by
  have hgraph : ((S.graphMatrix.map (sectionUnitMap (scalarsComp (K := K) hv))).map
      (scalarValues K W)).submatrix S.partEquiv S.partEquiv = hs.graphProjection := by
    refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
    refine (scalarValues_scalarsComp hv _ z).trans ?_
    refine (DFunLike.congr_fun (congrFun (congrFun S.graphMatrix_submatrix a) b) _).trans ?_
    induction z using OnePoint.rec with
    | infty =>
      exact (S.isProperSymbol.graphProjection_infty a b).trans
        (hs.graphProjection_infty a b).symm
    | coe w =>
      exact (S.isProperSymbol.graphProjection_coe a b (v w)).trans
        (hs.graphProjection_coe a b w).symm
  have hodd : ((S.oddIdempotent.matrix.map (sectionUnitMap (scalarsComp (K := K) hv))).map
      (scalarValues K W)).submatrix S.partEquiv S.partEquiv = fromBlocks 0 0 0 1 := by
    have h : (S.oddIdempotent.matrix.map (sectionUnitMap (scalarsComp (K := K) hv))).map
        (scalarValues K W) = S.oddProj.map (algebraMap ℂ C(OnePoint W, ℂ)) :=
      Matrix.ext fun i j => (congrArg (scalarValues K W)
        ((sectionUnitMap (scalarsComp (K := K) hv)).commutes (S.oddProj i j))).trans
          ((scalarValues K W).commutes (S.oddProj i j))
    refine (congrArg (fun M => Matrix.submatrix M S.partEquiv S.partEquiv) h).trans ?_
    rw [submatrix_map, oddProj_submatrix, fromBlocks_map]
    simp [Matrix.map_zero, Matrix.map_one]
  have hrep : (fun k => (S.rep (ψ k)).submatrix S.partEquiv S.partEquiv) =
      fun k => blockRep (S.evenRep.comp ψ) (S.oddRep.comp ψ) k :=
    funext fun k => S.rep_submatrix_eq (ψ k)
  rw [thomClass, map_sub, map_sub, ← idemClass_matrix S.graphIdempotent,
    ← idemClass_matrix S.oddIdempotent, IsProperSymbol.symbolClass]
  refine congrArg₂ (· - ·)
    ((congrArg _ (restrictMap_idemClass _ hψ _ _ _)).trans ((map_idemClass _ _ _ _ _).trans ?_))
    ((congrArg _ (restrictMap_idemClass _ hψ _ _ _)).trans ((map_idemClass _ _ _ _ _).trans ?_))
  · refine idemClass_congr _ _ _ _ _ _ ?_
    have h := idemEquiv_submatrix S.partEquiv
      (isIdempotentElem_map_algHom (isIdempotentElem_map_algHom S.graphIdempotent.isIdempotentElem
        (sectionUnitMap (scalarsComp (K := K) hv))) (scalarValues K W))
      (Intertwines.map_algHom (Intertwines.map_restrict (φ := ψ)
        (sectionUnitMap_action_along _ (scalarsComp_translate hv hvg))
        S.graphIdempotent.equivariant) (scalarValues K W) scalarValues_action)
    erw [hgraph, hrep] at h
    exact h
  · refine idemClass_congr _ _ _ _ _ _ ?_
    have he : IsIdempotentElem
        ((S.oddIdempotent.matrix.map (sectionUnitMap (scalarsComp (K := K) hv))).map
          (scalarValues K W)) :=
      isIdempotentElem_map_algHom (isIdempotentElem_map_algHom S.oddIdempotent.isIdempotentElem
        (sectionUnitMap (scalarsComp (K := K) hv))) (scalarValues K W)
    have h := idemEquiv_submatrix S.partEquiv he
      (Intertwines.map_algHom (Intertwines.map_restrict (φ := ψ)
        (sectionUnitMap_action_along _ (scalarsComp_translate hv hvg))
        S.oddIdempotent.equivariant) (scalarValues K W) scalarValues_action)
    have hswap := (idemEquiv_swap (ρ := S.evenRep.comp ψ) (π := S.oddRep.comp ψ)
      (σ := onePointAction W (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (e := (0 : Matrix S.EvenIndex S.EvenIndex C(OnePoint W, ℂ))) IsIdempotentElem.zero
      intertwines_zero
      (IsIdempotentElem.one : IsIdempotentElem (1 : Matrix S.OddIndex S.OddIndex C(OnePoint W, ℂ)))
      intertwines_one)
    erw [hodd, hrep] at h
    exact h.trans he IsIdempotentElem.one (hswap.trans
      (isIdempotentElem_fromBlocks IsIdempotentElem.zero IsIdempotentElem.one)
      IsIdempotentElem.one (idemEquiv_fromBlocks_zero IsIdempotentElem.one intertwines_one))

end SpinorModule

end KTheory

end
