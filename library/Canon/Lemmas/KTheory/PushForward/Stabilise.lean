/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.OpenEmbedding

/-!
# Tubular neighbourhoods with one more representation

An open embedding `X × ℝᵃ × V → Y × ℝᵇ × W` gives one of `X × ℝᵃ × (V × U)` in `Y × ℝᵇ × (W × U)`
for every representation `U`, with the same identification of twistings.

## Main definitions

* `KTheory.KOrientation.stabilise`: the embedding.

## Main results

* `KTheory.KOrientation.isBundleMap_stabilise`: the identification of twistings over it.
-/

noncomputable section

open Topology

namespace KTheory.KOrientation

open CompactOperatorBundle

section embedding

variable {G U V W X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace V] [MulAction G V] [TopologicalSpace W] [MulAction G W]
  [TopologicalSpace U] [MulAction G U] {a b : ℕ}
  {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)}

variable (U j) in
/-- An embedding, times one more representation. -/
def stabilise : EquivariantMap G (Suspended G X a × (V × U)) (Suspended G Y b × (W × U)) :=
  ⟨⟨fun w => ((j.1 (w.1, w.2.1)).1, ((j.1 (w.1, w.2.1)).2, w.2.2)), by fun_prop⟩, fun g w => by
    have h : j.1 (g • (w.1, w.2.1)) = g • j.1 (w.1, w.2.1) := j.2 g (w.1, w.2.1)
    have h₁ : (j.1 (g • (w.1, w.2.1))).1 = g • (j.1 (w.1, w.2.1)).1 := congrArg Prod.fst h
    have h₂ : (j.1 (g • (w.1, w.2.1))).2 = g • (j.1 (w.1, w.2.1)).2 := congrArg Prod.snd h
    exact Prod.ext h₁ (Prod.ext h₂ rfl)⟩

variable (U) in
/-- It is an open embedding when the given one is. -/
theorem isOpenEmbedding_stabilise (hj : IsOpenEmbedding j.1) :
    IsOpenEmbedding (stabilise U j).1 :=
  (Homeomorph.prodAssoc (Suspended G Y b) W U).isOpenEmbedding.comp
    ((hj.prodMap (IsOpenEmbedding.id (X := U))).comp
      (Homeomorph.prodAssoc (Suspended G X a) V U).symm.isOpenEmbedding)

end embedding

section frames

variable {G U V W X Y H P Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] [TopologicalSpace U] [MulAction G U] [ContinuousSMul G U] {a b : ℕ}
  {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q}
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
    j.1 F)

variable (U) in
/-- The frames over the product of the embedding with the representation. -/
def timesFrames (p : σ.PullbackFrames (compFst (V := U) (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))) :
    τ.PullbackFrames (compFst (V := U) (compFst (V := W)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))) :=
  ⟨((timesMap j U).1 p.1.1, (F ⟨(p.1.1.1, p.1.2), p.2⟩).1.2),
    (congrArg (fun z : Suspended G Y b × W => z.1.1)
      (hF.proj_map ⟨(p.1.1.1, p.1.2), p.2⟩).symm).trans (F ⟨(p.1.1.1, p.1.2), p.2⟩).2⟩

variable (U) in
/-- They are an isomorphism of the twistings. -/
theorem isBundleMap_timesFrames : IsBundleMap
    (σ.pullback (compFst (V := U) (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))))
    (τ.pullback (compFst (V := U) (compFst (V := W)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))))
    (timesMap j U).1 (timesFrames U hF) where
  continuous_map := by
    have h : Continuous fun p : σ.PullbackFrames (compFst (V := U) (compFst (V := V)
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) =>
        (⟨(p.1.1.1, p.1.2), p.2⟩ : σ.PullbackFrames (compFst (V := V)
          (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) :=
      Continuous.subtype_mk (by fun_prop) _
    exact Continuous.subtype_mk (((timesMap j U).1.continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (hF.continuous_map.comp h)))) _
  proj_map _ := rfl
  map_act p u := Subtype.ext (Prod.ext rfl (congrArg (fun z => z.1.2)
    (hF.map_act ⟨(p.1.1.1, p.1.2), p.2⟩ u)))
  map_smul g p := Subtype.ext (Prod.ext ((timesMap j U).2 g p.1.1) (congrArg (fun z => z.1.2)
    (hF.map_smul g ⟨(p.1.1.1, p.1.2), p.2⟩)))

variable (U) in
/-- The same frames over the embedding with one more representation. -/
def stabiliseFrames (p : σ.PullbackFrames (compFst (V := V × U)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) :
    τ.PullbackFrames (compFst (V := W × U)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) :=
  ⟨((stabilise U j).1 p.1.1, (F ⟨((p.1.1.1, p.1.1.2.1), p.1.2), p.2⟩).1.2),
    (congrArg (fun z : Suspended G Y b × W => z.1.1)
      (hF.proj_map ⟨((p.1.1.1, p.1.1.2.1), p.1.2), p.2⟩).symm).trans
        (F ⟨((p.1.1.1, p.1.1.2.1), p.1.2), p.2⟩).2⟩

variable (U) in
/-- They are an isomorphism of the twistings. -/
theorem isBundleMap_stabilise : IsBundleMap
    (σ.pullback (compFst (V := V × U) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := W × U) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
    (stabilise U j).1 (stabiliseFrames U hF) where
  continuous_map := by
    have h : Continuous fun p : σ.PullbackFrames (compFst (V := V × U)
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) =>
        (⟨((p.1.1.1, p.1.1.2.1), p.1.2), p.2⟩ : σ.PullbackFrames (compFst (V := V)
          (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) :=
      Continuous.subtype_mk (by fun_prop) _
    exact Continuous.subtype_mk (((stabilise U j).1.continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (hF.continuous_map.comp h)))) _
  proj_map _ := rfl
  map_act p u := Subtype.ext (Prod.ext rfl (congrArg (fun z => z.1.2)
    (hF.map_act ⟨((p.1.1.1, p.1.1.2.1), p.1.2), p.2⟩ u)))
  map_smul g p := Subtype.ext (Prod.ext ((stabilise U j).2 g p.1.1) (congrArg (fun z => z.1.2)
    (hF.map_smul g ⟨((p.1.1.1, p.1.1.2.1), p.1.2), p.2⟩)))

end frames

end KTheory.KOrientation
