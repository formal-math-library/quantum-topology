/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Embedding
import Canon.Lemmas.KTheory.PushForward.Formula
import Canon.Lemmas.KTheory.PushForward.Morita
import Canon.Lemmas.KTheory.PushForward.Values

/-!
# The push-forward along an embedding with trivial normal bundle

For a `K`-orientation given by an open embedding of `X × ℝᵃ × V` in `Y × ℝᵇ × W`, the push-forward
is the Thom homomorphism of `V`, the extension by zero and the inverse of the Thom isomorphism of
`W`.

## Main results

* `KTheory.KOrientation.pushforward_ofEmbedding_eq_iff`: this description.
-/

noncomputable section

open Topology

namespace KTheory.KOrientation

open CompactOperatorBundle

variable {G V X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  (c : EquivariantMap G O.normal.Total V)
  (j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × O.Thickening))
  (hjc : ∀ w, O.tube.1 w = j.1 (O.normal.coordinates a c w))
  [ContinuousSMul G Y] [T2Space Y] {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q]
  [MulAction G Q] (σ : CompactOperatorBundle G X H P) (τ : CompactOperatorBundle G Y H Q)
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames
      (compFst (V := O.Thickening) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := O.Thickening)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))) j.1 F)

/-- The identification of the twistings on the tubular neighbourhood that a map of twistings over
`j` gives. -/
def tubeFrames (p : σ.PullbackFrames (O.normal.toBase a)) : τ.PullbackFrames O.tubeToBase :=
  ⟨(p.1.1, (F ⟨(O.normal.coordinates a c p.1.1, p.1.2), p.2⟩).1.2),
    (congrArg (fun z : Suspended G Y b × O.Thickening => z.1.1) ((hjc p.1.1).trans
      (hF.proj_map ⟨(O.normal.coordinates a c p.1.1, p.1.2), p.2⟩).symm)).trans
        (F ⟨(O.normal.coordinates a c p.1.1, p.1.2), p.2⟩).2⟩

omit [T2Space Y] in
/-- It is an isomorphism of the two twistings. -/
theorem isBundleMap_tubeFrames :
    IsBundleMap (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase) id
      (O.tubeFrames c j hjc σ τ hF) where
  continuous_map := by
    refine Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (hF.continuous_map.comp
        (O.normal.isBundleMap_coordinates a c σ).continuous_map)))) _
  proj_map _ := rfl
  map_act p u := by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg (fun z => z.1.2) (hF.map_act ⟨(O.normal.coordinates a c p.1.1, p.1.2), p.2⟩ u)
  map_smul g p := by
    let C (w : σ.PullbackFrames (O.normal.toBase a)) :
        σ.PullbackFrames (compFst (V := V)
          (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) :=
      ⟨(O.normal.coordinates a c w.1.1, w.1.2), w.2⟩
    have hC : C (g • p) = g • C p := (O.normal.isBundleMap_coordinates a c σ).map_smul g p
    exact Subtype.ext (Prod.ext rfl ((congrArg (fun z => (F z).1.2) hC).trans
      (congrArg (fun z => z.1.2) (hF.map_smul g (C p)))))

variable [T2Space V] [AddCommGroup V] [Module ℝ V] {q : V → ℝ} (S : SpinorModule G V q)
  (hc : IsProperMap c.1)

/-- **The push-forward in coordinates.**  When the Thom class of the normal bundle is the pull-back
of that of `V`, and `j` the tubular neighbourhood in the coordinates `X × ℝᵃ × V`, the push-forward
is the Thom homomorphism of `V`, the push-forward along `j` and the inverse of the Thom isomorphism
of the thickening. -/
theorem pushforward_eq_iff_of_coordinate
    (hN : O.normal.thomClass = (isBundleMap_trivial c).twistedMap hc S.compactThomClass)
    (hco : IsHomeomorph (O.normal.coordinates a c)) (hj : IsOpenEmbedding j.1)
    (x : σ.TwistedKDegree a) (y : τ.TwistedKDegree b) :
    O.pushforward σ τ (.ofIsBundleMap (O.isBundleMap_tubeFrames c j hjc σ τ hF)) x = y ↔
      (τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) O.spinors y).1 =
        hF.push hj
          (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x).1 := by
  refine (O.pushforward_eq_iff σ τ _ x y).trans (Subtype.ext_iff.trans (Eq.congr_right ?_))
  have h₁ := congrArg Subtype.val ((MoritaEquivalence.equiv_ofIsBundleMap
    (O.isBundleMap_tubeFrames c j hjc σ τ hF) (O.normal.thomHom a σ x)))
  have h₂ := congrArg Subtype.val (O.normal.thomHom_eq a c hc σ S hN x)
  have hC : IsBundleMap (σ.pullback (O.normal.toBase a)) (σ.pullback (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))) (O.normal.coordinates a c)
      fun w => ⟨(O.normal.coordinates a c w.1.1, w.1.2), w.2⟩ :=
    ⟨(O.normal.isBundleMap_coordinates a c σ).continuous_map, fun _ => rfl, fun _ _ => rfl,
      fun g w => (O.normal.isBundleMap_coordinates a c σ).map_smul g w⟩
  have h₃ := IsBundleMap.push_push_k0Map (τ.isBundleMap_frameMap O.tubeToBase
    (compFst (V := O.Thickening) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))
    O.tube fun _ => rfl) O.isOpenEmbedding_tube (O.isBundleMap_tubeFrames c j hjc σ τ hF) .id hF hj
    hC hco (fun w => ?_) (O.normal.isBundleMap_coordinates a c σ)
    (O.normal.isProperMap_coordinates a c hc) (fun _ => rfl)
    (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x).1
  · exact (congrArg ((τ.isBundleMap_frameMap O.tubeToBase (compFst (V := O.Thickening)
      (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) O.tube fun _ => rfl).push
        O.isOpenEmbedding_tube) (h₁.trans (congrArg
          ((O.isBundleMap_tubeFrames c j hjc σ τ hF).push .id) h₂))).trans h₃
  · exact Subtype.ext (Prod.ext ((hjc w.1.1).trans
      (hF.proj_map ⟨(O.normal.coordinates a c w.1.1, w.1.2), w.2⟩).symm) rfl)

section ofEmbedding

variable {W : Type} [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W] {r : W → ℝ}
  (T : SpinorModule G W r) {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)}
  (hj : IsOpenEmbedding j.1) (h₀ : ∀ x t, (j.1 ((x, t), 0)).1.1 = f.1 x)
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
    j.1 F)

/-- **The push-forward along an embedding with trivial normal bundle** `V` is the Thom homomorphism
of `V`, the push-forward along the open embedding and the inverse of the Thom isomorphism of `W`. -/
theorem pushforward_ofEmbedding_eq_iff (x : σ.TwistedKDegree a) (y : τ.TwistedKDegree b) :
    (ofEmbedding S T j hj h₀).pushforward σ τ
        (.ofIsBundleMap ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames
          (KOrientedBundle.productCoordinate S) j (fun _ => rfl) σ τ hF)) x = y ↔
      (τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) T y).1 =
        hF.push hj
          (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x).1 := by
  -- with the statement known, its types are compared, not computed
  have h := pushforward_eq_iff_of_coordinate (ofEmbedding S T j hj h₀)
    (KOrientedBundle.productCoordinate S) j (fun _ => rfl) σ τ hF S
    (KOrientedBundle.isProperMap_productCoordinate S) rfl (isHomeomorph_splitTotal S a) hj x y
  exact h

end ofEmbedding

end KTheory.KOrientation
