/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutTwist
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.SelfGlueing
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor

/-!
# Components along a cut beside another surface

A surface is cut along a curve and glued to a second surface at a point off the curve.  The glued
surface is cut along the same curve, and the components of its vectors along the curve are those of
the first surface.

## Main results

* `FarTopology.ConformalBlocks.exists_pairComponent_cutComponent`: the components.
* `FarTopology.ConformalBlocks.pairEmbedding_tmul_eq_zero_iff`: embedded tensors that vanish.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] {A B A' B' Z Z' : Labeled Λ}
  {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
  {a' : A'.toMarkedSurface.points} {b' : B'.toMarkedSurface.points}
  {c : _} {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}
  {c' : _} {G' : (A'.toMarkedSurface.union B'.toMarkedSurface).Glueing (sumInl _ _ a')
    (sumInr _ _ b') c' Z'.toMarkedSurface}

/-- Glued morphisms carry corresponding labels over. -/
theorem IsPairLabelling.of_isGluedMorphism (h : IsPairLabelling G) (f : A ⟶ A') (g : B ⟶ B')
    (k : Z ⟶ Z') (hA : A'.label a' = A.label a)
    (hk : G.IsGluedMorphism G' (Morphism.sum f.toMorphism g.toMorphism) k.toMorphism) :
    IsPairLabelling G' := by
  have h1 := preservesLabels_of_isGluedMorphism hk k.preservesLabels (A.label a)
  have h2 := preservesLabels_sum f g
  obtain ⟨φ, hφ⟩ := Quot.exists_rep (Morphism.sum f.toMorphism g.toMorphism).isotopyClass
  intro x
  obtain ⟨y, rfl⟩ : ∃ y : (A.toMarkedSurface.union B.toMarkedSurface).points,
      ⟨φ.1 y, (φ.2.apply_mem_points_iff _).2 y.2⟩ = x :=
    ⟨⟨φ.1.symm x, (φ.2.symm.apply_mem_points_iff x).2 x.2⟩, Subtype.ext (φ.1.apply_symm_apply _)⟩
  rw [hA]
  exact (h1 φ hφ y).trans ((h y).trans (h2 φ hφ y).symm)

/-- An embedded tensor vanishes only with one of its factors. -/
theorem pairEmbedding_tmul_eq_zero_iff [Finite Λ] {V : BordismB.ModularFunctor Λ}
    (h : IsPairLabelling G) (y : V.obj A) {t : V.obj B} (ht : t ≠ 0) :
    pairEmbedding V h (y ⊗ₜ[ℂ] t) = 0 ↔ y = 0 := by
  refine ⟨fun h0 => by_contra fun hy => SatakeTheory.tmul_ne_zero (k := ℂ) hy ht ?_, fun h0 => ?_⟩
  · rw [← pairComponent_pairEmbedding h (y ⊗ₜ[ℂ] t), h0, map_zero]
  · rw [h0, TensorProduct.zero_tmul, map_zero]

section Cut

variable {A K Z : Labeled Λ} {a : A.toMarkedSurface.points} {k : K.toMarkedSurface.points}
  (D : SurfaceCut A.toMarkedSurface) (D' : SurfaceCut Z.toMarkedSurface)
  {c : _} {H : (A.toMarkedSurface.union K.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ k) c
    Z.toMarkedSurface} {r : D.target.points}
  {cT : _} {HT : (D.target.union K.toMarkedSurface).Glueing (sumInl _ _ r) (sumInr _ _ k) cT
    D'.target} {r₀ : D.source.points}
  {cS : _} {HS : (D.source.union K.toMarkedSurface).Glueing (sumInl _ _ r₀) (sumInr _ _ k) cS
    D'.source}

omit [LabelSet Λ] in
/-- The identity beside a diffeomorphism. -/
theorem isGluedMorphism_pushHom (hr : D.diffeo.1 a = r)
    (hT : ∀ y ∉ Set.range H.seam,
      HT.collapse (D'.diffeo.1 y) = Sum.map D.diffeo.1 id (H.collapse y)) :
    H.IsGluedMorphism HT (Morphism.sum (pushHom D.diffeo A.label 0).toMorphism
      (𝟙 K : K ⟶ K).toMorphism) (pushHom D'.diffeo Z.label 0).toMorphism := by
  refine ⟨rfl, D.diffeo.sum (idDiffeo _), D'.diffeo, rfl, rfl, ?_, rfl, hT⟩
  exact congrArg Sum.inl hr

variable [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- **The components along a cut beside another surface.** -/
theorem exists_pairComponent_cutComponent (h : IsPairLabelling H) (hr : D.diffeo.1 a = r)
    (hT : ∀ y ∉ Set.range H.seam,
      HT.collapse (D'.diffeo.1 y) = Sum.map D.diffeo.1 id (H.collapse y))
    (hr₀ : D.glueing.collapse r = r₀) (hp : HS.collapse D'.fst = Sum.inl D.fst.1)
    (hq : HS.collapse D'.snd = Sum.inl D.snd.1)
    (hcomm : ∀ y ∉ Set.range HT.seam, HT.collapse y ∉ Sum.inl '' Set.range D.glueing.seam →
      Sum.map D.glueing.collapse id (HT.collapse y) = HS.collapse (D'.glueing.collapse y)) (ν : Λ) :
    ∃ hS : IsPairLabelling
        (A := Labeled.mk D.source (D.glueing.label (pushLabel D.diffeo A.label) ν)) (a := r₀)
        (B := K) (Z := Labeled.mk D'.source (D'.glueing.label (pushLabel D'.diffeo Z.label) ν)) HS,
      (∀ (y : V.obj A) (t : V.obj K),
        cutComponent V D' Z.label ν (pairEmbedding V h (y ⊗ₜ[ℂ] t)) =
          pairEmbedding V hS (cutComponent V D A.label ν y ⊗ₜ[ℂ] t)) ∧
      ∀ z : V.obj Z, pairComponent V hS (cutComponent V D' Z.label ν z) =
        TensorProduct.map (cutComponent V D A.label ν) LinearMap.id (pairComponent V h z) := by
  have hk := isGluedMorphism_pushHom D D' hr hT
  have hA : (Labeled.mk D.target (pushLabel D.diffeo A.label)).label r = A.label a :=
    (congrArg (pushLabel D.diffeo A.label) (Subtype.ext hr.symm)).trans
      (pushLabel_apply D.diffeo A.label a)
  have hT' := h.of_isGluedMorphism (pushHom D.diffeo A.label 0) (𝟙 K) (pushHom D'.diffeo Z.label 0)
    hA hk
  refine ⟨hT'.cut hr₀ hp hq hcomm ν, fun y t => ?_, fun z => ?_⟩
  · have h1 := pairEmbedding_natural (V := V) h hT' _ (𝟙 K) (pushHom D'.diffeo Z.label 0) hA hk
      (y ⊗ₜ t)
    refine (congrArg (fun w => V.glueIso D'.glueing _ w ν) h1).trans ?_
    refine Eq.trans ?_ (glueIso_pairEmbedding V hT' hr₀ hp hq hcomm ν _ t)
    rw [TensorProduct.map_tmul, V.map_id]
    rfl
  · have h1 := pairComponent_natural (V := V) h hT' _ (𝟙 K) (pushHom D'.diffeo Z.label 0) hA hk z
    refine (pairComponent_glueIso V hT' hr₀ hp hq hcomm ν _).trans ((congrArg _ h1).trans ?_)
    rw [V.map_id]
    exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) (pairComponent V h z)).symm

end Cut

end FarTopology.ConformalBlocks
