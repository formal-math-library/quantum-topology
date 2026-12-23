/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.HQFT.GluingBordism
import Canon.Lemmas.LinearAlgebra.MaslovEquiv

/-!
# Subspaces carried through glued X-cobordisms

Subspaces of the first cohomology of the bases are carried through a glued X-cobordism piece by
piece.  Maslov indices do not change under diffeomorphisms that preserve the orientations.

## Main results

* `ShortProofs.SurgeryHQFT.map_comap_gluing₀`, `ShortProofs.SurgeryHQFT.map_comap_gluing₁`:
  subspaces carried through a gluing.
* `ShortProofs.SurgeryHQFT.maslovIndexB_map_diffeomorph`: the index under a diffeomorphism.
-/

open Set Function Manifold AlgebraicTopology HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Diffeomorph

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]

/-- Restriction along a diffeomorphism is bijective. -/
theorem bijective_map_diffeomorph (e : A ≃ₘ⟮𝓡 2, 𝓡 2⟯ B) :
    Bijective (singularCohomologyB.map ℝ ℝ 1 (⟨e, e.continuous⟩ : C(A, B))) := by
  refine ⟨LeftInverse.injective
    (g := singularCohomologyB.map ℝ ℝ 1 (⟨e.symm, e.symm.continuous⟩ : C(B, A))) fun c => ?_,
    RightInverse.surjective
      (g := singularCohomologyB.map ℝ ℝ 1 (⟨e.symm, e.symm.continuous⟩ : C(B, A))) fun c => ?_⟩
  all_goals rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  · rw [show (⟨e, e.continuous⟩ : C(A, B)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id B
      from ContinuousMap.ext e.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  · rw [show (⟨e.symm, e.symm.continuous⟩ : C(B, A)).comp ⟨e, e.continuous⟩ = ContinuousMap.id A
      from ContinuousMap.ext e.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply]

/-- Restriction in two steps, for images. -/
theorem map_map_diffeomorph {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (a : C(A, B)) (b : C(B, Z)) (c : C(A, Z)) (h : ∀ m, b (a m) = c m)
    (L : Submodule ℝ (singularCohomologyB ℝ Z ℝ 1)) :
    (L.map (singularCohomologyB.map ℝ ℝ 1 b)).map (singularCohomologyB.map ℝ ℝ 1 a) =
      L.map (singularCohomologyB.map ℝ ℝ 1 c) := by
  obtain rfl : b.comp a = c := ContinuousMap.ext h
  rw [← Submodule.map_comp, ← singularCohomologyB.map_comp]

end Diffeomorph

/-- The Maslov index of subspaces restricted along a diffeomorphism preserving orientations. -/
theorem maslovIndexB_map_diffeomorph {T U : BordismB.ClosedOrientedManifold 2}
    (g : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.carrier) (hg : T.orientation.Preserves U.orientation g)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.carrier ℝ 1)}
    {β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.carrier ℝ 1)}
    (hβ : T.IsCupPairing (p := 1) (q := 1) ℝ β) (hβ' : U.IsCupPairing (p := 1) (q := 1) ℝ β')
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ U.carrier ℝ 1)) :
    β.maslovIndexB (L₁.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩))
        (L₂.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩))
        (L₃.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)) =
      β'.maslovIndexB L₁ L₂ L₃ := by
  have h : β.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)
      (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = β' :=
    LinearMap.ext fun a => LinearMap.ext fun b => hβ.apply_map_map (k := 1) hβ' g hg a b
  rw [← h, LinearMap.BilinForm.maslovIndexB_compl₁₂ β _ (bijective_map_diffeomorph g)]

section Gluing

variable {A B W : XCobordism.{0} X x 2} {f : A.xBase₁.XHomeomorph B.xBase₀}
  (g : XCobordism.Gluing A B W f)

/-- The forward carrying through the bordism under an X-cobordism. -/
theorem pushLagrangian_eq_map_comap (W : XCobordism.{0} X x 2)
    (L : Submodule ℝ (singularCohomologyB ℝ W.xBase₀.M ℝ 1)) :
    (cobordismBordism W).pushLagrangian L =
      (L.comap (singularCohomologyB.map ℝ ℝ 1
          (⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ : C(W.xBase₀.M, W.W)))).map
        (singularCohomologyB.map ℝ ℝ 1
          (⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ : C(W.xBase₁.M, W.W))) := by
  refine congrArg₂ (fun (p : C(W.xBase₀.M, W.W)) (q : C(W.xBase₁.M, W.W)) =>
    (L.comap (singularCohomologyB.map ℝ ℝ 1 p)).map (singularCohomologyB.map ℝ ℝ 1 q)) ?_ ?_
  exacts [ContinuousMap.ext (cobordismBordism_inCollar W),
    ContinuousMap.ext (cobordismBordism_outCollar W)]

/-- The backward carrying through the bordism under an X-cobordism. -/
theorem pullLagrangian_eq_map_comap (W : XCobordism.{0} X x 2)
    (L : Submodule ℝ (singularCohomologyB ℝ W.xBase₁.M ℝ 1)) :
    (cobordismBordism W).pullLagrangian L =
      (L.comap (singularCohomologyB.map ℝ ℝ 1
          (⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ : C(W.xBase₁.M, W.W)))).map
        (singularCohomologyB.map ℝ ℝ 1
          (⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ : C(W.xBase₀.M, W.W))) := by
  refine congrArg₂ (fun (p : C(W.xBase₀.M, W.W)) (q : C(W.xBase₁.M, W.W)) =>
    (L.comap (singularCohomologyB.map ℝ ℝ 1 q)).map (singularCohomologyB.map ℝ ℝ 1 p)) ?_ ?_
  exacts [ContinuousMap.ext (cobordismBordism_inCollar W),
    ContinuousMap.ext (cobordismBordism_outCollar W)]

include g in
/-- **Subspaces carried forwards through a gluing.** -/
theorem map_comap_gluing₁ (L : Submodule ℝ (singularCohomologyB ℝ W.xBase₀.M ℝ 1)) :
    ((cobordismBordism W).pushLagrangian L).map (singularCohomologyB.map ℝ ℝ 1
        (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ :
          C(B.xBase₁.M, W.xBase₁.M))) =
      (cobordismBordism B).pushLagrangian
        (((cobordismBordism A).pushLagrangian (L.map (singularCohomologyB.map ℝ ℝ 1
            (⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩ :
              C(A.xBase₀.M, W.xBase₀.M))))).comap
          (singularCohomologyB.map ℝ ℝ 1
            (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(A.xBase₁.M, B.xBase₀.M)))) := by
  obtain ⟨j₀, j₁, hj, -⟩ := exists_bordismGluing g isClosed_empty (disjoint_bot_left (a := _))
  set L' := L.map (singularCohomologyB.map ℝ ℝ 1
    (⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩ : C(A.xBase₀.M, W.xBase₀.M)))
  refine Eq.trans ?_ ((hj.pushLagrangian_eq L').trans ?_)
  · show ((L.comap (singularCohomologyB.map ℝ ℝ 1 (cobordismBordism W).inEnd)).map
      (singularCohomologyB.map ℝ ℝ 1 (cobordismBordism W).outEnd)).map _ =
      (L'.comap (singularCohomologyB.map ℝ ℝ 1 (gluedBordism g).inEnd)).map
        (singularCohomologyB.map ℝ ℝ 1 (gluedBordism g).outEnd)
    refine (map_map_diffeomorph
      (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ : C(B.xBase₁.M, W.xBase₁.M))
      (cobordismBordism W).outEnd (gluedBordism g).outEnd (fun m =>
      ((cobordismBordism_outCollar W _).trans (g.incl₁_comp m).symm).trans
        (gluedBordism_outCollar g m).symm) _).trans ?_
    refine congrArg (Submodule.map _) ?_
    refine (congrArg (Submodule.comap _) (Submodule.comap_map_eq_of_injective
      (bijective_map_diffeomorph g.base₀.toDiffeomorph).1 L).symm).trans ?_
    exact comap_comap_map (cobordismBordism W).inEnd
      (⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩ : C(A.xBase₀.M, W.xBase₀.M))
      (gluedBordism g).inEnd (fun m =>
      ((cobordismBordism_inCollar W _).trans (g.incl₀_comp m).symm).trans
        (gluedBordism_inCollar g m).symm) L'
  · show (((cobordismBordism A).pushLagrangian L').comap
      (singularCohomologyB.map ℝ ℝ 1 (attachedBordism f).inEnd)).map
      (singularCohomologyB.map ℝ ℝ 1 (attachedBordism f).outEnd) = _
    exact congrArg (Submodule.map _) (comap_comap_map (cobordismBordism B).inEnd
      (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(A.xBase₁.M, B.xBase₀.M))
      (attachedBordism f).inEnd (fun m => rfl) _).symm

include g in
/-- **Subspaces carried backwards through a gluing.** -/
theorem map_comap_gluing₀ (L : Submodule ℝ (singularCohomologyB ℝ W.xBase₁.M ℝ 1)) :
    ((cobordismBordism W).pullLagrangian L).map (singularCohomologyB.map ℝ ℝ 1
        (⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩ :
          C(A.xBase₀.M, W.xBase₀.M))) =
      (cobordismBordism A).pullLagrangian
        (((cobordismBordism B).pullLagrangian (L.map (singularCohomologyB.map ℝ ℝ 1
            (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ :
              C(B.xBase₁.M, W.xBase₁.M))))).map
          (singularCohomologyB.map ℝ ℝ 1
            (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(A.xBase₁.M, B.xBase₀.M)))) := by
  obtain ⟨j₀, j₁, hj, -⟩ := exists_bordismGluing g isClosed_empty (disjoint_bot_left (a := _))
  set L' := L.map (singularCohomologyB.map ℝ ℝ 1
    (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ : C(B.xBase₁.M, W.xBase₁.M)))
  refine Eq.trans ?_ ((hj.pullLagrangian_eq L').trans ?_)
  · show ((L.comap (singularCohomologyB.map ℝ ℝ 1 (cobordismBordism W).outEnd)).map
      (singularCohomologyB.map ℝ ℝ 1 (cobordismBordism W).inEnd)).map _ =
      (L'.comap (singularCohomologyB.map ℝ ℝ 1 (gluedBordism g).outEnd)).map
        (singularCohomologyB.map ℝ ℝ 1 (gluedBordism g).inEnd)
    refine (map_map_diffeomorph
      (⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩ : C(A.xBase₀.M, W.xBase₀.M))
      (cobordismBordism W).inEnd (gluedBordism g).inEnd (fun m =>
      ((cobordismBordism_inCollar W _).trans (g.incl₀_comp m).symm).trans
        (gluedBordism_inCollar g m).symm) _).trans ?_
    refine congrArg (Submodule.map _) ?_
    refine (congrArg (Submodule.comap _) (Submodule.comap_map_eq_of_injective
      (bijective_map_diffeomorph g.base₁.toDiffeomorph).1 L).symm).trans ?_
    exact comap_comap_map (cobordismBordism W).outEnd
      (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ : C(B.xBase₁.M, W.xBase₁.M))
      (gluedBordism g).outEnd (fun m =>
      ((cobordismBordism_outCollar W _).trans (g.incl₁_comp m).symm).trans
        (gluedBordism_outCollar g m).symm) L'
  · refine congrArg _ ?_
    show (L'.comap (singularCohomologyB.map ℝ ℝ 1 (attachedBordism f).outEnd)).map
      (singularCohomologyB.map ℝ ℝ 1 (attachedBordism f).inEnd) = _
    exact (map_map_diffeomorph
      (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(A.xBase₁.M, B.xBase₀.M))
      (cobordismBordism B).inEnd (attachedBordism f).inEnd (fun m => rfl) _).symm

end Gluing

end ShortProofs.SurgeryHQFT

end
