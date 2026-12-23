/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnTube
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Weights
import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.ExtendedSurgery
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurgeredSpace

/-!
# The surgery theory with gluing anomaly on coloured cobordisms

The surgery theory with gluing anomaly is constructed with vectors for the coloured graphs that fill
surfaces.  These are the vectors of coloured cobordisms from the empty surface.

## Main results

* `FurtherTheory.GraphHQFT.isSurgeryExtendedHQFT_of_byInputs`: the constructed theory is the surgery
  theory.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT AlgebraicTopology
open ShortProofs.SurgeryHQFT
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

omit [Field k] in
/-- A manifold with a surgery presentation is connected. -/
theorem SurgeryPresentation.connectedSpace {P : GGraph X x} (Q : SurgeryPresentation P) :
    ConnectedSpace P.space.W where
  toPreconnectedSpace := preconnectedSpace_of_isSurgeryMap Q.isSurgeryMap
  toNonempty := ⟨Q.surgery (Knot.stereoInv Q.viewpoint)⟩

omit [Field k] in
/-- **The linking matrix of the surgery link** of a presentation is that of its braid word. -/
theorem PlainPresentation.linkingMatrix_eq {P : GGraph X x} (Q : PlainPresentation φ P) :
    (Q.link.toSphere.linkingMatrix fun i => (Q.tube.corePair i).sphereLinkingNumber 0 1) =
      Matrix.of fun a b => ReshetikhinTuraev.linkingMatrix Q.word
        (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot a))
        (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot b)) := by
  ext a b
  by_cases h : a = b
  · subst h
    exact (if_pos rfl).trans (Q.framing_eq a)
  · exact (if_neg h).trans ((Knot.Link.sphereLinkingNumber_toSphere _ _ _).trans
      (FieldTheoryResults.SurgeryHQFT.linkingNumber_of_drawn (fun _ _ => Q.componentSlot_unique) Q.link_eq h))

/-- The weight of a composite of extended coloured graphs is that of the glued manifolds. -/
theorem exists_glued_of_isComposite {W : WeightedXCobordism X x} {P : W.base₀.Filling S φ}
    {Q : W.base₁.Filling S φ} (h : P.IsComposite (.ofXCobordism S φ W) Q) (hP : P.graph.IsUpright)
    (hQ : Q.graph.IsUpright) : ∃ D : ColouredFilling.Glued W.toXCobordism
      (P.toCobordism.filling ExtendedXSurface.isEmpty_empty hP)
      (Q.toCobordism.filling ExtendedXSurface.isEmpty_empty hQ),
      WeightedXCobordism.IsGluing
        (ColouredFilling.weighted (N := W.base₀) (P.toCobordism.filling _ hP) P.weight)
        W.forgetTarget
        (ColouredFilling.weighted (N := W.base₁) (Q.toCobordism.filling _ hQ) Q.weight)
        (ColouredFilling.seamIso (N := W.base₀) (P.toCobordism.filling _ hP) P.weight)
        D.gluing := by
  obtain ⟨⟨D⟩, β, hβ, hw⟩ := h
  obtain ⟨D'⟩ := D.nonempty_glued ExtendedXSurface.isEmpty_empty hP hQ
  have hid : ∀ {A : Type} [TopologicalSpace A] (a : C(A, A)) (_ : ∀ m, a m = m)
      (L : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)),
      L.map (singularCohomologyB.map ℝ ℝ 1 a) = L := fun a ha L => by
      rw [show a = ContinuousMap.id _ from ContinuousMap.ext ha, singularCohomologyB.map_id,
        Submodule.map_id]
  let P' := P.toCobordism.filling ExtendedXSurface.isEmpty_empty hP
  obtain ⟨β', hβ', -⟩ := (P'.weighted (N := W.base₀) P.weight).isLagrangian₁
  refine ⟨D', Submodule.map_bot _, (map_map_diffeomorph _ _ (ContinuousMap.id _) (fun m => ?_)
    W.lagrangian₁).trans (hid _ (fun _ => rfl) _), β', hβ',
      hw.trans (congrArg (P.weight + W.weight - ·) ?_)⟩
  · exact (congrArg Q.target.toDiffeomorph.symm (D'.target_eq m).symm).trans
      (Q.target.toDiffeomorph.symm_apply_apply m)
  refine Eq.trans ?_ (maslovIndexB_map_diffeomorph (T := toClosedSurface W.toXCobordism.xBase₀)
    (U := toClosedSurface P'.toXGraph.bare.xBase₁) P.target.toDiffeomorph
    ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 P.target.isPreserving) hβ hβ' _ _ _)
  refine congr (congrArg₂ β.maslovIndexB ?_ ?_) ?_
  · refine Eq.trans ?_ (map_map_diffeomorph _ _ ⟨P.target.toFun,
      P.space.isClosedEmbedding₁.continuous.comp P.target.toDiffeomorph.continuous⟩
        (fun _ => rfl) _).symm
    refine congrArg (Submodule.map (ExtendedColouredXGraph.restrict P.target)) ?_
    exact (comap_comap_comp ⟨P.space.incl₀, P.space.isClosedEmbedding₀.continuous⟩
      ⟨P.source.toDiffeomorph, P.source.toDiffeomorph.continuous⟩ ⊥).symm.trans
        (congrArg (Submodule.comap _)
          (LinearMap.ker_eq_bot.2 (bijective_map_diffeomorph P.source.toDiffeomorph).1))
  · exact (hid _ (fun _ => rfl) _).symm.trans (map_map_diffeomorph _ _ (ContinuousMap.id _)
      P.target.toDiffeomorph.symm_apply_apply _).symm
  · exact (hid _ (fun _ => rfl) _).symm.trans (map_map_diffeomorph _ _ (ContinuousMap.id _)
      P.target.toDiffeomorph.symm_apply_apply _).symm

variable [PivotalCategoryB C] {D : k} {E : ExtendedHQFT X x k}

/-- **The constructed theory is the surgery theory** with gluing anomaly. -/
theorem isSurgeryExtendedHQFT_of_byInputs
    (h : ShortProofs.SurgeryHQFT.IsSurgeryExtendedHQFT S D φ E) :
    DefectTQFT.IsSurgeryExtendedHQFT S D φ E := by
  obtain ⟨V, hspan, hglue, hunion, hclosed⟩ := exists_vectors h
  refine ⟨h.1, h.2.1, h.2.2.1, fun {M} P hP => V (N := M)
    (P.toCobordism.filling ExtendedXSurface.isEmpty_empty hP) P.weight, fun M => ?_,
    fun W P hP Q hQ hc => ?_, fun {M N L} U P hP P' hP' Q hQ hc => ?_, fun P hP Q T N J hJ => ?_⟩
  · refine top_le_iff.1 ((hspan M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, n, rfl⟩
    let Q : M.Filling S φ :=
      { toCobordism := P.cobordism (ExtendedXSurface.isEmpty_empty (X := X) (x := x)), weight := n }
    exact ⟨Q, P.isFilling.2, congrArg (V (N := M) · n) (P.filling_cobordism _).symm⟩
  · obtain ⟨D, hD⟩ := exists_glued_of_isComposite hc hP hQ
    exact hglue W _ P.weight _ Q.weight D hD
  · obtain ⟨⟨U₀, U₁, hi, hj, ⟨D⟩⟩, hw⟩ := hc
    obtain ⟨D'⟩ := D.nonempty_joined hi hj ExtendedXSurface.isEmpty_empty
      ExtendedXSurface.isEmpty_empty ExtendedXSurface.isEmpty_empty hP hP' hQ
    let Q' : ColouredFilling S φ L.toXManifold :=
      Q.toCobordism.filling ExtendedXSurface.isEmpty_empty hQ
    have h := hunion U _ P.weight _ P'.weight Q' D'
    exact (congrArg (fun n => E.tensorIso U (V Q' n)) hw).trans h
  · refine (hclosed (N := ExtendedXSurface.empty X x)
      (P.toCobordism.filling ExtendedXSurface.isEmpty_empty hP) P.weight
      ExtendedXSurface.isEmpty_empty Q.connectedSpace h.2.1.2.2.1 Q T N J hJ).trans ?_
    exact congrArg (fun A : Matrix _ _ ℤ => (_ / _) ^ (P.weight - (A.map Int.cast).signature) * _)
      (T.toPlainPresentation hP).linkingMatrix_eq.symm

end FurtherTheory.GraphHQFT
