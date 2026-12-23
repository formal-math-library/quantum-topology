import Canon.Bordism.DiffeoClass
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Oriented homeomorphism and oriented diffeomorphism of closed 3-manifolds

Two closed oriented smooth 3-manifolds, connected or not, are related by a homeomorphism that
preserves the orientations (`Canon.AreOrientedHomeomorphic`) exactly when they are related by such
a diffeomorphism (`Manifold.Orientation.Diffeomorphic`).  For connected manifolds this is the
smoothing of homeomorphisms in dimension three; here it is applied to one component after another.

## Main results

* `Published.Links.ClosedOrientedManifold.areOrientedHomeomorphic_iff`: the two relations agree.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.ClosedOrientedManifold

open Canon (AreOrientedHomeomorphic IsTopologicallyOrientationPreserving)
open BordismB.ClosedOrientedManifold (ofOther)

/-- A closed manifold that is homeomorphic to the disjoint union of two closed manifolds is
diffeomorphic to the disjoint union of two manifolds homeomorphic to these, with orientations. -/
theorem exists_parts {Y Z X' : Canon.ClosedOrientedManifold 3}
    (h : AreOrientedHomeomorphic (Y.disjointUnion Z).orientation X'.orientation) :
    ∃ Y' Z' : Canon.ClosedOrientedManifold 3,
      AreOrientedHomeomorphic Y.orientation Y'.orientation ∧
      AreOrientedHomeomorphic Z.orientation Z'.orientation ∧
      (ofOther (Y'.disjointUnion Z')).orientation.Diffeomorphic (ofOther X').orientation := by
  obtain ⟨g, hg⟩ := h
  have hl : IsOpenEmbedding (g ∘ Sum.inl) := g.isOpenEmbedding.comp .inl
  have hr : IsOpenEmbedding (g ∘ Sum.inr) := g.isOpenEmbedding.comp .inr
  let U : Opens X'.carrier := ⟨range (g ∘ Sum.inl), hl.isOpen_range⟩
  let V : Opens X'.carrier := ⟨range (g ∘ Sum.inr), hr.isOpen_range⟩
  have hU : IsClosed (U : Set X'.carrier) := (isCompact_range hl.continuous).isClosed
  have hV : IsClosed (V : Set X'.carrier) := (isCompact_range hr.continuous).isClosed
  have hUV : IsCompl (U : Set X'.carrier) (V : Set X'.carrier) := by
    have e : (V : Set X'.carrier) = (U : Set X'.carrier)ᶜ := by
      change range (g ∘ Sum.inr) = (range (g ∘ Sum.inl))ᶜ
      rw [range_comp, range_comp, ← compl_range_inl, image_compl_eq g.bijective]
    exact e ▸ isCompl_compl
  obtain ⟨k, hk, ho⟩ := X'.exists_diffeomorph_parts hU hV hUV
  have hG : IsTopologicallyOrientationPreserving (Y.disjointUnion Z).orientation
      ((X'.part U hU).disjointUnion (X'.part V hV)).orientation
      (g.trans k.toHomeomorph.symm) :=
    (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (k.mdifferentiable (by simp)) ho).homeomorph_symm (f := k.toHomeomorph)
      |>.homeomorph_trans hg
  obtain ⟨h1, h2⟩ := Canon.isTopologicallyOrientationPreserving_sum_iff.1 hG
  refine ⟨X'.part U hU, X'.part V hV, ⟨hl.toIsEmbedding.toHomeomorph,
    Canon.isTopologicallyOrientationPreserving_inl_comp_iff.1 (Eq.mp (congrArg _ ?_) h1)⟩,
    ⟨hr.toIsEmbedding.toHomeomorph,
      Canon.isTopologicallyOrientationPreserving_inr_comp_iff.1 (Eq.mp (congrArg _ ?_) h2)⟩,
    ⟨k, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ho⟩⟩
  · funext y
    exact k.toHomeomorph.symm_apply_eq.2
      (congrFun hk (Sum.inl (hl.toIsEmbedding.toHomeomorph y))).symm
  · funext z
    exact k.toHomeomorph.symm_apply_eq.2
      (congrFun hk (Sum.inr (hr.toIsEmbedding.toHomeomorph z))).symm

/-- Closed oriented 3-manifolds with an orientation-preserving homeomorphism have an
orientation-preserving diffeomorphism. -/
theorem diffeomorphic_of_areOrientedHomeomorphic {X X' : Canon.ClosedOrientedManifold 3}
    (h : AreOrientedHomeomorphic X.orientation X'.orientation) :
    (ofOther X).orientation.Diffeomorphic (ofOther X').orientation := by
  revert X'
  refine Canon.ClosedOrientedManifold.induction_components (P := fun X => ∀ {X'},
    AreOrientedHomeomorphic X.orientation X'.orientation →
      (ofOther X).orientation.Diffeomorphic (ofOther X').orientation)
    (fun X hX X' h => ?_) (fun X Y Z hY hZ e he X' h => ?_) X
  · obtain ⟨g, -⟩ := h
    have hX' : IsEmpty X'.carrier := g.symm.toEquiv.isEmpty
    exact ⟨⟨g.toEquiv, fun x => hX.elim x, fun x => hX'.elim x⟩, fun x => hX.elim x⟩
  · have he' := (Manifold.Orientation.preserves_toOther_iff (ofOther (Y.disjointUnion Z)).orientation
      (ofOther X).orientation e).1 he
    obtain ⟨Y', Z', h1, h2, h3⟩ := exists_parts (Y := Y) (Z := Z) (AreOrientedHomeomorphic.trans
      ⟨e.toHomeomorph, Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
        (e.mdifferentiable (by simp)) he⟩ h)
    have hY' : ConnectedSpace Y'.carrier := by
      obtain ⟨f, -⟩ := h1
      exact f.surjective.connectedSpace f.continuous
    obtain ⟨f, hf⟩ := h1.exists_diffeomorph
    have h4 := BordismB.DiffeoClass.sum_congr (M := ofOther Y) (M' := ofOther Y')
      ⟨f, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hf⟩ (hZ h2)
    rw [← BordismB.ClosedOrientedManifold.ofOther_disjointUnion,
      ← BordismB.ClosedOrientedManifold.ofOther_disjointUnion] at h4
    exact (BordismB.DiffeoClass.setoid 3).trans ((BordismB.DiffeoClass.setoid 3).symm ⟨e, he'⟩)
      ((BordismB.DiffeoClass.setoid 3).trans h4 h3)

/-- Closed oriented 3-manifolds, connected or not, are oriented homeomorphic
(`Canon.AreOrientedHomeomorphic`) exactly when they are oriented diffeomorphic
(`Manifold.Orientation.Diffeomorphic`). -/
theorem areOrientedHomeomorphic_iff {M N : BordismB.ClosedOrientedManifold 3} :
    AreOrientedHomeomorphic M.toOther.orientation N.toOther.orientation ↔
      M.orientation.Diffeomorphic N.orientation :=
  ⟨diffeomorphic_of_areOrientedHomeomorphic, fun ⟨f, hf⟩ => ⟨f.toHomeomorph,
    Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (f.mdifferentiable (by simp)) ((M.orientation.preserves_toOther_iff N.orientation f).2 hf)⟩⟩

end Published.Links.ClosedOrientedManifold
