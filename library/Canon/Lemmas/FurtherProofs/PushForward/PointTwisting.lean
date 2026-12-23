/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.FHT.TwistedRepresentation
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.LimitValues
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.LineRetract
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.PointProduct

/-!
# Multiplying by a twisting of a point changes no group

The sections of the product of a twisting with a twisting of a point are the limit of their corners
at the finite-dimensional invariant subspaces `V` of the second fibre.  A class of such a corner is
one of the first twisting, through the representation on `V`.

## Main results

* `KTheory.CompactOperatorBundle.existsUnique_isProduct_point`: each class is the product of exactly
  one class with that of the trivial representation.
* `KTheory.CompactOperatorBundle.existsUnique_isProduct_character`: each class is the product of
  exactly one class with that of a twisted representation of dimension one.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X Y H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H₁ P₁}
  {σ₀ : CompactOperatorBundle G Y H₂ P₂} {τ' : CompactOperatorBundle G X H P}

/-- The products with the class of a trivial line are all classes, and each once. -/
theorem IsTrivialLine.existsUnique_k0Product {q : P₂} {π : G →* unitary (H₂ →L[ℂ] H₂)}
    {e : EquivariantIdempotent σ₀.action} {w v : Fin e.rank → H₂}
    (h : σ₀.IsTrivialLine q π e.rep e.matrix w v)
    (hπ : ∀ v, Continuous fun g => (π g : H₂ →L[ℂ] H₂) v) (ν : Pairing τ σ₀ τ' EquivariantMap.fst)
    (z : τ'.sectionsAction.k0) : ∃! x : τ.sectionsAction.k0,
      k0Product ν.isCommutingPair_leftMap x (equivariantK0.of e) =
        equivariantK0.map ν.sectionsMap ν.sectionsMap_unitAction z := by
  have hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1 :=
    (Homeomorph.prodUnique X Y).isHomeomorph
  obtain ⟨V₀, hV₀⟩ := h.exists_finiteInvariant
  have hW : ∀ V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π),
      Continuous V.matrixRep := fun V =>
    continuous_matrix fun i j => continuous_const.inner (hπ (V.vec j))
  have hL := AlgAction.isLimitCone_fixedCorner τ'.sectionsAction
    (fun V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π) =>
      fun _ : P₁ => ν.right V.1.starProjection)
    (fun V g c hc => ν.sectionsAction_mem_corner h.smul_frame V g c hc) (ν.corner_mono q)
    FiniteInvariant.directed fun c _ hε => ν.exists_mem_corner_norm_sub_lt hf hπ q c hε
  let P : τ.sectionsAction.k0 →+ equivariantK0 ν.productAction :=
    ((k0Product ν.isCommutingPair_leftMap).flip (equivariantK0.of e)).comp (AddSubgroup.subtype _)
  let Q : τ'.sectionsAction.k0 →+ equivariantK0 ν.productAction :=
    (equivariantK0.map ν.sectionsMap ν.sectionsMap_unitAction).comp (AddSubgroup.subtype _)
  let F : ∀ V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π),
      (ν.cornerAction h.smul_frame V).k0 →+ τ.sectionsAction.k0 := fun V =>
    ((flattenHom (ν.isMatrixEquivariant_sliceHom h.smul_frame V hf) (hW V)).comp
      (AddSubgroup.subtype _)).codRestrict _ fun y => flattenHom_mem_k0
        (ν.isMatrixEquivariant_sliceHom h.smul_frame V hf) (hW V) (fun _ _ _ => rfl) y
  have hQ : ∀ z, Q z = 0 → z = 0 := fun z hz =>
    ν.eq_zero_of_map_sectionsMap_eq_zero hf hz
  have hPQ : ∀ V y, P (F V y) = Q (AlgAction.k0Map _ (hL.equivariant_cone V) y) := fun V y =>
    ((ν.map_sectionsMap_eq hf h e.continuous_rep e.isIdempotentElem e.equivariant V (hW V)
      (hL.equivariant_cone V) y).trans (congrArg _ (idemClass_matrix e))).symm
  have hF : ∀ x, ∃ V, ∃ y : (ν.cornerAction h.smul_frame V).k0, ∀ V' (hV : V ≤ V'),
      F V' (AlgAction.k0Map _ (hL.equivariant_map hV) y) = x := fun x =>
    ⟨V₀, ⟨flattenHom (ν.isMatrixEquivariant_lineHom hf h hV₀) e.continuous_rep x,
      flattenHom_mem_k0 (ν.isMatrixEquivariant_lineHom hf h hV₀) e.continuous_rep
        (fun _ _ _ => rfl) x⟩, fun V' hV => Subtype.ext (ν.flattenHom_lineHom hf h hV₀ hV
          e.continuous_rep (hW V') (hL.equivariant_map hV) x)⟩
  exact hL.existsUnique_eq P Q hQ F hPQ hF z

/-- **Multiplying by a twisting of a point changes no group**: every class of rank zero is the
product of exactly one class of rank zero with the class of the trivial representation. -/
theorem existsUnique_isProduct_point (ν : Pairing τ σ₀ τ' EquivariantMap.fst)
    {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    {z : equivariantK0 τ'.action} (hz : z ∈ τ'.twistedK) :
    ∃! x : equivariantK0 τ.action, x ∈ τ.twistedK ∧ ν.IsProduct x c₀ z := by
  have hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1 :=
    (Homeomorph.prodUnique X Y).isHomeomorph
  have hc := hc₀.augmentation_eq_zero
  obtain ⟨q, π, e, w, v, hπ, h, rfl⟩ := hc₀.exists_isTrivialLine
  obtain ⟨z', rfl⟩ := exists_sectionsAction_k0_eq hz
  obtain ⟨x, hx, hx'⟩ := h.existsUnique_k0Product hπ ν z'
  refine ⟨x.1, ⟨(τ.twistedKEquiv x).2,
    (ν.isProduct_iff hf (τ.twistedKEquiv x).2 hc _).2 hx⟩, fun x₁ hx₁ => ?_⟩
  obtain ⟨x', rfl⟩ := exists_sectionsAction_k0_eq hx₁.1
  exact congrArg Subtype.val (hx' x' ((ν.isProduct_iff hf hx₁.1 hc _).1 hx₁.2))

/-- **Multiplying by the class of a twisted representation of dimension one** of a point changes no
group: every twisted class is the product of exactly one with it. -/
theorem existsUnique_isProduct_character (ν : Pairing τ σ₀ τ' EquivariantMap.fst) {p : P₂}
    {χ : σ₀.FrameExtension p →* Matrix (Fin 1) (Fin 1) ℂ} {c : σ₀.twistedK}
    (hc : σ₀.IsRepresentationClass p χ c) (z : τ'.twistedK) :
    ∃! x : τ.twistedK, ν.IsProduct x.1 c.1 z.1 := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_isProduct_point ν hc.isSplitRepresentationClass_one z.2
  exact ⟨⟨x, hx.1⟩, hx.2, fun y hy => Subtype.ext (hx' y.1 ⟨y.2, hy⟩)⟩

end KTheory.CompactOperatorBundle
