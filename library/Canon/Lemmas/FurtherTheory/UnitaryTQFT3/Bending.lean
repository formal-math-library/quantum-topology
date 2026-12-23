/-
Bent cylinders under diffeomorphisms, and the reverse of a bordism out of the empty manifold.
-/
import Canon.Bordism.GlueAlong
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.StableInvariance.BendIn

/-!
# Bent cylinders

The bent cylinder `∅ → M ⊔ M̄` is carried to the bent cylinder of another manifold by a
diffeomorphism, by the exchange of its two ends, and by the disjoint union of two of them.  A
diffeomorphism of bordisms out of the empty manifold needs to be compatible only with the
parametrisations of the boundaries to give an equation between classes.

## Main results

* `FurtherTheory.Bending.mk_comp_ofDiffeo_of_boundary`: the general criterion.
* `FurtherTheory.Bending.bentCylinder_map`, `FurtherTheory.Bending.bentCylinder_reverse`,
  `FurtherTheory.Bending.bentCylinder_sum`: the three equations.
* `FurtherTheory.Bending.reverse_eq_opposite_comp_evaluation`: a bordism out of the empty manifold
  read backwards is its opposite followed by the evaluation.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Bending

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A diffeomorphism of bordisms out of the empty manifold that restricts to `f` on the boundary
turns one class, followed by the class of `f`, into the other. -/
theorem mk_comp_ofDiffeo_of_boundary (S₁ : BordismB (empty m) M) (S₂ : BordismB (empty m) N)
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S₂.carrier)
    (hψ : S₁.orientation.Preserves S₂.orientation ψ)
    (h : ∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) :
    (Hom.mk S₁).comp (Hom.ofDiffeo f hf) = Hom.mk S₂ := by
  rw [Hom.mk_comp_ofDiffeo]
  refine Hom.mk_eq_mk_iff.2 (equiv_of_boundary ψ hψ
    (fun x => isEmptyElim (α := (empty m).carrier) x) fun y => ?_)
  change ψ (S₁.outCollar (Manifold.halfLineMk 0, f.symm y)) = _
  rw [h, f.apply_symm_apply]

/-- The product of the identity of the interval with an orientation-preserving diffeomorphism,
read between the cylinders. -/
theorem exists_cylinderMap (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    ∃ ψ : (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (cylinder N).carrier,
      (cylinder M).orientation.Preserves (cylinder N).orientation ψ ∧
      (∀ p, ψ ((cylinder M).inCollar p) = (cylinder N).inCollar (p.1, f p.2)) ∧
      ∀ p, ψ ((cylinder M).outCollar p) = (cylinder N).outCollar (p.1, f p.2) := by
  refine ⟨(cylinderDiffeomorph M).trans
    (((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).prodCongr f).trans
      (cylinderDiffeomorph N).symm), ?_, fun _ => rfl, fun _ => rfl⟩
  exact (preserves_cylinderDiffeomorph M).diffeomorph_trans
    ((Manifold.Orientation.Preserves.prodMap (fun _ => Manifold.Orientation.preservesAt_id _ _) hf
      mdifferentiable_id (f.mdifferentiable (by simp))).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm N))

/-- A diffeomorphism carries the bent cylinder over its source to that over its target. -/
theorem bentCylinder_map (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.mk (cylinder M).bendIn).comp (Hom.ofDiffeo
        (sumCongr (M := M) (N := N) (M' := M.reverse) (N' := N.reverse) f f)
        (preserves_sumCongr hf (preserves_reverse hf))) =
      Hom.mk (cylinder N).bendIn := by
  obtain ⟨ψ, hψ, hin, hout⟩ := exists_cylinderMap f hf
  refine mk_comp_ofDiffeo_of_boundary _ _ _ _ ψ hψ ?_
  rintro (x | x)
  · exact hout _
  · exact hin _

/-- The exchange of the ends and the identity from `M` to `M` reversed twice. -/
def swapDiffeo (M : ClosedOrientedManifold m) :
    (M.sum M.reverse).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.reverse.sum M.reverse.reverse).carrier :=
  (sumComm M M.reverse).trans
    (sumCongr (M := M.reverse) (N := M.reverse) (M' := M) (N' := M.reverse.reverse)
      (Diffeomorph.refl (𝓡 m) M.reverse.carrier ∞) (Diffeomorph.refl (𝓡 m) M.carrier ∞))

/-- The exchange of the ends preserves orientation. -/
theorem preserves_swapDiffeo (M : ClosedOrientedManifold m) :
    (M.sum M.reverse).orientation.Preserves (M.reverse.sum M.reverse.reverse).orientation
      (swapDiffeo M) :=
  preserves_trans (preserves_sumComm M M.reverse)
    (preserves_sumCongr (preserves_refl M.reverse) (preserves_refl_reverse_reverse M))

/-- The flip of the cylinder carries the bent cylinder over `M` to that over `M̄`. -/
theorem bentCylinder_reverse (M : ClosedOrientedManifold m) :
    (Hom.mk (cylinder M).bendIn).comp (Hom.ofDiffeo (swapDiffeo M) (preserves_swapDiffeo M)) =
      Hom.mk (cylinder M.reverse).bendIn := by
  obtain ⟨ψ, hψ, hin, hout⟩ := equiv_iff_exists_boundary.1 (mate_cylinder_equiv M)
  refine mk_comp_ofDiffeo_of_boundary _ _ _ _ ψ hψ ?_
  rintro (x | x)
  · exact hin x
  · exact hout x

/-- The regrouping of the ends of two bent bordisms into the ends of their disjoint union bent. -/
def regroupDiffeo (M A N B : ClosedOrientedManifold m) :
    ((M.sum A.reverse).sum (N.sum B.reverse)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
      ((M.sum N).sum (A.sum B).reverse).carrier :=
  (sumAssoc M A.reverse (N.sum B.reverse)).trans <|
  (sumCongr (M := M) (N := M) (Diffeomorph.refl (𝓡 m) M.carrier ∞)
    (sumComm A.reverse (N.sum B.reverse))).trans <|
  (sumCongr (M := M) (N := M) (Diffeomorph.refl (𝓡 m) M.carrier ∞)
    (sumAssoc N B.reverse A.reverse)).trans <|
  (sumCongr (M := M) (N := M) (Diffeomorph.refl (𝓡 m) M.carrier ∞)
    (sumCongr (M := N) (N := N) (Diffeomorph.refl (𝓡 m) N.carrier ∞)
      (sumComm B.reverse A.reverse))).trans <|
  (sumAssoc M N (A.reverse.sum B.reverse)).symm.trans
    (sumCongr (M := M.sum N) (N := M.sum N) (M' := A.reverse.sum B.reverse)
      (N' := (A.sum B).reverse) (Diffeomorph.refl (𝓡 m) (M.carrier ⊕ N.carrier) ∞)
      (Diffeomorph.refl (𝓡 m) (A.carrier ⊕ B.carrier) ∞))

/-- The regrouping preserves orientation. -/
theorem preserves_regroupDiffeo (M A N B : ClosedOrientedManifold m) :
    ((M.sum A.reverse).sum (N.sum B.reverse)).orientation.Preserves
      ((M.sum N).sum (A.sum B).reverse).orientation (regroupDiffeo M A N B) :=
  preserves_trans (preserves_sumAssoc _ _ _) <|
  preserves_trans (preserves_sumCongr (preserves_refl M) (preserves_sumComm _ _)) <|
  preserves_trans (preserves_sumCongr (preserves_refl M) (preserves_sumAssoc _ _ _)) <|
  preserves_trans (preserves_sumCongr (preserves_refl M)
    (preserves_sumCongr (preserves_refl N) (preserves_sumComm _ _))) <|
  preserves_trans (preserves_symm _ (preserves_sumAssoc _ _ _))
    (preserves_sumCongr (preserves_refl (M.sum N)) (preserves_refl_reverse_sum A B))

/-- Two bent cylinders side by side are the bent cylinder over the disjoint union. -/
theorem bentCylinder_sum (M N : ClosedOrientedManifold m) :
    ((λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
        ((Hom.mk (cylinder M).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ M ⊗ M.reverse) ⊗ₘ
          (Hom.mk (cylinder N).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ N.reverse)) ≫
        (Hom.ofDiffeo (regroupDiffeo M M N N) (preserves_regroupDiffeo M M N N) :
          (M ⊗ M.reverse) ⊗ (N ⊗ N.reverse) ⟶ (M ⊗ N) ⊗ (M.sum N).reverse) :
      𝟙_ (ClosedOrientedManifold m) ⟶ (M ⊗ N) ⊗ (M.sum N).reverse) =
      Hom.mk (cylinder (M.sum N)).bendIn := by
  obtain ⟨ψ, hψ, hin, hout⟩ := equiv_iff_exists_boundary.1 (cylinder_sum_equiv M N)
  have hu : ((λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
      ((Hom.mk (cylinder M).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ M ⊗ M.reverse) ⊗ₘ
        (Hom.mk (cylinder N).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ N.reverse))) =
      Hom.mk (((cylinder M).bendIn.sum (cylinder N).bendIn).relabelIn
        (emptySum (empty m)).symm (preserves_symm _ (preserves_emptySum (empty m)))) :=
    Hom.ofDiffeo_comp_mk _ _ _
  rw [← Category.assoc, hu]
  refine mk_comp_ofDiffeo_of_boundary _ _ _ _ ψ hψ ?_
  rintro ((x | x) | (x | x))
  · exact hout (Sum.inl x)
  · exact hin (Sum.inl x)
  · exact hout (Sum.inr x)
  · exact hin (Sum.inr x)

/-- The opposite of a bordism out of the empty manifold is its reverse with the source bent. -/
theorem opposite_eq_bendIn_reverse (S : BordismB (empty m) M) :
    Hom.mk S.opposite = (Hom.mk S.reverse.bendIn).comp
      (Hom.ofDiffeo (emptySum M.reverse) (preserves_emptySum M.reverse)) := by
  refine (mk_comp_ofDiffeo_of_boundary S.reverse.bendIn S.opposite (emptySum M.reverse)
    (preserves_emptySum M.reverse) (Diffeomorph.refl (𝓡∂ (m + 1)) S.carrier ∞)
    (fun _ => Manifold.Orientation.preservesAt_id _ _) ?_).symm
  rintro (x | x)
  · exact isEmptyElim (α := (empty m).carrier) x
  · rfl

/-- A bordism out of the empty manifold read backwards is its opposite, beside the identity,
followed by the evaluation. -/
theorem reverse_eq_opposite_comp_evaluation (s : 𝟙_ (ClosedOrientedManifold m) ⟶ M) :
    (Hom.reverse s : M ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      CategoryStruct.comp (λ_ M).inv
        (CategoryStruct.comp
          (MonoidalCategoryStruct.whiskerRight (C := ClosedOrientedManifold m)
            (X₁ := 𝟙_ (ClosedOrientedManifold m)) (X₂ := M.reverse) (Hom.opposite s) M)
          (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ (ClosedOrientedManifold m))) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  have h := mk_bendIn_whiskerRight_comp S.reverse
  have ho : ((Hom.mk S).opposite : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse) =
      CategoryStruct.comp
        (Hom.mk S.reverse.bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶
          𝟙_ (ClosedOrientedManifold m) ⊗ M.reverse)
        (λ_ M.reverse).hom :=
    opposite_eq_bendIn_reverse S
  rw [ho, comp_whiskerRight, Category.assoc]
  have hl : CategoryStruct.comp
      (MonoidalCategoryStruct.whiskerRight (C := ClosedOrientedManifold m) (λ_ M.reverse).hom M)
      (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      CategoryStruct.comp
        (CategoryStruct.comp (α_ (𝟙_ (ClosedOrientedManifold m)) M.reverse M).hom
          (𝟙_ (ClosedOrientedManifold m) ◁
            (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ (ClosedOrientedManifold m))))
        (ρ_ (𝟙_ (ClosedOrientedManifold m))).hom := by
    simp [unitors_inv_equal]
  have hr : (Hom.mk S).reverse = Hom.mk S.reverse := rfl
  rw [hl, Category.assoc, reassoc_of% h, hr]
  simp

end FurtherTheory.Bending

end
