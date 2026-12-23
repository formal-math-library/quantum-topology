/-
Bordisms charted with corners.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange

/-!
# Bordisms charted with corners

A bordism between closed 3-manifolds, charted over the product of a half line and a half space,
is a bordism with corners between any two bordisms of empty surfaces identified with its ends.

## Main definitions

* `HandleCalculus.cornerDiffeomorph W`: the identity of the points of `W`.
* `HandleCalculus.cellOfBordism`: the bordism with corners.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Manifold

/-- The middle chart: exponential in the coordinate of the three-dimensional factor. -/
def innerEmbedding :
    OpenPartialHomeomorph (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3)))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 3)) :=
  (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod (EuclideanHalfSpace.expChart 3)

/-- The half space of dimension four, inside the product of the half line and the half space of
dimension three. -/
def cornerEmbedding : OpenPartialHomeomorph (EuclideanHalfSpace (3 + 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 3)) :=
  (halfSpaceProdHomeomorph 3).symm.toOpenPartialHomeomorph ≫ₕ
    innerEmbedding

theorem mem_source_cornerEmbedding (x : EuclideanHalfSpace (3 + 1)) :
    x ∈ cornerEmbedding.source :=
  ⟨trivial, trivial, trivial⟩

theorem contMDiffOn_cornerEmbedding (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡∂ 3)) k cornerEmbedding cornerEmbedding.source := by
  have hexp : ContDiff ℝ k ((𝓡∂ 3) ∘ EuclideanHalfSpace.expChart 3 ∘ (𝓡 3).symm) := by
    rw [← contDiffOn_univ, ← ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 3)]
    exact EuclideanHalfSpace.contDiffOn_expChart 3 k
  have h : ContMDiffOn ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡∂ 3)) k
      (innerEmbedding) univ := by
    refine contMDiffOn_of_model_eq (U := univ)
      (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) =>
        (p.1, ((𝓡∂ 3) ∘ EuclideanHalfSpace.expChart 3 ∘ (𝓡 3).symm) p.2))
      ?_ ?_ (subset_univ _) fun x _ => rfl
    · exact (innerEmbedding).continuousOn.mono fun _ _ => ⟨trivial, trivial⟩
    · exact (contDiff_fst.prodMk (hexp.comp contDiff_snd)).contDiffOn
  exact h.comp (contMDiffOn_halfSpaceProdHomeomorph_symm 3 k _) fun _ _ => trivial

theorem contMDiffOn_cornerEmbedding_symm (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ (3 + 1)) k cornerEmbedding.symm
      cornerEmbedding.target := by
  have h : ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ 3)) ((𝓡∂ 1).prod (𝓡 3)) k
      (innerEmbedding).symm cornerEmbedding.target := by
    refine contMDiffOn_of_contDiffOn_model
      ((innerEmbedding).symm.continuousOn.mono fun _ hx => hx.1) ?_
    refine (ContDiffOn.prodMk (contDiff_fst.contDiffOn.congr fun z hz => ?_)
      ((EuclideanHalfSpace.contDiffOn_expChart_symm 3 k).comp contDiff_snd.contDiffOn ?_))
    · obtain ⟨-, w, rfl⟩ := hz
      exact congrArg (𝓡∂ 1) ((𝓡∂ 1).left_inv w.1)
    · rintro z ⟨hz, w, rfl⟩
      exact ⟨hz.1.2, w.2, rfl⟩
  exact (contMDiffOn_halfSpaceProdHomeomorph 3 k univ).comp h fun _ _ => trivial

open BordismB Manifold

variable {M N : ClosedOrientedManifold 3}

/-- The points of a bordism, charted with corners. -/
abbrev CornerCarrier (W : BordismB M N) : Type :=
  ModelChange cornerEmbedding W.carrier fun _ => mem_source_cornerEmbedding _

instance (W : BordismB M N) :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ (CornerCarrier W) :=
  ModelChange.isManifold (𝓡∂ (3 + 1)) _ (contMDiffOn_cornerEmbedding ∞)
    (contMDiffOn_cornerEmbedding_symm ∞) _ _

/-- The identity of the points, into the manifold with corners. -/
def cornerDiffeomorph (W : BordismB M N) :
    W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡∂ 3)⟯ CornerCarrier W :=
  ModelChange.diffeomorph _ _ (contMDiffOn_cornerEmbedding ∞)
    (contMDiffOn_cornerEmbedding_symm ∞) _ _

/-- The orientation of the bordism, with corners. -/
def cornerOrientation (W : BordismB M N) :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 3)) (CornerCarrier W) :=
  ModelChange.orientation (contMDiffOn_cornerEmbedding 1) (contMDiffOn_cornerEmbedding_symm 1)
    W.orientation

theorem preserves_cornerDiffeomorph (W : BordismB M N) :
    W.orientation.Preserves (cornerOrientation W) (cornerDiffeomorph W) :=
  ModelChange.preserves_equiv (contMDiffOn_cornerEmbedding 1)
    (contMDiffOn_cornerEmbedding_symm 1) W.orientation

variable {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}

/-- Read through a diffeomorphism of the closed manifold, the product with the half line keeps
its orientation. -/
theorem preserves_prodCongr_symm (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (hM : M.orientation.Preserves f.orientation eM) :
    (BordismB.halfLine.prod f.orientation).Preserves (BordismB.halfLine.prod M.orientation)
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr eM.symm) :=
  Manifold.Orientation.Preserves.prodMap
    (fun x => Manifold.Orientation.preservesAt_id _ x) hM.diffeomorph_symm mdifferentiable_id
    (eM.symm.mdifferentiable (by simp))

/-- A bordism as a 2-cell between the 1-cells identified with its ends. -/
def cellOfBordism (W : BordismB M N) (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier) (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) : TwoBordism f g :=
  haveI : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstanceAs (IsEmpty Empty)
  haveI := isEmpty_cylinder_carrier (ClosedOrientedManifold.empty 2)
  haveI : IsManifold ((𝓡∂ 1).prod (𝓡∂ (2 + 1))) ∞ (CornerCarrier W) :=
    inferInstanceAs (IsManifold ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ (CornerCarrier W))
  haveI : T2Space (CornerCarrier W) := W.t2Space
  haveI : CompactSpace (CornerCarrier W) := W.compactSpace
  let ψ := cornerDiffeomorph W
  let a := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr eM.symm
  let b := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr eN.symm
  have ha := preserves_prodCongr_symm eM hM
  have hb := preserves_prodCongr_symm eN hN
  have hψ := preserves_cornerDiffeomorph W
  { carrier := CornerCarrier W
    orientation := cornerOrientation W
    sourceCollar := ψ ∘ W.inCollar ∘ a
    targetCollar := ψ ∘ W.outCollar ∘ b
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p =>
      IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (a.isLocalDiffeomorph p)
          (W.isLocalDiffeomorph_inCollar _))
        (ψ.isLocalDiffeomorph _)
    injective_sourceCollar := ψ.injective.comp (W.injective_inCollar.comp a.injective)
    preserves_sourceCollar := fun p =>
      Manifold.Orientation.PreservesAt.comp (hψ _)
        (Manifold.Orientation.PreservesAt.comp (W.preserves_inCollar _) (ha p)
          ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
          (a.mdifferentiable (by simp) _))
        (ψ.mdifferentiable (by simp) _)
        (((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)).comp _
          (a.mdifferentiable (by simp) _))
    isLocalDiffeomorph_targetCollar := fun p =>
      IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (b.isLocalDiffeomorph p)
          (W.isLocalDiffeomorph_outCollar _))
        (ψ.isLocalDiffeomorph _)
    injective_targetCollar := ψ.injective.comp (W.injective_outCollar.comp b.injective)
    reverses_targetCollar := fun p =>
      Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hψ _))
        (Manifold.Orientation.PreservesAt.comp (W.reverses_outCollar _) (hb p)
          ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
          (b.mdifferentiable (by simp) _))
        (ψ.mdifferentiable (by simp) _)
        (((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)).comp _
          (b.mdifferentiable (by simp) _))
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro x ⟨p, rfl⟩ ⟨q, hq⟩
      exact Set.disjoint_left.1 W.disjoint_range ⟨a p, rfl⟩ ⟨b q, ψ.injective hq⟩
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [← ψ.image_boundary (by simp), W.boundary_eq, image_union]
      ext x
      simp only [mem_union, mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨a.symm p, hp,
            congrArg (ψ ∘ W.inCollar) (a.apply_symm_apply p)⟩)
        · exact Or.inl (Or.inr ⟨b.symm p, hp,
            congrArg (ψ ∘ W.outCollar) (b.apply_symm_apply p)⟩)
      · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, -⟩ | ⟨p, -⟩))
        · exact Or.inl ⟨_, ⟨a p, hp, rfl⟩, rfl⟩
        · exact Or.inr ⟨_, ⟨b p, hp, rfl⟩, rfl⟩
        all_goals exact isEmptyElim p.2 }

end HandleCalculus
