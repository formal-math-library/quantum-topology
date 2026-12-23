/-
Gluings of manifolds with corners along a face, in the proofs and officially.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.CornerBordism.Model

/-!
# Gluing manifolds with corners along a face

The proofs glue two manifolds with corners along a face with a `Canon.Manifold.CollarGluing`.  The
result is a gluing in the official sense `BordismB.IsSeamGluing`.

## Main results

* `Published2.Links.CornerBordism.isSeamGluing_of_collarGluing`.
* `Published2.Links.CornerBordism.isLocalDiffeomorphAt_cornerPoint`,
  `Published2.Links.CornerBordism.preservesAt_cornerPoint_iff`: local diffeomorphisms and maps that
  preserve orientation at a point, over the two models.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published2.Links.CornerBordism

section Point

variable (m : ℕ) (A B : Type) [TopologicalSpace A] [ChartedSpace (ProofModel m) A]
  [TopologicalSpace B] [ChartedSpace (ProofModel m) B]

/-- A point of a manifold with corners of the proofs as a point of the manifold over the official
model. -/
abbrev cornerPoint : A ≃ OverOfficialModel (m := m) A :=
  Manifold.ModelChange.equiv _ A _

variable {m A B} [IsManifold (Canon.cornerModel m) ∞ A] [IsManifold (Canon.cornerModel m) ∞ B]

/-- The official orientation of a manifold with corners of the proofs: the opposite one, because the
last half line of the model moves to the first place. -/
abbrev cornerOrientation (o : Canon.ManifoldOrientation (Canon.cornerModel m) A) :
    Manifold.Orientation (officialModel m) (OverOfficialModel (m := m) A) :=
  Manifold.ModelChange.orientation (contMDiffOn_cornerHomeomorph m 1 _)
    (contMDiffOn_cornerHomeomorph_symm m 1 _) (-Manifold.Orientation.ofOther o)

/-- A local diffeomorphism of manifolds with corners is one over the official model. -/
theorem isLocalDiffeomorphAt_cornerPoint {f : A → B} {a : A}
    (hf : IsLocalDiffeomorphAt (Canon.cornerModel m) (Canon.cornerModel m) ∞ f a) :
    IsLocalDiffeomorphAt (officialModel m) (officialModel m) ∞
      (cornerPoint m B ∘ f ∘ (cornerPoint m A).symm) (cornerPoint m A a) :=
  (((OverOfficialModel.diffeomorph (m := m) A).symm.isLocalDiffeomorph (cornerPoint m A a)).comp _ _
    (g := f) hf).comp _ _ ((OverOfficialModel.diffeomorph (m := m) B).isLocalDiffeomorph _)

/-- A differentiable map preserves the official orientations exactly where it preserves those of the
proofs. -/
theorem preservesAt_cornerPoint_iff {oA : Canon.ManifoldOrientation (Canon.cornerModel m) A}
    {oB : Canon.ManifoldOrientation (Canon.cornerModel m) B} {f : A → B} {a : A}
    (hf : MDifferentiableAt (Canon.cornerModel m) (Canon.cornerModel m) f a) :
    (cornerOrientation oA).PreservesAt (cornerOrientation oB)
        (cornerPoint m B ∘ f ∘ (cornerPoint m A).symm) (cornerPoint m A a) ↔
      Canon.PreservesOrientationAt oA oB f a :=
  (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
    (((OverOfficialModel.diffeomorph (m := m) B).mdifferentiable (by simp) _).comp a hf)).trans
      ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hf).trans
        (Manifold.Orientation.preservesAt_neg_neg_iff.trans
          (Manifold.Orientation.preservesAt_iff_other _ _ _ _)))

end Point

section Gluing

variable {m : ℕ} {A B F F' : Type} [TopologicalSpace A] [ChartedSpace (ProofModel m) A]
  [IsManifold (Canon.cornerModel m) ∞ A] [TopologicalSpace B] [ChartedSpace (ProofModel m) B]
  [IsManifold (Canon.cornerModel m) ∞ B] [TopologicalSpace F]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) F]
  [IsManifold (Canon.collarModel m) ∞ F] [TopologicalSpace F']
  [ChartedSpace (EuclideanHalfSpace (m + 1)) F'] [IsManifold (𝓡∂ (m + 1)) ∞ F']

omit [IsManifold (Canon.collarModel m) ∞ F] [IsManifold (𝓡∂ (m + 1)) ∞ F'] in
/-- A collar of the proofs with a closed zero section is a collar of a face in the official
sense. -/
theorem isFaceCollar_of_collar {c : F × EuclideanHalfSpace 1 → A} (hi : Injective c)
    (hc : IsLocalDiffeomorph (Canon.cornerModel m) (Canon.cornerModel m) ∞ c)
    (h : IsClosed (range fun y => c (y, 0))) (φ : F' ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ F) :
    BordismB.IsFaceCollar (officialModel m) (𝓡∂ (m + 1))
      (fun p : EuclideanHalfSpace 1 × F' => cornerPoint m A (c (φ p.2, p.1))) := by
  let e := (Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ (m + 1)) (EuclideanHalfSpace 1) F' ∞).trans
    (Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞))
  have hce : IsLocalDiffeomorph (officialModel m) (officialModel m) ∞
      (fun p : EuclideanHalfSpace 1 × F' => cornerPoint m A (c (φ p.2, p.1))) := fun p =>
    ((e.isLocalDiffeomorph p).comp _ _ (hc _)).comp _ _
      ((OverOfficialModel.diffeomorph (m := m) A).isLocalDiffeomorph _)
  have hie : Injective fun p : EuclideanHalfSpace 1 × F' => cornerPoint m A (c (φ p.2, p.1)) :=
    (cornerPoint m A).injective.comp (hi.comp e.injective)
  refine ⟨⟨(hce.isOpenEmbedding hie).isEmbedding.comp (isEmbedding_prodMkRight _), ?_⟩,
    univ, isOpen_univ, fun _ => mem_univ _, hie.injOn, fun p => hce p⟩
  have hr : range ((fun p : EuclideanHalfSpace 1 × F' => cornerPoint m A (c (φ p.2, p.1))) ∘
      fun y => (_root_.Manifold.halfLineMk 0, y)) = cornerPoint m A '' range fun y => c (y, 0) := by
    rw [BordismB.halfLineMk_zero, ← range_comp, ← φ.surjective.range_comp]
    rfl
  exact (congrArg IsClosed hr).mpr ((Manifold.ModelChange.homeomorph _ A _).isClosedMap _ h)

/-- **Gluing along a face.**  Two manifolds `A` and `B` with corners that the proofs glue along a
face `F` are glued along it in the official sense, by the two inclusions, for any parametrisation
`φ` of the face over the official model. -/
theorem isSeamGluing_of_collarGluing [T2Space A] [T2Space B]
    (G : Canon.Manifold.CollarGluing (Canon.collarModel m) F A B)
    (φ : F' ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ F)
    {oA : Canon.ManifoldOrientation (Canon.cornerModel m) A}
    {oB : Canon.ManifoldOrientation (Canon.cornerModel m) B}
    {oG : Canon.ManifoldOrientation (Canon.cornerModel m) G.Space}
    (hA : ∀ a ∈ G.away₁, Canon.PreservesOrientationAt oA oG G.inl a)
    (hB : ∀ b ∈ G.away₂, Canon.PreservesOrientationAt oB oG G.inr b) :
    BordismB.IsSeamGluing (officialModel m) (𝓡∂ (m + 1))
      (fun p : EuclideanHalfSpace 1 × F' => cornerPoint m A (G.collar₁ (φ p.2, p.1)))
      (fun p : EuclideanHalfSpace 1 × F' => cornerPoint m B (G.collar₂ (φ p.2, p.1)))
      (cornerOrientation oA) (cornerOrientation oB) (cornerOrientation oG)
      (cornerPoint m G.Space ∘ G.inl ∘ (cornerPoint m A).symm)
      (cornerPoint m G.Space ∘ G.inr ∘ (cornerPoint m B).symm) := by
  have hp : Continuous (cornerPoint m G.Space) :=
    (OverOfficialModel.diffeomorph (m := m) G.Space).continuous
  have hsA : Continuous (cornerPoint m A).symm :=
    (OverOfficialModel.diffeomorph (m := m) A).symm.continuous
  have hsB : Continuous (cornerPoint m B).symm :=
    (OverOfficialModel.diffeomorph (m := m) B).symm.continuous
  refine ⟨⟨hp.comp (G.continuous_inl.comp hsA), hp.comp (G.continuous_inr.comp hsB)⟩,
    ⟨(cornerPoint m G.Space).injective.comp (G.inl_injective.comp (cornerPoint m A).symm.injective),
      (cornerPoint m G.Space).injective.comp
        (G.inr_injective.comp (cornerPoint m B).symm.injective)⟩,
    ⟨?_, fun a b => ?_⟩, fun a ha => ?_, fun b hb => ?_, fun y => ?_,
    isFaceCollar_of_collar G.injective₁ G.isLocalDiffeomorph₁ G.isClosed₁ φ,
    isFaceCollar_of_collar G.injective₂ G.isLocalDiffeomorph₂ G.isClosed₂ φ⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := (cornerPoint m G.Space).surjective x
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := G.exists_inl_or_inr x
    exacts [.inl ⟨cornerPoint m A w, rfl⟩, .inr ⟨cornerPoint m B w, rfl⟩]
  · obtain ⟨a, rfl⟩ := (cornerPoint m A).surjective a
    obtain ⟨b, rfl⟩ := (cornerPoint m B).surjective b
    refine (cornerPoint m G.Space).injective.eq_iff.trans (G.inl_eq_inr_iff.trans
      (φ.surjective.exists.trans (exists_congr fun y => ?_)))
    rw [BordismB.halfLineMk_zero]
    exact and_congr ⟨fun h => congrArg (cornerPoint m A) h, fun h => (cornerPoint m A).injective h⟩
      ⟨fun h => congrArg (cornerPoint m B) h, fun h => (cornerPoint m B).injective h⟩
  · obtain ⟨a, rfl⟩ := (cornerPoint m A).surjective a
    have ha' : a ∈ G.away₁ := fun ⟨y, hy⟩ => ha ⟨(0, φ.symm y), rfl, by
      simp only [φ.apply_symm_apply]
      exact congrArg (cornerPoint m A) hy⟩
    have h := G.isLocalDiffeomorphAt_inl ha'
    exact ⟨isLocalDiffeomorphAt_cornerPoint h,
      (preservesAt_cornerPoint_iff (h.mdifferentiableAt (by simp))).2 (hA a ha')⟩
  · obtain ⟨b, rfl⟩ := (cornerPoint m B).surjective b
    have hb' : b ∈ G.away₂ := fun ⟨y, hy⟩ => hb ⟨(0, φ.symm y), rfl, by
      simp only [φ.apply_symm_apply]
      exact congrArg (cornerPoint m B) hy⟩
    have h := G.isLocalDiffeomorphAt_inr hb'
    exact ⟨isLocalDiffeomorphAt_cornerPoint h,
      (preservesAt_cornerPoint_iff (h.mdifferentiableAt (by simp))).2 (hB b hb')⟩
  · let e := (Diffeomorph.prodComm 𝓘(ℝ) (𝓡∂ (m + 1)) ℝ F' ∞).trans
      (Manifold.prodCongrDiffeomorph φ (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))
    have he : BordismB.seamBicollar
        (fun p : EuclideanHalfSpace 1 × F' => cornerPoint m A (G.collar₁ (φ p.2, p.1)))
        (fun p : EuclideanHalfSpace 1 × F' => cornerPoint m B (G.collar₂ (φ p.2, p.1)))
        (cornerPoint m G.Space ∘ G.inl ∘ (cornerPoint m A).symm)
        (cornerPoint m G.Space ∘ G.inr ∘ (cornerPoint m B).symm) =
        cornerPoint m G.Space ∘ G.seam ∘ e := by
      funext q
      show _ = cornerPoint m G.Space (G.seam (φ q.2, q.1))
      unfold BordismB.seamBicollar Canon.Manifold.CollarGluing.seam
      rw [BordismB.halfLineMk_eq, BordismB.halfLineMk_eq]
      by_cases hq : q.1 ≤ 0
      · rw [if_pos hq, if_pos hq]
        rfl
      · rw [if_neg hq, if_neg hq]
        rfl
    rw [he]
    exact ((e.isLocalDiffeomorph _).comp _ _ (G.isLocalDiffeomorph_seam _)).comp _ _
      ((OverOfficialModel.diffeomorph (m := m) G.Space).isLocalDiffeomorph _)

end Gluing

end Published2.Links.CornerBordism
