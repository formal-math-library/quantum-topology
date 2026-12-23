import Canon.Lemmas.Links2.CollarGluing.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Glue

/-!
# Gluing manifolds along collars

The proofs glue two manifolds `W₁` and `W₂` with boundary along collars `Y × [0, ∞)`; the official
`Published2.CollarGluing` glues manifolds with any model with corners along collars `[0, ∞) × Y`.
For manifolds with boundary the gluing data are the same, with the factors of the collars exchanged,
and the glued manifolds are diffeomorphic, by the map that is the identity on `W₁` and on `W₂`.

## Main results

* `Published2.Links.CollarGluing.equiv`: the gluing data agree.
* `Published2.Links.CollarGluing.diffeomorph`: the glued manifolds agree.
* `Published2.Links.CollarGluing.diffeomorph_inl`, `Published2.Links.CollarGluing.diffeomorph_inr`,
  `Published2.Links.CollarGluing.diffeomorph_seam`: so do the inclusions and the two-sided collars.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]

/-- The points of the half line with a given coordinate agree. -/
theorem halfLineMk_eq (t : ℝ) : Canon.Manifold.halfLineMk t = _root_.Manifold.halfLineMk t :=
  Canon.Manifold.halfLineCoord_injective (by
    simp [Canon.Manifold.halfLineCoord, Canon.Manifold.halfLineMk, _root_.Manifold.halfLineMk])

/-- **Gluing data.** The collars of the proofs and the official ones are the same maps with the two
factors exchanged. -/
def equiv : Canon.Manifold.CollarGluing J Y W₁ W₂ ≃
    Published2.CollarGluing (J.prod (𝓡∂ 1)) J W₁ W₂ Y where
  toFun G :=
    { left := G.collar₁ ∘ Prod.swap
      right := G.collar₂ ∘ Prod.swap
      isLocalDiffeomorph_left := fun p =>
        ((Diffeomorph.prodComm (𝓡∂ 1) J (EuclideanHalfSpace 1) Y ∞).isLocalDiffeomorph p).comp _ _
          (G.isLocalDiffeomorph₁ _)
      isLocalDiffeomorph_right := fun p =>
        ((Diffeomorph.prodComm (𝓡∂ 1) J (EuclideanHalfSpace 1) Y ∞).isLocalDiffeomorph p).comp _ _
          (G.isLocalDiffeomorph₂ _)
      injective_left := G.injective₁.comp Prod.swap_injective
      injective_right := G.injective₂.comp Prod.swap_injective
      isClosed_left := G.isClosed₁
      isClosed_right := G.isClosed₂ }
  invFun c :=
    { collar₁ := c.left ∘ Prod.swap
      collar₂ := c.right ∘ Prod.swap
      injective₁ := c.injective_left.comp Prod.swap_injective
      injective₂ := c.injective_right.comp Prod.swap_injective
      isLocalDiffeomorph₁ := fun p =>
        ((Diffeomorph.prodComm J (𝓡∂ 1) Y (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p).comp _ _
          (c.isLocalDiffeomorph_left _)
      isLocalDiffeomorph₂ := fun p =>
        ((Diffeomorph.prodComm J (𝓡∂ 1) Y (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p).comp _ _
          (c.isLocalDiffeomorph_right _)
      isClosed₁ := c.isClosed_left
      isClosed₂ := c.isClosed_right }
  left_inv _ := rfl
  right_inv _ := rfl

variable (G : Canon.Manifold.CollarGluing J Y W₁ W₂)

/-- The glued spaces agree, by the map that is the identity on the two manifolds. -/
def spaceEquiv : G.Space ≃ (equiv G).Space where
  toFun := G.desc (equiv G).inl (equiv G).inr (equiv G).inl_left_zero
  invFun := GluedSpace.desc G.inl G.inr G.inl_collar_zero
  left_inv p := by rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  right_inv p := by rcases (equiv G).exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

/-- The two-sided collars correspond. -/
theorem spaceEquiv_seam (y : Y) (t : ℝ) :
    spaceEquiv G (G.seam (y, t)) = (equiv G).bicollar (t, y) := by
  rcases le_total t 0 with ht | ht
  · rw [G.seam_of_nonpos ht, (equiv G).bicollar_of_nonpos ht, ← halfLineMk_eq]
    rfl
  · rw [G.seam_of_nonneg ht, (equiv G).bicollar_of_nonneg ht, ← halfLineMk_eq]
    rfl

/-- **Glued manifolds.** The manifold that the proofs glue and the official one are diffeomorphic,
by the map that is the identity on the two manifolds. -/
def diffeomorph : G.Space ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (equiv G).Space where
  toEquiv := spaceEquiv G
  contMDiff_toFun := by
    refine G.contMDiff_iff.2 ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
    · exact ((equiv G).isLocalDiffeomorphAt_inl hw).contMDiffAt
    · exact ((equiv G).isLocalDiffeomorphAt_inr hw).contMDiffAt
    · exact ((equiv G).isLocalDiffeomorph_bicollar.contMDiff.comp
        (Diffeomorph.prodComm J 𝓘(ℝ) Y ℝ ∞).contMDiff).congr fun p => spaceEquiv_seam G p.1 p.2
  contMDiff_invFun := by
    refine (equiv G).contMDiff_iff.2 ⟨fun w hw => ?_, fun w hw => ?_, fun y => ?_⟩
    · exact (G.isLocalDiffeomorphAt_inl hw).contMDiffAt
    · exact (G.isLocalDiffeomorphAt_inr hw).contMDiffAt
    · exact ((G.isLocalDiffeomorph_seam.contMDiff.comp
        (Diffeomorph.prodComm 𝓘(ℝ) J ℝ Y ∞).contMDiff).congr fun p =>
          (Equiv.symm_apply_eq _).2 (spaceEquiv_seam G p.2 p.1).symm) (0, y)

/-- The diffeomorphism is the identity on the first manifold. -/
@[simp] theorem diffeomorph_inl (w : W₁) : diffeomorph G (G.inl w) = (equiv G).inl w :=
  rfl

/-- The diffeomorphism is the identity on the second manifold. -/
@[simp] theorem diffeomorph_inr (w : W₂) : diffeomorph G (G.inr w) = (equiv G).inr w :=
  rfl

/-- The diffeomorphism takes the two-sided collar to the official one. -/
theorem diffeomorph_seam (y : Y) (t : ℝ) :
    diffeomorph G (G.seam (y, t)) = (equiv G).bicollar (t, y) :=
  spaceEquiv_seam G y t

end Published2.Links.CollarGluing

end
