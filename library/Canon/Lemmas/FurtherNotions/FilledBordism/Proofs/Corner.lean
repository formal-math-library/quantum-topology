import Canon.Lemmas.Bordism.InducedOrientation
import Canon.Lemmas.FurtherNotions.FilledBordism.Determined
import Canon.Lemmas.FurtherNotions.FilledBordism.Witnesses.EveryObject

/-!
# The faces of a cell at a corner

Two faces of an oriented 4-manifold meet in a surface.  The orientation that one of them gives the
surface as a part of its boundary determines the one that the other gives it.

## Main results

* `FurtherNotions.orientation_eq_iff_of_corner`: the statement for two hyperplanes of a vector space.
* `FurtherNotions.IsFace.orientation_eq_iff_of_corner`: the statement for two faces of a cell.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions

section Linear

variable {m : ℕ} {V₁ V₂ T : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
  [AddCommGroup T] [Module ℝ T]

/-- Let `g` vanish on the hyperplane `V₁` of `T` and `f` on the hyperplane `V₂`.  Let `b₁` and `b₂`
be bases of them that, after vectors where `g` and `f` are negative, give bases of `T` with one
orientation.  Let the bases `c₁` and `c₂` agree but for the first vectors, and let `g` be negative
at that of `c₂`.  If `f` is positive at that of `c₁`, the bases `b₁`, `c₁` have one orientation
exactly if `b₂`, `c₂` have, and if `f` is negative there exactly if they have not. -/
theorem orientation_eq_iff_of_corner {Λ₁ : V₁ →ₗ[ℝ] T} {Λ₂ : V₂ →ₗ[ℝ] T} {f g : T →ₗ[ℝ] ℝ}
    (hg : ∀ v, g (Λ₁ v) = 0) (hf : ∀ v, f (Λ₂ v) = 0) {b₁ c₁ : Basis (Fin (m + 1)) ℝ V₁}
    {b₂ c₂ : Basis (Fin (m + 1)) ℝ V₂} {t₁ t₂ : Basis (Fin (m + 2)) ℝ T}
    (ht₁ : ∀ i : Fin (m + 1), t₁ i.succ = Λ₁ (b₁ i))
    (ht₂ : ∀ i : Fin (m + 1), t₂ i.succ = Λ₂ (b₂ i))
    (hg₁ : g (t₁ 0) < 0) (hf₂ : f (t₂ 0) < 0) (ht : t₁.orientation = t₂.orientation)
    (hc : ∀ i : Fin m, Λ₁ (c₁ i.succ) = Λ₂ (c₂ i.succ)) (hc₂ : g (Λ₂ (c₂ 0)) < 0)
    (hc₁ : f (Λ₁ (c₁ 0)) ≠ 0) :
    b₁.orientation = c₁.orientation ↔
      (b₂.orientation = c₂.orientation ↔ 0 < f (Λ₁ (c₁ 0))) := by
  have hΛ₁ : Injective Λ₁ := LinearMap.injective_of_linearIndependent b₁.span_eq
    ((funext ht₁ : t₁ ∘ Fin.succ = Λ₁ ∘ b₁) ▸ t₁.linearIndependent.comp _ (Fin.succ_injective _))
  have hn : 0 < g (-Λ₂ (c₂ 0)) := by simpa using hc₂
  obtain ⟨t₃, h0, hs⟩ := exists_basis_hyperplane (finrank_eq_card_basis t₁ |>.trans (by simp)) hΛ₁
    hg hn.ne' c₁
  obtain ⟨t₄, ho, h40, h41, h4s, -⟩ := exists_basis_quarterTurn t₃
  have h4 : ∀ i : Fin (m + 1), t₄ i.succ = Λ₂ (c₂ i) := fun i => by
    induction i using Fin.cases with
    | zero => exact h41.trans (by rw [h0, neg_neg])
    | succ i => exact (h4s i).trans ((hs i.succ).trans (hc i))
  have h13 := Bordism.orientation_eq_iff_of_succ (b := b₁) (b' := c₁) (c := t₁) (c' := t₃) rfl ht₁
    hs hg hg₁.ne (h0.symm ▸ hn.ne')
  have h24 := Bordism.orientation_eq_iff_of_succ (b := b₂) (b' := c₂) (c := t₂) (c' := t₄) rfl ht₂
    h4 hf hf₂.ne (by rwa [Fin.cast_eq_self, h40, ← Fin.succ_zero_eq_one, hs])
  have h1 : ¬0 < g (t₁ 0) * g (t₃ 0) := (mul_neg_of_neg_of_pos hg₁ (h0 ▸ hn)).not_gt
  have h2 : 0 < f (t₂ 0) * f (t₄ 0) ↔ ¬0 < f (Λ₁ (c₁ 0)) := by
    rw [h40, ← Fin.succ_zero_eq_one, hs]
    exact ⟨fun h => ((neg_iff_neg_of_mul_pos h).1 hf₂).not_gt,
      fun h => mul_pos_of_neg_of_neg hf₂ (lt_of_le_of_ne (not_lt.1 h) hc₁)⟩
  rw [Fin.cast_eq_self] at h13 h24
  rw [← ht, ho, h13, h2, iff_false_left h1] at h24
  exact (not_iff_not.1 (h24.trans not_iff.symm)).trans Iff.comm

end Linear

section Face

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {s t : ℝ}
  {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanHalfSpace 3) N₁]
  [IsManifold (𝓡∂ 3) ∞ N₁] [TopologicalSpace N₂] [ChartedSpace (EuclideanHalfSpace 3) N₂]
  [IsManifold (𝓡∂ 3) ∞ N₂] {o₁ : Manifold.Orientation (𝓡∂ 3) N₁}
  {o₂ : Manifold.Orientation (𝓡∂ 3) N₂} {r₁ r₂ : ℕ} {j₁ : N₁ → (Fin r₁ → ℝ) × (Fin 4 → ℝ)}
  {j₂ : N₂ → (Fin r₂ → ℝ) × (Fin 4 → ℝ)} {A₁ A₂ : Set Ambient} {f g : Ambient →ₗ[ℝ] ℝ}

/-- Two faces of a cell, along which `g` and `f` are constant, meet at a point.  Compare bases of
their tangent spaces there that agree but for the first vectors, where `g` decreases along that of
the second face.  If `f` increases along that of the first face, both bases are positive or none is,
and if `f` decreases exactly one is. -/
theorem IsFace.orientation_eq_iff_of_corner (h₁ : IsFace (positiveFrames hφ c s t) A₁ g o₁ j₁)
    (h₂ : IsFace (positiveFrames hφ c s t) A₂ f o₂ j₂) {x₁ : N₁} {x₂ : N₂}
    (hx : extend (j₂ x₂) = extend (j₁ x₁))
    (hg : ∀ v, g (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin 4 → ℝ)) j₁ x₁ v)) = 0)
    (hf : ∀ v, f (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₂ → ℝ) × (Fin 4 → ℝ)) j₂ x₂ v)) = 0)
    {c₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x₁)}
    {c₂ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x₂)}
    (hc : ∀ i : Fin 2,
      extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin 4 → ℝ)) j₁ x₁
        (c₁ (Fin.cast finrank_euclideanSpace_fin.symm i.succ))) =
      extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₂ → ℝ) × (Fin 4 → ℝ)) j₂ x₂
        (c₂ (Fin.cast finrank_euclideanSpace_fin.symm i.succ))))
    (hc₂ : g (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₂ → ℝ) × (Fin 4 → ℝ)) j₂ x₂
      (c₂ (Fin.cast finrank_euclideanSpace_fin.symm 0)))) < 0)
    (hc₁ : f (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin 4 → ℝ)) j₁ x₁
      (c₁ (Fin.cast finrank_euclideanSpace_fin.symm 0)))) ≠ 0) :
    c₁.orientation = o₁.toFun x₁ ↔ (c₂.orientation = o₂.toFun x₂ ↔
      0 < f (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin 4 → ℝ)) j₁ x₁
        (c₁ (Fin.cast finrank_euclideanSpace_fin.symm 0))))) := by
  obtain ⟨b₁, ν₁, hb₁, hν₁, hF₁⟩ := h₁.2.2.2 x₁
  obtain ⟨b₂, ν₂, hb₂, hν₂, hF₂⟩ := h₂.2.2.2 x₂
  rw [hx] at hF₂
  obtain ⟨hli, G, hG, hGv⟩ := exists_rotation_of_mem_positiveFrames hF₁ hF₂
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 := finCongr finrank_euclideanSpace_fin
  let D₁ : TangentSpace (𝓡∂ 3) x₁ →ₗ[ℝ] Ambient := (extendZeroProd r₁ 4).comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin 4 → ℝ)) j₁ x₁).toLinearMap
  let D₂ : TangentSpace (𝓡∂ 3) x₂ →ₗ[ℝ] Ambient := (extendZeroProd r₂ 4).comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r₂ → ℝ) × (Fin 4 → ℝ)) j₂ x₂).toLinearMap
  -- the tangent space of the 4-manifold
  let t₁ := Basis.span hli
  obtain ⟨t₂, ht, ht₂⟩ := exists_basis_sum_smul t₁ (hG ▸ one_pos : 0 < G.det)
  have ht₂v : ∀ i, (t₂ i : Ambient) = _ := fun i =>
    ((congrArg Subtype.val (ht₂ i)).trans ((Submodule.coe_sum _ _ _).trans
      (Finset.sum_congr rfl fun k _ => congrArg (G i k • ·)
        (congrArg Subtype.val (Basis.span_apply hli k))))).trans (hGv i).symm
  let Λ₁ := (b₁.reindex e).constr ℝ fun i => t₁ i.succ
  let Λ₂ := (b₂.reindex e).constr ℝ fun i => t₂ i.succ
  have hΛ₁ : ∀ v, (Λ₁ v : Ambient) = D₁ v := LinearMap.congr_fun
    ((b₁.reindex e).ext (f₁ := (Submodule.subtype _).comp Λ₁) fun i => by
      rw [LinearMap.comp_apply, Basis.constr_basis, Basis.reindex_apply]
      exact congrArg Subtype.val (Basis.span_apply hli i.succ))
  have hΛ₂ : ∀ v, (Λ₂ v : Ambient) = D₂ v := LinearMap.congr_fun
    ((b₂.reindex e).ext (f₁ := (Submodule.subtype _).comp Λ₂) fun i => by
      rw [LinearMap.comp_apply, Basis.constr_basis, Basis.reindex_apply]
      exact (ht₂v i.succ).trans rfl)
  have key := FurtherNotions.orientation_eq_iff_of_corner (m := 2) (Λ₁ := Λ₁) (Λ₂ := Λ₂)
    (f := f.comp (Submodule.subtype _)) (g := g.comp (Submodule.subtype _))
    (b₁ := b₁.reindex e) (c₁ := c₁.reindex e) (b₂ := b₂.reindex e) (c₂ := c₂.reindex e)
    (t₁ := t₁) (t₂ := t₂) (fun v => (congrArg g (hΛ₁ v)).trans (hg v))
    (fun v => (congrArg f (hΛ₂ v)).trans (hf v))
    (fun i => ((b₁.reindex e).constr_basis ℝ (fun i => t₁ i.succ) i).symm)
    (fun i => ((b₂.reindex e).constr_basis ℝ (fun i => t₂ i.succ) i).symm)
    ((congrArg g (congrArg Subtype.val (Basis.span_apply hli 0))).trans_lt hν₁)
    ((congrArg f (ht₂v 0)).trans_lt hν₂) ht.symm
    (fun i => Subtype.ext ((hΛ₁ _).trans ((congrArg D₁ (c₁.reindex_apply e _)).trans ((hc i).trans
      ((congrArg D₂ (c₂.reindex_apply e _)).symm.trans (hΛ₂ _).symm)))))
    ((congrArg g ((hΛ₂ _).trans (congrArg D₂ (c₂.reindex_apply e _)))).trans_lt hc₂)
    ((congrArg f ((hΛ₁ _).trans (congrArg D₁ (c₁.reindex_apply e _)))).trans_ne hc₁)
  have h0 : f.comp (Submodule.subtype _) (Λ₁ (c₁.reindex e 0)) = f (D₁ (c₁ (e.symm 0))) :=
    congrArg f ((hΛ₁ _).trans (congrArg D₁ (c₁.reindex_apply e _)))
  rw [h0, Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_reindex,
    Basis.orientation_reindex, (Orientation.reindex ℝ _ e).injective.eq_iff,
    (Orientation.reindex ℝ _ e).injective.eq_iff, hb₁, hb₂, eq_comm,
    eq_comm (a := o₂.toFun x₂)] at key
  exact key

end Face

end FurtherNotions
