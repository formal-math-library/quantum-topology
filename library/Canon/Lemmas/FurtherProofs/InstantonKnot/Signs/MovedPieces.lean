/-
Pieces which are carried over by symmetries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns

/-!
# Symmetries of the second piece

A cylinder which is joined to a manifold can be moved before.  If the operators over the cylinder
are invariant under translations, signs multiply as before: a translation is the square of another
one, so it does not change the signs over the cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.Pieces.carry P a b`: the second piece is carried over.

## Main results

* `FurtherProofs.InstantonKnot.Orients.carried_carried`: squares of symmetries keep signs.
* `FurtherProofs.InstantonKnot.MultipliesAlong.carry`: the signs multiply as before.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Symmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
  {σ : BorderFunction E F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}

/-- **The square of a symmetry keeps signs.** -/
theorem Orients.carried_carried (hσ : Orients 𝒟 σ) (h : IsOperatorClass 𝒟)
    (hab : ∀ T ∈ 𝒟, b ∘L T ∘L a.symm ∈ 𝒟) {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hS : corner S ∈ 𝒟) (hi : S.IsInvertible) : σ (carried a b (carried a b S)) = σ S := by
  have h1 {p q : ℕ} {R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hR : corner R ∈ 𝒟) :
      corner (carried a b R) ∈ 𝒟 := by
    rw [corner_carried]
    exact hab _ hR
  have i1 := isInvertible_carried (a := a) (b := b) hi
  have h2 : sign (carried a b S) (carried a b (carried a b S)) = sign S (carried a b S) :=
    sign_comp_prodMap hi i1 (h.sub_mem hS (h1 hS)) ⟨a.symm, rfl⟩ ⟨b, rfl⟩
  rw [← hσ.mul_eq_sign (h1 hS) (h1 (h1 hS)) i1 (isInvertible_carried i1),
    ← hσ.mul_eq_sign hS (h1 hS) hi i1] at h2
  have h3 := hσ.mul_self (h1 hS) i1
  linear_combination σ (carried a b S) * h2 + (σ S - σ (carried a b (carried a b S))) * h3

end Symmetry

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

namespace Pieces

variable (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) (a : E₂ ≃ₗᵢ[ℝ] E₂) (b : F₂ ≃ₗᵢ[ℝ] F₂)

/-- The second piece is carried over by the isometries `a` and `b`. -/
def carry : Pieces E F (E₁ × E₂) (F₁ × F₂) where
  cut := (ContinuousLinearMap.id ℝ E₁).prodMap (a : E₂ →L[ℝ] E₂) ∘L P.cut
  cutF := (ContinuousLinearMap.id ℝ F₁).prodMap (b : F₂ →L[ℝ] F₂) ∘L P.cutF
  glue := P.glue ∘L (ContinuousLinearMap.id ℝ E₁).prodMap (a.symm : E₂ →L[ℝ] E₂)
  glueF := P.glueF ∘L (ContinuousLinearMap.id ℝ F₁).prodMap (b.symm : F₂ →L[ℝ] F₂)
  glue_cut u := (congrArg (fun v => P.glue ((P.cut u).1, v)) (a.symm_apply_apply _)).trans
    (P.glue_cut u)
  glueF_cutF w := (congrArg (fun v => P.glueF ((P.cutF w).1, v)) (b.symm_apply_apply _)).trans
    (P.glueF_cutF w)

variable {P a b} {T : E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {c ε : ℝ}

omit [NormedSpace ℝ E₁] in
private theorem norm_mk_map (v : E₁ × E₂) : ‖(v.1, a v.2)‖ = ‖v‖ :=
  congrArg (max ‖v.1‖) (a.norm_map v.2)

theorem IsBoundedBy.carry (h : P.IsBoundedBy c) : (P.carry a b).IsBoundedBy c where
  norm_cut u := (norm_mk_map _).trans_le (h.norm_cut u)
  norm_cutF w := (norm_mk_map _).trans_le (h.norm_cutF w)
  norm_glue v := (h.norm_glue _).trans_eq (congrArg (c * ·) (norm_mk_map (a := a.symm) v))
  norm_glueF w := (h.norm_glueF _).trans_eq (congrArg (c * ·) (norm_mk_map (a := b.symm) w))

theorem isSplit_carry : (P.carry a b).IsSplit T (T₁.prodMap T₂) ε ↔
    P.IsSplit T (T₁.prodMap ((b.symm : F₂ →L[ℝ] F₂) ∘L T₂ ∘L (a : E₂ →L[ℝ] E₂))) ε := by
  have h1 (u : E) : ‖T₁.prodMap T₂ ((P.carry a b).cut u) - (P.carry a b).cutF (T u)‖ =
      ‖T₁.prodMap ((b.symm : F₂ →L[ℝ] F₂) ∘L T₂ ∘L (a : E₂ →L[ℝ] E₂)) (P.cut u) -
        P.cutF (T u)‖ := by
    rw [← norm_mk_map (a := b) (_ - P.cutF (T u))]
    refine congrArg norm (Prod.ext rfl ?_)
    change T₂ (a _) - b _ = b (b.symm (T₂ (a _)) - _)
    rw [map_sub, b.apply_symm_apply]
    rfl
  have h2 (v : E₁ × E₂) : ‖T ((P.carry a b).glue v) - (P.carry a b).glueF (T₁.prodMap T₂ v)‖ =
      ‖T (P.glue (v.1, a.symm v.2)) - P.glueF (T₁.prodMap ((b.symm : F₂ →L[ℝ] F₂) ∘L T₂ ∘L
        (a : E₂ →L[ℝ] E₂)) (v.1, a.symm v.2))‖ := by
    change _ = ‖_ - P.glueF (T₁ v.1, b.symm (T₂ (a (a.symm v.2))))‖
    rw [a.apply_symm_apply]
    rfl
  refine ⟨fun h => ⟨fun u => (h1 u).symm.trans_le (h.comm_cut u), fun v => ?_⟩,
    fun h => ⟨fun u => (h1 u).trans_le (h.comm_cut u), fun v => ?_⟩⟩
  · have h3 := h.comm_glue (v.1, a v.2)
    rw [h2, norm_mk_map] at h3
    dsimp only at h3
    rwa [a.symm_apply_apply] at h3
  · rw [h2, ← norm_mk_map (a := a.symm) v]
    exact h.comm_glue _

theorem glued_carry {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} :
    (P.carry a b).glued T (together S₁ S₂) = P.glued T (together S₁
      (carried a.symm.toContinuousLinearEquiv b.symm.toContinuousLinearEquiv S₂)) := by
  refine ContinuousLinearMap.ext fun ⟨u, c⟩ => ?_
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := (append p₁ p₂).surjective c
  have h1 : carried a.symm.toContinuousLinearEquiv b.symm.toContinuousLinearEquiv S₂ (0, c₂) =
      (b.symm (S₂ (0, c₂)).1, (S₂ (0, c₂)).2) := by
    change (b.symm (S₂ (a 0, c₂)).1, (S₂ (a 0, c₂)).2) = _
    rw [map_zero]
  rw [glued_apply, glued_apply, together_apply, together_apply, together_apply, together_apply,
    Prod.snd_zero, h1]
  rfl

end Pieces

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}

theorem IsExhausting.carry (h : IsExhausting l P) (a : E₂ ≃ₗᵢ[ℝ] E₂) (b : F₂ ≃ₗᵢ[ℝ] F₂) :
    IsExhausting l fun i => (P i).carry a b where
  exists_isBoundedBy := h.exists_isBoundedBy.imp fun _ hc => hc.mono fun _ hi => hi.carry
  tendsto_glueF w := by
    have h1 := h.tendsto_glueF (w.1, b.symm w.2)
    have h2 : Continuous fun w : F₁ × F₂ => (w.1, b w.2) := by fun_prop
    have h3 := (h2.tendsto _).comp h1
    dsimp only at h3
    rwa [b.apply_symm_apply] at h3
  tendsto_comp φ := by
    have h1 := h.tendsto_comp (φ ∘L (ContinuousLinearMap.id ℝ E₁).prodMap (a : E₂ →L[ℝ] E₂))
    have h2 : Continuous fun ψ : E₁ × E₂ →L[ℝ] ℝ =>
        ψ ∘L (ContinuousLinearMap.id ℝ E₁).prodMap (a.symm : E₂ →L[ℝ] E₂) := by fun_prop
    have h3 := (h2.tendsto _).comp h1
    have h4 : (φ ∘L (ContinuousLinearMap.id ℝ E₁).prodMap (a : E₂ →L[ℝ] E₂)) ∘L
        (ContinuousLinearMap.id ℝ E₁).prodMap (a.symm : E₂ →L[ℝ] E₂) = φ :=
      ContinuousLinearMap.ext fun v => congrArg (fun w => φ (v.1, w)) (a.apply_symm_apply v.2)
    rwa [h4] at h3

variable {χ : ι → ℤ} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} {σ : ∀ i, BorderFunction (E i) (F i)}
  {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {σ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}
  {σ₂ : BorderFunction E₂ F₂}

/-- **The second piece may be moved** by the square of a symmetry of its operators. -/
theorem MultipliesAlong.carry [CompleteSpace E₂] [CompleteSpace F₂]
    (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (a : E₂ ≃ₗᵢ[ℝ] E₂) (b : F₂ ≃ₗᵢ[ℝ] F₂)
    (hab : ∀ T ∈ 𝒟₂, (b.symm : F₂ →L[ℝ] F₂) ∘L T ∘L (a : E₂ →L[ℝ] E₂) ∈ 𝒟₂) :
    MultipliesAlong l (fun i => (P i).carry (a.trans a) (b.trans b)) χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ where
  __ := h
  isExhausting := h.isExhausting.carry _ _
  exists_isSplit h₁ h₂ hε := (h.exists_isSplit h₁ (hab _ (hab _ h₂)) hε).mono
    fun i ⟨T, hT, hs⟩ => ⟨T, hT, Pieces.isSplit_carry.2 hs⟩
  exists_eq p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂ := by
    set a' := a.symm.toContinuousLinearEquiv
    set b' := b.symm.toContinuousLinearEquiv
    have h3 : corner (carried a' b' (carried a' b' S₂)) ∈ 𝒟₂ := by
      rw [corner_carried, corner_carried]
      exact hab _ (hab _ h₂)
    obtain ⟨ε, hε, h4⟩ := h.exists_eq h₁ h3 i₁ (isInvertible_carried (isInvertible_carried i₂))
    refine ⟨ε, hε, h4.mono fun i hi T hT hs => ?_⟩
    rw [← h.orients_second.carried_carried (a := a') (b := b') h.second hab h₂ i₂]
    rw [Pieces.glued_carry]
    refine hi T hT ?_
    rw [corner_carried, corner_carried]
    exact (Pieces.isSplit_carry (a := a.trans a) (b := b.trans b)).1 hs

end FurtherProofs.InstantonKnot
