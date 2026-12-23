/-
Further unknowns and equations that are given by vectors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CompactBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineBorders

/-!
# Further unknowns and equations that are given by vectors

Operators with further unknowns and equations are glued along a long neck.  If the unknowns and
equations are given by vectors on the two parts, then those of the glued operator are given by the
glued vectors.  The glued operator is invertible if both operators are.

## Main results

* `FurtherProofs.InstantonKnot.borderedBy_eq_glued`: unknowns and equations of glued operators.
* `FurtherProofs.InstantonKnot.Pieces.IsSplit.isInvertible_together`: **glued operators are
  invertible**, with a bound.
-/

open Filter MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]

section Space

variable [NormedSpace ℝ F] [NormedSpace ℝ F₁] [NormedSpace ℝ F₂] {p q p₁ q₁ p₂ q₂ : ℕ}

/-- Operators with further unknowns and equations are carried to such operators. -/
theorem carried_borderedBy {a : E ≃L[ℝ] E₁} {b : F ≃L[ℝ] F₁} (T : E →L[ℝ] F) (ψ : Fin p → F)
    (w : Fin q → E →L[ℝ] ℝ) : carried a b (borderedBy T ψ w 0) =
      borderedBy (b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap) (fun i => b (ψ i))
        (fun j => w j ∘L a.symm.toContinuousLinearMap) 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [carried, borderedBy_apply]

/-- Operators with further unknowns and equations that differ little. -/
theorem norm_borderedBy_sub_le {T T' : E →L[ℝ] F} {ψ ψ' : Fin p → F} {w w' : Fin q → E →L[ℝ] ℝ}
    {M : Matrix (Fin q) (Fin p) ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hT : ‖T' - T‖ ≤ ε)
    (hψ : ∀ i, ‖ψ' i - ψ i‖ ≤ ε) (hw : ∀ j, ‖w' j - w j‖ ≤ ε) :
    ‖borderedBy T' ψ' w' M - borderedBy T ψ w M‖ ≤ (p + 1) * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : (borderedBy T' ψ' w' M - borderedBy T ψ w M) x =
      ((T' - T) x.1 + ∑ i, x.2 i • (ψ' i - ψ i), fun j => (w' j - w j) x.1) := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp only [sub_apply, borderedBy_apply, Prod.fst_sub, smul_sub, Finset.sum_sub_distrib]
      abel
    · simp [borderedBy_apply]
  have h2 (i : Fin p) : ‖x.2 i • (ψ' i - ψ i)‖ ≤ ‖x‖ * ε := by
    rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)) (hψ i) (norm_nonneg _)
      (norm_nonneg _)
  have h3 : ‖∑ i, x.2 i • (ψ' i - ψ i)‖ ≤ p * (‖x‖ * ε) := by
    simpa using norm_sum_le_of_le Finset.univ fun i _ => h2 i
  have h4 : ‖(T' - T) x.1‖ ≤ ε * ‖x‖ :=
    ((T' - T).le_of_opNorm_le hT x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hε)
  have h5 (j : Fin q) : ‖(w' j - w j) x.1‖ ≤ ε * ‖x‖ :=
    ((w' j - w j).le_of_opNorm_le (hw j) x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hε)
  have h6 : 0 ≤ p * (ε * ‖x‖) := by positivity
  rw [h1, Prod.norm_mk]
  refine max_le ((norm_add_le _ _).trans ?_) ((pi_norm_le_iff_of_nonneg (by positivity)).2
    fun j => (h5 j).trans ?_) <;> linarith

/-- **A glued operator is invertible** if the two operators have bounded inverses. -/
theorem Pieces.IsSplit.isInvertible_together [CompleteSpace E] [CompleteSpace F]
    {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {T : E →L[ℝ] F}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} {ε c : ℝ}
    (h : P.IsSplit T ((corner S₁).prodMap (corner S₂)) ε) (hS : P.IsFar (together S₁ S₂) 0)
    (hP : P.IsBoundedBy c) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (h₁ : ∀ x, ‖x‖ ≤ c * ‖S₁ x‖) (h₂ : ∀ x, ‖x‖ ≤ c * ‖S₂ x‖) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hsmall : 2 * c ^ 2 * ε ≤ 1) : (P.glued T (together S₁ S₂)).IsInvertible ∧
      ∀ x, ‖x‖ ≤ 2 * c ^ 3 * ‖P.glued T (together S₁ S₂) x‖ := by
  have h3 : (P.dealt (append p₁ p₂) (append q₁ q₂)).IsSplit (P.glued T (together S₁ S₂))
      (S₁.prodMap S₂) (ε + 0) := by
    refine Pieces.IsSplit.dealt (by rwa [corner_together]) hS (fun ⟨x, z⟩ => ?_) hε le_rfl
      (norm_append _ _) (norm_append _ _)
    obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective z
    rw [together_apply, deal_apply, deal_apply]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [add_zero] at h3
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h4 (w) : ‖(S₁.prodMap S₂).inverse w‖ ≤ c * ‖w‖ := by
    obtain ⟨x, rfl⟩ := (i₁.prodMap i₂).bijective.2 w
    rw [(i₁.prodMap i₂).inverse_apply_self]
    exact norm_prod_le_iff.2
      ⟨(h₁ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le (S₁.prodMap S₂ x)) hc0),
        (h₂ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le (S₁.prodMap S₂ x)) hc0)⟩
  obtain ⟨D, hD, h5⟩ := h3.exists_equiv (hP.dealt hc (norm_append _ _) (norm_append _ _))
    (i₁.prodMap i₂) hc h4 hε hsmall
  refine ⟨⟨D, hD⟩, fun x => ?_⟩
  rw [← hD]
  simpa using h5 (D x)

end Space

/-- **The further unknowns and equations of a glued operator** that are given by vectors. -/
theorem borderedBy_eq_glued [InnerProductSpace ℝ F] [InnerProductSpace ℝ F₁]
    [InnerProductSpace ℝ F₂] {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {T : E →L[ℝ] F}
    {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {v : E →L[ℝ] F} {v₁ : E₁ →L[ℝ] F₁} {v₂ : E₂ →L[ℝ] F₂}
    {p₁ q₁ p₂ q₂ : ℕ} {ψ : Fin (p₁ + p₂) → F} {ψ₁ : Fin p₁ → F₁} {ψ₂ : Fin p₂ → F₂}
    {w : Fin (q₁ + q₂) → F} {w₁ : Fin q₁ → F₁} {w₂ : Fin q₂ → F₂}
    (hv₁ : ∀ w x, ⟪w, v₁ (P.cut x).1⟫ = ⟪P.glueF (w, 0), v x⟫)
    (hv₂ : ∀ w x, ⟪w, v₂ (P.cut x).2⟫ = ⟪P.glueF (0, w), v x⟫)
    (h₁ : ∀ i, ψ (.castAdd p₂ i) = P.glueF (ψ₁ i, 0))
    (h₂ : ∀ i, ψ (.natAdd p₁ i) = P.glueF (0, ψ₂ i))
    (h₁' : ∀ j, w (.castAdd q₂ j) = P.glueF (w₁ j, 0))
    (h₂' : ∀ j, w (.natAdd q₁ j) = P.glueF (0, w₂ j)) :
    borderedBy T ψ (fun j => innerSL ℝ (w j) ∘L v) 0 =
      P.glued T (together (borderedBy T₁ ψ₁ (fun j => innerSL ℝ (w₁ j) ∘L v₁) 0)
        (borderedBy T₂ ψ₂ (fun j => innerSL ℝ (w₂ j) ∘L v₂) 0)) := by
  have h {x y : F} (h : x = y) : Tendsto (fun _ : Unit => x - y) ⊤ (𝓝 0) := by
    rw [h, sub_self]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds (tendsto_borderedBy_inner_sub_glued
    (P := fun _ => P) (T := fun _ => T) (ψ := fun _ => ψ) (w := fun _ => w) (fun _ => hv₁)
    (fun _ => hv₂) (fun i => h (h₁ i)) (fun i => h (h₂ i)) (fun i => h (h₁' i))
    fun i => h (h₂' i)))

section Lives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {W' : Type*} [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {B : MetricBundle T W} {p q : ℕ} {K : Set M}

/-- Further unknowns and equations that are given by square integrable functions live where the
functions do. -/
theorem livesIn_borderedBy {D : B.jets →L[ℝ] Lp W' 2 T.volume} {ψ : Fin p → Lp W' 2 T.volume}
    {w : Fin q → Lp W 2 T.volume} (hψ : ∀ i, ∀ᵐ x ∂T.volume, x ∉ K → ψ i x = 0)
    (hw : ∀ j, ∀ᵐ x ∂T.volume, x ∉ K → w j x = 0) :
    LivesIn K (borderedBy D ψ (fun j => innerSL ℝ (w j) ∘L B.jetValue) 0) where
  ae_eq_zero u := by
    have h1 : (borderedBy D ψ (fun j => innerSL ℝ (w j) ∘L B.jetValue) 0 (0, u)).1 =
        ∑ i, u i • ψ i := by simp [borderedBy_apply]
    rw [h1]
    refine Finset.sum_induction _ (fun f : Lp W' 2 T.volume => ∀ᵐ x ∂T.volume, x ∉ K → f x = 0)
      (fun f g hf hg => ?_) ((Lp.coeFn_zero W' 2 T.volume).mono fun _ hx _ => hx) fun i _ => ?_
    · filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3 hx
      rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
    · filter_upwards [hψ i, Lp.coeFn_smul (u i) (ψ i)] with x h1 h2 hx
      rw [h2, Pi.smul_apply, h1 hx, smul_zero]
  apply_eq_zero J hJ := by
    have h1 (j : Fin q) : ⟪w j, B.jetValue J⟫ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hw j, hJ] with x h1 h2
      by_cases hx : x ∈ K
      · rw [(h2 (not_not.2 hx)).1, inner_zero_right, Pi.zero_apply]
      · rw [h1 hx, inner_zero_left, Pi.zero_apply]
    funext j
    simp [borderedBy_apply, h1]

end Lives

end FurtherProofs.InstantonKnot
