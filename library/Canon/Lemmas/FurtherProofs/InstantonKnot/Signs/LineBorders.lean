/-
Further unknowns and equations of operators over a cylinder which is cut in a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together

/-!
# Unknowns and equations over a long cylinder

An operator over a cylinder has finitely many further unknowns and equations, which are given by
functions over the cylinder.  If the cylinder is cut in a long neck, and each of these functions is
near one of the two parts, then the operator is near the one which is glued from operators over the
two parts.

## Main results

* `FurtherProofs.InstantonKnot.tendsto_borderedBy_sub_glued`,
  `FurtherProofs.InstantonKnot.tendsto_borderedBy_inner_sub_glued`: operators whose unknowns and
  equations are those of the pieces in the limit.
* `FurtherProofs.InstantonKnot.MetricFrame.End.tendsto_glueF_fst_sub`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.tendsto_glueF_snd_sub`: functions over the pieces
  as functions over the cylinder.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Glued

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {ι : Type*} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {T : ι → E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {p₁ q₁ p₂ q₂ : ℕ}
  {ψ : ι → Fin (p₁ + p₂) → F} {ψ₁ : Fin p₁ → F₁} {ψ₂ : Fin p₂ → F₂}
  {w : ι → Fin (q₁ + q₂) → E →L[ℝ] ℝ} {w₁ : Fin q₁ → E₁ →L[ℝ] ℝ} {w₂ : Fin q₂ → E₂ →L[ℝ] ℝ}

/-- **An operator is near the one which is glued from the pieces** if its further unknowns and
equations are near those of the pieces. -/
theorem tendsto_borderedBy_sub_glued
    (h₁ : ∀ i, Tendsto (fun n => ψ n (.castAdd p₂ i) - (P n).glueF (ψ₁ i, 0)) l (𝓝 0))
    (h₂ : ∀ i, Tendsto (fun n => ψ n (.natAdd p₁ i) - (P n).glueF (0, ψ₂ i)) l (𝓝 0))
    (h₁' : ∀ j, Tendsto (fun n => w n (.castAdd q₂ j) - w₁ j ∘L .fst ℝ E₁ E₂ ∘L (P n).cut) l (𝓝 0))
    (h₂' : ∀ j, Tendsto (fun n => w n (.natAdd q₁ j) - w₂ j ∘L .snd ℝ E₁ E₂ ∘L (P n).cut) l
      (𝓝 0)) :
    Tendsto (fun n => borderedBy (T n) (ψ n) (w n) 0 -
      (P n).glued (T n) (together (borderedBy T₁ ψ₁ w₁ 0) (borderedBy T₂ ψ₂ w₂ 0))) l (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => (∑ i, ‖ψ n (.castAdd p₂ i) - (P n).glueF (ψ₁ i, 0)‖ +
    ∑ i, ‖ψ n (.natAdd p₁ i) - (P n).glueF (0, ψ₂ i)‖) +
      (∑ j, ‖w n (.castAdd q₂ j) - w₁ j ∘L .fst ℝ E₁ E₂ ∘L (P n).cut‖ +
        ∑ j, ‖w n (.natAdd q₁ j) - w₂ j ∘L .snd ℝ E₁ E₂ ∘L (P n).cut‖)) (fun n => ?_) ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨x, s⟩ => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective s
    have h1 (i) := (norm_le_pi_norm _ i).trans (norm_snd_le (x, append p₁ p₂ (a, b)))
    have h2 : (borderedBy (T n) (ψ n) (w n) 0 -
        (P n).glued (T n) (together (borderedBy T₁ ψ₁ w₁ 0) (borderedBy T₂ ψ₂ w₂ 0)))
          (x, append p₁ p₂ (a, b)) =
          (∑ i, a i • (ψ n (.castAdd p₂ i) - (P n).glueF (ψ₁ i, 0)) +
            ∑ i, b i • (ψ n (.natAdd p₁ i) - (P n).glueF (0, ψ₂ i)),
          append q₁ q₂ (fun j => (w n (.castAdd q₂ j) - w₁ j ∘L .fst ℝ E₁ E₂ ∘L (P n).cut) x,
            fun j => (w n (.natAdd q₁ j) - w₂ j ∘L .snd ℝ E₁ E₂ ∘L (P n).cut) x)) := by
      have h3 := together_apply (S₁ := borderedBy T₁ ψ₁ w₁ 0) (S₂ := borderedBy T₂ ψ₂ w₂ 0) 0 a b
      have h4 := together_apply (S₁ := borderedBy T₁ ψ₁ w₁ 0) (S₂ := borderedBy T₂ ψ₂ w₂ 0)
        ((P n).cut x) a b
      have h5 : ((∑ i, a i • ψ₁ i, ∑ i, b i • ψ₂ i) : F₁ × F₂) =
          ∑ i, a i • (ψ₁ i, 0) + ∑ i, b i • (0, ψ₂ i) := by
        simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      rw [sub_apply, borderedBy_apply, Pieces.glued_apply, h3, h4]
      refine Prod.ext ?_ (funext fun j => j.addCases (fun j => ?_) fun j => ?_)
      · simp [borderedBy_apply, append_apply, Fin.sum_univ_add, smul_sub, h5, -Prod.smul_mk]
        abel
      · simp [borderedBy_apply, append_apply]
      · simp [borderedBy_apply, append_apply]
    have ha (i) : ‖a i‖ ≤ ‖(x, append p₁ p₂ (a, b))‖ := by
      simpa [append_apply] using h1 (.castAdd p₂ i)
    have hb (i) : ‖b i‖ ≤ ‖(x, append p₁ p₂ (a, b))‖ := by
      simpa [append_apply] using h1 (.natAdd p₁ i)
    have hx := norm_fst_le (x, append p₁ p₂ (a, b))
    have hsum {k : ℕ} {v : Fin k → F} {c : Fin k → ℝ}
        (hc : ∀ i, ‖c i‖ ≤ ‖(x, append p₁ p₂ (a, b))‖) :
        ‖∑ i, c i • v i‖ ≤ (∑ i, ‖v i‖) * ‖(x, append p₁ p₂ (a, b))‖ := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, mul_comm]
      gcongr
      exact hc i
    have hcoord {k : ℕ} {v : Fin k → E →L[ℝ] ℝ} (j : Fin k) :
        ‖v j x‖ ≤ (∑ i, ‖v i‖) * ‖(x, append p₁ p₂ (a, b))‖ :=
      ((v j).le_opNorm x).trans (mul_le_mul (Finset.single_le_sum (f := fun i => ‖v i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) hx (norm_nonneg _) (by positivity))
    rw [h2, norm_prod_le_iff, add_mul]
    refine ⟨le_add_of_le_of_nonneg ?_ (by positivity), le_add_of_nonneg_of_le (by positivity) ?_⟩
    · rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hsum ha) (hsum hb))
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [add_mul]
      refine j.addCases (fun j => ?_) fun j => ?_
      · refine (congrArg norm (Fin.append_left _ _ j)).trans_le ?_
        exact le_add_of_le_of_nonneg (hcoord (v := fun j => w n (.castAdd q₂ j) -
          w₁ j ∘L .fst ℝ E₁ E₂ ∘L (P n).cut) j) (by positivity)
      · refine (congrArg norm (Fin.append_right _ _ j)).trans_le ?_
        exact le_add_of_nonneg_of_le (by positivity) (hcoord (v := fun j => w n (.natAdd q₁ j) -
          w₂ j ∘L .snd ℝ E₁ E₂ ∘L (P n).cut) j)
  · have h1 := (tendsto_finsetSum Finset.univ fun i _ => (h₁ i).norm).add
      (tendsto_finsetSum Finset.univ fun i _ => (h₂ i).norm)
    have h2 := (tendsto_finsetSum Finset.univ fun i _ => (h₁' i).norm).add
      (tendsto_finsetSum Finset.univ fun i _ => (h₂' i).norm)
    simpa using h1.add h2

end Glued

section Inner

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [InnerProductSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [InnerProductSpace ℝ F₂] {ι : Type*} {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {T : ι → E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂} {v : E →L[ℝ] F} {v₁ : E₁ →L[ℝ] F₁}
  {v₂ : E₂ →L[ℝ] F₂} {p₁ q₁ p₂ q₂ : ℕ} {ψ : ι → Fin (p₁ + p₂) → F} {ψ₁ : Fin p₁ → F₁}
  {ψ₂ : Fin p₂ → F₂} {w : ι → Fin (q₁ + q₂) → F} {w₁ : Fin q₁ → F₁} {w₂ : Fin q₂ → F₂}

/-- **An operator is near the one which is glued from the pieces** if the vectors of its further
unknowns and equations are near those of the pieces. -/
theorem tendsto_borderedBy_inner_sub_glued
    (hv₁ : ∀ n w x, ⟪w, v₁ ((P n).cut x).1⟫ = ⟪(P n).glueF (w, 0), v x⟫)
    (hv₂ : ∀ n w x, ⟪w, v₂ ((P n).cut x).2⟫ = ⟪(P n).glueF (0, w), v x⟫)
    (h₁ : ∀ i, Tendsto (fun n => ψ n (.castAdd p₂ i) - (P n).glueF (ψ₁ i, 0)) l (𝓝 0))
    (h₂ : ∀ i, Tendsto (fun n => ψ n (.natAdd p₁ i) - (P n).glueF (0, ψ₂ i)) l (𝓝 0))
    (h₁' : ∀ j, Tendsto (fun n => w n (.castAdd q₂ j) - (P n).glueF (w₁ j, 0)) l (𝓝 0))
    (h₂' : ∀ j, Tendsto (fun n => w n (.natAdd q₁ j) - (P n).glueF (0, w₂ j)) l (𝓝 0)) :
    Tendsto (fun n => borderedBy (T n) (ψ n) (fun j => innerSL ℝ (w n j) ∘L v) 0 -
      (P n).glued (T n) (together (borderedBy T₁ ψ₁ (fun j => innerSL ℝ (w₁ j) ∘L v₁) 0)
        (borderedBy T₂ ψ₂ (fun j => innerSL ℝ (w₂ j) ∘L v₂) 0))) l (𝓝 0) := by
  have h {f : ι → F} (hf : Tendsto f l (𝓝 0)) :
      Tendsto (fun n => innerSL ℝ (f n) ∘L v) l (𝓝 0) := by
    have h1 := (((innerSL ℝ).continuous.clm_comp (continuous_const (y := v))).tendsto
      (0 : F)).comp hf
    rw [map_zero, ContinuousLinearMap.zero_comp] at h1
    exact h1
  refine tendsto_borderedBy_sub_glued h₁ h₂ (fun j => (h (h₁' j)).congr fun n => ?_)
    fun j => (h (h₂' j)).congr fun n => ?_
  · ext x
    simp [hv₁]
  · ext x
    simp [hv₂]

end Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)}
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Ψ : T.End J} {F' : MetricBundle Ψ.frame.cylinder V'}
  (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) (a : ℝ)

namespace MetricFrame.End

/-- Functions over the cylinder are moved twice. -/
theorem moveLp_add (c d : ℝ) (f : Lp W 2 Ψ.frame.cylinder.volume) :
    Ψ.moveLp W c (Ψ.moveLp W d f) = Ψ.moveLp W (c + d) f := Lp.ext <| by
  have h := Ψ.frame.isIdentification_translate c
  filter_upwards [h.coeFn_lpEquiv rfl rfl (Ψ.moveLp W d f), h.ae_comp
      ((Ψ.frame.isIdentification_translate d).coeFn_lpEquiv rfl rfl f),
    (Ψ.frame.isIdentification_translate (c + d)).coeFn_lpEquiv rfl rfl f] with p h1 h2 h3
  refine h1.trans ((h2 (mem_univ p)).trans (Eq.trans ?_ h3.symm))
  exact congrArg (fun t => f (t, p.2)) (add_assoc p.1 c d)

private theorem tendsto_half : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
  Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le

/-- **A function over the first piece** is nearly the same function over the cylinder. -/
theorem tendsto_glueF_fst_sub (w : Lp W 2 Ψ.frame.cylinder.volume) :
    Tendsto (fun r : Ioi (0 : ℝ) => (laterPieces W hF' a r).glueF (w, 0) - w) atTop (𝓝 0) := by
  have hs : Measurable fun p : ℝ × Ψ.Slice => Ψ.sign * p.1 + 2 * a := by fun_prop
  have e : Ψ.frame.cylinder.IsIdentification Ψ.frame.cylinder (.refl _) :=
    isIdentification_refl_iff.2 rfl
  have h1 : (e.lpEquiv W rfl rfl).symm w = w := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (Lp.ext (e.coeFn_lpEquiv rfl rfl w)).symm
  refine squeeze_zero_norm (fun r => ?_) ((tendsto_tailLp hs w).comp tendsto_half)
  have h3 := (Ψ.laterNeck a r.2).isSharedCutoff.norm_cutLp_symm_sub_le (a := r / 2) e rfl rfl
    (fun _ => rfl) (fun _ => neckLeft_nonneg _) hs
      (fun x hx => ((Ψ.laterNeck a r.2).eventuallyEq_one hx).self_of_nhds) w
  have h4 : (laterPieces W hF' a r).glueF (w, 0) =
      (Ψ.laterNeck a r.2).isSharedCutoff.symm.cutLp W w +
        (Ψ.laterNeck a r.2).swap.isSharedCutoff.symm.cutLp W 0 := rfl
  rw [h1] at h3
  rwa [h4, map_zero, add_zero]

/-- **A function over the second piece** is nearly the function over the cylinder which is moved. -/
theorem tendsto_glueF_snd_sub (w : Lp W 2 Ψ.frame.cylinder.volume) :
    Tendsto (fun r : Ioi (0 : ℝ) => (laterPieces W hF' a r).glueF (0, w) -
      (Ψ.moveLp W (Ψ.sign * (2 * r - 2 * a))).symm w) atTop (𝓝 0) := by
  have hs : Measurable fun p : ℝ × Ψ.Slice => -Ψ.sign * p.1 := by fun_prop
  refine squeeze_zero_norm (fun r => ?_) ((tendsto_tailLp hs w).comp tendsto_half)
  have h3 := (Ψ.laterNeck a r.2).swap.isSharedCutoff.norm_cutLp_symm_sub_le (a := r / 2)
    (Ψ.frame.isIdentification_translate (Ψ.sign * (2 * r - 2 * a))) rfl rfl (fun _ => rfl)
      (fun _ => neckLeft_nonneg _) hs
        (fun x hx => ((Ψ.laterNeck a r.2).swap.eventuallyEq_one hx).self_of_nhds) w
  have h4 : (laterPieces W hF' a r).glueF (0, w) =
      (Ψ.laterNeck a r.2).isSharedCutoff.symm.cutLp W 0 +
        (Ψ.laterNeck a r.2).swap.isSharedCutoff.symm.cutLp W w := rfl
  rwa [h4, map_zero, zero_add]

/-- Products with the first part of a section. -/
theorem inner_jetValue_cut_fst (r : Ioi (0 : ℝ)) (w : Lp V' 2 Ψ.frame.cylinder.volume)
    (G : F'.jets) : ⟪w, F'.jetValue ((laterPieces V' hF' a r).cut G).1⟫ =
      ⟪(laterPieces V' hF' a r).glueF (w, 0), F'.jetValue G⟫ := by
  have h1 := (Ψ.laterNeck a r.2).isSharedCutoff.jetValue_cutJets (F'.isIdentification_ofSet _) G
  have h2 : (laterPieces V' hF' a r).glueF (w, 0) =
      (Ψ.laterNeck a r.2).isSharedCutoff.symm.cutLp V' w +
        (Ψ.laterNeck a r.2).swap.isSharedCutoff.symm.cutLp V' 0 := rfl
  have h3 := (Ψ.laterNeck a r.2).isSharedCutoff.inner_cutLp_left (F'.jetValue G) w
  rw [h2, map_zero, add_zero, real_inner_comm (F'.jetValue G), ← h3, ← real_inner_comm w]
  exact congrArg (⟪·, w⟫) h1

/-- Products with the second part of a section. -/
theorem inner_jetValue_cut_snd (r : Ioi (0 : ℝ)) (w : Lp V' 2 Ψ.frame.cylinder.volume)
    (G : F'.jets) : ⟪w, F'.jetValue ((laterPieces V' hF' a r).cut G).2⟫ =
      ⟪(laterPieces V' hF' a r).glueF (0, w), F'.jetValue G⟫ := by
  have h1 := (Ψ.laterNeck a r.2).swap.isSharedCutoff.jetValue_cutJets
    ((hF' _).restrOpen (isOpen_lt (by fun_prop) continuous_const)) G
  have h2 : (laterPieces V' hF' a r).glueF (0, w) =
      (Ψ.laterNeck a r.2).isSharedCutoff.symm.cutLp V' 0 +
        (Ψ.laterNeck a r.2).swap.isSharedCutoff.symm.cutLp V' w := rfl
  have h3 := (Ψ.laterNeck a r.2).swap.isSharedCutoff.inner_cutLp_left (F'.jetValue G) w
  rw [h2, map_zero, zero_add, real_inner_comm (F'.jetValue G), ← h3, ← real_inner_comm w]
  exact congrArg (⟪·, w⟫) h1

end MetricFrame.End

end FurtherProofs.InstantonKnot
