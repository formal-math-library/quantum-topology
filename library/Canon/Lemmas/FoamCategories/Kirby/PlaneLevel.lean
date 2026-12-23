/-
Surfaces of the hyperplane `x₂ = 0` given by a regular level.
-/
import Canon.Lemmas.Knot.Cobordism.LevelChart
import Canon.Lemmas.Knot.Cobordism.SaddleSurface

/-!
# Level surfaces in the hyperplane `x₂ = 0` of space-time

A smooth function of `(x₀, x₁, t)` with regular zero level cuts out of the hyperplane `x₂ = 0` of
`ℝ³ × ℝ` a surface, oriented by the gradient: where the horizontal part of the gradient does not
vanish, the coframe is that of a collar over the horizontal tangent vector.

## Main results

* `FoamCat.PlaneLevel.exists_chart`: every point of the surface lies in a positive parametrization.
-/

open scoped ContDiff Topology

noncomputable section

open Knot

namespace FoamCat.PlaneLevel

variable {F : ℝ × ℝ × ℝ → ℝ}

/-- The gradient. -/
def grad (F : ℝ × ℝ × ℝ → ℝ) (Q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ F Q (1, 0, 0), fderiv ℝ F Q (0, 1, 0), fderiv ℝ F Q (0, 0, 1))

theorem fderiv_apply (Q v : ℝ × ℝ × ℝ) :
    fderiv ℝ F Q v = v.1 * (grad F Q).1 + v.2.1 * (grad F Q).2.1 + v.2.2 * (grad F Q).2.2 := by
  obtain ⟨a, b, c⟩ := v
  have h : ((a, b, c) : ℝ × ℝ × ℝ) =
      a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • (0, 1, 0) + c • (0, 0, 1) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

theorem grad_ne_zero {Q : ℝ × ℝ × ℝ} (h : fderiv ℝ F Q ≠ 0) : grad F Q ≠ 0 := fun h0 =>
  h (ContinuousLinearMap.ext fun v => by rw [fderiv_apply, h0]; simp)

/-- The zero set of `F` in the hyperplane `x₂ = 0`. -/
def carrier (F : ℝ × ℝ × ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {x | x.1 2 = 0 ∧ F (x.1 0, x.1 1, x.2) = 0}

theorem mem_carrier_iff (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    x ∈ carrier F ↔ saddlePlaneIncl (saddlePlaneCoord x) = x ∧ F (saddlePlaneCoord x) = 0 := by
  rw [saddlePlaneIncl_saddlePlaneCoord_iff, saddlePlaneCoord_apply]
  rfl

/-- The orientation of the surface by the gradient. -/
def coframe (F : ℝ × ℝ × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if (grad F (saddlePlaneCoord x)).1 = 0 ∧ (grad F (saddlePlaneCoord x)).2.1 = 0 then
    ((grad F (saddlePlaneCoord x)).2.2 • (EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
      (EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
  else collarCoframe
    !₂[-(grad F (saddlePlaneCoord x)).2.1 / 2, (grad F (saddlePlaneCoord x)).1 / 2, 0]

/-- The coframe is positive on two tangent vectors whose cross product is a positive multiple of
the gradient. -/
theorem wedge_coframe_pos {Q u v : ℝ × ℝ × ℝ} {l : ℝ} (hl : 0 < l) (hN : grad F Q ≠ 0)
    (h1 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = l * (grad F Q).1)
    (h2 : u.2.2 * v.1 - u.1 * v.2.2 = l * (grad F Q).2.1)
    (h3 : u.1 * v.2.1 - u.2.1 * v.1 = l * (grad F Q).2.2) :
    0 < wedge (coframe F (saddlePlaneIncl Q)) (saddlePlaneIncl u) (saddlePlaneIncl v) := by
  rw [coframe, saddlePlaneCoord_saddlePlaneIncl]
  split_ifs with h
  · have hN3 : (grad F Q).2.2 ≠ 0 := fun h3' => hN (Prod.ext h.1 (Prod.ext h.2 h3'))
    have e : wedge ((grad F Q).2.2 • (EuclideanSpace.proj (0 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
        (EuclideanSpace.proj (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
        (saddlePlaneIncl u) (saddlePlaneIncl v) = l * (grad F Q).2.2 ^ 2 := by
      rw [wedge_apply]
      simp
      linear_combination (grad F Q).2.2 * h3
    rw [e]
    positivity
  · have hin : ∀ w : ℝ × ℝ × ℝ,
        inner ℝ (!₂[-(grad F Q).2.1 / 2, (grad F Q).1 / 2, 0] : EuclideanSpace ℝ (Fin 3))
          (saddlePlaneIncl w).1 = (-(grad F Q).2.1 * w.1 + (grad F Q).1 * w.2.1) / 2 := by
      intro w
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
      ring
    have e : wedge (collarCoframe !₂[-(grad F Q).2.1 / 2, (grad F Q).1 / 2, 0])
        (saddlePlaneIncl u) (saddlePlaneIncl v) =
          l * ((grad F Q).1 ^ 2 + (grad F Q).2.1 ^ 2) / 2 := by
      rw [wedge_apply, collarCoframe_eq]
      simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, hin, saddlePlaneIncl_snd]
      linear_combination ((grad F Q).1 / 2) * h1 + ((grad F Q).2.1 / 2) * h2
    rw [e]
    rcases not_and_or.1 h with h | h <;> positivity

/-- A regular point of the surface at which the derivative in the first of the cyclically ordered
coordinates `σ (a, b, c)` does not vanish lies in a positive parametrization. -/
theorem exists_chart_of_arrangement (hF : ContDiff ℝ ∞ F) (σ τ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (hτσ : ∀ P, τ (σ P) = P) (hστ : ∀ P, σ (τ P) = P)
    (hcross : ∀ Q, fderiv ℝ F Q (σ (1, 0, 0)) ≠ 0 → ∀ b c : ℝ,
      fderiv ℝ F Q (σ (b, 1, 0)) = 0 → fderiv ℝ F Q (σ (c, 0, 1)) = 0 →
      (fderiv ℝ F Q (σ (1, 0, 0)) > 0 →
        0 < wedge (coframe F (saddlePlaneIncl Q)) (saddlePlaneIncl (σ (b, 1, 0)))
          (saddlePlaneIncl (σ (c, 0, 1)))) ∧
      (fderiv ℝ F Q (σ (1, 0, 0)) < 0 →
        0 < wedge (coframe F (saddlePlaneIncl Q)) (saddlePlaneIncl (σ (c, 0, 1)))
          (saddlePlaneIncl (σ (b, 1, 0)))))
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ carrier F)
    (hd : fderiv ℝ F (saddlePlaneCoord x) (σ (1, 0, 0)) ≠ 0) :
    ∃ V φ, IsPositiveChart (carrier F) (coframe F) V φ ∧ x ∈ φ '' V := by
  obtain ⟨hx1, hx2⟩ := (mem_carrier_iff x).1 hx
  set H : ℝ × ℝ × ℝ → ℝ := fun P => F (σ P) with hHdef
  have hH : ContDiff ℝ ∞ H := hF.comp σ.contDiff
  have hfd : ∀ P v, fderiv ℝ H P v = fderiv ℝ F (σ P) (σ v) := by
    intro P v
    have h2 : HasFDerivAt H ((fderiv ℝ F (σ P)).comp σ) P :=
      HasFDerivAt.comp (f := fun P => σ P) P
        (hF.differentiable (by simp)).differentiableAt.hasFDerivAt σ.hasFDerivAt
    rw [h2.fderiv]
    rfl
  set P₀ : ℝ × ℝ × ℝ := τ (saddlePlaneCoord x)
  have hσP₀ : σ P₀ = saddlePlaneCoord x := hστ _
  have h0 : H P₀ = 0 := by rw [hHdef]; dsimp only; rwa [hσP₀]
  set g : ℝ × ℝ × ℝ → ℝ := fun P => fderiv ℝ F (σ P) (σ (1, 0, 0)) with hgdef
  have hgc : Continuous g :=
    ((hF.continuous_fderiv (by simp)).comp σ.continuous).clm_apply continuous_const
  have hg0 : g P₀ ≠ 0 := by simpa [hgdef, hσP₀] using hd
  have hd' : fderiv ℝ H P₀ (1, 0, 0) ≠ 0 := by rw [hfd]; exact hg0
  obtain ⟨W, V, f, hWo, hWsub, hVo, hP₀V, hf₀, hf, hgr, hz⟩ :=
    exists_graph_of_fderiv_ne_zero hH h0 hd'
      (isOpen_lt continuous_const (hgc.mul continuous_const))
      (show P₀ ∈ {P | 0 < g P * g P₀} from mul_self_pos.2 hg0)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := graph_chart (saddlePlaneIncl.comp σ) (τ.comp saddlePlaneCoord)
    (fun P => by
      show τ (saddlePlaneCoord (saddlePlaneIncl (σ P))) = P
      rw [saddlePlaneCoord_saddlePlaneIncl, hτσ])
    (S := carrier F) (H := H)
    (fun y => by
      rw [mem_carrier_iff]
      show _ ↔ saddlePlaneIncl (σ (τ (saddlePlaneCoord y))) = y ∧
        F (σ (τ (saddlePlaneCoord y))) = 0
      rw [hστ])
    hWo hVo hf hgr hz
  have key : ∀ bc ∈ V, 0 < g (f bc, bc) * g P₀ ∧ _ := fun bc hbc => by
    have t1 := fderiv_graph_eq_zero hH hVo hf (fun bc hbc => (hgr bc hbc).2) hbc (1, 0)
    have t2 := fderiv_graph_eq_zero hH hVo hf (fun bc hbc => (hgr bc hbc).2) hbc (0, 1)
    rw [hfd] at t1 t2
    have hs : 0 < g (f bc, bc) * g P₀ := hWsub (hgr bc hbc).1
    exact ⟨hs, hcross _ (left_ne_zero_of_mul hs.ne') _ _ t1 t2⟩
  have himg : (saddlePlaneIncl.comp σ) (f P₀.2, P₀.2) = x := by
    rw [hf₀]
    show saddlePlaneIncl (σ P₀) = x
    rw [hσP₀]
    exact hx1
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · refine ⟨_, _, isPositiveChart_comp_swap hVo hc1 hc2 hc3 fun bc hbc => ?_, P₀.2.swap,
      by simpa using hP₀V, by simpa using himg⟩
    rw [hc4 bc hbc, hc4 bc hbc]
    exact (key bc hbc).2.2 (neg_of_mul_pos_left (by linarith [(key bc hbc).1]) hneg.le)
  · refine ⟨V, _, ⟨hVo, hc1, hc2, hc3, fun bc hbc => ?_⟩, P₀.2, hP₀V, himg⟩
    rw [hc4 bc hbc, hc4 bc hbc]
    exact (key bc hbc).2.1 (pos_of_mul_pos_left (key bc hbc).1 hpos.le)

/-- **Every regular point of the surface lies in a positive parametrization.** -/
theorem exists_chart (hF : ContDiff ℝ ∞ F) {x : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hx : x ∈ carrier F) (hreg : fderiv ℝ F (saddlePlaneCoord x) ≠ 0) :
    ∃ V φ, IsPositiveChart (carrier F) (coframe F) V φ ∧ x ∈ φ '' V := by
  have hgrad : ∀ {Q v}, fderiv ℝ F Q v ≠ 0 → grad F Q ≠ 0 := fun h =>
    grad_ne_zero fun h0 => h (by rw [h0]; rfl)
  have h0 := grad_ne_zero hreg
  by_cases ha : (grad F (saddlePlaneCoord x)).1 ≠ 0
  · refine exists_chart_of_arrangement hF (ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.id ℝ _) (fun _ => rfl) (fun _ => rfl)
      (fun Q hd b c t1 t2 => ?_) hx ha
    have hQ := hgrad hd
    simp only [ContinuousLinearMap.id_apply, fderiv_apply, one_mul, zero_mul, add_zero]
      at hd t1 t2 ⊢
    constructor <;> intro hs
    · exact wedge_coframe_pos (inv_pos.2 hs) hQ
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    · exact wedge_coframe_pos (inv_pos.2 (neg_pos.2 hs)) hQ
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
  by_cases hb : (grad F (saddlePlaneCoord x)).2.1 ≠ 0
  · refine exists_chart_of_arrangement hF permCAB permBCA (fun _ => rfl) (fun _ => rfl)
      (fun Q hd b c t1 t2 => ?_) hx hb
    have hQ := hgrad hd
    have e : ∀ a b c : ℝ, permCAB (a, b, c) = (c, a, b) := fun _ _ _ => rfl
    simp only [e, fderiv_apply, one_mul, zero_mul, add_zero, zero_add] at hd t1 t2 ⊢
    constructor <;> intro hs
    · exact wedge_coframe_pos (inv_pos.2 hs) hQ
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    · exact wedge_coframe_pos (inv_pos.2 (neg_pos.2 hs)) hQ
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
  · have hc : (grad F (saddlePlaneCoord x)).2.2 ≠ 0 := fun h =>
      h0 (Prod.ext (not_not.1 ha) (Prod.ext (not_not.1 hb) h))
    refine exists_chart_of_arrangement hF permBCA permCAB (fun _ => rfl) (fun _ => rfl)
      (fun Q hd b c t1 t2 => ?_) hx hc
    have hQ := hgrad hd
    have e : ∀ a b c : ℝ, permBCA (a, b, c) = (b, c, a) := fun _ _ _ => rfl
    simp only [e, fderiv_apply, one_mul, zero_mul, add_zero, zero_add] at hd t1 t2 ⊢
    constructor <;> intro hs
    · exact wedge_coframe_pos (inv_pos.2 hs) hQ
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    · exact wedge_coframe_pos (inv_pos.2 (neg_pos.2 hs)) hQ
        (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)

end FoamCat.PlaneLevel

end
