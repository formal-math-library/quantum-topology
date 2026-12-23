/-
Coherent signs of operators over a line with a Green operator exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Translations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSigns

/-!
# Coherent signs over a line

The operators `1 + b R` over a line have coherent signs, whatever the limits of the terms are, as
long as the constant operators with these limits are invertible.

## Main results

* `FurtherProofs.InstantonKnot.isTwoCuts_timePieces`: paths are cut at two places.
* `FurtherProofs.InstantonKnot.IsGreen.exists_isGreenLine_of_isInvertible`: **coherent signs
  exist.**
-/

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul)
open private exists_signs from Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSigns
open private isSplitting_greenOperator from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Glueing

noncomputable section

namespace FurtherProofs.InstantonKnot

section Cuts

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {θ θ₁ θ₂ θ₃ θ₄ : ℝ →ᵇ ℝ}
  {c c₁ c₂ c₃ c₄ : ℝ}

/-- Paths are moved and multiplied twice, in two ways. -/
private theorem cutPath_comm (h : ∀ t, θ₁ t * θ₂ (t + c₁) = θ₃ t * θ₄ (t + c₃))
    (hc : c₁ + c₂ = c₃ + c₄) (f : SquarePaths H) :
    cutPath θ₁ c₁ (cutPath θ₂ c₂ f) = cutPath θ₃ c₃ (cutPath θ₄ c₄ f) :=
  (cutPath_cutPath (θ'' := θ₁ * θ₂.compContinuous ⟨(· + c₁), by fun_prop⟩) (fun _ => rfl) rfl
    f).trans (cutPath_cutPath h hc.symm f).symm

private theorem cutPath_zero (c : ℝ) (f : SquarePaths H) : cutPath 0 c f = 0 := by
  have h := cutPath_add_apply (θ := 0) (θ' := 0) (c := c) f
  rwa [add_zero, left_eq_add] at h

private theorem cutPath_sub_cutPath_one (θ : ℝ →ᵇ ℝ) (c : ℝ) (f : SquarePaths H) :
    cutPath θ c f - cutPath 1 c f = -cutPath (1 - θ) c f := by
  have h := cutPath_add_apply (θ := θ) (θ' := 1 - θ) (c := c) f
  rw [add_sub_cancel] at h
  rw [h, sub_add_cancel_left]

private theorem cutPath_cutPath_eq_zero (h : ∀ t, θ₁ t * θ₂ (t + c₁) = 0) (f : SquarePaths H) :
    cutPath θ₁ c₁ (cutPath θ₂ c₂ f) = 0 :=
  (cutPath_cutPath (θ'' := 0) (fun t => (h t).symm) rfl f).trans (cutPath_zero _ f)

variable {A₁ A₂ A₃ C₁ C₂ C₃ D₁ D₃ : ℝ →ᵇ ℝ} {x y z : ℝ}

/-- Cut-offs `A`, `C` and `D` for two cuts, the second of which is later. -/
private theorem cutPath_twice (hx : x = z + y) (e1 : ∀ t, C₁ t * A₁ t = C₁ t)
    (e2 : ∀ t, A₁ (t + y) = D₁ t) (e3 : ∀ t, A₂ t * C₂ (t + z) = A₂ t)
    (e4 : ∀ t, A₂ t * C₁ (t + x) = 0) (e5 : ∀ t, C₃ (t + y) = C₂ t) (e6 : ∀ t, A₃ (t + x) = A₂ t)
    (e7 : ∀ t, D₃ (t + z) = A₂ t) (u v w : SquarePaths H) :
    cutPath C₁ 0 (cutPath A₁ 0 u) = cutPath C₁ 0 u ∧
      cutPath D₁ 0 (cutPath C₂ y u) = cutPath C₂ y (cutPath A₁ 0 u) ∧
      cutPath A₂ z (cutPath C₂ y u) = cutPath A₂ x u ∧
      cutPath A₁ 0 (cutPath C₁ 0 u + cutPath C₃ (-y) v) =
        cutPath C₁ 0 u + cutPath C₃ (-y) (cutPath D₁ 0 v) ∧
      cutPath A₂ x (cutPath C₁ 0 u + cutPath C₃ (-y) v) = cutPath A₂ z v ∧
      cutPath C₁ 0 (cutPath A₁ 0 u + cutPath A₃ (-x) v) = cutPath C₁ 0 u ∧
      cutPath C₂ y (cutPath A₁ 0 u + cutPath A₃ (-x) v) =
        cutPath D₁ 0 (cutPath C₂ y u) + cutPath D₃ (-z) v ∧
      cutPath A₁ 0 (cutPath C₁ 0 u + cutPath C₃ (-y) v) + cutPath A₃ (-x) w =
        cutPath C₁ 0 u + cutPath C₃ (-y) (cutPath D₁ 0 v + cutPath D₃ (-z) w) := by
  subst hx
  have f3 (t : ℝ) : C₃ (t + (z + y)) = C₂ (t + z) := by rw [← add_assoc, e5]
  have f4 (t : ℝ) : C₁ t * A₃ t = 0 := by
    have h := e4 (t - (z + y))
    rwa [sub_add_cancel, ← e6, sub_add_cancel, mul_comm] at h
  have f5 (t : ℝ) : D₁ (t + -y) = A₁ t := by rw [← e2, neg_add_cancel_right]
  have f6 (t : ℝ) : A₃ (t + y) = D₃ t := by
    have h := e7 (t - z)
    rw [sub_add_cancel, ← e6] at h
    rw [h]
    congr 1
    ring
  have f7 (t : ℝ) : C₂ t * D₃ t = D₃ t := by
    have h := e3 (t - z)
    rwa [sub_add_cancel, ← e7, sub_add_cancel, mul_comm] at h
  have f8 (t : ℝ) : C₃ t * D₃ (t + -y) = A₃ t := by
    have h := f7 (t + -y)
    rw [← e5, neg_add_cancel_right] at h
    rw [h, ← f6, neg_add_cancel_right]
  have g1 (u : SquarePaths H) : cutPath C₁ 0 (cutPath A₁ 0 u) = cutPath C₁ 0 u :=
    cutPath_cutPath (fun t => by rw [add_zero, e1]) (add_zero 0) u
  have g1' (u : SquarePaths H) : cutPath A₁ 0 (cutPath C₁ 0 u) = cutPath C₁ 0 u :=
    cutPath_cutPath (fun t => by rw [add_zero, mul_comm, e1]) (add_zero 0) u
  have g2 (u : SquarePaths H) : cutPath D₁ 0 (cutPath C₂ y u) = cutPath C₂ y (cutPath A₁ 0 u) :=
    cutPath_comm (fun t => by rw [add_zero, e2, mul_comm]) (by ring) u
  have g3 (u : SquarePaths H) : cutPath A₁ 0 (cutPath C₃ (-y) u) =
      cutPath C₃ (-y) (cutPath D₁ 0 u) :=
    cutPath_comm (fun t => by rw [add_zero, f5, mul_comm]) (by ring) u
  refine ⟨g1 u, g2 u, cutPath_cutPath (fun t => (e3 t).symm) rfl u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, g1', g3]
  · rw [map_add, cutPath_cutPath_eq_zero e4, zero_add]
    exact cutPath_cutPath (fun t => by rw [f3, e3]) (by ring) v
  · rw [map_add, g1, cutPath_cutPath_eq_zero (fun t => by rw [add_zero, f4]), add_zero]
  · rw [map_add, g2]
    exact congrArg _ (cutPath_cutPath (fun t => by rw [f6, f7]) (by ring) v)
  · rw [map_add, map_add, g1', g3, add_assoc]
    exact congrArg _ (congrArg _ (cutPath_cutPath (fun t => (f8 t).symm) (by ring) w).symm)

end Cuts

section Necks

variable {x y z s s' t t' r r' : ℝ}

private theorem neckPath_div (hr : 0 < r) (s x t : ℝ) :
    neckPath (s / r) x t = neckLeft ((s * t + x * r) / r) := by
  rw [neckPath_apply]
  congr 1
  field_simp

/-- A cut-off is one where another one is not zero. -/
private theorem neckPath_mul_eq_left (hr : 0 < r) (hr' : 0 < r')
    (h : s * t + x * r < r / 2 → s' * t' + y * r' ≤ -(r' / 2)) :
    neckPath (s / r) x t * neckPath (s' / r') y t' = neckPath (s / r) x t := by
  rw [neckPath_div hr, neckPath_div hr']
  rcases lt_or_ge (s * t + x * r) (r / 2) with hx | hx
  · rw [neckLeft_eq_one ((div_le_iff₀ hr').2 ((h hx).trans_eq (by ring))), mul_one]
  · rw [neckLeft_eq_zero ((le_div_iff₀ hr).2 ((by ring : 1 / 2 * r = r / 2).trans_le hx)), zero_mul]

/-- A cut-off is zero where another one is not. -/
private theorem neckPath_mul_eq_zero (hr : 0 < r) (hr' : 0 < r')
    (h : s * t + x * r < r / 2 → r' / 2 ≤ s' * t' + y * r') :
    neckPath (s / r) x t * neckPath (s' / r') y t' = 0 := by
  rw [neckPath_div hr, neckPath_div hr']
  rcases lt_or_ge (s * t + x * r) (r / 2) with hx | hx
  · rw [neckLeft_eq_zero ((le_div_iff₀ hr').2 ((by ring : 1 / 2 * r' = r' / 2).trans_le (h hx))),
      mul_zero]
  · rw [neckLeft_eq_zero ((le_div_iff₀ hr).2 ((by ring : 1 / 2 * r = r / 2).trans_le hx)), zero_mul]

end Necks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {σ : ℝ}

private theorem neckPath_add (hσ : σ * σ = 1) (a : ℝ) (r : Ioi (0 : ℝ)) (t : ℝ) :
    neckPath (-σ / r) (1 - 2 * a / r) (t + σ * (2 * r - 2 * a)) = neckPath (-σ / r) (-1) t := by
  have hr : (r : ℝ) ≠ 0 := r.2.ne'
  rw [neckPath_apply, neckPath_apply]
  congr 1
  field_simp
  linear_combination (2 * a - 2 * r) * hσ

/-- **Paths are cut at two places.** -/
theorem isTwoCuts_timePieces (hσ : σ * σ = 1) {a b : Ioi (0 : ℝ)} (hab : 3 * (a : ℝ) ≤ b) :
    Pieces.IsTwoCuts (timePieces (H := H) hσ 0 b) (timePieces hσ 0 a) (timePieces hσ 0 a)
      (timePieces hσ a b) := by
  have ha : (0 : ℝ) < a := a.2
  have hb : (0 : ℝ) < b := b.2
  have e1 (t : ℝ) : neckPath (σ / a) (2 * 0 / a - 1) t * neckPath (σ / b) (2 * 0 / b - 1) t =
      neckPath (σ / a) (2 * 0 / a - 1) t :=
    neckPath_mul_eq_left ha hb fun h => by linear_combination h + (1 / 2) * hab
  have e2 (t : ℝ) : neckPath (σ / b) (2 * 0 / b - 1) (t + σ * (2 * a - 2 * 0)) =
      neckPath (σ / b) (2 * a / b - 1) t := by
    rw [neckPath_apply, neckPath_apply]
    congr 1
    linear_combination 2 * a / b * hσ
  have e3 (t : ℝ) : neckPath (-σ / b) (-1) t * neckPath (-σ / a) (-1) (t + σ * (2 * b - 2 * a)) =
      neckPath (-σ / b) (-1) t :=
    neckPath_mul_eq_left hb ha fun h => by
      linear_combination h + (1 / 2) * hab + (2 * a - 2 * b) * hσ
  have e4 (t : ℝ) : neckPath (-σ / b) (-1) t *
      neckPath (σ / a) (2 * 0 / a - 1) (t + σ * (2 * b - 2 * 0)) = 0 :=
    neckPath_mul_eq_zero hb ha fun h => by
      linear_combination h + (1 / 2) * hab - 2 * b * hσ
  have h (u v w : SquarePaths H) := cutPath_twice (by ring) e1 e2 e3 e4 (neckPath_add hσ 0 a)
    (neckPath_add hσ 0 b) (neckPath_add hσ a b) u v w
  exact ⟨fun u => (h u 0 0).1.symm, fun u => Prod.ext (h u 0 0).2.1 (h u 0 0).2.2.1,
    fun u v => Prod.ext (h u v 0).2.2.2.1 (h u v 0).2.2.2.2.1,
    fun u v => Prod.ext (h u v 0).2.2.2.2.2.1 (h u v 0).2.2.2.2.2.2.1,
    fun u => (h u 0 0).1.symm, fun u => Prod.ext (h u 0 0).2.1 (h u 0 0).2.2.1,
    fun u v => Prod.ext (h u v 0).2.2.2.1 (h u v 0).2.2.2.2.1,
    fun u v => Prod.ext (h u v 0).2.2.2.2.2.1 (h u v 0).2.2.2.2.2.2.1,
    fun u v w => (h u v w).2.2.2.2.2.2.2⟩

variable {R T : SquarePaths H →L[ℝ] SquarePaths H} {β₀ β₁ : H →L[ℝ] H}

/-- What is left of a pair of paths, glued and cut again, is near the place of the cut. -/
private theorem cutPath_mixing (hσ : σ * σ = 1) (a : ℝ) (r : Ioi (0 : ℝ))
    (v : SquarePaths H × SquarePaths H) :
    cutPath (neckPath (4 * σ / r) (3 / 2)) 0 ((timePieces hσ a r).mixing v) =
      (timePieces hσ a r).mixing v := by
  have hr : (0 : ℝ) < r := r.2
  have e1 (t : ℝ) : neckPath (σ / r) (2 * a / r - 1) (t + σ * (2 * r - 2 * a)) *
      neckPath (4 * σ / r) (3 / 2) t =
        neckPath (σ / r) (2 * a / r - 1) (t + σ * (2 * r - 2 * a)) :=
    neckPath_mul_eq_left hr hr fun h => by
      have h1 : 2 * a / r * r = 2 * a := div_mul_cancel₀ _ hr.ne'
      linear_combination 4 * h - 4 * h1 + 4 * (2 * a - 2 * r) * hσ
  have e2 := neckPath_add hσ a r
  have e3 (t : ℝ) : neckPath (-σ / r) (-1) t = 1 ∨ neckPath (4 * σ / r) (3 / 2) t = 1 := by
    rw [neckPath_div hr, neckPath_div hr]
    rcases le_total (-σ * t) (r / 2) with h | h
    · exact .inl (neckLeft_eq_one ((div_le_iff₀ hr).2 (by linarith)))
    · exact .inr (neckLeft_eq_one ((div_le_iff₀ hr).2 (by linarith)))
  have e4 : (timePieces hσ a r).mixing v = cutPath (neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a))
      (cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 v.1 +
        cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))) v.2) - v.2 := rfl
  rw [e4]
  generalize neckPath (σ / r) (2 * a / r - 1) = θ at *
  generalize neckPath (-σ / r) (1 - 2 * a / r) = θ₁ at *
  generalize neckPath (-σ / r) (-1) = θ₂ at *
  generalize neckPath (4 * σ / r) (3 / 2) = χ at *
  generalize σ * (2 * r - 2 * a) = c at *
  have e5 : cutPath θ₂ c (cutPath θ 0 v.1) =
      cutPath (θ₂ * θ.compContinuous ⟨(· + c), by fun_prop⟩) c v.1 :=
    cutPath_cutPath (fun _ => rfl) (add_zero c) v.1
  have e6 : cutPath θ₂ c (cutPath θ₁ (-c) v.2) = cutPath (θ₂ * θ₂) 0 v.2 :=
    cutPath_cutPath (fun t => by rw [e2]; rfl) (add_neg_cancel c) v.2
  have e7 : cutPath χ 0 (cutPath (θ₂ * θ₂) 0 v.2) = cutPath (χ * (θ₂ * θ₂)) 0 v.2 :=
    cutPath_cutPath (fun t => by rw [add_zero]; rfl) (add_zero 0) v.2
  have e8 : χ * (θ₂ * θ₂) + 1 = θ₂ * θ₂ + χ := BoundedContinuousFunction.ext fun t => by
    change χ t * (θ₂ t * θ₂ t) + 1 = θ₂ t * θ₂ t + χ t
    rcases e3 t with h | h <;> rw [h] <;> ring
  have e9 := cutPath_add_apply (θ := χ * (θ₂ * θ₂)) (θ' := 1) (c := 0) v.2
  rw [e8, cutPath_add_apply, cutPath_one] at e9
  rw [map_add, map_sub, map_add, e5, e6, e7, cutPath_cutPath (θ'' := θ₂ * θ.compContinuous
    ⟨(· + c), by fun_prop⟩) (fun t => ?_) (zero_add c)]
  · rw [add_sub_assoc, add_sub_assoc, sub_eq_sub_iff_add_eq_add.2 e9.symm]
  · rw [add_zero]
    change θ₂ t * θ (t + c) = χ t * (θ₂ t * θ (t + c))
    linear_combination -θ₂ t * e1 t

/-- **Near the place of the cut** an operator looks like its first limit. -/
private theorem IsGreen.agreeNear (hR : IsGreen R) (hσ : σ * σ = 1) (a : ℝ)
    (hT : T ∈ greenOperators σ R β₀ β₁) :
    AgreeNear atTop (timePieces hσ a) T (greenOperator R (.const ℝ β₀)) := by
  obtain ⟨b, hb, -, rfl⟩ := hT
  obtain ⟨C, hC⟩ := hR.exists_norm_sub_le
  obtain ⟨b', hb'⟩ : ∃ b', b - .const ℝ β₀ = b' := ⟨_, rfl⟩
  intro ε hε
  have h0 : Tendsto (fun r : Ioi (0 : ℝ) => ‖b'‖ * (C * (4 * neckSlope / r))) atTop (𝓝 0) := by
    simpa using ((Tendsto.const_div_atTop (map_val_Ioi_atTop 0).le (4 * neckSlope)).const_mul
      C).const_mul ‖b'‖
  have h1 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 4) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) (map_val_Ioi_atTop 0).le
  filter_upwards [h0.eventually_le_const (show 0 < ε / 10 by positivity),
    h1.eventually (eventually_forall_norm_sub_le_of_atBot hσ hb
      (show 0 < ε / (10 * (‖R‖ + 1)) by positivity))] with r hr hr' v
  have h2 : ‖(timePieces hσ a r).mixing v‖ ≤ 5 * ‖v‖ := by
    have h3 := isBoundedBy_timePieces (H := H) hσ a r
    have h4 := (norm_snd_le _).trans ((h3.norm_cut _).trans
      (mul_le_mul_of_nonneg_left (h3.norm_glue v) zero_le_two))
    exact (norm_sub_le _ _).trans ((add_le_add h4 (norm_snd_le v)).trans_eq (by ring))
  have h3 := hC (neckPath (4 * σ / r) (3 / 2)) 0 (4 * neckSlope / r) (contDiff_neckPath _ _)
    (abs_neckPath_le _ _) (fun t => (abs_deriv_neckPath_le _ _ _).trans_eq ?_)
    ((timePieces hσ a r).mixing v)
  · rw [cutPath_mixing] at h3
    generalize (timePieces hσ a r).mixing v = m at *
    have h4 := norm_fibreMul_cutPath_le (b := b') (θ := neckPath (4 * σ / r) (3 / 2)) (c := 0)
      (show 0 ≤ ε / (10 * (‖R‖ + 1)) by positivity) (abs_neckPath_le _ _) (fun t ht => ?_) (R m)
    · have h5 : fibreMul volume 2 b' (R m) = fibreMul volume 2 b' (R m - cutPath
          (neckPath (4 * σ / r) (3 / 2)) 0 (R m)) + fibreMul volume 2 b' (cutPath
            (neckPath (4 * σ / r) (3 / 2)) 0 (R m)) := by rw [← map_add, sub_add_cancel]
      have h6 := (norm_fibreMul_le b'.norm_coe_le_norm _).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg b'))
      have h7 : ε / (10 * (‖R‖ + 1)) * ‖R m‖ ≤ ε / 10 * ‖m‖ := by
        refine (mul_le_mul_of_nonneg_left (R.le_opNorm m) (by positivity)).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg m)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg R]
      have h8 := mul_le_mul_of_nonneg_right hr (norm_nonneg m)
      rw [← sub_apply, greenOperator_sub, hb', ContinuousLinearMap.comp_apply, h5]
      refine (norm_add_le _ _).trans ?_
      nlinarith
    · have h5 : ¬1 / 2 * r ≤ 4 * σ * t + 3 / 2 * r := fun h => ht <| by
        rw [neckPath_div r.2]
        exact neckLeft_eq_zero ((le_div_iff₀ r.2).2 h)
      rw [← hb']
      exact hr' t (by linarith)
  · rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < r from r.2), Nat.abs_ofNat]
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> rw [h] <;> simp <;> ring

/-- An operator which is moved in the time. -/
private theorem IsGreen.movePath_comp_greenOperator (hR : IsGreen R) (c : ℝ) (b : ℝ →ᵇ H →L[ℝ] H) :
    ((movePath (H := H) c).symm : SquarePaths H →L[ℝ] SquarePaths H) ∘L greenOperator R b ∘L
      (movePath (H := H) c : SquarePaths H →L[ℝ] SquarePaths H) =
        greenOperator R (b.compContinuous ⟨(· + -c), by fun_prop⟩) := by
  refine ContinuousLinearMap.ext fun f => (movePath c).symm_apply_eq.2 ?_
  have h1 := norm_fibreMul_cutPath_sub_le (b := b.compContinuous ⟨(· + -c), by fun_prop⟩)
    (b' := b) (θ := 1) (c := c) le_rfl (fun _ => abs_one.le) (fun t _ => ?_) (R f)
  · rw [zero_mul] at h1
    exact (congrArg (movePath c f + fibreMul volume 2 b ·) (hR.apply_movePath c f)).trans
      ((congrArg (movePath c f + ·) (sub_eq_zero.1 (norm_le_zero_iff.1 h1))).trans
        (map_add (movePath c) _ _).symm)
  · exact (norm_eq_zero.2 (sub_eq_zero.2 (congrArg b (add_neg_cancel_right t c).symm))).le

/-- The second half of a path is the path, moved in the time, up to a tail. -/
private theorem norm_cutPath_one_sub_le (hσ : σ * σ = 1) (a : ℝ) (r : Ioi (0 : ℝ))
    (w : SquarePaths H) :
    ‖cutPath (1 - neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))) w‖ ≤
      ‖tailLp (s := fun t => -σ * t) (by fun_prop) (r / 2) w‖ := by
  refine norm_cutPath_le_tailLp (fun t => ?_) _ (fun t ht => ?_) w
  · have h1 := neckLeft_nonneg (-σ / r * t + (1 - 2 * a / r))
    have h2 := (abs_le.1 (abs_neckPath_le (-σ / r) (1 - 2 * a / r) t)).2
    change |1 - neckPath (-σ / r) (1 - 2 * a / r) t| ≤ 1
    rw [neckPath_apply] at h2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 : 2 * a / r * r = 2 * a := div_mul_cancel₀ _ r.2.ne'
    refine sub_eq_zero.2 ?_
    rw [neckPath_div r.2, neckLeft_eq_one ((div_le_iff₀ r.2).2 ?_)]
    · rfl
    · linear_combination ht - h1 + (2 * a - 2 * r) * hσ

/-- **An operator behind a constant one** has the same signs. -/
private theorem IsGreen.isNeutral [CompleteSpace H] (hR : IsGreen R) (hσ : σ * σ = 1) (a : ℝ)
    {S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin 0 → ℝ)}
    (hS : corner S = greenOperator R (.const ℝ β₀)) (hi : S.IsInvertible) {p q : ℕ}
    {V : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hV : corner V ∈ greenOperators σ R β₀ β₁) (hi' : V.IsInvertible) :
    IsNeutral atTop (timePieces hσ a) (greenOperators σ R β₀ β₁) S V := by
  obtain ⟨b, h₀, h₁, hb⟩ := hV
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  refine isNeutral_of_tendsto (𝒟 := greenOperators σ R β₀ β₁)
    (a := fun r => movePath (σ * (r - a))) (b := fun r => (movePath (σ * (r - a))).symm)
    (M := fun r => greenOperator R (b.compContinuous ⟨(· + -(σ * (2 * r - 2 * a))), by fun_prop⟩))
    (isExhausting_timePieces hσ a) (fun _ hK _ hK' => hR.sub_mem_approximable hσ hK hK')
    (fun r K hK => ?_) (fun φ ε hε => ?_) (fun w => ?_) ?_ (fun r => ?_) hS hi hb
    ⟨b, h₀, h₁, rfl⟩ hi'
  · obtain ⟨b, h₀, h₁, rfl⟩ := hK
    have h3 (t : ℝ) : b (σ * (t + -(σ * (σ * (r - a))))) = b (σ * t + -(σ * (r - a))) :=
      congrArg b (by linear_combination -σ * (r - a) * hσ)
    exact ⟨_, (h₀.comp (tendsto_atBot_add_const_right _ _ tendsto_id)).congr h3,
      (h₁.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).congr h3,
        hR.movePath_comp_greenOperator _ b⟩
  · obtain ⟨g, hg⟩ : ∃ g, ∀ y, φ y = ⟪g, y⟫ :=
      ⟨(InnerProductSpace.toDual ℝ _).symm φ, fun _ => by rw [InnerProductSpace.toDual_symm_apply]⟩
    filter_upwards [((tendsto_tailLp (μ := volume) (s := fun t : ℝ => -σ * t) (by fun_prop) g).comp
      h2).eventually_le_const hε] with r hr x
    have h3 : ((timePieces hσ a r).cut x).2 - movePath (σ * (r - a)) (movePath (σ * (r - a)) x) =
        -cutPath (1 - neckPath (-σ / r) (-1)) (σ * (2 * r - 2 * a)) x :=
      (congrArg _ (cutPath_cutPath (fun _ => (one_mul (1 : ℝ)).symm) (by ring) x)).trans
        (cutPath_sub_cutPath_one _ _ x)
    rw [h3, hg, inner_neg_right, abs_neg, real_inner_comm, inner_cutPath (θ' := 1 - neckPath
      (-σ / r) (1 - 2 * a / r)) (fun t => congrArg (1 - ·) (neckPath_add hσ a r t)), mul_comm ε]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_cutPath_one_sub_le hσ a r g).trans hr) (norm_nonneg x))
  · refine squeeze_zero_norm (fun r => ?_) ((tendsto_tailLp (μ := volume) (s := fun t : ℝ => -σ * t)
      (by fun_prop) w).comp h2)
    have h3 : (movePath (σ * (r - a))).symm ((movePath (σ * (r - a))).symm w) =
        cutPath 1 (-(σ * (2 * r - 2 * a))) w :=
      cutPath_cutPath (fun _ => (one_mul (1 : ℝ)).symm) (by ring) w
    have h4 : (timePieces hσ a r).glueF (0, w) = cutPath (neckPath (σ / r) (2 * a / r - 1)) 0 0 +
        cutPath (neckPath (-σ / r) (1 - 2 * a / r)) (-(σ * (2 * r - 2 * a))) w := rfl
    rw [h3, h4, map_zero, zero_add, cutPath_sub_cutPath_one, norm_neg]
    exact norm_cutPath_one_sub_le hσ a r w
  · refine isSplitting_greenOperator hR hσ (B := ‖b‖ + ‖β₀‖) (fun r => ?_)
      ((BoundedContinuousFunction.norm_const_le β₀).trans (by linarith [norm_nonneg b]))
        (by linarith [norm_nonneg β₀]) (fun ε hε => ?_) fun ε hε => .of_forall fun r t _ => ?_
    · exact le_add_of_le_of_nonneg ((BoundedContinuousFunction.norm_le (norm_nonneg b)).2 fun t =>
        b.norm_coe_le_norm _) (norm_nonneg β₀)
    · filter_upwards [h2.eventually (eventually_forall_norm_sub_le_of_atBot hσ h₀ hε)]
        with r hr t ht
      refine (norm_sub_rev _ _).trans_le (hr (t + -(σ * (2 * r - 2 * a))) ?_)
      linear_combination ht + (2 * a - 2 * r) * hσ
    · exact (norm_eq_zero.2 (sub_eq_zero.2 (congrArg b (add_neg_cancel_right t _).symm))).trans_le
        hε.le
  · rw [hR.movePath_comp_greenOperator, hR.movePath_comp_greenOperator]
    exact congrArg (greenOperator R) (BoundedContinuousFunction.ext fun t => congrArg b (by
      change t + -(σ * (r - a)) + -(σ * (r - a)) = t + -(σ * (2 * r - 2 * a))
      ring))

variable {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}

/-- **Coherent signs exist** if the limits are invertible. -/
theorem IsGreen.exists_isGreenLine_of_isInvertible [CompleteSpace H] (hR : IsGreen R)
    (hσ : σ * σ = 1) (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible) :
    ∃ τ, IsGreenLine hσ R β τ := by
  have h1 (u r s t : 𝓛) : IsTriple atTop (timePieces hσ 0) (timePieces hσ 0) (timePieces hσ 0)
      (fun a : Ioi (0 : ℝ) => timePieces hσ a) (greenOperators σ R (β u) (β t))
      (greenOperators σ R (β u) (β s)) (greenOperators σ R (β r) (β t))
      (greenOperators σ R (β u) (β r)) (greenOperators σ R (β r) (β s))
      (greenOperators σ R (β s) (β t)) := by
    have h2 (s : 𝓛) : ∃ K, K ∈ greenOperators σ R (β r) (β s) :=
      (hR.isOperatorClass hσ (hi r) (hi s)).exists_isInvertible.elim fun _ h =>
        h.elim fun _ h => h.elim fun S hS => ⟨_, hS.1⟩
    obtain ⟨T, hT⟩ := h2 s
    obtain ⟨V, hV⟩ := h2 t
    exact {
      later := hR.isGlueing hσ 0 (hi u) (hi s) (hi t)
      first := hR.isGlueing hσ 0 (hi u) (hi r) (hi s)
      earlier := hR.isGlueing hσ 0 (hi u) (hi r) (hi t)
      last := .of_forall fun a => hR.isGlueing hσ a (hi r) (hi s) (hi t)
      exists_isBoundedBy := ⟨2, .of_forall fun a => .of_forall (isBoundedBy_timePieces hσ a)⟩
      eventually_isTwoCuts := .of_forall fun a => (Tendsto.eventually_ge_atTop
        (map_val_Ioi_atTop 0).le (3 * (a : ℝ))).mono fun _ hb => isTwoCuts_timePieces hσ hb
      exists_agreeNear := ⟨V, hV, T, hT, V, _, (hR.agreeNear hσ 0 hT).trans fun ε hε =>
        (hR.agreeNear hσ 0 hV ε hε).mono fun a ha v => (norm_sub_rev _ _).trans_le (ha v),
          fun ε hε => .of_forall fun a => hR.isSplitting hσ a hV ε hε⟩ }
  obtain ⟨τ, hτ, hτ'⟩ := exists_signs h1 (K := fun s => greenOperator R (.const ℝ (β s)))
    (fun s => const_mem_greenOperators σ R (β s)) hi (fun s t p q S V hS hi hV hi' =>
      .of_forall fun a => hR.isNeutral hσ a hS hi hV hi') (χ := fun _ _ => 1) fun _ _ => one_mul 1
  have h2 : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ R (β s) (β t)) τ :=
    ⟨fun r s t => .of_forall fun a => hR.isGlueing hσ a (hi r) (hi s) (hi t), hτ,
      by simpa using hτ'⟩
  exact (hR.exists_isGreenLine hi h2).imp fun _ => And.left

end FurtherProofs.InstantonKnot
