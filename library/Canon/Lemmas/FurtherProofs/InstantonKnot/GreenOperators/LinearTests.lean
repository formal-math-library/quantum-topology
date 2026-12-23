/-
Nearly complex linear operators over a line, seen from dense sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LimitBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallTerms

/-!
# Nearly complex linear operators on dense sets

An operator `1 + b R` over a line and a complex structure are given. We know what the complex
structure adds to the operator only for a dense set of paths, up to bounded terms, and similarly for
the adjoint operator. Then the operator is nearly complex linear. So are the constant operators at
the limits of `b`, since paths which are moved far away see nothing else.

## Main definition

* `FurtherProofs.InstantonKnot.IsNearlyLinearPath`: nearly complex linear operators over a line.

## Main results

* `FurtherProofs.InstantonKnot.isNearlyLinearPath_of_dense`: **dense sets suffice.**
* `FurtherProofs.InstantonKnot.IsNearlyLinearPath.isNearlyLinear`: **the limits** are nearly
  complex linear.
-/

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Topology
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction RealInnerProductSpace
open private tendsto_fibreMul_movePath from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LimitBounds
open private exists_eq_conjugateTerm from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Linear

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {b d : ℝ →ᵇ H →L[ℝ] H} {J C β δ : H →L[ℝ] H} {σ K M : ℝ}

/-- What the complex structure adds to an operator over a line. -/
theorem IsComplexFor.fibreMul_eq (h : IsComplexFor R J C)
    (hd : ∀ t, d t = b t - conjugateTerm J C (b t)) (f : SquarePaths H) :
    fibreMul volume 2 d (R f) = greenOperator R b f +
      J.compLpL 2 volume (greenOperator R b (onUnknowns R J C f)) := by
  obtain ⟨b', hb'⟩ := exists_eq_conjugateTerm J C b
  obtain rfl : d = b - b' :=
    BoundedContinuousFunction.ext fun t => (hd t).trans (congrArg (b t - ·) (hb' t).symm)
  have h1 := DFunLike.congr_fun (h.comp_greenOperator_comp hb') f
  refine Eq.trans ?_ (congrArg (greenOperator R b f + ·) h1).symm
  exact (DFunLike.congr_fun (greenOperator_sub R b' b) f).symm.trans (sub_eq_add_neg _ _)

/-- Paths which are moved far away only see the limit of a term. -/
private theorem tendsto_norm_add (hσ : σ * σ = 1) (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 β))
    (f g : SquarePaths H) :
    Tendsto (fun c => ‖movePath (-(σ * c)) g + fibreMul volume 2 b (movePath (-(σ * c)) f)‖) atTop
      (𝓝 ‖g + fibreMul volume 2 (.const ℝ β) f‖) := by
  have h1 : Tendsto (fun t => (b - BoundedContinuousFunction.const ℝ β) (σ * t)) atTop (𝓝 0) :=
    (sub_self β) ▸ hb.sub_const β
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun c => ?_)
    (norm_zero (E := SquarePaths H) ▸ (tendsto_fibreMul_movePath hσ h1 f).norm))
  have h2 := norm_fibreMul_cutPath_sub_le (b := .const ℝ β) (b' := .const ℝ β) (θ := 1)
    (c := -(σ * c)) le_rfl (fun _ => abs_one.le) (fun t _ => (norm_eq_zero.2 (sub_self β)).le) f
  rw [zero_mul] at h2
  replace h2 : fibreMul volume 2 (.const ℝ β) (movePath (-(σ * c)) f) =
      movePath (-(σ * c)) (fibreMul volume 2 (.const ℝ β) f) :=
    sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [← (movePath (H := H) (-(σ * c))).norm_map (g + _), map_add, ← h2, map_sub, sub_apply]
  refine (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm ?_)
  abel

/-- Estimates for the constant operators at a limit. -/
private theorem norm_le_of_tendsto [CompleteSpace H] (hR : IsGreen R) (hσ : σ * σ = 1)
    (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 β)) (hd : Tendsto (fun t => d (σ * t)) atTop (𝓝 δ))
    (h : ∀ f, ‖fibreMul volume 2 d (R f)‖ ≤ K * ‖R f‖ + ‖greenOperator R b f‖) (f : SquarePaths H) :
    ‖δ.compLpL 2 volume (R f)‖ ≤ K * ‖R f‖ + ‖greenOperator R (.const ℝ β) f‖ := by
  have h1 := tendsto_norm_add hσ hd (R f) 0
  have h2 := (tendsto_norm_add hσ hb (R f) f).const_add (K * ‖R f‖)
  rw [zero_add, fibreMul_const] at h1
  refine le_of_tendsto_of_tendsto' h1 h2 fun c => ?_
  have h3 := h (movePath (-(σ * c)) f)
  rw [hR.apply_movePath, LinearIsometryEquiv.norm_map] at h3
  rw [map_zero, zero_add]
  refine h3.trans_eq (congrArg (K * ‖R f‖ + ‖movePath (-(σ * c)) f + ·‖) ?_)
  exact congrArg (fibreMul volume 2 b) (hR.apply_movePath _ _)

variable [CompleteSpace H]

/-- **The operator `1 + b R` over a line is nearly complex linear**: it differs from its conjugate
by a term that is bounded by `K` after `R`, up to the operator itself, and this is so for the
adjoint operators. -/
structure IsNearlyLinearPath (K : ℝ) (R : PathOperator H) (J C : H →L[ℝ] H) (b : ℝ →ᵇ H →L[ℝ] H) :
    Prop where
  norm_le {d : ℝ →ᵇ H →L[ℝ] H} (hd : ∀ t, d t = b t - conjugateTerm J C (b t)) (f : SquarePaths H) :
    ‖fibreMul volume 2 d (R f)‖ ≤ K * ‖R f‖ + ‖greenOperator R b f‖
  norm_adjoint_le {d : ℝ →ᵇ H →L[ℝ] H} (hd : ∀ t, d t = b t - conjugateTerm J C (b t))
    (g : SquarePaths H) : ‖fibreMul volume 2 (adjointTerm d) (adjoint R g)‖ ≤
      K * ‖adjoint R g‖ + ‖greenOperator (adjoint R) (adjointTerm b) g‖

/-- Static operators. -/
theorem IsNearlyLinearPath.of_const (h : IsNearlyLinearPath K R J C (.const ℝ β)) :
    IsNearlyLinear K R J C β where
  norm_le f := by
    rw [← fibreMul_const]
    exact h.norm_le (d := .const ℝ _) (fun _ => rfl) f
  norm_adjoint_le g := by
    rw [← fibreMul_const, ← adjointTerm_const, ← adjointTerm_const]
    exact h.norm_adjoint_le (d := .const ℝ _) (fun _ => rfl) g

/-- **The limits of nearly complex linear operators** over a line. -/
theorem IsNearlyLinearPath.isNearlyLinear (h : IsNearlyLinearPath K R J C b) (hR : IsGreen R)
    (hσ : σ * σ = 1) (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 β)) :
    IsNearlyLinear K R J C β := by
  obtain ⟨b', hb'⟩ := exists_eq_conjugateTerm J C b
  have h1 (t : ℝ) : (b - b') t = b t - conjugateTerm J C (b t) := congrArg (b t - ·) (hb' t)
  have h2 : Tendsto (fun t => (b - b') (σ * t)) atTop (𝓝 (β - conjugateTerm J C β)) := by
    simp only [h1]
    exact hb.sub (((continuous_conjugateTerm J C).tendsto _).comp hb)
  have h3 {b : ℝ →ᵇ H →L[ℝ] H} {β : H →L[ℝ] H} (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 β)) :
      Tendsto (fun t => adjointTerm b (σ * t)) atTop (𝓝 (adjoint β)) :=
    ((adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.tendsto _).comp hb
  exact ⟨norm_le_of_tendsto hR hσ hb h2 (h.norm_le h1),
    norm_le_of_tendsto hR.adjoint hσ (h3 hb) (h3 h2) (h.norm_adjoint_le h1)⟩

/-- The adjoint of an operator that is known on a dense set, up to bounded terms. -/
private theorem norm_adjoint_sub_le {D : PathOperator H} {𝒬 : Set (SquarePaths H)}
    (h𝒬 : Dense 𝒬) (hK : 0 ≤ K) {p w : SquarePaths H}
    (h : ∀ q ∈ 𝒬, ∃ d, ⟪p, d⟫ = ⟪w, q⟫ ∧ ‖D q - d‖ ≤ K * ‖q‖) : ‖adjoint D p - w‖ ≤ K * ‖p‖ := by
  have h1 (q : SquarePaths H) : ⟪adjoint D p - w, q⟫ ≤ K * ‖p‖ * ‖q‖ := by
    refine h𝒬.induction (P := fun q => ⟪adjoint D p - w, q⟫ ≤ K * ‖p‖ * ‖q‖) (fun q hq => ?_)
      (isClosed_le (by fun_prop) (by fun_prop)) q
    obtain ⟨d, h1, h2⟩ := h q hq
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ← h1, ← inner_sub_right]
    refine (real_inner_le_norm _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg p)]
  have h2 := h1 (adjoint D p - w)
  rw [real_inner_self_eq_norm_sq, sq] at h2
  by_contra! h3
  exact h2.not_gt (mul_lt_mul_of_pos_right h3 ((by positivity : 0 ≤ K * ‖p‖).trans_lt h3))

/-- **What the complex structure adds to an operator**, on dense sets. The pairs in `𝒮` give it up
to bounded terms, and the pairs in `𝒯` belong to the adjoint. -/
theorem isNearlyLinearPath_of_dense (hK : 0 ≤ K) (hR : DenseRange R)
    {𝒮 𝒯 : Set (SquarePaths H × SquarePaths H)} (h𝒮 : Dense (Prod.fst '' 𝒮))
    (h𝒯 : Dense (Prod.fst '' 𝒯))
    (hd : ∀ p ∈ 𝒮, (∀ d : ℝ →ᵇ H →L[ℝ] H, (∀ t, d t = b t - conjugateTerm J C (b t)) →
      ‖fibreMul volume 2 d (R p.1) - p.2‖ ≤ K * ‖R p.1‖) ∧
        ‖p.2‖ ≤ M * ‖R p.1‖ + ‖greenOperator R b p.1‖)
    (hw : ∀ q ∈ 𝒯, ‖q.2‖ ≤ M * ‖adjoint R q.1‖ + ‖greenOperator (adjoint R) (adjointTerm b) q.1‖)
    (h : ∀ p ∈ 𝒮, ∀ q ∈ 𝒯, ⟪adjoint R q.1, p.2⟫ = ⟪q.2, R p.1⟫) :
    IsNearlyLinearPath (K + M) R J C b where
  norm_le {d} hb f := by
    refine h𝒮.induction (P := fun f => ‖fibreMul volume 2 d (R f)‖ ≤
      (K + M) * ‖R f‖ + ‖greenOperator R b f‖) ?_ (isClosed_le (by fun_prop) (by fun_prop)) f
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hd p hp
    linarith [h1 d hb, norm_le_norm_sub_add (fibreMul volume 2 d (R p.1)) p.2]
  norm_adjoint_le {d} hb g := by
    refine h𝒯.induction (P := fun g => ‖fibreMul volume 2 (adjointTerm d) (adjoint R g)‖ ≤
      (K + M) * ‖adjoint R g‖ + ‖greenOperator (adjoint R) (adjointTerm b) g‖) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) g
    rintro _ ⟨q, hq, rfl⟩
    have h1 := norm_adjoint_sub_le (D := fibreMul volume 2 d)
      (hR.dense_image R.continuous h𝒮) hK (p := adjoint R q.1) (w := q.2) (by
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p.2, h p hp q hq, (hd p hp).1 d hb⟩)
    rw [← adjoint_fibreMul]
    linarith [hw q hq, norm_le_norm_sub_add (adjoint (fibreMul volume 2 d) (adjoint R q.1)) q.2]

end FurtherProofs.InstantonKnot
