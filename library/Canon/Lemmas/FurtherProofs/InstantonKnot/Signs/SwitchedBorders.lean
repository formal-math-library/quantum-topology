/-
Borders of equations which are switched long before or long after they run along a path.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# Borders of switched equations

General facts on borders which are put at late places.

## Main results

* `FurtherProofs.InstantonKnot.append_form_mem`: the functions of two borders, one after the
  other.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.hasParity`: the parity of a border.
* `FurtherProofs.InstantonKnot.isFar_exp_mul`: decaying paths cannot be seen from far away.
-/

open scoped Topology
open Set Filter
open SingularInstanton (Border)

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The functions of two borders, one after the other. -/
theorem append_form_mem {X : Type*} {Q₀ : Set (X → ℝ)} {f g : Border X X} {e e' d d' : X → X}
    (hf : ∀ k, (fun u => f.Q (e' u) k) ∈ Q₀) (hg : ∀ k, (fun u => g.Q (d' u) k) ∈ Q₀) (k) :
    (fun u => ((f.transport e e').append (g.transport d d')).Q u k) ∈ Q₀ := by
  obtain ⟨m, n, ψ, Q, N⟩ := f
  obtain ⟨m', n', ψ', Q', N'⟩ := g
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · show (fun u => Fin.append (Q (e' u)) (Q' (d' u)) (Fin.castAdd n' k)) ∈ Q₀
    simpa only [Fin.append_left] using! hf k
  · show (fun u => Fin.append (Q (e' u)) (Q' (d' u)) (Fin.natAdd n k)) ∈ Q₀
    simpa only [Fin.append_right] using! hg k

/-- The border of an operator gives the parity of its class. -/
theorem WeakSpaces.HasSign.hasParity {X E F : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] {U : Submodule ℝ X} {W : WeakSpaces U E F}
    {L : E →L[ℝ] F} {σ : BorderFunction E F} {f : Border X X} {s : ℤ} {𝒟 : Set (E →L[ℝ] F)}
    (h : W.HasSign L σ f s) (h𝒟 : IsOperatorClass 𝒟) (hL : L ∈ 𝒟) :
    HasParity 𝒟 (f.m + f.n : ℕ) := by
  obtain ⟨e, he⟩ := h𝒟.exists_hasParity
  obtain ⟨R, hR, -⟩ := h
  rwa [he (hR.toHasVectors.corner_eq.symm ▸ hL) hR.isInvertible]

/-- Decaying paths cannot be seen from far away. -/
theorem isFar_exp_mul {X S ι : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup S]
    [NormedSpace ℝ S] {U U₁ : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → S} {ν : Seminorm ℝ S} {δ : ℝ}
    {l : Filter ι} {c c' : ι → ℝ}
    (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
    (hc : Tendsto (fun i => c i - c' i) l (Bornology.cobounded ℝ)) :
    IsFar Φ ν l U₁ (fun i => c i - c' i) fun i => Real.exp (δ * c i) / Real.exp (δ * c' i) := by
  intro w _ R
  have h1 : Tendsto (fun z : ι × ℝ => z.2 + (c z.1 - c' z.1)) (l ×ˢ 𝓟 (Icc (-R) R))
      (Bornology.cobounded ℝ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _
      (eventually_prod_principal_iff.2 (.of_forall fun i t ht => ?_))
      (tendsto_atTop_add_const_right _ (-R)
        ((tendsto_norm_atTop_iff_cobounded.2 hc).comp tendsto_fst)))
    have h2 := norm_sub_norm_le (c i - c' i) (-t)
    rw [norm_neg, sub_neg_eq_add, add_comm _ t] at h2
    have h3 : ‖t‖ ≤ R := abs_le.2 ht
    exact (by linarith : ‖c i - c' i‖ + -R ≤ ‖c i - c' i‖ - ‖t‖).trans h2
  refine squeeze_zero' (.of_forall fun z => apply_nonneg _ _) ?_
    (((hfar w).comp h1).const_mul (Real.exp (|δ| * R)) |>.trans_eq (by rw [mul_zero]))
  refine eventually_prod_principal_iff.2 (.of_forall fun i t ht => ?_)
  dsimp only [Function.comp_apply]
  rw [map_smul_eq_mul, ← Real.exp_sub, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (apply_nonneg _ _)
  have h3 : -(δ * t) ≤ |δ| * R := (neg_le_abs _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg δ)))
  linarith

/-- The place of the second piece. -/
theorem tendsto_place (a : ℝ) {f : Ioi (0 : ℝ) → ℝ} (hf : ∀ i, f i = 2 * i - 2 * a) :
    Tendsto f atTop atTop := by
  rw [funext hf]
  exact tendsto_atTop_add_const_right _ _
    (Tendsto.const_mul_atTop two_pos (map_val_Ioi_atTop (0 : ℝ)).le)

theorem tendsto_neg_place (a : ℝ) {f : Ioi (0 : ℝ) → ℝ} (hf : ∀ i, f i = -(2 * i - 2 * a)) :
    Tendsto f atTop atBot := by
  rw [funext hf]
  exact tendsto_neg_atTop_atBot.comp (tendsto_place a fun _ => rfl)

theorem tendsto_coe_zero {f : Ioi (0 : ℝ) → ℝ} (hf : ∀ i, f i = 0) :
    Tendsto (fun i => (f i : EReal)) atTop (𝓝 0) := by
  simp only [hf, EReal.coe_zero, tendsto_const_nhds]

/-- Late places are late times. -/
theorem eventually_two_mul {p : ℝ → Prop} (a : ℝ)
    (h : ∀ᶠ i : Ioi (0 : ℝ) in atTop, p (2 * i - 2 * a)) : ∀ᶠ T in atTop, p (2 * T) := by
  have h1 : Tendsto (fun T : ℝ => (⟨max 1 (T + a), mem_Ioi.2 (lt_max_of_lt_left one_pos)⟩ :
      Ioi (0 : ℝ))) atTop atTop := tendsto_Ioi_atTop.2 (tendsto_atTop_mono
    (fun T => le_max_right 1 (T + a)) (tendsto_atTop_add_const_right _ a tendsto_id))
  filter_upwards [h1.eventually h, eventually_ge_atTop (1 - a)] with T hT h2
  have h3 : 2 * max 1 (T + a) - 2 * a = 2 * T := by
    rw [max_eq_right (by linarith)]
    ring
  rwa [h3] at hT

end FurtherProofs.InstantonKnot
