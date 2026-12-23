/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Lines

/-!
# Triple products over a discrete commutative group

An isomorphism over the multiplication of a discrete commutative group gives two isomorphisms over
the products of three elements.  Unitary operators, natural for changes of frame, join them; the
group changes these operators by the coboundary of the lines.  So invariant ones exist exactly if the
lines form a cocycle.

## Main results

* `FurtherNotions.MultiplicationIso.HasLines.exists_associator`: the operators.
* `FurtherNotions.MultiplicationIso.HasLines.exists_invariant_iff`: when they are invariant.
-/

noncomputable section

open Set KTheory

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {k : G → G → G → UnitAddCircle}

/-- **Operators over the triple products** of a discrete commutative group: the group changes them by
the coboundary of the lines. -/
theorem HasLines.exists_associator (hk : HasLines μ k) :
    ∃ W : P → P → P → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun x : P × P × P => (W x.1 x.2.1 x.2.2 : H →L[ℂ] H) v) ∧
      (∀ p q r, τ.act (μ.frame (μ.frame p q) r) (W p q r) = μ.frame p (μ.frame q r)) ∧
      (∀ p q r (u v w : unitary (H →L[ℂ] H)),
        μ.left (μ.left u * μ.right v) * μ.right w *
            (W (τ.act p u) (τ.act q v) (τ.act r w) : H →L[ℂ] H) =
          W p q r * (μ.left u * μ.right (μ.left v * μ.right w))) ∧
      ∀ (g : G) p q r, phase (k (τ.proj p).out (τ.proj q).out g +
          k ((τ.proj p).out * (τ.proj q).out) (τ.proj r).out g) * W (g • p) (g • q) (g • r) =
        phase (k (τ.proj q).out (τ.proj r).out g +
          k (τ.proj p).out ((τ.proj q).out * (τ.proj r).out) g) * W p q r := by
  obtain ⟨b, π, S, hb, hbg, hbf, hS⟩ := hk
  obtain ⟨T, hTμ, hTf, hTp, hTs⟩ := exists_square μ
  have hT : ∀ u v u' v', T (u * u', v * v') = T (u, v) * T (u', v') := fun u v u' v' => by
    rw [← map_mul, Prod.mk_mul_mk]
  have hTl : ∀ θ u v, T (phase θ * u, v) = phase θ * T (u, v) := fun θ u v => by
    have h := hTp θ 0
    rw [phase_zero, add_zero] at h
    calc T (phase θ * u, v) = T ((phase θ, 1) * (u, v)) := by rw [Prod.mk_mul_mk, one_mul]
      _ = _ := by rw [map_mul, h]
  have hTr : ∀ θ u v, T (u, phase θ * v) = phase θ * T (u, v) := fun θ u v => by
    have h := hTp 0 θ
    rw [phase_zero, zero_add] at h
    calc T (u, phase θ * v) = T ((1, phase θ) * (u, v)) := by rw [Prod.mk_mul_mk, one_mul]
      _ = _ := by rw [map_mul, h]
  have hSπ : ∀ x y g u v, S x y * T (π x g * u, π y g * v) =
      phase (k x y g) * (π (x * y) g * (S x y * T (u, v))) := fun x y g u v => by
    have h : S x y * T (π x g, π y g) = phase (k x y g) * (π (x * y) g * S x y) :=
      Subtype.ext ((congrArg _ (hTμ _ _)).trans
        ((hS x y g).trans (coe_phase_mul _ (π (x * y) g * S x y)).symm))
    rw [hT, ← mul_assoc, h]
    simp only [mul_assoc]
  -- the operators that move the frames over the triple products
  obtain ⟨A, hA₀⟩ : ∃ A : G → G → G → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H) →
      unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H), ∀ x y z u v w,
        A x y z u v w = S (x * y) z * T (S x y * T (u, v), w) := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨B, hB₀⟩ : ∃ B : G → G → G → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H) →
      unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H), ∀ x y z u v w,
        B x y z u v w = S x (y * z) * T (u, S y z * T (v, w)) := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  have hA : ∀ x y z u v w, μ.frame (μ.frame (τ.act (b x) u) (τ.act (b y) v)) (τ.act (b z) w) =
      τ.act (b (x * y * z)) (A x y z u v w) := fun x y z u v w => by
    rw [hTf, hbf, τ.act_mul, hTf, hbf, τ.act_mul, hA₀]
  have hB : ∀ x y z u v w, μ.frame (τ.act (b x) u) (μ.frame (τ.act (b y) v) (τ.act (b z) w)) =
      τ.act (b (x * y * z)) (B x y z u v w) := fun x y z u v w => by
    rw [hTf, hbf, τ.act_mul, hTf, hbf, τ.act_mul, mul_assoc, hB₀]
  have hAm : ∀ x y z u v w u' v' w', A x y z (u * u') (v * v') (w * w') =
      A x y z u v w * T (T (u', v'), w') := fun x y z u v w u' v' w' => by
    rw [hA₀, hA₀, hT u, ← mul_assoc (S x y), hT, mul_assoc]
  have hBm : ∀ x y z u v w u' v' w', B x y z (u * u') (v * v') (w * w') =
      B x y z u v w * T (u', T (v', w')) := fun x y z u v w u' v' w' => by
    rw [hB₀, hB₀, hT v, ← mul_assoc (S y z), hT, mul_assoc]
  have hA1 : ∀ x y z u v w, A x y z u v w = A x y z 1 1 1 * T (T (u, v), w) :=
    fun x y z u v w => by rw [← hAm, one_mul, one_mul, one_mul]
  have hB1 : ∀ x y z u v w, B x y z u v w = B x y z 1 1 1 * T (u, T (v, w)) :=
    fun x y z u v w => by rw [← hBm, one_mul, one_mul, one_mul]
  have h3 : ∀ a b c (X : unitary (H →L[ℂ] H)),
      phase a * (phase b * (phase c * X)) = phase (a + b + c) * X := fun a b c X => by
    rw [phase_add, phase_add, mul_assoc, mul_assoc]
  have hAθ : ∀ x y z u v w a b c, A x y z (phase a * u) (phase b * v) (phase c * w) =
      phase (a + b + c) * A x y z u v w := fun x y z u v w a b c => by
    rw [hA1, hTl, hTl, hTr, hTr, hTl, h3, mul_phase_mul, ← hA1, add_right_comm]
  have hBθ : ∀ x y z u v w a b c, B x y z (phase a * u) (phase b * v) (phase c * w) =
      phase (a + b + c) * B x y z u v w := fun x y z u v w a b c => by
    rw [hB1, hTl, hTl, hTr, hTr, hTr, h3, mul_phase_mul, ← hB1]
  have hcancel : ∀ u v w : unitary (H →L[ℂ] H), star (u * v) * (u * w) = star v * w :=
    fun u v w => by rw [star_mul, mul_assoc, ← mul_assoc (star u), Unitary.star_mul_self, one_mul]
  have hcancel' : ∀ u w : unitary (H →L[ℂ] H), u * (star u * w) = w := fun u w => by
    rw [← mul_assoc, Unitary.mul_star_self, one_mul]
  choose l hl using fun p => τ.exists_act_eq (b (τ.proj p).out) p (hb _)
  let W : P → P → P → unitary (H →L[ℂ] H) := fun p q r =>
    star (A (τ.proj p).out (τ.proj q).out (τ.proj r).out (l p) (l q) (l r)) *
      B (τ.proj p).out (τ.proj q).out (τ.proj r).out (l p) (l q) (l r)
  -- the operator does not depend on the lifts
  have hW : ∀ {p q r x y z u v w}, τ.act (b x) u = p → τ.act (b y) v = q → τ.act (b z) w = r →
      W p q r = star (A x y z u v w) * B x y z u v w := fun {p q r x y z u v w} hu hv hw => by
    have hx : ∀ {p x u}, τ.act (b x) u = p → (τ.proj p).out = x := fun {p x u} h => by
      rw [← h, τ.proj_act, hb]
      rfl
    have e : ∀ {p x u}, τ.act (b x) u = p → ∃ θ, l p = phase θ * u := fun {p x u} h => by
      have := hl p
      rw [hx h] at this
      exact τ.exists_phase_of_act_eq (this.trans h.symm)
    obtain ⟨θ₁, h₁⟩ := e hu
    obtain ⟨θ₂, h₂⟩ := e hv
    obtain ⟨θ₃, h₃⟩ := e hw
    simp only [W]
    rw [hx hu, hx hv, hx hw, h₁, h₂, h₃, hAθ, hBθ, hcancel]
  refine ⟨W, fun v => ?_, fun p q r => ?_, fun p q r u v w => ?_, fun g p q r => ?_⟩
  · -- near each triple of frames there are continuous lifts over fixed elements of the group
    have key : ∀ {f : P × P × P → P}, Continuous f → ∀ x₀, ∃ O : Set (P × P × P), IsOpen O ∧
        x₀ ∈ O ∧ ∃ u : P × P × P → unitary (H →L[ℂ] H), IsStrongOn u O ∧
          ∀ x ∈ O, τ.act (b (τ.proj (f x₀)).out) (u x) = f x := fun {f} hf x₀ => by
      have hd : DiscreteTopology (Conjugation G) := inferInstanceAs (DiscreteTopology G)
      obtain ⟨O, hO, hx₀, -, u, hu, hf'⟩ := τ.exists_act_lift_near
        ((isOpen_discrete {τ.proj (f x₀)}).preimage (τ.continuous_proj.comp hf))
        hf.continuousOn (g := fun _ => b (τ.proj (f x₀)).out) continuousOn_const
        (fun x hx => (hx : τ.proj (f x) = _).trans (hb _).symm) rfl
      exact ⟨O, hO, hx₀, u, hu, hf'⟩
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨O₁, hO₁, hx₁, u₁, hu₁, hf₁⟩ := key continuous_fst x₀
    obtain ⟨O₂, hO₂, hx₂, u₂, hu₂, hf₂⟩ := key (continuous_fst.comp continuous_snd) x₀
    obtain ⟨O₃, hO₃, hx₃, u₃, hu₃, hf₃⟩ := key (continuous_snd.comp continuous_snd) x₀
    have hO := (hO₁.inter hO₂).inter hO₃
    have h₁ := hu₁.mono (inter_subset_left.trans inter_subset_left : O₁ ∩ O₂ ∩ O₃ ⊆ O₁)
    have h₂ := hu₂.mono (inter_subset_left.trans inter_subset_right : O₁ ∩ O₂ ∩ O₃ ⊆ O₂)
    have h₃ := hu₃.mono (inter_subset_right : O₁ ∩ O₂ ∩ O₃ ⊆ O₃)
    refine ((IsStrongOn.congr ?_ fun x hx =>
      hW (hf₁ x hx.1.1) (hf₂ x hx.1.2) (hf₃ x hx.2)) v).continuousAt
        (hO.mem_nhds ⟨⟨hx₁, hx₂⟩, hx₃⟩)
    simp only [hA₀, hB₀]
    have hc := fun u : unitary (H →L[ℂ] H) => isStrongOn_const u (O₁ ∩ O₂ ∩ O₃)
    exact ((hc _).mul (hTs ((hc _).mul (hTs h₁ h₂)) h₃)).star.mul
      ((hc _).mul (hTs h₁ ((hc _).mul (hTs h₂ h₃))))
  · have e := hA (τ.proj p).out (τ.proj q).out (τ.proj r).out (l p) (l q) (l r)
    have e' := hB (τ.proj p).out (τ.proj q).out (τ.proj r).out (l p) (l q) (l r)
    rw [hl, hl, hl] at e e'
    rw [e, e', τ.act_mul, hcancel']
  · have e : ∀ p u, τ.act (b (τ.proj p).out) (l p * u) = τ.act p u := fun p u => by
      rw [← τ.act_mul, hl]
    have h₁ := hW (e p u) (e q v) (e r w)
    have h₂ : W p q r = _ := hW (hl p) (hl q) (hl r)
    have h₃ : T (T (u, v), w) * W (τ.act p u) (τ.act q v) (τ.act r w) =
        W p q r * T (u, T (v, w)) := by
      rw [h₁, h₂, hAm, hBm, star_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self,
        one_mul]
    have := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) h₃
    simpa only [Submonoid.coe_mul, hTμ] using this
  · have e : ∀ p, τ.act (b (τ.proj p).out) (π (τ.proj p).out g * l p) = g • p := fun p => by
      rw [← τ.act_mul, ← hbg, ← τ.smul_act, hl]
    rw [hW (e p) (e q) (e r), hW (hl p) (hl q) (hl r)]
    generalize (τ.proj p).out = x
    generalize (τ.proj q).out = y
    generalize (τ.proj r).out = z
    have hAπ : A x y z (π x g * l p) (π y g * l q) (π z g * l r) =
        phase (k x y g + k (x * y) z g) * (π (x * y * z) g * A x y z (l p) (l q) (l r)) := by
      rw [hA₀, hSπ, hTl, mul_phase_mul, hSπ, ← mul_assoc (phase _) (phase _), ← phase_add, hA₀]
    have hBπ : B x y z (π x g * l p) (π y g * l q) (π z g * l r) =
        phase (k y z g + k x (y * z) g) * (π (x * y * z) g * B x y z (l p) (l q) (l r)) := by
      rw [hB₀, hSπ, hTr, mul_phase_mul, hSπ, ← mul_assoc (phase _) (phase _), ← phase_add, hB₀,
        ← mul_assoc x]
    rw [hAπ, hBπ, star_mul, mul_assoc, ← mul_phase_mul, hcancel', mul_phase_mul, hcancel]

/-- **Invariant operators over the triple products** exist exactly if the lines form a cocycle. -/
theorem HasLines.exists_invariant_iff (hk : HasLines μ k) :
    (∃ W : P → P → P → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun x : P × P × P => (W x.1 x.2.1 x.2.2 : H →L[ℂ] H) v) ∧
      (∀ p q r, τ.act (μ.frame (μ.frame p q) r) (W p q r) = μ.frame p (μ.frame q r)) ∧
      (∀ p q r (u v w : unitary (H →L[ℂ] H)),
        μ.left (μ.left u * μ.right v) * μ.right w *
            (W (τ.act p u) (τ.act q v) (τ.act r w) : H →L[ℂ] H) =
          W p q r * (μ.left u * μ.right (μ.left v * μ.right w))) ∧
      ∀ (g : G) p q r, W (g • p) (g • q) (g • r) = W p q r) ↔
      ∀ x y z g, k x y g + k (x * y) z g = k y z g + k x (y * z) g := by
  obtain ⟨V, hV, hVf, hVn, hVg⟩ := hk.exists_associator
  constructor
  · rintro ⟨W, -, hWf, hWn, hWg⟩ x y z g
    obtain ⟨b, π, -, hb, hbg, -⟩ := hk
    obtain ⟨T, hTμ, -, -, -⟩ := exists_square μ
    obtain ⟨t, ht⟩ : ∃ t, W (b x) (b y) (b z) = phase t * V (b x) (b y) (b z) :=
      τ.exists_phase_of_act_eq ((hWf _ _ _).trans (hVf _ _ _).symm)
    -- the two families change in the same way when the group moves the frames
    have hn : ∀ {U : P → P → P → unitary (H →L[ℂ] H)}, (∀ p q r (u v w : unitary (H →L[ℂ] H)),
        μ.left (μ.left u * μ.right v) * μ.right w *
            (U (τ.act p u) (τ.act q v) (τ.act r w) : H →L[ℂ] H) =
          U p q r * (μ.left u * μ.right (μ.left v * μ.right w))) →
        T (T (π x g, π y g), π z g) * U (g • b x) (g • b y) (g • b z) =
          U (b x) (b y) (b z) * T (π x g, T (π y g, π z g)) := fun {U} hU => by
      have h := hU (b x) (b y) (b z) (π x g) (π y g) (π z g)
      rw [← hbg, ← hbg, ← hbg] at h
      exact Subtype.ext (by simpa only [Submonoid.coe_mul, ← hTμ] using h)
    have h : W (g • b x) (g • b y) (g • b z) = phase t * V (g • b x) (g • b y) (g • b z) := by
      refine mul_left_cancel (a := T (T (π x g, π y g), π z g)) ?_
      rw [hn hWn, ht, mul_phase_mul, hn hVn, mul_assoc]
    rw [hWg, ht] at h
    have hg := hVg g (b x) (b y) (b z)
    rw [← mul_left_cancel h, hb, hb, hb] at hg
    exact phase_mul_inj hg
  · intro h
    refine ⟨V, hV, hVf, hVn, fun g p q r => ?_⟩
    have hg := hVg g p q r
    rw [h] at hg
    exact mul_left_cancel hg

end FurtherNotions.MultiplicationIso
