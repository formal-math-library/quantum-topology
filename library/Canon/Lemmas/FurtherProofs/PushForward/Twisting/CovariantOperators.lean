/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Multiplication.Covariant
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.FrameOperators
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.RegularOperators
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.Switch
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting

/-!
# Covariant comparisons of two twistings

Let two twistings with an action of a compact, simply connected group have frames over the same
cover, and let the difference of their obstruction cocycles be a coboundary.  After multiplication
with the regular representation on a Hilbert space of infinite dimension there are unitary
operators, strongly continuous in the point, that compare the frames and move as the group does.

## Main results

* `FurtherProofs.PushForward.exists_covariantOperators`: the operators.
-/

open Set KTheory AngleCocycle
open scoped Topology

noncomputable section

namespace FurtherProofs.PushForward

variable {G K X κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype κ] {A : κ → Set X}

/-- **Covariant operators** between the frames of two twistings. -/
theorem exists_covariantOperators (hK : ¬ FiniteDimensional ℂ K)
    (hline : HasTrivialLineBundles (G × X)) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hA : ∀ a, IsOpen (A a)) (hcov : ∀ x, ∃ a, x ∈ A a) (D₁ D₂ : FrameOperators G K A)
    (h : IsTrivial₂ A fun a b d x => D₁.cocycle a b d x - D₂.cocycle a b d x) :
    ∃ (T : K →ₗ[ℂ] K →ₗ[ℂ] K) (D : UnitaryProduct K K K) (R : G →* unitary (K →L[ℂ] K))
      (Ω : κ → X → unitary (K →L[ℂ] K)),
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤ ∧
      (∀ u v x y, (D.hom (u, v)).1 (T x y) = T (u.1 x) (v.1 y)) ∧
      (∀ v, Continuous fun g => (R g).1 v) ∧ (∀ a, IsStrongOn (Ω a) (A a)) ∧
      ∀ a b g x, x ∈ A a → g • x ∈ A b → ∃ e, Ω b (g • x) * D.hom (D₁.move a b g x, R g) =
        phase e * (D.hom (D₂.move a b g x, R g) * Ω a x) := by
  classical
  have : Nontrivial K := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.1 hn
    exact hK inferInstance
  obtain ⟨β, hβ, hβc⟩ := h
  let Γ : κ → κ → X → unitary (K →L[ℂ] K) → unitary (K →L[ℂ] K) := fun a b x N =>
    phase (-β a b x) * star (D₂.trans a b x) * N * D₁.trans a b x
  have hΓ : ∀ a b, IsTwoSidedOn (Γ a b) (A a ∩ A b) := fun a b => isTwoSidedOn_of_strong
    ((D₂.strong_trans a b).star.phase_mul (hβ a b).neg) (D₁.strong_trans a b) fun x _ N => rfl
  have hΓc : ∀ a b d, ∀ x ∈ A a ∩ A b ∩ A d, ∀ N, Γ b d x (Γ a b x N) = Γ a d x N := by
    intro a b d x hx N
    calc Γ b d x (Γ a b x N)
        = phase (-β b d x) * (phase (-β a b x) * (star (D₂.trans a b x * D₂.trans b d x) * N *
            (D₁.trans a b x * D₁.trans b d x))) := by
          rw [star_mul]
          simp only [Γ, mul_assoc]
          rw [mul_phase_mul (star _)]
      _ = _ := by
          rw [D₁.trans_trans a b d x hx, D₂.trans_trans a b d x hx, star_phase_mul,
            phase_mul_mul_phase_mul, ← mul_assoc, ← mul_assoc, ← phase_add, ← phase_add]
          simp only [Γ, mul_assoc]
          congr 2
          have e := hβc a b d x hx
          dsimp only at e
          linear_combination (norm := abel) e
  let Φ : κ → κ → G × X → unitary (K →L[ℂ] K) → unitary (K →L[ℂ] K) := fun a b y N =>
    D₂.move a b y.1 y.2 * N * star (D₁.move a b y.1 y.2)
  obtain ⟨Ψ, hΨ, -, hΨc, hΨΦ⟩ := exists_coherent_action hline hx₀ hA hcov hΓ hΓc (Φ := Φ)
    (fun a b z ha hb => by
      obtain ⟨O₁, hO₁, hz₁, r, hr, hr'⟩ := D₁.exists_lift a b z ha hb
      obtain ⟨O₂, hO₂, hz₂, s, hs, hs'⟩ := D₂.exists_lift a b z ha hb
      refine ⟨O₁ ∩ O₂ ∩ (Prod.snd ⁻¹' A a ∩ (fun z => z.1 • z.2) ⁻¹' A b),
        (hO₁.inter hO₂).inter (((hA a).preimage continuous_snd).inter
          ((hA b).preimage continuous_smul)), ⟨⟨hz₁, hz₂⟩, ha, hb⟩, fun y hy => hy.2,
        fun y N => s y * N * star (r y), isTwoSidedOn_of_strong (hs.mono fun y hy => hy.1.2)
          (hr.mono fun y hy => hy.1.1).star fun y _ N => rfl, fun y hy => ?_⟩
      obtain ⟨e₁, h₁⟩ := hr' y hy.1.1
      obtain ⟨e₂, h₂⟩ := hs' y hy.1.2
      refine ⟨e₂ + -e₁, fun N => ?_⟩
      simp only [Φ]
      rw [h₁, h₂, star_phase_mul, phase_mul_mul_phase_mul])
    (fun a a' b b' g x ha ha' hb hb' => by
      obtain ⟨e₁, h₁⟩ := D₁.move_trans a a' b b' g x ha ha' hb hb'
      obtain ⟨e₂, h₂⟩ := D₂.move_trans a a' b b' g x ha ha' hb hb'
      have h₁' := (star_mul_eq_of_mul_eq h₁).2
      have h₂' := (star_mul_eq_of_mul_eq h₂).1
      refine ⟨-β b b' (g • x) + (e₂ + -e₁) + β a a' x, fun N => ?_⟩
      simp only [Γ, Φ]
      calc phase (-β b b' (g • x)) * star (D₂.trans b b' (g • x)) *
            (D₂.move a b g x * N * star (D₁.move a b g x)) * D₁.trans b b' (g • x)
          = phase (-β b b' (g • x)) * ((star (D₂.trans b b' (g • x)) * D₂.move a b g x) * N *
              (star (D₁.move a b g x) * D₁.trans b b' (g • x))) := by simp only [mul_assoc]
        _ = _ := by
          rw [h₁', h₂', phase_mul_mul_phase_mul, mul_assoc (phase (-β a a' x)) _ N,
            mul_assoc (phase (-β a a' x)) _ _, mul_phase_mul (D₂.move a' b' g x),
            mul_assoc (phase (-β a a' x)), ← mul_assoc, ← phase_add,
            ← mul_assoc (phase (-β b b' (g • x) + _ + _)), ← phase_add, add_neg_cancel_right]
          simp only [mul_assoc])
    (fun a b d g k x ha hb hd => by
      obtain ⟨e₁, h₁⟩ := D₁.move_move a b d g k x ha hb hd
      obtain ⟨e₂, h₂⟩ := D₂.move_move a b d g k x ha hb hd
      refine ⟨e₂ + -e₁, fun N => ?_⟩
      simp only [Φ]
      rw [← phase_mul_mul_phase_mul, ← h₂, ← star_phase_mul, ← h₁, star_mul]
      simp only [mul_assoc])
  obtain ⟨T₀, hT₀, hd₀⟩ := exists_tensor_self hK
  obtain ⟨θ, hθ, -, -⟩ := exists_tensorUnitary hT₀ hd₀
  obtain ⟨S, hS₁, hS₂, hS₃⟩ := exists_switch hK hA hcov hT₀ hd₀ hθ
  obtain ⟨R, T, O, hR, hT, hd, hO, hOs⟩ := exists_regular (G := G) hK hT₀ hd₀ hθ
  obtain ⟨θ', hθ', hθp, hθs⟩ := exists_tensorUnitary hT hd
  let W : κ → X → G → unitary (K →L[ℂ] K) := fun b x k =>
    S (k⁻¹ • x) fun a => Ψ a b (k, k⁻¹ • x) 1
  have hW : ∀ b, IsStrongOn (fun q : X × G => W b q.1 q.2) (A b ×ˢ univ) := fun b =>
    hS₃ (fun q : X × G => q.2⁻¹ • q.1) (fun a q => Ψ a b (q.2, q.2⁻¹ • q.1) 1) _ (by fun_prop)
      fun a => ((hΨ a b).comp_param (g := fun q : X × G => (q.2, q.2⁻¹ • q.1)) (by fun_prop)
        fun q hq => ⟨hq.2, by simpa using hq.1.1⟩).apply (isStrongOn_const 1 _)
  refine ⟨T, ⟨θ', hθp, hθs⟩, R, fun b x => O (W b x), hT, hd, hθ', hR,
    fun b => hOs (W b) _ (hW b), fun a b g x ha hb => ?_⟩
  obtain ⟨e, he⟩ := hΨΦ a b g x ha hb
  have hWg : W b (g • x) = fun k => θ (phase e * D₂.move a b g x, 1) * W a x (g⁻¹ * k) *
      θ (star (D₁.move a b g x), 1) := funext fun k => by
    have hp : k⁻¹ • g • x = (g⁻¹ * k)⁻¹ • x := by rw [mul_inv_rev, inv_inv, mul_smul]
    simp only [W]
    rw [← hS₂, hp]
    refine hS₁ _ _ _ fun d hd => ?_
    have h := hΨc d a b g (g⁻¹ * k) _ hd (by rwa [smul_inv_smul]) (by rwa [smul_inv_smul]) 1
    rw [smul_inv_smul, mul_inv_cancel_left] at h
    rw [← h, he]
    simp only [Φ, mul_assoc]
  have hWa : IsStrongOn (W a x) univ := (hW a).comp (g := fun k : G => (x, k)) (by fun_prop)
    fun k _ => ⟨ha, trivial⟩
  have hWa' : IsStrongOn (fun k => W a x (g⁻¹ * k)) univ :=
    hWa.comp (continuous_const.mul continuous_id).continuousOn (mapsTo_univ _ _)
  refine ⟨e, ?_⟩
  calc O (W b (g • x)) * θ' (D₁.move a b g x, R g)
      = θ' (phase e * D₂.move a b g x, 1) * (O (fun k => W a x (g⁻¹ * k)) * θ' (1, R g)) := by
        rw [hWg, (hO θ' hθ' _ hWa').1, mul_assoc, mul_assoc, ← map_mul, Prod.mk_mul_mk,
          Unitary.star_mul_self, one_mul]
    _ = phase e * (θ' (D₂.move a b g x, R g) * O (W a x)) := by
        rw [← (hO θ' hθ' _ hWa).2, ← mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_one, ← mul_assoc]
        have h := hθp e 0 (D₂.move a b g x) (R g)
        rw [phase_zero, add_zero] at h
        rw [h]

end FurtherProofs.PushForward
