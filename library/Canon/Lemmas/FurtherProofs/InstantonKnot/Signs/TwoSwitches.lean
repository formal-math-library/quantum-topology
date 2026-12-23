/-
Terms of order zero over a cylinder which change twice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedTerms

/-!
# Terms with two switches

A term of an evolution equation changes from one constant term to a second one and then to a third
one.  The two changes are made by switches at different times, which may be infinite.  The terms are
continuous in both times.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSlidingTerm_twoSwitches`: the terms slide.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.adjoint_apply`: adjoint terms.
-/

open Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {θ : EReal → ℝ} {k k' : EReal → EReal → End ℝ S}
  {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

private theorem IsSlidingTerm.apply_coe (h : IsSlidingTerm hT k B) (p q : EReal) (v : S) :
    B (p, q) v = (k p q v : S) := by
  simpa [diagonal_apply] using (h.isOrderZero p q).apply_coe 0 v

/-- **Adjoint terms** on the vectors. -/
theorem IsSlidingTerm.adjoint_apply (h : IsSlidingTerm hT k B)
    (h' : ∀ p q u v, ⟪k p q u, v⟫ = ⟪u, k' p q v⟫) (p q : EReal) (v : S) :
    (B (p, q)).adjoint v = (k' p q v : S) :=
  (Completion.denseRange_coe (α := S)).eq_of_inner_left ℝ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_left, h.apply_coe, Completion.inner_coe,
      Completion.inner_coe, real_inner_comm, h', real_inner_comm]

/-- Terms which are replaced early by a constant term. -/
private theorem IsSlidingTerm.exists_replaced {Q : EReal → End ℝ S}
    (h : IsSlidingTerm hT (fun p _ => Q p) B) {R : End ℝ S} (hR : IsBoundedTerm hT R)
    (hθ : IsSwitch θ) : ∃ C : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun p q => (1 - θ p) • Q q + θ p • R) C := by
  have hθ' : IsSwitch fun p => 2 * θ p := ⟨contDiff_const.mul hθ.contDiff,
    hθ.exists_eq.imp fun R hR => ⟨fun t ht => congrArg _ (hR.1 t ht),
      fun t ht => congrArg _ (hR.2 t ht)⟩⟩
  have hQ (p : EReal) (hp : ∀ t : ℝ, (t : EReal) + p = p) : IsBoundedTerm hT (Q p) := by
    have h1 := h.isOrderZero p p
    simp only [hp] at h1
    exact h1.isBoundedTerm
  have hz : IsBoundedTerm hT (0 : End ℝ S) := by simpa using hR.smul 0
  have e (p q : EReal) : (1 - 2 * θ p / 2) • Q q - (2 * θ p / 2) • ((0 : End ℝ S) ∘ₗ Q q ∘ₗ 0) +
      (2 * θ p) • (2 : ℝ)⁻¹ • R = (1 - θ p) • Q q + θ p • R := by
    rw [LinearMap.zero_comp, smul_zero, sub_zero, smul_smul]
    congr 2 <;> ring
  simpa only [e] using exists_isSlidingTerm_switch (b := ⟨fun q => B (q, ⊥), by fun_prop⟩)
    (h.apply_coe · ⊥) ⟨_, by simpa using h.isOrderZero 0 ⊥⟩ (hQ ⊥ fun t => EReal.add_bot _)
    (hQ ⊤ EReal.coe_add_top) hz (hR.smul 2⁻¹) hθ'

/-- Constant terms. -/
theorem IsBoundedTerm.exists_isSlidingTerm {R : End ℝ S} (hR : IsBoundedTerm hT R) :
    ∃ C : C(EReal × EReal, Completion S →L[ℝ] Completion S), IsSlidingTerm hT (fun _ _ => R) C := by
  have hz : IsBoundedTerm hT (0 : End ℝ S) := by simpa using hR.smul 0
  have h := exists_isOrderZero_sum (fun _ : Unit => hR) (c := fun _ _ => 1) fun _ =>
    isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) fun _ _ => rfl
  simpa using exists_isSlidingTerm_switch (θ := 0) (Q := fun _ => R) (b := .const _ hR.extension)
    (fun _ => hR.extension_coe) (by simpa using h) hR hR hz hz
    ⟨contDiff_const, 0, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Terms with two switches** slide: the first term is `R₁`, the second one `R₀` and the last one
`R₂`. -/
theorem exists_isSlidingTerm_twoSwitches {R₀ R₁ R₂ : End ℝ S} (h₀ : IsBoundedTerm hT R₀)
    (h₁ : IsBoundedTerm hT R₁) (h₂ : IsBoundedTerm hT R₂) (hθ : IsSwitch θ) :
    ∃ B : C(EReal × EReal, Completion S →L[ℝ] Completion S), IsSlidingTerm hT
      (fun p q => θ q • ((1 - θ p) • R₀ + θ p • R₁) + (1 - θ q) • R₂) B := by
  have hθ' : IsSwitch fun p => 1 - θ p := ⟨contDiff_const.sub hθ.contDiff,
    hθ.exists_eq.imp fun R hR => ⟨fun t ht => congrArg _ (hR.1 t ht),
      fun t ht => congrArg _ (hR.2 t ht)⟩⟩
  obtain ⟨_, h⟩ := h₀.exists_isSlidingTerm
  obtain ⟨_, h⟩ := h.exists_replaced h₁ hθ
  obtain ⟨B, h⟩ := h.exists_replaced h₂ hθ'
  simp only [sub_sub_cancel] at h
  exact ⟨B.comp .prodSwap, fun p q => h.isOrderZero q p,
    fun n => (h.exists_norm_embed_le n).imp fun C hC p q => hC q p⟩

end FurtherProofs.InstantonKnot
