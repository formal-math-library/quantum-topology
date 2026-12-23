/-
The lower bound for quivers with at most one arrow.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Large

/-!
# Quivers with at most one arrow

The lower bound for the dimensions of the representations of such a quiver is that for an arrow
between different vertices or for a loop.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- The moment matrices of a quiver with one arrow. -/
theorem momentProduct_of_forall_eq {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    (c : k) (G : Q.MatrixFamily d B) (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) {t : Q.I₁}
    (ht : ∀ e, e = t) : momentProduct c G Gs Gt v = arrowMoment c G Gs Gt v t := by
  have h : (Finset.univ : Finset Q.I₁) = {t} := Finset.ext fun e => by simp [ht e]
  rw [momentProduct, h, Finset.sort_singleton]
  exact List.prod_singleton

variable {k : Type} [Field k] {ℓ : ℕ} {q : kˣ}

/-- The bound for a quiver without arrows. -/
theorem hasLargeModules_of_isEmpty [IsEmpty Q.I₁] : HasLargeModules ℓ q Q d := by
  intro W _ _ _ _ _ _ _ _ _
  rw [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
  exact Module.finrank_pos

/-- The bound for a quiver with one arrow. -/
theorem hasLargeModules_of_forall_eq {t : Q.I₁} (ht : ∀ e, e = t)
    (he : Q.s t ≠ Q.t t → HasLargeEdges ℓ q (d (Q.s t)) (d (Q.t t)))
    (hl : Q.s t = Q.t t → HasLargeLoops ℓ q (d (Q.s t))) : HasLargeModules ℓ q Q d := by
  intro W _ _ _ _ G Gs Gt h hc
  have hu : (Finset.univ : Finset Q.I₁) = {t} := Finset.ext fun e => by simp [ht e]
  rw [hu, Finset.sum_singleton]
  simp only [momentProduct_of_forall_eq _ G Gs Gt _ ht] at hc
  by_cases hst : Q.s t = Q.t t
  · have h₁ := hc (Q.s t)
    have e₁ := h.source_mul t
    have e₂ := h.mul_source t
    have hm : ∀ {x w : Q.I₀} (h : x = w) {M N : Matrix (Fin (d x)) (Fin (d x)) (Module.End k W)},
        M * N = 1 → atVertexMatrix h M * atVertexMatrix h N = 1 := by
      rintro x _ rfl M N h
      exact h
    have e₃ := hm hst.symm (h.target_mul t)
    have e₄ := hm hst.symm (h.mul_target t)
    rw [arrowMoment, dif_pos rfl, dif_pos hst.symm] at h₁
    rw [sourceFactor, dif_pos hst] at e₁ e₂ h₁
    rw [targetFactor, dif_pos hst] at e₃ e₄ h₁
    rw [← hst]
    exact hl hst W _ _ (Gs t) (atVertexMatrix hst.symm (Gt t)) (h.loop t hst) e₁ e₂ e₃ e₄ h₁
  · have h₁ := hc (Q.s t)
    have h₂ := hc (Q.t t)
    have e₁ := h.source_mul t
    have e₂ := h.mul_source t
    rw [arrowMoment, dif_pos rfl, dif_neg (Ne.symm hst)] at h₁
    rw [arrowMoment, dif_neg hst, dif_pos rfl, targetFactor, dif_neg hst] at h₂
    rw [sourceFactor, dif_neg hst] at e₁ e₂
    exact he hst W _ _ (Gs t) (h.edge t hst) e₁ e₂ h₁ h₂

end FurtherTheory.QuiverAzumaya

end
