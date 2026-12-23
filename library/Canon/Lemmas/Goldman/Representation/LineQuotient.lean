/-
The positive representations of the integers in the real units and their quotient by conjugation.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Goldman.Representation.RealLine

/-!
# The quotient of the positive representations of `ℤ` in `ℝˣ`

Conjugation is trivial, and the logarithm of the value at the generator presents the line as the
smooth quotient.

## Main results

* `Goldman.RealLine.isSmoothPoint_of_mem_positiveReps`: the positive representations are smooth.
* `Goldman.RealLine.isSmoothQuotient_logGen`: the line is their smooth quotient.
-/

open TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.RealLine

/-- Positive representations of `ℤ` are smooth points. -/
theorem isSmoothPoint_of_mem_positiveReps {φ : Multiplicative ℤ →* ℝˣ} (h : φ ∈ positiveReps) :
    IsSmoothPoint 𝓘(ℝ, ℝ) φ := by
  obtain ⟨x, rfl⟩ : φ ∈ Set.range posParam := range_posParam ▸ h
  exact ⟨1, line₁, posParam, ⟨isEmbedding_posParam, range_posParam ▸ isOpen_positiveReps,
    contMDiff_posParam, immersion_posParam⟩, x, rfl, fun u hu => exists_mfderiv_posParam x u
      fun a b => (hu a b).trans <| congrArg (u a + ·) <|
        (Units.mfderiv_conj_apply (R := ℝ) (posParam x a) (@id ℝ (u b))).trans (by
          rw [mul_comm ((posParam x a : ℝˣ) : ℝ), Units.mul_inv_cancel_right]
          rfl)⟩

/-- Conjugation fixes the representations in `ℝˣ`. -/
theorem conj_comp {π : Type*} [Group π] (g : ℝˣ) (φ : π →* ℝˣ) :
    (MulAut.conj g).toMonoidHom.comp φ = φ :=
  MonoidHom.ext fun γ => by simp

/-- The positive representations of `ℤ` have the line as smooth quotient. -/
theorem isSmoothQuotient_logGen :
    IsSmoothQuotient 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveReps logGen where
  isOpen := isOpen_positiveReps
  conj_mem g φ hφ := by rwa [conj_comp]
  isSmoothPoint φ hφ := isSmoothPoint_of_mem_positiveReps hφ
  surjective s := ⟨⟨ofGen (expUnit s), by simp [positiveReps, expUnit, Real.exp_pos]⟩, by
    simp [logGen, logUnit_expUnit]⟩
  eq_iff φ φ' := by
    simp only [conj_comp, exists_const]
    refine ⟨fun h => ?_, fun h => by rw [logGen, logGen, h]⟩
    have e : ∀ χ : positiveReps, ofGen (expUnit (logGen χ)) = χ.1 := fun χ =>
      (congrArg ofGen (expUnit_logUnit χ.2)).trans (ofGen_apply_gen χ.1)
    rw [← e φ, ← e φ', h]
  submersion n V ψ hψ := by
    have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ (logGen ∘ ψ) :=
      contMDiff_logUnit.comp (hψ.contMDiff gen)
    refine ⟨hsm, fun x => ?_⟩
    set D := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) (logGen ∘ ψ) x with hD
    have hker : ∀ v, D v = 0 → v = 0 := fun v hv => hψ.immersion x v fun γ => by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ a : ℝˣ, ofGen a γ = a ^ k := ⟨γ.toAdd, fun a => by simp⟩
      have hf : (fun y => (ψ y).1 γ) =
          (fun s : ℝ => expUnit ((k : ℝ) * s)) ∘ (logGen ∘ ψ) := funext fun y => by
        show _ = expUnit ((k : ℝ) * logUnit ((ψ y).1 gen))
        rw [expUnit_mul, expUnit_logUnit (ψ y).2, ← hk, ofGen_apply_gen]
      rw [hf]
      exact (mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) (g := fun s : ℝ => expUnit ((k : ℝ) * s)) x
        ((contMDiff_expUnit.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiable
          (by simp) _) (hsm.mdifferentiable (by simp) x) v).trans
        ((congrArg _ hv).trans (map_zero _))
    by_cases hzero : ∀ v, D v = 0
    · exfalso
      have hn : Subsingleton (EuclideanSpace ℝ (Fin n)) :=
        ⟨fun a b => (hker a (hzero a)).trans (hker b (hzero b)).symm⟩
      have hV : ∀ y : V, y = x := fun y => Subtype.ext (Subsingleton.elim _ _)
      have hr : Set.range (fun y => (ψ y).1) = {(ψ x).1} :=
        Set.eq_singleton_iff_unique_mem.2 ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; simp [hV y]⟩
      have ho := hψ.isOpen_range
      rw [hr] at ho
      exact not_isOpen_singleton_rep _ ho
    · obtain ⟨v, hv⟩ := not_forall.1 hzero
      have hv' : @id ℝ (D v) ≠ 0 := hv
      intro w
      refine ⟨(@id ℝ w / @id ℝ (D v)) • v, ?_⟩
      rw [map_smul]
      show (@id ℝ w / @id ℝ (D v)) * @id ℝ (D v) = _
      rw [div_mul_cancel₀ _ hv']
      rfl

end Goldman.RealLine

end
