/-
Dual pairs added to framed problems, with images independent of given vectors.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Invariants

/-!
# Padding

A framed operator has sections that vanish far out, with images independent of given vectors, and
forms dual to them.  So dual pairs can be added to a framed problem, which changes no invariant.

## Main results

* `KnotContact.exists_sections`: the sections.
* `KnotContact.IsInvariant.exists_pad`: the padded problem.
-/

open FloerAnalysis.Orientation Module Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {top : EndOperator} {r : Vec} {ρ : EndProblem → ℤˣ} {B : ℂ → Vec →L[ℝ] Vec}
  {m n : ℕ} {ψ : Fin m → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ}

/-- **Independent sections.**  For a framed operator there are sections that vanish far out, with
images independent of a given space of finite dimension, on which given forms vanish. -/
theorem exists_sections (R : EndRealisation top r W E) (hB : B ∈ top.potentials)
    {b : Border (ℂ → Vec) (ℂ → Vec)} (hb : b.IsFraming (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B)
      R.source R.target formSpace) {q : Fin n → (ℂ → Vec) → ℝ} (hq : ∀ i, q i ∈ formSpace)
    (S : Submodule ℝ (ℂ → Vec)) [FiniteDimensional ℝ S] (k : ℕ) :
    ∃ η : Fin k → ℂ → Vec, (∀ j, η j ∈ R.source ∧ η j ∈ vanishingFar) ∧
      (∀ i j, q i (η j) = 0) ∧ ∀ c : Fin k → ℝ,
        ∑ j, c j • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (η j) ∈ S → c = 0 := by
  have hD := (R.realises B hB).isLinearMap
  let V : Submodule ℝ (ℂ → Vec) := R.source ⊓ vanishingFar
  let L : V →ₗ[ℝ] ℂ → Vec :=
    (IsLinearMap.mk' _ hD) ∘ₗ Submodule.inclusion (inf_le_left : V ≤ R.source)
  have hS : FiniteDimensional ℝ (S.comap L) := finiteDimensional_comap hD hb S inf_le_left
  let qL : V →ₗ[ℝ] Fin n → ℝ :=
    LinearMap.pi fun i => (IsLinearMap.mk' _ (isLinearMap_of_mem_discForms (hq i))) ∘ₗ V.subtype
  obtain ⟨v, hv, hvS⟩ := exists_independent (not_finiteDimensional_sections R) L qL S hS k
  exact ⟨fun j => v j, fun j => (v j).2, fun i j => congrFun (hv j) i, hvS⟩

/-- **Padding.**  Dual pairs can be added to a framed problem so that their images are independent
of a given space, and invariants do not change. -/
theorem IsInvariant.exists_pad (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) (hB : B ∈ top.potentials) (hψ : ∀ j, ψ j ∈ vanishingFar)
    (hf : (top.problem B ψ q).IsFramed r) (S : Submodule ℝ (ℂ → Vec)) [FiniteDimensional ℝ S]
    (k : ℕ) :
    ∃ η : Fin (2 * k) → ℂ → Vec, (∀ j, η j ∈ R.source ∧ η j ∈ vanishingFar) ∧
      (∀ c : Fin (2 * k) → ℝ,
        ∑ j, c j • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (η j) ∈ S → c = 0) ∧
      ∃ (n' : ℕ) (q' : Fin n' → (ℂ → Vec) → ℝ), (top.problem B (Fin.append ψ fun j =>
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (η j)) q').IsFramed r ∧
          ρ (top.problem B (Fin.append ψ fun j =>
            dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (η j)) q') = ρ (top.problem B ψ q) := by
  set D := dbarOperator (Fin.elim0 : Fin 0 → ℝ) B with hDdef
  have hD := (R.realises B hB).isLinearMap
  induction k with
  | zero =>
    have h : (Fin.append ψ fun j : Fin 0 => D ((Fin.elim0 : Fin 0 → ℂ → Vec) j)) = ψ :=
      (Fin.append_right_nil _ _ rfl).trans (by simp)
    refine ⟨Fin.elim0, fun j => j.elim0, fun c _ => funext fun j : Fin 0 => j.elim0, n, q, ?_⟩
    change (top.problem B (Fin.append ψ fun j : Fin 0 => D ((Fin.elim0 : Fin 0 → ℂ → Vec) j))
      q).IsFramed r ∧ ρ (top.problem B (Fin.append ψ fun j : Fin 0 =>
        D ((Fin.elim0 : Fin 0 → ℂ → Vec) j)) q) = _
    rw [h]
    exact ⟨hf, rfl⟩
  | succ k ih =>
    obtain ⟨η, hη, hηS, n', q', hf', hρ'⟩ := ih
    let S' : Submodule ℝ (ℂ → Vec) := S ⊔ Submodule.span ℝ (range fun j => D (η j))
    have : FiniteDimensional ℝ (Submodule.span ℝ (range fun j => D (η j))) :=
      FiniteDimensional.span_of_finite ℝ (finite_range _)
    obtain ⟨ζ, hζ, hqζ, hζS⟩ := exists_sections R hB (R.isFramed_iff.1 hf') hf'.2.1 S' 2
    have hζi : LinearIndependent ℝ ζ := Fintype.linearIndependent_iff.2 fun c hc j =>
      congrFun (hζS c (by
        rw [← map_combination hD (fun j => (hζ j).1), hc]
        exact hD.map_zero.symm ▸ S'.zero_mem)) j
    obtain ⟨p, hp, hpζ⟩ := exists_dual_forms (U0 := R.source) hζi (fun j => (hζ j).1)
      (fun q => isLinearMap_of_mem_discForms) (fun ξ hξ h => congrArg Subtype.val
        (R.spaces.forms_separate ⟨ξ, hξ⟩ h))
    let η' : Fin (2 * k + 2) → ℂ → Vec := Fin.append η ζ
    have h : (Fin.append ψ fun j => D (η' j)) = Fin.append (Fin.append ψ fun j => D (η j))
        fun j => D (ζ j) := by
      have h1 : (fun j => D (η' j)) = Fin.append (fun j => D (η j)) fun j => D (ζ j) := by
        funext j
        induction j using Fin.addCases <;> simp [η']
      rw [h1, Fin.append_assoc]
      rfl
    have hfar := append_mem_vanishingFar hψ fun j => dbarOperator_mem_vanishingFar B (hη j).2
    have hP := isComparable_problem htop hB hfar hf'
    have hζ1 : ∀ j, ζ j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r := fun j =>
      R.coe_source ▸ (hζ j).1
    have hadd : top.problem B (Fin.append ψ fun j => D (η' j)) (Fin.append q' p) =
        (top.problem B (Fin.append ψ fun j => D (η j)) q').addPair ζ p := by
      rw [h]
      rfl
    refine ⟨η', fun j => ?_, fun c hc => ?_, n' + 2, Fin.append q' p, ?_⟩
    · change Fin (2 * k + 2) at j
      induction j using Fin.addCases with
      | left j => simpa [η'] using hη j
      | right j => simpa [η'] using hζ j
    · change Fin (2 * k + 2) → ℝ at c
      change ∑ j : Fin (2 * k + 2), c j • D (η' j) ∈ S at hc
      simp only [Fin.sum_univ_add, η', Fin.append_left, Fin.append_right] at hc
      have h2 : (fun j => c (Fin.natAdd (2 * k) j)) = 0 := hζS _ (by
        have h3 := S'.sub_mem (Submodule.mem_sup_left hc) (Submodule.mem_sup_right
          (Submodule.sum_mem _ (t := Finset.univ) fun j _ => Submodule.smul_mem _
            (c (Fin.castAdd 2 j)) (Submodule.subset_span (mem_range_self j))))
        rwa [add_sub_cancel_left] at h3)
      have h3 : (fun j => c (Fin.castAdd 2 j)) = 0 := hηS _ (by
        have h4 (j : Fin 2) : c (Fin.natAdd (2 * k) j) = 0 := congrFun h2 j
        simpa only [h4, zero_smul, Finset.sum_const_zero, add_zero] using hc)
      funext j
      change Fin (2 * k + 2) at j
      induction j using Fin.addCases with
      | left j => exact congrFun h3 j
      | right j => exact congrFun h2 j
    · change (top.problem B (Fin.append ψ fun j => D (η' j)) (Fin.append q' p)).IsFramed r ∧
        ρ (top.problem B (Fin.append ψ fun j => D (η' j)) (Fin.append q' p)) = _
      rw [hadd]
      exact ⟨(hP.addPair R hζ1 (exists_radius fun j => (hζ j).2) hp hqζ hpζ).isFramed,
        (hρ.addPair _ ζ p hP hζ1 (exists_radius fun j => (hζ j).2) hp hqζ hpζ).trans hρ'⟩

end KnotContact

end
