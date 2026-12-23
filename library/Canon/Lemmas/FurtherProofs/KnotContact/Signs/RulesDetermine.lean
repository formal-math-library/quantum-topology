/-
The rules of signs determine the signs of framed problems.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EvenFramings

/-!
# The rules determine the sign

A quantity of framed problems that is constant in families and that neither a reversed equation nor
a dual pair changes is constant on the problems with an even number of added unknowns.  So any
quantity that satisfies the rules of signs is the sign up to a constant.

## Main results

* `KnotContact.IsInvariant.eq_top`: invariants are constant.
* `KnotContact.IsSignRule.eq_mul`: the rules determine the sign.
-/

open FloerAnalysis.Orientation Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {ρ : EndProblem → ℤˣ} {P : EndProblem}

/-- Invariants have the same value at all framed operators with the boundary condition of `top`. -/
theorem IsInvariant.eq_of_potential (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ top.potentials) {m n : ℕ}
    (hm : Even m) {ψ : Fin m → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ} (hψ : ∀ j, ψ j ∈ vanishingFar)
    (hf : (top.problem B ψ q).IsFramed r) : ρ (top.problem B ψ q) = ρ top.toProblem := by
  have htop' : top.potential ∈ top.potentials := ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩
  let A (t : ℝ) (z : ℂ) : Vec →L[ℝ] Vec := (1 - t) • B z + t • top.potential z
  have hA0 : A 0 = B := funext fun z => EndOperator.segment_zero _ _
  have hA1 : A 1 = top.potential := funext fun z => EndOperator.segment_one _ _
  have hfam : top.IsFamily univ A := (EndOperator.isFamily_const hB).segment
    (EndOperator.isFamily_const htop') continuousOn_id
  refine eq_of_locally_eq (S := fun t => {P | ∃ (m n : ℕ) (ψ : Fin m → ℂ → Vec)
    (q : Fin n → (ℂ → Vec) → ℝ), Even m ∧ (∀ j, ψ j ∈ vanishingFar) ∧
      (top.problem (A t) ψ q).IsFramed r ∧ P = top.problem (A t) ψ q}) (f := ρ) ?_
    (fun t₀ ht₀ => ?_) ⟨m, n, ψ, q, hm, hψ, by rwa [hA0], by rw [hA0]⟩
    ⟨0, top.index, Fin.elim0, top.forms, ⟨0, rfl⟩, fun j => j.elim0, by
      rw [hA1]
      exact htop.2.2.2, by
      rw [hA1]
      rfl⟩
  · rintro t - _ ⟨m, n, ψ, q, hm, hψ, hf, rfl⟩ _ ⟨m', n', ψ', q', hm', hψ', hf', rfl⟩
    exact hρ.eq_of_even R htop (hfam.mem t (mem_univ t)) hm hm' hψ hψ' hf hf'
  · obtain ⟨m, n, ψ, q, hm, hψ, hf⟩ := R.exists_even_framing (hfam.mem t₀ (mem_univ t₀))
    have hev := R.spaces.eventually_isFraming
      (fun t (_ : t ∈ Icc (0 : ℝ) 1) => R.realises _ (hfam.mem t (mem_univ t)))
      (fun t _ => R.isFredholm _ (hfam.mem t (mem_univ t)))
      ((hfam.continuousOn_operator R).mono (subset_univ _)) ht₀ (R.isFramed_iff.1 hf)
    refine ⟨_, ⟨m, n, ψ, q, hm, hψ, hf, rfl⟩, ?_⟩
    filter_upwards [eventually_forall_segment ht₀ hev] with t ht
    have h1 : t₀ + 1 * (t - t₀) = t := by ring
    have h0 : t₀ + 0 * (t - t₀) = t₀ := by ring
    refine ⟨_, ⟨m, n, ψ, q, hm, hψ, R.isFramed_iff.2 ?_, rfl⟩, ?_⟩
    · have := ht 1 (right_mem_Icc.2 zero_le_one)
      rwa [h1] at this
    obtain ⟨ρ₁, hρ₁⟩ := hfam.eq_top
    obtain ⟨ρ₂, hρ₂⟩ := exists_radius hψ
    have key := hρ.eq_of_path htop (B := fun s => A (t₀ + s * (t - t₀))) (ψ := fun _ => ψ)
      (q := fun _ => q) (R₀ := max ρ₁ ρ₂) ?_
      (fun j => (puncturedHalf_elim0 ▸ (hf.1 j).2.1).continuousOn.comp continuousOn_snd
        fun _ h => h.2)
      (fun i => isContinuousForm_const (hf.2.1 i))
      (fun _ z hz h => hρ₁ _ (mem_univ _) z hz ((le_max_left _ _).trans h))
      (fun _ j z hz h => hρ₂ j z hz ((le_max_right _ _).trans h))
      fun s hs => R.isFramed_iff.2 (ht s hs)
    · rw [h0, h1] at key
      exact key.symm
    · have hs : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => t₀ + x.1 * (t - t₀)) (univ ×ˢ upperHalf) := by
        fun_prop
      exact ((contDiffOn_const.sub hs).smul (hB.1.comp contDiff_snd.contDiffOn fun _ h => h.2)).add
        (hs.smul (htop.2.2.1.comp contDiff_snd.contDiffOn fun _ h => h.2))

/-- **Invariants are constant** on comparable problems with an even number of added unknowns. -/
theorem IsInvariant.eq_top (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) (hP : P.IsComparable top r) (he : Even P.unknowns) :
    ρ P = ρ top.toProblem := by
  obtain ⟨Z, hZ, rfl, hZ1⟩ := hP.exists_family htop
  rw [hρ.family Z fun t _ => hZ t]
  have h : Z.at 1 = top.problem (Z.potential 1) (Z.image 1) (Z.form 1) :=
    congrArg (fun F => (⟨F, Z.potential 1, Z.unknowns, Z.image 1, Z.equations, Z.form 1⟩ :
      EndProblem)) hZ1
  have hf := (hZ 1).isFramed
  rw [h] at hf ⊢
  exact hρ.eq_of_potential R htop ⟨(Z.isOver 1).3, Z.radius, Z.potential_far 1⟩ he
    (fun j => ⟨Z.radius, Z.image_far 1 j⟩) hf

/-- **The rules determine the sign.** -/
theorem IsSignRule.eq_mul (R : EndRealisation top r W E) (htop : top.IsFramed r)
    {s : EndProblem → ℤˣ} (hs : IsSignRule top r s) {P : EndProblem} (hP : P.IsComparable top r)
    (he : Even P.unknowns) {σ : ℤˣ} (h : P.HasSign top r σ) : s P = σ * s top.toProblem := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_isSignRule_hasSign R htop
  have htop' : top.toProblem.IsComparable top r := isComparable_problem htop
    ⟨htop.2.2.1, 0, fun _ _ _ => rfl⟩ (fun j : Fin 0 => j.elim0) htop.2.2.2
  have key : s P * s₀ P = s top.toProblem * s₀ top.toProblem :=
    (hs.isInvariant hs₀).eq_top R htop hP he
  rw [h₀ P σ hP h, h₀ _ 1 htop' (EndProblem.hasSign_self R htop), mul_one] at key
  rw [← key, mul_comm σ, mul_assoc, Int.units_mul_self, mul_one]

end KnotContact

end
