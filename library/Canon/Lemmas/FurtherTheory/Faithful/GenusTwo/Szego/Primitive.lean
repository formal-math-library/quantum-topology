/-
First-order changes of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.General

/-!
# First-order changes of the Szegő kernel

The representation changes to first order by a cocycle, and the Szegő kernel with it.  If the change
of the triangles of the kernel is a commutator with one matrix, then the cocycle has a holomorphic
primitive.

## Main definitions

* `FurtherTheory.Faithful.Szego.IsVariation`: a first-order change of the kernel.

## Main results

* `FurtherTheory.Faithful.Szego.IsVariation.exists_primitive`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {v : Γ → Matrix (Fin 2) (Fin 2) ℂ} {D : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q r z : ℂ}

/-- The Szegő kernel `S` changes to first order by `D` when the representation changes by `v`. -/
structure IsVariation (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (v : Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (D : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  analyticAt_left : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
    ∀ i j, AnalyticAt ℂ (fun z => D z w i j) z
  analyticAt_right : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
    (∀ γ, moebius (ι γ) w ≠ z) → ∀ i j, AnalyticAt ℂ (fun w => D z w i j) w
  left : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
    D (moebius (ι γ) z) w = automorphyFactor (ι γ) z • (v γ * S z w + (ρ γ).1 * D z w)
  right : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
    D z (moebius (ι γ) w) =
      automorphyFactor (ι γ) w • (D z w * star (ρ γ).1 + S z w * star (v γ))
  mul_star_add : ∀ γ, v γ * star (ρ γ).1 + (ρ γ).1 * star (v γ) = 0

/-- **A change that is a commutator on the triangles has a holomorphic primitive.** -/
theorem IsVariation.exists_primitive (hD : IsVariation ι ρ S v D) (hS : IsSzegoKernel ι ρ S)
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0)
    {a : Matrix (Fin 2) (Fin 2) ℂ}
    (hat : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      a * triangle S p r q - triangle S p r q * a =
        D p q * S q r * S r p + S p q * D q r * S r p + S p q * S q r * D r p) :
    ∃ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ q ∈ upperHalfPlaneSet, ∀ i j, AnalyticAt ℂ (fun q => H q i j) q) ∧
        ∀ γ, ∀ q ∈ upperHalfPlaneSet, H (moebius (ι γ) q) =
          v γ * star (ρ γ).1 + (ρ γ).1 * H q * star (ρ γ).1 := by
  have hd0 : (0 : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by simp
  have hne : (S p r).det ≠ 0 := det_ne_zero_of_forall_or hS hp hcov
  set b : Matrix (Fin 2) (Fin 2) ℂ := -(S p r).det⁻¹ • ((D r p + S r p * a) * S p r) with hb
  have hbr : (D r p + S r p * a) * S p r = -(S p r).det • b := by
    rw [hb, smul_smul, neg_mul_neg, mul_inv_cancel₀ hne, one_smul]
  have hab : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      (a * S p q - D p q) * S q r = S p q * (D q r + S q r * b) := fun q hq hn => by
    have h1 := hat q hq hn
    have h2 : (a * S p q - D p q) * S q r * S r p =
        S p q * (D q r * S r p + S q r * (D r p + S r p * a)) := by
      rw [triangle] at h1
      simp only [sub_mul, mul_add, mul_assoc] at h1 ⊢
      rw [sub_eq_iff_eq_add] at h1 ⊢
      rw [h1]
      abel
    have h3 : S r p * S p r = -(S p r).det • 1 := by
      rw [mul_swap hS h hfree hr hp, det_comm hS h hfree hp hr]
    refine smul_right_injective _ (neg_ne_zero.2 hne) ?_
    calc -(S p r).det • ((a * S p q - D p q) * S q r)
        = (a * S p q - D p q) * S q r * S r p * S p r := by
          rw [mul_assoc _ (S r p), h3, mul_smul_comm, mul_one]
      _ = S p q * (D q r * (S r p * S p r) + S q r * ((D r p + S r p * a) * S p r)) := by
          rw [h2]
          simp only [mul_assoc, add_mul]
      _ = -(S p r).det • (S p q * (D q r + S q r * b)) := by
          rw [h3, hbr]
          simp only [mul_smul_comm, mul_one, smul_add, mul_add]
  set H₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => -(S q p * (a * S p q - D p q)) with hH₁
  set H₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => -((D q r + S q r * b) * S r q) with hH₂
  have hH : ∀ q ∈ upperHalfPlaneSet, (S q r).det • H₁ q = (S p q).det • H₂ q := fun q hq => by
    by_cases hqp : ∃ γ, moebius (ι γ) p = q
    · obtain ⟨γ, rfl⟩ := hqp
      rw [hH₁]
      simp [orbit_right hS hp γ, hS.orbit γ p hp]
    by_cases hqr : ∃ γ, moebius (ι γ) r = q
    · obtain ⟨γ, rfl⟩ := hqr
      rw [hH₂]
      simp [orbit_right hS hr γ, hS.orbit γ r hr]
    push Not at hqp hqr
    have h1 := congrArg (fun x => S q p * x * S r q) (hab q hq (by simpa using ⟨hqp, hqr⟩))
    have h2 : S q p * ((a * S p q - D p q) * S q r) * S r q = (S q r).det • H₁ q := by
      rw [show S q p * ((a * S p q - D p q) * S q r) * S r q =
        S q p * (a * S p q - D p q) * (S q r * S r q) by simp only [mul_assoc],
        mul_swap hS h hfree hq hr, hH₁, mul_smul_comm, mul_one, neg_smul, smul_neg]
    have h3 : S q p * (S p q * (D q r + S q r * b)) * S r q = (S p q).det • H₂ q := by
      rw [show S q p * (S p q * (D q r + S q r * b)) * S r q =
        S q p * S p q * ((D q r + S q r * b) * S r q) by simp only [mul_assoc],
        mul_swap hS h hfree hq hp, hH₂, smul_mul_assoc, one_mul, neg_smul, smul_neg,
        det_comm hS h hfree hp hq]
    rw [← h2, ← h3]
    exact h1
  set H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    if (S p q).det ≠ 0 then (S p q).det⁻¹ • H₁ q else (S q r).det⁻¹ • H₂ q with hHdef
  have hHp : ∀ q, (S p q).det ≠ 0 → H q = (S p q).det⁻¹ • H₁ q := fun q hq => if_pos hq
  have hHr : ∀ q ∈ upperHalfPlaneSet, (S q r).det ≠ 0 → H q = (S q r).det⁻¹ • H₂ q :=
      fun q hq hq' => by
    by_cases hqp : (S p q).det ≠ 0
    · rw [hHp q hqp, inv_smul_eq_iff₀ hqp, smul_comm, ← hH q hq, inv_smul_smul₀ hq']
    · exact if_neg hqp
  refine ⟨H, fun q hq i j => ?_, fun γ q hq => ?_⟩
  · rcases hcov q hq with h0 | h0
    · have hn : ∀ γ, moebius (ι γ) p ≠ q := fun γ he => h0 (by rw [← he, orbit_right hS hp γ, hd0])
      have hn' := forall_moebius_ne_comm hq hn
      have h1 := hS.analyticAt_right h hp hq hn'
      have h2 := hS.analyticAt_left h hq hp hn
      have h3 := hD.analyticAt_right p hp q hq hn'
      refine (analyticAt_smul (M := H₁) ((analyticAt_det h1).inv h0) (fun i j => ?_) i j).congr ?_
      · exact (analyticAt_mul h2 (N := fun q => a * S p q - D p q) (fun i j => (analyticAt_mul
          (M := fun _ => a) (fun _ _ => analyticAt_const) h1 i j).sub (h3 i j)) i j).neg
      · filter_upwards [(analyticAt_det h1).continuousAt.eventually_ne h0] with v hv
        rw [hHp v hv]
        rfl
    · have hn : ∀ γ, moebius (ι γ) r ≠ q := fun γ he => h0 (by rw [← he, hS.orbit γ r hr, hd0])
      have h1 := hS.analyticAt_left h hq hr hn
      have h2 := hD.analyticAt_left q hq r hr hn
      have h3 := hS.analyticAt_right h hr hq (forall_moebius_ne_comm hq hn)
      refine (analyticAt_smul (M := H₂) ((analyticAt_det h1).inv h0) (fun i j => ?_) i j).congr ?_
      · exact (analyticAt_mul (M := fun q => D q r + S q r * b) (fun i j => (h2 i j).add
          (analyticAt_mul h1 (N := fun _ => b) (fun _ _ => analyticAt_const) i j)) h3 i j).neg
      · filter_upwards [(analyticAt_det h1).continuousAt.eventually_ne h0,
          isOpen_upperHalfPlaneSet.mem_nhds hq] with v hv hvU
        rw [hHr v hvU hv]
        rfl
  · have hj := pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hq)
    have hv := eq_neg_of_add_eq_zero_left (hD.mul_star_add γ)
    have hdj : ∀ {d : ℂ}, d ≠ 0 → (automorphyFactor (ι γ) q ^ 2 * d)⁻¹ *
        (automorphyFactor (ι γ) q * automorphyFactor (ι γ) q) = d⁻¹ := fun {d} hd => by
      rw [← sq, mul_inv, mul_right_comm, inv_mul_cancel₀ hj, one_mul]
    rcases hcov q hq with h0 | h0
    · have hn : ∀ γ, moebius (ι γ) q ≠ p := forall_moebius_ne_comm hq fun γ he =>
        h0 (by rw [← he, orbit_right hS hp γ, hd0])
      have hd1 := det_moebius hS hp hq γ
      rw [hHp _ (by rw [hd1]; exact mul_ne_zero hj h0), hHp q h0, hd1, hH₁]
      simp only [hS.left γ q hq p hp, hS.right γ p hp q hq, hD.right γ p hp q hq hn]
      have h1 : (ρ γ).1 * S q p * (S p q * star (v γ)) = -(S p q).det • ((ρ γ).1 * star (v γ)) := by
        rw [show (ρ γ).1 * S q p * (S p q * star (v γ)) = (ρ γ).1 * (S q p * S p q) * star (v γ) by
          simp only [mul_assoc], mul_swap hS h hfree hq hp, mul_smul_comm, mul_one, smul_mul_assoc,
          det_comm hS h hfree hp hq]
      rw [mul_smul_comm, ← smul_sub, smul_mul_smul_comm, ← smul_neg, smul_smul, hdj h0, hv]
      rw [← sub_sub, mul_sub, h1, neg_smul, sub_neg_eq_add, neg_add, smul_add, smul_neg _ (_ • _),
        inv_smul_smul₀ h0, add_comm]
      simp only [mul_sub, sub_mul, mul_assoc, smul_neg, mul_neg, neg_mul, mul_smul_comm,
        smul_mul_assoc, smul_sub]
    · have hn : ∀ γ, moebius (ι γ) r ≠ q := fun γ he => h0 (by rw [← he, hS.orbit γ r hr, hd0])
      have hd1 : (S (moebius (ι γ) q) r).det = automorphyFactor (ι γ) q ^ 2 * (S q r).det := by
        rw [det_comm hS h hfree hr (moebius_mem _ hq), det_moebius hS hr hq,
          det_comm hS h hfree hr hq]
      rw [hHr _ (moebius_mem _ hq) (by rw [hd1]; exact mul_ne_zero hj h0), hHr q hq h0, hd1, hH₂]
      simp only [hS.left γ q hq r hr, hS.right γ r hr q hq, hD.left γ q hq r hr hn]
      have h1 : v γ * S q r * (S r q * star (ρ γ).1) = -(S q r).det • (v γ * star (ρ γ).1) := by
        rw [show v γ * S q r * (S r q * star (ρ γ).1) = v γ * (S q r * S r q) * star (ρ γ).1 by
          simp only [mul_assoc], mul_swap hS h hfree hq hr, mul_smul_comm, mul_one, smul_mul_assoc]
      rw [smul_mul_assoc, ← smul_add, smul_mul_smul_comm, ← smul_neg, smul_smul, hdj h0, add_assoc,
        add_mul, h1, neg_smul, neg_add, neg_neg, smul_add, inv_smul_smul₀ h0]
      simp only [mul_add, add_mul, mul_assoc, smul_neg, mul_neg, neg_mul, mul_smul_comm,
        smul_mul_assoc, smul_add]

end FurtherTheory.Faithful.Szego
