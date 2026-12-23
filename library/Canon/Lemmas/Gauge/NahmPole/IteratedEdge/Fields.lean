/-
Iterated-edge operators in the fields of the blow-up.
-/
import Canon.Gauge.NahmPole.Knot.IteratedEdge

/-!
# Iterated-edge operators and the fields of the blow-up

In the coordinates `(x⁰, R, ω)` of the blow-up along the axis, with `s` the normal coordinate of
`ω`, the iterated-edge vector fields are spanned by `s R ∂₀`, `s R ∂_R` and `s ∂_ω`.

## Main definitions

* `KapustinWitten.IsFieldCombination φ L`: the operator is a combination of these fields and of a
  term of order zero, with coefficients smooth up to the faces and an invertible symbol.

## Main results

* `KapustinWitten.isEllipticIteratedEdgeOn_iff_fields`: the elliptic iterated-edge operators whose
  term of order zero is smooth up to the faces are these combinations.
-/

noncomputable section

namespace KapustinWitten

open Set Filter
open scoped Topology Manifold ContDiff

set_option maxSynthPendingDepth 3

/-- The normal coordinate of a point of the blow-up is `R s`. -/
theorem knotBlowDown_three (p : ℝ × ℝ × (Fin 3 → ℝ)) :
    knotBlowDown p 3 = p.2.1 * p.2.2 2 :=
  rfl

section Frame

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Coord → F}
  {p : ℝ × ℝ × (Fin 3 → ℝ)}

/-- The differential of the blow-down map. -/
theorem hasFDerivAt_knotBlowDown (p : ℝ × ℝ × (Fin 3 → ℝ)) :
    ∃ D : (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] Coord, HasFDerivAt knotBlowDown D p ∧
      ∀ q, D q = ![q.1, q.2.1 * p.2.2 0 + p.2.1 * q.2.2 0, q.2.1 * p.2.2 1 + p.2.1 * q.2.2 1,
        q.2.1 * p.2.2 2 + p.2.1 * q.2.2 2] := by
  let t : (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ := .fst ℝ ℝ (ℝ × (Fin 3 → ℝ))
  let r : (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp (.snd ℝ ℝ (ℝ × (Fin 3 → ℝ)))
  let o : Fin 3 → (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun a =>
    (ContinuousLinearMap.proj a).comp
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp (.snd ℝ ℝ (ℝ × (Fin 3 → ℝ))))
  have h : ∀ a, HasFDerivAt (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.1 * q.2.2 a)
      (p.2.1 • o a + p.2.2 a • r) p := fun a => r.hasFDerivAt.mul (o a).hasFDerivAt
  refine ⟨ContinuousLinearMap.pi ![t, p.2.1 • o 0 + p.2.2 0 • r, p.2.1 • o 1 + p.2.2 1 • r,
    p.2.1 • o 2 + p.2.2 2 • r], hasFDerivAt_pi.2 fun μ => ?_, fun q => ?_⟩
  · fin_cases μ
    exacts [t.hasFDerivAt, h 0, h 1, h 2]
  · ext μ
    fin_cases μ <;> simp [t, r, o] <;> ring

/-- The derivative along a vector of coordinates is the sum of the partial derivatives. -/
theorem fderiv_eq_sum (z v : Coord) :
    fderiv ℝ u z v = ∑ μ, v μ • fderiv ℝ u z (Pi.single μ 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp [map_smul]

/-- The field `s R ∂_R` of the blow-up is `∑ ω_a y ∂_a`. -/
theorem fderiv_comp_radial (hu : DifferentiableAt ℝ u (knotBlowDown p)) :
    (p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0) =
      ∑ a : Fin 3, p.2.2 a •
        (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1)) := by
  obtain ⟨D, hD, hDq⟩ := hasFDerivAt_knotBlowDown p
  rw [(hu.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum, hDq,
    knotBlowDown_three]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, smul_smul]
  ring_nf

/-- The field `s R ∂₀` is `y ∂₀`. -/
theorem fderiv_comp_axial (hu : DifferentiableAt ℝ u (knotBlowDown p)) :
    (p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (1, 0, 0) =
      knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single 0 1) := by
  obtain ⟨D, hD, hDq⟩ := hasFDerivAt_knotBlowDown p
  rw [(hu.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum, hDq,
    knotBlowDown_three]
  simp [Fin.sum_univ_four, mul_comm p.2.1]

/-- The field `s ∂_ω` in a direction `v` is `∑ v_a y ∂_a`. -/
theorem fderiv_comp_angular (hu : DifferentiableAt ℝ u (knotBlowDown p)) (v : Fin 3 → ℝ) :
    p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p (0, 0, v) =
      ∑ a : Fin 3, v a • (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1)) := by
  obtain ⟨D, hD, hDq⟩ := hasFDerivAt_knotBlowDown p
  rw [(hu.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum, hDq,
    knotBlowDown_three]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, smul_smul]
  ring_nf

/-- So `y ∂_a` is the radial field with coefficient `ω_a` plus the angular one along the tangent
part `e_a - ω_a ω` of the direction `e_a`. -/
theorem fderiv_coord_eq (hu : DifferentiableAt ℝ u (knotBlowDown p)) (hθ : ∑ a, p.2.2 a ^ 2 = 1)
    (a : Fin 3) :
    knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1) =
        p.2.2 a • ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0)) +
          p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p (0, 0, Pi.single a 1 - p.2.2 a • p.2.2) ∧
      ∑ b, p.2.2 b * (Pi.single a 1 - p.2.2 a • p.2.2 : Fin 3 → ℝ) b = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fderiv_comp_radial hu, fderiv_comp_angular hu, Finset.smul_sum, ← Finset.sum_add_distrib,
      Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · simp [smul_smul, ← add_smul]
      ring_nf
    · simp [hb, smul_smul, mul_assoc]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_congr rfl (fun b _ => by ring : ∀ b ∈ Finset.univ,
      p.2.2 b * (p.2.2 a * p.2.2 b) = p.2.2 a * p.2.2 b ^ 2), ← Finset.mul_sum, hθ]
    simp

end Frame

section Fields

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {L : (Coord → V) → Coord → F}

/-- On the blow-up of the chart along its axis the operator is a combination of `s R ∂₀`, `s R ∂_R`,
`s` times the fields of the hemisphere, which are spanned by the tangent parts of the `e_a`, and a
term of order zero, with coefficients smooth up to the faces and with a symbol that is invertible at
the non-zero `(τ, ρ, η)`, `η` tangent to the hemisphere. -/
def IsFieldCombination (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (L : (Coord → V) → Coord → F) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧
  ∃ (c₀ c₁ : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F)
    (d : Fin 3 → ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F) (b : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F),
    ContDiffOn ℝ ∞ c₀ (knotBlowUp φ) ∧ ContDiffOn ℝ ∞ c₁ (knotBlowUp φ) ∧
    (∀ a, ContDiffOn ℝ ∞ (d a) (knotBlowUp φ)) ∧ ContDiffOn ℝ ∞ b (knotBlowUp φ) ∧
    (∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
      DifferentiableAt ℝ u (knotBlowDown p) →
        L u (knotBlowDown p) =
          c₀ p ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (1, 0, 0)) +
            c₁ p ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0)) +
            ∑ a, d a p (p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p
              (0, 0, Pi.single a 1 - p.2.2 a • p.2.2)) +
            b p (u (knotBlowDown p))) ∧
    ∀ p ∈ knotBlowUp φ, ∀ (τ ρ : ℝ) (η : Fin 3 → ℝ), ∑ a, η a * p.2.2 a = 0 →
      (τ, ρ, η) ≠ 0 →
        Function.Bijective fun v => τ • c₀ p v + ρ • c₁ p v + ∑ a, η a • d a p v

/-- **In the fields of the blow-up.**  The operators of this kind whose term of order zero is smooth
up to the faces are the combinations of these fields. -/
theorem isEllipticIteratedEdgeOn_iff_fields :
    (IsEllipticIteratedEdgeOn φ L ∧ ∃ b : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F,
        ContDiffOn ℝ ∞ b (knotBlowUp φ) ∧ ∀ v, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
          L (fun _ => v) (knotBlowDown p) = b p v) ↔ IsFieldCombination φ L := by
  have hω : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin 3 → ℝ) => p.2.2 a := fun a => by fun_prop
  constructor
  · rintro ⟨⟨hφ, a, b, ha, -, -, heq, hbij⟩, b₀, hb₀, hL⟩
    refine ⟨hφ, a 0, fun p => ∑ c : Fin 3, p.2.2 c • a c.succ p, fun c => a c.succ, b₀, ha 0,
      ContDiffOn.sum fun c _ => (hω c).contDiffOn.smul (ha _), fun c => ha _, hb₀,
      fun u p hp hy hu => ?_, fun p hp τ ρ η hη h0 => ?_⟩
    · have e : b p (u (knotBlowDown p)) = b₀ p (u (knotBlowDown p)) := by
        rw [← hL _ p hp hy, heq _ p hp hy (differentiableAt_const _)]
        simp
      rw [heq u p hp hy hu, e, Fin.sum_univ_succ, fderiv_comp_axial hu]
      simp only [fun c => (fderiv_coord_eq hu hp.2.1 c).1, map_add, map_smul, Fin.sum_univ_three,
        add_apply, smul_apply]
      module
    · convert hbij p hp (Fin.cons τ fun c => ρ * p.2.2 c + η c) (fun h => h0 ?_) using 2 with v
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_apply, smul_apply]
        simp
        module
      · have h1 : ∀ c, ρ * p.2.2 c + η c = 0 := fun c => congrFun h c.succ
        have hρ : ρ = 0 := by
          have h2 := hp.2.1
          rw [Fin.sum_univ_three] at hη h2
          linear_combination p.2.2 0 * h1 0 + p.2.2 1 * h1 1 + p.2.2 2 * h1 2 - hη - ρ * h2
        subst hρ
        exact Prod.ext (congrFun h 0) (Prod.ext rfl (funext fun c => by simpa using h1 c))
  · rintro ⟨hφ, c₀, c₁, d, b, hc₀, hc₁, hd, hb, heq, hbij⟩
    have hfun : ∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
        DifferentiableAt ℝ u (knotBlowDown p) → L u (knotBlowDown p) =
          c₀ p (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single 0 1)) +
            ∑ a : Fin 3, (p.2.2 a • c₁ p + d a p - p.2.2 a • ∑ e, p.2.2 e • d e p)
              (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1)) +
            b p (u (knotBlowDown p)) := fun u p hp hy hu => by
      have h1 : ∀ a : Fin 3, p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p
          (0, 0, Pi.single a 1 - p.2.2 a • p.2.2) =
            knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1) -
              p.2.2 a • ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0)) := fun a =>
        eq_sub_of_add_eq' (fderiv_coord_eq hu hp.2.1 a).1.symm
      rw [heq u p hp hy hu, fderiv_comp_axial hu]
      simp only [h1, fderiv_comp_radial hu, Fin.sum_univ_three, map_add, map_sub, map_smul,
        add_apply, sub_apply, smul_apply]
      module
    refine ⟨⟨hφ, Fin.cons c₀ fun a p =>
        p.2.2 a • c₁ p + d a p - p.2.2 a • ∑ e, p.2.2 e • d e p, b, fun μ => ?_, hb.continuousOn,
      hb.mono inter_subset_left, fun u p hp hy hu => ?_, fun p hp ξ hξ => ?_⟩, b, hb,
      fun v p hp hy => ?_⟩
    · cases μ using Fin.cases with
      | zero => exact hc₀
      | succ a => exact (((hω a).contDiffOn.smul hc₁).add (hd a)).sub ((hω a).contDiffOn.smul
          (ContDiffOn.sum fun e _ => (hω e).contDiffOn.smul (hd e)))
    · rw [hfun u p hp hy hu, Fin.sum_univ_succ]
      rfl
    · set ρ := ∑ a : Fin 3, ξ a.succ * p.2.2 a with hρ
      convert hbij p hp (ξ 0) ρ (fun a => ξ a.succ - ρ * p.2.2 a) ?_ (fun h => hξ ?_) using 2 with v
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp [hρ, Fin.sum_univ_three]
        module
      · have h2 := hp.2.1
        simp only [Fin.sum_univ_three] at hρ h2 ⊢
        linear_combination -ρ * h2 - hρ
      · have h1 := congrArg (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.1) h
        have h2 := congrArg (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.2) h
        simp only [Prod.snd_zero, Prod.fst_zero] at h1 h2
        ext μ
        cases μ using Fin.cases with
        | zero => exact congrArg Prod.fst h
        | succ a => simpa [h1] using congrFun h2 a
    · rw [hfun _ p hp hy (differentiableAt_const _)]
      simp

end Fields

end KapustinWitten

end
