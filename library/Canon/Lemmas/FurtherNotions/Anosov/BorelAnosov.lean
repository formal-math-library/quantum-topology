/-
Borel–Anosov representations of surface groups and contracted splittings over the geodesic flow.
-/
import Canon.Lemmas.FurtherNotions.Anosov.SurfaceFlow
import Canon.Lemmas.FurtherNotions.FlowSpace.OrbitGaps

/-!
# Borel–Anosov representations and the geodesic flow

A representation of the group of a compact hyperbolic surface has linearly growing gaps between its
singular values exactly when its flat bundle over the unit tangent bundle splits into lines and the
geodesic flow contracts the quotients of the lengths in an earlier and a later line.

## Main results

* `FurtherNotions.Anosov.exists_splitting`: from gaps to a contracted splitting.
* `FurtherNotions.Anosov.exists_splitting_halfTurn`: the half turn reverses it.
* `FurtherNotions.Anosov.isBorelAnosov_of_splitting`: the converse.
-/

open Matrix FockGoncharov Topology GarsideBaxter.Anosov
open scoped MatrixGroups

namespace FurtherNotions.Anosov

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m} {S : Set Γ}

/-- A Borel–Anosov representation makes the singular values separate along the geodesic flow. -/
theorem exists_gappedFlow (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)} (hK : IsCompact K)
    (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ interior K) (h : IsBorelAnosov S ρ) :
    ∃ D : GappedFlow (liftGroup ρ) PSL(2, ℝ) m,
      D.toCodedFlow = (surfaceFlow h₀ hK hcov).bundle ρ := by
  obtain ⟨L, hL, hLM⟩ := exists_le_wordLength ρ₀ hK h.1 h.2.1
  obtain ⟨M, hM⟩ := hLM 1
  exact (surfaceFlow h₀ hK hcov).exists_gappedFlow_of_isBorelAnosov h hL fun x hx t _ γ hγ =>
    hM x (by rwa [map_one, inv_one, one_mul]) t γ hγ

/-- **From gaps to a splitting**, which the half turn of the vectors reverses. -/
theorem exists_splitting_halfTurn (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)}
    (hK : IsCompact K) (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ K) (h : IsBorelAnosov S ρ) :
    ∃ (P : Fin m → PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ)
      (Q : PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ) (c C : ℝ), 0 < c ∧ (∀ i, Continuous (P i)) ∧
      (∀ u i j, P i u * P j u = if i = j then P i u else 0) ∧ (∀ u, ∑ i, P i u = 1) ∧
      (∀ i u, (P i u).trace = 1) ∧ (∀ i u t, P i (u * geodesicFlow t) = P i u) ∧
      (∀ i u, P i.rev (u * halfTurn) = P i u) ∧
      (∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ u,
        P i (ρ₀ γ * u) = A.val * P i u * A⁻¹.val) ∧
      Continuous Q ∧ (∀ u, (Q u).PosDef) ∧
      (∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ u,
        A.valᵀ * Q (ρ₀ γ * u) * A.val = Q u) ∧
      ∀ u t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ, P i u *ᵥ v = v → P j u *ᵥ w = w →
        (v ⬝ᵥ Q (u * geodesicFlow t) *ᵥ v) * (w ⬝ᵥ Q u *ᵥ w) ≤
          C * Real.exp (-c * t) * ((v ⬝ᵥ Q u *ᵥ v) * (w ⬝ᵥ Q (u * geodesicFlow t) *ᵥ w)) := by
  have := locallyCompactSpace_psl
  obtain ⟨K', hK', hcov', hflip, -⟩ := exists_core hK hcov
  obtain ⟨D, hD⟩ := exists_gappedFlow h₀ hK' hcov' h
  obtain ⟨Q, hQc, hQp, hQ⟩ := D.exists_form
  obtain ⟨C, hC⟩ := D.exists_contraction hQc hQp hQ
  have hflow : ∀ t u, D.flow t u = u * geodesicFlow t := fun t u => by rw [hD]; rfl
  simp only [hflow] at hC
  rw [hD] at hQ
  refine ⟨D.line, Q, D.rate, C, D.rate_pos, D.continuous_line, fun u i j => D.line_mul_line i j u,
    D.sum_line, D.trace_line, fun i u t => by rw [← hflow, D.line_flow], fun i u => ?_,
    fun i γ A hA u => (surfaceFlow h₀ hK' hcov').line_hol_of_mk_eq hD i hA u, hQc, hQp,
    fun γ A hA hA' u => hQ ⟨(γ, A), hA, hA'⟩ u, hC⟩
  have h1 : ∀ {p}, p ≤ m → D.split (m - p) (u * halfTurn) = 1 - D.split p u := fun hp =>
    D.split_of_reversing (f := (· * halfTurn))
      (fun t u => by rw [hflow, hflow, mul_assoc, mul_assoc, geodesicFlow_mul_halfTurn, neg_neg])
      (fun γ u hu => by
        rw [hD] at hu ⊢
        show (ρ₀ γ.1.1)⁻¹ * (u * halfTurn) ∈ K'
        rw [← mul_assoc]
        exact hflip _ hu) hp u
  have h4 : (i.rev : ℕ) + 1 = m - i := by rw [Fin.val_rev]; omega
  rw [GappedFlow.line, h4, Fin.val_rev, h1 i.2.le, h1 i.2, sub_sub_sub_cancel_left]
  rfl

/-- **From gaps to a splitting.**  For a Borel–Anosov representation of the group of a compact
hyperbolic surface, the flat bundle over the unit tangent bundle splits into lines that the geodesic
flow preserves, and the flow contracts the quotients of the lengths in an earlier and a later line
exponentially. -/
theorem exists_splitting (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)} (hK : IsCompact K)
    (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ K) (h : IsBorelAnosov S ρ) :
    ∃ (P : Fin m → PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ)
      (Q : PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ) (c C : ℝ), 0 < c ∧ (∀ i, Continuous (P i)) ∧
      (∀ u i j, P i u * P j u = if i = j then P i u else 0) ∧ (∀ u, ∑ i, P i u = 1) ∧
      (∀ i u, (P i u).trace = 1) ∧ (∀ i u t, P i (u * geodesicFlow t) = P i u) ∧
      (∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ u,
        P i (ρ₀ γ * u) = A.val * P i u * A⁻¹.val) ∧
      Continuous Q ∧ (∀ u, (Q u).PosDef) ∧
      (∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ u,
        A.valᵀ * Q (ρ₀ γ * u) * A.val = Q u) ∧
      ∀ u t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ, P i u *ᵥ v = v → P j u *ᵥ w = w →
        (v ⬝ᵥ Q (u * geodesicFlow t) *ᵥ v) * (w ⬝ᵥ Q u *ᵥ w) ≤
          C * Real.exp (-c * t) * ((v ⬝ᵥ Q u *ᵥ v) * (w ⬝ᵥ Q (u * geodesicFlow t) *ᵥ w)) := by
  obtain ⟨P, Q, c, C, hc, h1, h2, h3, h4, h5, -, h6, h7⟩ := exists_splitting_halfTurn h₀ hK hcov h
  exact ⟨P, Q, c, C, hc, h1, h2, h3, h4, h5, h6, h7⟩

/-- **From a splitting to gaps.**  If the flat bundle over the unit tangent bundle of a compact
hyperbolic surface splits into lines that the geodesic flow preserves, and for some metric the flow
contracts the quotients of the lengths in an earlier and a later line exponentially, then the
representation is Borel–Anosov. -/
theorem isBorelAnosov_of_splitting (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)}
    (hK : IsCompact K) (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ K) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) {P : Fin m → PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hPc : ∀ i, Continuous (P i)) (hP : ∀ u i j, P i u * P j u = if i = j then P i u else 0)
    (hsum : ∀ u, ∑ i, P i u = 1) (htr : ∀ i u, (P i u).trace = 1)
    (hflow : ∀ i u t, P i (u * geodesicFlow t) = P i u)
    (hhol : ∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ u,
      P i (ρ₀ γ * u) = A.val * P i u * A⁻¹.val)
    {Q : PSL(2, ℝ) → Matrix (Fin m) (Fin m) ℝ} (hQc : Continuous Q) (hQp : ∀ u, (Q u).PosDef)
    (hQ : ∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ u,
      A.valᵀ * Q (ρ₀ γ * u) * A.val = Q u) {c C : ℝ} (hc : 0 < c)
    (h : ∀ u t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ, P i u *ᵥ v = v → P j u *ᵥ w = w →
      (v ⬝ᵥ Q (u * geodesicFlow t) *ᵥ v) * (w ⬝ᵥ Q u *ᵥ w) ≤
        C * Real.exp (-c * t) * ((v ⬝ᵥ Q u *ᵥ v) * (w ⬝ᵥ Q (u * geodesicFlow t) *ᵥ w))) :
    IsBorelAnosov S ρ := by
  obtain ⟨K', hK', hcov', hflip, hrot⟩ := exists_core hK hcov
  have hN : ∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ u v,
      √((A.val *ᵥ v) ⬝ᵥ Q (ρ₀ γ * u) *ᵥ A.val *ᵥ v) = √(v ⬝ᵥ Q u *ᵥ v) := fun γ A hA hA' u v => by
    rw [← hQ γ A hA hA' u, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  have hcon : ∀ u t, 0 ≤ t → ∀ i j : Fin m, (i : ℕ) + 1 = j → ∀ v w : Fin m → ℝ, P i u *ᵥ v = v →
      P j u *ᵥ w = w → √(v ⬝ᵥ Q (u * geodesicFlow t) *ᵥ v) * √(w ⬝ᵥ Q u *ᵥ w) ≤
        √(max C 0) * Real.exp (-(c / 2) * t) *
          (√(v ⬝ᵥ Q u *ᵥ v) * √(w ⬝ᵥ Q (u * geodesicFlow t) *ᵥ w)) := by
    intro u t ht i j hij v w hv hw
    have hq : ∀ u (v : Fin m → ℝ), 0 ≤ v ⬝ᵥ Q u *ᵥ v := fun u v => by
      simpa using (hQp u).posSemidef.dotProduct_mulVec_nonneg v
    have h1 : Real.exp (-c * t) = Real.exp (-(c / 2) * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← Real.sqrt_mul (hq _ _), ← Real.sqrt_mul (hq _ _), ← Real.sqrt_sq (Real.exp_pos _).le,
      ← h1, ← Real.sqrt_mul (le_max_right _ _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((h u t ht i j (Fin.lt_def.2 (by omega)) v w hv hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        (mul_nonneg (hq _ _) (hq _ _))))
  obtain ⟨a, ha, hspeed⟩ := (surfaceFlow h₀ hK' hcov').exists_wordLength_le hgen
  obtain ⟨C', hC'⟩ := (surfaceFlow h₀ hK' hcov').exists_ratio_le hPc hP hsum htr
    (fun i t u => hflow i u t) hhol (N := fun u v => √(v ⬝ᵥ Q u *ᵥ v)) (continuous_sqrt_form hQc)
    (fun u v => sqrt_form_pos (hQp u)) (fun u r v => sqrt_form_smul _ _ _) hN (half_pos hc).le hcon
  refine FlowSpace.isBorelAnosov_of_ratio_le hS hgen ha hspeed (Set.finite_singleton 1)
    (fun γ => ⟨1, rfl, 1, rfl, ?_⟩) (half_pos hc) hC'
  rw [one_mul, mul_one]
  exact exists_flow_mem hflip hrot (ρ₀ γ)

end FurtherNotions.Anosov
