import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Closed
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Smooth

/-!
# Free torus quotients are smooth projective varieties

The quotient of a smooth algebraic set by a torus that acts freely is, when it is compact, a smooth
projective variety: the lines through the images of the points under some monomials are the orbits,
and they form a smooth Zariski closed cone.  Semi-invariant polynomials on the set are given by
polynomials on the cone.

## Main statements

* `FurtherNotions.WeightFiltration.exists_eval_quotCone`: semi-invariant polynomials.
* `FurtherNotions.WeightFiltration.exists_projectiveQuotient`: the quotient.
-/

open MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

variable {ι J : Type*} [Fintype J] [DecidableEq J] {ψ : ι → J → ℤ}

/-- Polynomials that the torus multiplies by one character are given by homogeneous polynomials on
the cone, up to a common factor that is not zero in a chart. -/
theorem exists_eval_quotCone {N : ℕ} (hN : ∀ i j, ψ i j ≤ N) (hN0 : N ≠ 0) {Y : Set (ι → ℂ)}
    {κ : Type*} [Finite κ] {F : κ → MvPolynomial ι ℂ} {χ : (J → ℂˣ) → ℂˣ}
    (hF : ∀ k t, ∀ y ∈ Y, eval (torusAct ψ t y) (F k) = χ t * eval y (F k)) (a : Frame ψ) :
    ∃ (G : κ → MvPolynomial (QuotIndex ψ) ℂ) (d : ℕ), (∀ k, (G k).IsHomogeneous d) ∧
      ∀ y ∈ Y, ∀ (c : ℂ) (w : QuotIndex ψ → ℂ), w = c • quotMap ψ N y →
        ∃ m : ℂ, (w (a, none) ≠ 0 → m ≠ 0) ∧ ∀ k, eval w (G k) = m * eval y (F k) := by
  have := Fintype.ofFinite κ
  choose P n hn hP using exists_eval_div (ι := ι) (a, none) (fun i => ((a, some i) : QuotIndex ψ))
  have hk : ∀ k, ∑ l, n (F l) - n (F k) + 1 + n (F k) = ∑ l, n (F l) + 1 := fun k => by
    have := Finset.single_le_sum (f := fun l => n (F l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  refine ⟨fun k => X (a, none) ^ (∑ l, n (F l) - n (F k) + 1) * P (F k), ∑ l, n (F l) + 1,
    fun k => hk k ▸ (isHomogeneous_X_pow _ _).mul (hn (F k)), fun y hy c w h => ?_⟩
  obtain hw | hw := eq_or_ne (w (a, none)) 0
  · exact ⟨0, fun h => absurd hw h, fun k => by simp [hw]⟩
  · obtain ⟨t, ht, -, -⟩ := exists_torusAct_eq_div hN hN0 a h hw
    refine ⟨w (a, none) ^ (∑ l, n (F l) + 1) * χ t, fun _ =>
      mul_ne_zero (pow_ne_zero _ hw) (χ t).ne_zero, fun k => ?_⟩
    rw [map_mul, map_pow, eval_X, hP _ w hw, ht, hF k t y hy, ← mul_assoc, ← pow_add, hk, mul_assoc]

/-- Renumbering the coordinates does not change whether a set is Zariski closed. -/
theorem IsZariskiClosed.preimage_comp {κ κ' : Type*} {A : Set (κ → ℂ)} (hA : IsZariskiClosed A)
    (e : κ → κ') : IsZariskiClosed {w : κ' → ℂ | w ∘ e ∈ A} := by
  obtain ⟨P, hP⟩ := hA
  refine ⟨rename e '' P, fun w => ?_⟩
  rw [Set.forall_mem_image]
  simp only [eval_rename]
  exact hP _

/-- **The quotient of a smooth algebraic set by a free torus action is a smooth projective variety**
when it is compact.  There is a map `q` such that the lines through the points `q y` are the orbits,
the union of these lines is Zariski closed, and near each of its points but the origin there is a
map `z` back to the set, such that transverse coordinates are carried to transverse functions.
Polynomials that the torus multiplies by one character are given by homogeneous polynomials on the
lines, up to a common factor that is not zero near a given orbit. -/
theorem exists_projectiveQuotient [Fintype ι] {Y : Set (ι → ℂ)}
    (hT : ∀ t, ∀ y ∈ Y, torusAct ψ t y ∈ Y)
    (h0 : ∀ y ∈ Y, ∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) {P : Set (MvPolynomial ι ℂ)}
    (hP : ∀ y : ι → ℂ, (∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) →
      (y ∈ Y ↔ ∀ p ∈ P, eval y p = 0)) (hY : ∀ y ∈ Y, IsSubmanifoldAt Y y)
    {K : Set (ι → ℂ)} (hK : IsCompact K) (hKY : K ⊆ Y) (hYK : ∀ y ∈ Y, ∃ t, torusAct ψ t y ∈ K) :
    ∃ (n : ℕ) (q : (ι → ℂ) → Fin n → ℂ) (C : Set (Fin n → ℂ)),
      C = {w | ∃ c : ℂˣ, ∃ y ∈ Y, w = (c : ℂ) • q y} ∧ (∀ y ∈ Y, q y ≠ 0) ∧
      IsZariskiClosed (C ∪ {0}) ∧
      (∀ w ∈ C, ∃ z : (Fin n → ℂ) → ι → ℂ, ContDiffAt ℂ 1 z w ∧
        (∀ᶠ v in 𝓝 w, v ∈ C → z v ∈ Y ∧ ∃ c : ℂˣ, v = (c : ℂ) • q (z v)) ∧
        ∀ {κ : Type} (p : κ → ι), IsTransverseAt Y (fun k y => y (p k)) (z w) →
          IsTransverseAt C (fun k v => z v (p k)) w) ∧
      (∀ y ∈ Y, ∀ y' ∈ Y, ∀ c : ℂ, q y' = c • q y → ∃ t, y' = torusAct ψ t y) ∧
      ∀ {κ : Type} [Finite κ] {F : κ → MvPolynomial ι ℂ} {χ : (J → ℂˣ) → ℂˣ},
        (∀ k t, ∀ y ∈ Y, eval (torusAct ψ t y) (F k) = χ t * eval y (F k)) →
        ∀ y₀ ∈ Y, ∃ (G : κ → MvPolynomial (Fin n) ℂ) (d : ℕ), (∀ k, (G k).IsHomogeneous d) ∧
          ∀ y ∈ Y, ∀ c : ℂˣ, ∃ m : ℂ, (y = y₀ → m ≠ 0) ∧
            ∀ k, eval ((c : ℂ) • q y) (G k) = m * eval y (F k) := by
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ i j, ψ i j ≤ N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × J => (ψ p.1 p.2).toNat).bddAbove
    refine ⟨M + 1, M.succ_ne_zero, fun i j => ?_⟩
    have := hM ⟨(i, j), rfl⟩
    simp only at this
    omega
  have := Fintype.ofFinite (QuotIndex ψ)
  let e := Fintype.equivFin (QuotIndex ψ)
  obtain ⟨E, hE⟩ : ∃ E : (Fin (Fintype.card (QuotIndex ψ)) → ℂ) ≃L[ℂ] (QuotIndex ψ → ℂ),
      ∀ w, E w = w ∘ e := ⟨(LinearEquiv.funCongrLeft ℂ ℂ e).toContinuousLinearEquiv, fun _ => rfl⟩
  have hEe : ∀ w : QuotIndex ψ → ℂ, E (w ∘ e.symm) = w := fun w => by
    rw [hE, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  have hC : ∀ w, E w ∈ quotCone ψ N Y ↔ ∃ c : ℂˣ, ∃ y ∈ Y, w = (c : ℂ) • quotMap ψ N y ∘ e.symm :=
    fun w => exists_congr fun c => exists_congr fun y => and_congr_right fun _ => by
      rw [← E.injective.eq_iff, map_smul, hEe]
  have hq : ∀ y ∈ Y, ∃ a : Frame ψ, quotMap ψ N y (a, none) ≠ 0 := fun y hy =>
    exists_ne_zero_of_mem_quotCone h0 ⟨1, y, hy, (one_smul ℂ _).symm⟩
  refine ⟨_, fun y => quotMap ψ N y ∘ e.symm, E ⁻¹' quotCone ψ N Y, Set.ext hC, fun y hy h => ?_,
    ?_, fun w hw => ?_, fun y hy y' hy' c h => ?_, fun {κ} _ F χ hF y₀ hy₀ => ?_⟩
  · obtain ⟨a, ha⟩ := hq y hy
    exact ha (by rw [← hEe (quotMap ψ N y), show quotMap ψ N y ∘ e.symm = 0 from h, map_zero,
      Pi.zero_apply])
  · convert! (isZariskiClosed_insert_quotCone hN hN0 hT h0 hP hK hKY hYK).preimage_comp e using 1
    ext w
    rw [Set.mem_ofPred_eq, ← hE]
    exact or_congr Iff.rfl (map_eq_zero_iff E E.injective).symm
  · obtain ⟨z, hz, hzY, hzt⟩ := exists_section_quotCone hN hN0 hT h0 hY hw
    refine ⟨fun v => z (E v), hz.comp w E.contDiff.contDiffAt, ?_, fun p hp =>
      IsTransverseAt.preimage (P := E.toContinuousLinearMap) (hzt p hp) E.surjective fun k =>
        (contDiffAt_pi.1 hz (p k)).differentiableAt one_ne_zero⟩
    filter_upwards [E.continuous.continuousAt.eventually hzY] with v hv hvC
    obtain ⟨h1, c, hc⟩ := hv hvC
    exact ⟨h1, c, E.injective (by rw [map_smul, hEe, ← hc])⟩
  · have h' : quotMap ψ N y' = c • quotMap ψ N y := by
      rw [← hEe (quotMap ψ N y'), show quotMap ψ N y' ∘ e.symm = c • quotMap ψ N y ∘ e.symm from h,
        map_smul, hEe]
    obtain ⟨a, ha⟩ := hq y' hy'
    obtain ⟨s, hs, -, -⟩ := exists_torusAct_eq_div hN hN0 a h' ha
    obtain ⟨t, ht, -, -⟩ := exists_torusAct_eq_div hN hN0 a (one_smul ℂ _).symm ha
    refine ⟨t⁻¹ * s, ?_⟩
    rw [torusAct_mul, ← hs, ht, ← torusAct_mul, inv_mul_cancel]
    exact funext fun i => by simp [torusAct]
  · obtain ⟨a, ha⟩ := hq y₀ hy₀
    obtain ⟨G, d, hd, hG⟩ := exists_eval_quotCone hN hN0 hF a
    refine ⟨fun k => rename e (G k), d, fun k => (hd k).rename_isHomogeneous, fun y hy c => ?_⟩
    obtain ⟨m, hm, hmG⟩ := hG y hy c _ rfl
    refine ⟨m, fun h => hm (mul_ne_zero c.ne_zero (h ▸ ha)), fun k => ?_⟩
    rw [eval_rename, ← hmG k, ← hE, map_smul, hEe]

end FurtherNotions.WeightFiltration
