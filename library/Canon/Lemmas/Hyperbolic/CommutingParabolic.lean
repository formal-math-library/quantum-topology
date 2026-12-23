/-
Parabolic elements of a discrete torsion free subgroup of `PSL(2, ℂ)` normalised by an element.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Hyperbolic.PleatingLocus
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.Rigidity.Parabolic

/-!
# Elements whose conjugacy class is periodic are parabolic

Let `Γ` be a group of isometries of hyperbolic 3-space acting freely and properly discontinuously.
An element of `PSL(2, ℂ)` in `Γ` that commutes with an independent one is parabolic.
If `r` is an injective homomorphism into `Γ` and `A ∈ Γ`, no non-zero power of which is in the
image of `r`, satisfies `r (ψ x) = A r x A⁻¹`, the elements whose class some power of `ψ` carries
to itself or to the inverse class have parabolic images.

* `Hyperbolic.isParabolic_of_commute`, `Hyperbolic.isParabolic_of_periodic_class`.
-/

open Matrix Metric
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

/-- A matrix of trace `2` or `-2` other than `1` and `-1` is parabolic. -/
theorem isParabolic_toGL_of_trace {M : SL(2, ℂ)} (h1 : M ≠ 1) (h2 : M ≠ -1)
    (htr : M 0 0 + M 1 1 = 2 ∨ M 0 0 + M 1 1 = -2) :
    (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hM : ∀ i j, M i j = if i = j then s else 0 := fun i j => by
      show ((Matrix.SpecialLinearGroup.toGL M : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j = _
      rw [← hs, scalar_apply, diagonal_apply]
    have hs' : s = 1 ∨ s = -1 := by
      rcases htr with h | h <;> rw [hM, hM, if_pos rfl, if_pos rfl] at h
      · exact Or.inl (by linear_combination h / 2)
      · exact Or.inr (by linear_combination h / 2)
    rcases hs' with rfl | rfl
    · exact h1 (by ext i j; rw [hM]; simp [one_apply])
    · refine h2 (by ext i j; rw [hM]; simp [one_apply]; split_ifs <;> simp)
  · rw [discr_fin_two, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, M.det_coe, trace_fin_two]
    rcases htr with h | h <;> rw [h] <;> norm_num

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- In a group acting freely and properly discontinuously, an element of `PSL(2, ℂ)` that
commutes with an independent one is parabolic: every matrix of it is. -/
theorem isParabolic_of_commute
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : pslIsometry a ∈ Γ)
    (hb : pslIsometry b ∈ Γ) (hab : Commute a b)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0)
    {M : SL(2, ℂ)} (hM : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a) :
    (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  subst hM
  have hinj := pslIsometry_injective_of_moebius
  obtain ⟨A, hA, htr⟩ := exists_moebius_trace_eq_two_of_commute hfree hpd ha hb
    (by rw [← map_mul, hab.eq, map_mul]) fun m n h =>
      hind m n (hinj (by rw [map_mul, map_zpow, map_zpow, h, map_one]))
  have hne : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ≠ 1 := fun h1 => by
    have h2 := (hind 1 0 (by rw [zpow_one, zpow_zero, mul_one, h1])).1
    exact one_ne_zero h2
  have hMA : M = A ∨ M = -A := by
    have h : moebius M = moebius A := hA
    have h1 : (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M := hinj h.symm
    exact (Pleated.coe_eq_coe_iff A M).1 h1
  refine isParabolic_toGL_of_trace (fun h => hne (by rw [h]; rfl))
    (fun h => hne ((Pleated.coe_eq_coe_iff 1 M).2 (Or.inr h)).symm) ?_
  rcases hMA with rfl | rfl
  · exact Or.inl htr
  · refine Or.inr ?_
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    linear_combination -htr

/-- Let the injective homomorphism `r` have values in a group `Γ` of orientation preserving
isometries acting freely and properly discontinuously, and let `A ∈ Γ` satisfy
`r (ψ x) = A r x A⁻¹` and have no non-zero power in the image of `r`. If a positive iterate of
`ψ` carries `g ≠ 1` to a conjugate of `g` or of its inverse, then `r g` is parabolic. -/
theorem isParabolic_of_periodic_class (hΓ : Γ ≤ orientationPreserving)
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {G : Type*} [Group G] {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : ∀ x, pslIsometry (r x) ∈ Γ) (hinj : Function.Injective r)
    {A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hA : pslIsometry A ∈ Γ) {ψ : G → G}
    (hψ : ∀ x, r (ψ x) = A * r x * A⁻¹)
    (hAr : ∀ (m : ℤ) (x : G), A ^ m = r x → m = 0 ∧ x = 1)
    {g h : G} (hg : g ≠ 1) {k : ℕ} (hk : 0 < k)
    (hper : ψ^[k] g = h * g * h⁻¹ ∨ ψ^[k] g = h * g⁻¹ * h⁻¹)
    {M : SL(2, ℂ)} (hM : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) :
    (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  have hpow : ∀ (j : ℕ) (x : G), r (ψ^[j] x) = A ^ j * r x * (A ^ j)⁻¹ := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hψ, ih, pow_succ']; group
  set T := (r h)⁻¹ * A ^ k with hT
  have hTmem : pslIsometry T ∈ Γ := by
    rw [hT, map_mul, map_inv, map_pow]
    exact Γ.mul_mem (Γ.inv_mem (hr h)) (Γ.pow_mem hA k)
  have hconj : T * r g * T⁻¹ = r g ∨ T * r g * T⁻¹ = (r g)⁻¹ := by
    have h1 : T * r g * T⁻¹ = (r h)⁻¹ * r (ψ^[k] g) * r h := by
      rw [hpow, hT]; group
    rcases hper with e | e <;> rw [e, map_mul, map_mul, map_inv] at h1
    · exact Or.inl (by rw [h1]; group)
    · refine Or.inr ?_
      rw [h1, map_inv]; group
  have hcomm : Commute (r g) (T * T) := by
    have h2 : T * T * r g * (T * T)⁻¹ = r g := by
      rcases hconj with e | e
      · calc T * T * r g * (T * T)⁻¹ = T * (T * r g * T⁻¹) * T⁻¹ := by group
          _ = r g := by rw [e, e]
      · calc T * T * r g * (T * T)⁻¹ = T * (T * r g * T⁻¹) * T⁻¹ := by group
          _ = T * (r g)⁻¹ * T⁻¹ := by rw [e]
          _ = (T * r g * T⁻¹)⁻¹ := by group
          _ = r g := by rw [e, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  -- the powers of `T * T` lie over non-zero powers of `A`
  obtain ⟨y, hTT⟩ : ∃ y, T * T = r y * A ^ (2 * k) :=
    ⟨h⁻¹ * ψ^[k] h⁻¹, by rw [map_mul, hpow, map_inv, hT, two_mul, pow_add]; group⟩
  have hnat : ∀ n : ℕ, ∃ x : G, (T * T) ^ n = r x * A ^ (2 * k * n) := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      refine ⟨x * ψ^[2 * k * n] y, ?_⟩
      rw [pow_succ, hx, hTT, map_mul, hpow, show 2 * k * (n + 1) = 2 * k * n + 2 * k by ring,
        pow_add]
      group
  have hg' : ∀ m : ℤ, r g ^ m = 1 → m = 0 := by
    intro m hm
    by_contra hm0
    have hfin : IsOfFinOrder (pslIsometry (r g)) :=
      isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm0, by rw [← map_zpow, hm, map_one]⟩
    have h1 := eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ hfree (hr g) hfin
    exact hg (hinj ((pslIsometry_injective_of_moebius (h1.trans (map_one pslIsometry).symm)).trans
      (map_one r).symm))
  have hind : ∀ m n : ℤ, r g ^ m * (T * T) ^ n = 1 → m = 0 ∧ n = 0 := by
    have key : ∀ (m : ℤ) (n : ℕ), r g ^ m * (T * T) ^ n = 1 → m = 0 ∧ n = 0 := by
      intro m n hmn
      have hn0 : n = 0 := by
        obtain ⟨x, hx⟩ := hnat n
        rw [hx, ← mul_assoc, ← map_zpow, ← map_mul, mul_eq_one_iff_inv_eq, ← map_inv] at hmn
        have hn := (hAr (2 * k * n : ℕ) _ ((zpow_natCast A _).trans hmn.symm)).1
        have : 2 * k * n = 0 := by exact_mod_cast hn
        rcases Nat.mul_eq_zero.1 this with h0 | h0
        · omega
        · exact h0
      subst hn0
      exact ⟨hg' m (by simpa using hmn), rfl⟩
    intro m n hmn
    obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast] at hmn
      have := key m j hmn
      exact ⟨this.1, by simp [this.2]⟩
    · rw [zpow_neg, zpow_natCast] at hmn
      have h5 : r g ^ (-m) * (T * T) ^ j = 1 := by
        rw [zpow_neg]
        exact inv_mul_eq_one.2 (mul_inv_eq_one.1 hmn)
      have := key (-m) j h5
      exact ⟨by simpa using this.1, by simp [this.2]⟩
  exact isParabolic_of_commute hfree hpd (hr g)
    (by rw [map_mul]; exact Γ.mul_mem hTmem hTmem) hcomm hind hM

end Hyperbolic

end
