import Canon.Lemmas.FurtherTheorems.TriplyGraded.DifferenceReduction
import Canon.Lemmas.Soergel.ExtensionWords

/-!
# Rouquier complexes as polynomials in the mean of the variables

The polynomials in `x_1, …, x_n` are the polynomials in their mean with coefficients in the
polynomials in the differences `x_q - x_{q+1}`.  In the same way the model of the Rouquier complex
of a braid word over all the variables consists of the polynomials in one variable with coefficients
in its model over the differences.

## Main definitions

* `FurtherTheorems.TriplyGraded.IsExpansion`: a map of complexes of bimodules over the two rings that
  is such an expansion.

## Main results

* `FurtherTheorems.TriplyGraded.exists_isExpansion_rouquierModel`: the expansion of the model of a
  Rouquier complex.
* `FurtherTheorems.TriplyGraded.sum_theta_rouquierModel`: the sum of the variables acts on both sides
  of the model in the same way.
-/

open MvPolynomial Soergel Soergel.BimoduleComplex

noncomputable section

namespace FurtherTheorems.TriplyGraded

variable (k : Type) [Field k] {n : ℕ}

/-- Half of a Cartan number in terms of the pairings of the variables with the coroot. -/
theorem halfCartan_eq_eps_sub [CharZero k] (i q : Fin (n - 1)) :
    halfCartan k (QuantumGroup.glCartan n) i q =
      (eps k (lo n i) (hi n i) (lo n q) - eps k (lo n i) (hi n i) (hi n q)) / 2 := by
  rw [sub_div, ← sum_diffCoeff_mul_cartan, ← sum_diffCoeff_mul_cartan, ← Finset.sum_sub_distrib]
  simp only [← sub_mul, diffCoeff_lo_sub_hi]
  simp

/-- A map from a complex `M` of bimodules over the polynomials in `x_1, …, x_n` to the polynomials
in one variable with coefficients in a complex `N` over the polynomials in their differences is an
expansion when it is bijective, preserves the degrees and commutes with the differentials and with
the differences of the variables on both sides. -/
structure IsExpansion (M : BimoduleComplex k n) (N : BimoduleComplex k (n - 1))
    (e : M.carrier →ₗ[k] ℕ →₀ N.carrier) : Prop where
  xl : ∀ q u m, e (M.xl (lo n q) u) m - e (M.xl (hi n q) u) m = N.xl q (e u m)
  xr : ∀ q u m, e (M.xr (lo n q) u) m - e (M.xr (hi n q) u) m = N.xr q (e u m)
  d : ∀ u m, e (M.d u) m = N.d (e u m)
  mem : ∀ a b u, u ∈ M.piece a b → ∀ m : ℕ, e u m ∈ N.piece (a - 2 * m) b
  bijective : Function.Bijective e

/-- The variables in terms of the differences and of their mean. -/
def meanHom (N : ℕ) : MvPolynomial (Fin (N + 1)) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
  aeval fun p => (∑ q : Fin N, diffCoeff k p q • X q.castSucc) + X (Fin.last N)

theorem meanHom_lo_sub_hi {N : ℕ} (q : Fin N) :
    meanHom k N (X (lo (N + 1) q)) - meanHom k N (X (hi (N + 1) q)) = X q.castSucc := by
  rw [meanHom, aeval_X, aeval_X, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  have h (r : Fin N) : diffCoeff k (lo (N + 1) q) r - diffCoeff k (hi (N + 1) q) r =
      if r = q then 1 else 0 := diffCoeff_lo_sub_hi k (n := N + 1) q r
  simp only [h]
  simp

theorem meanHom_sum [CharZero k] (N : ℕ) :
    meanHom k N (∑ p, X p) = ((N : k) + 1) • X (Fin.last N) := by
  simp only [map_sum, meanHom, aeval_X, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h (q : Fin N) : ∑ p : Fin (N + 1), diffCoeff k p q = 0 := sum_diffCoeff k (n := N + 1) q
  simp only [← Finset.sum_smul, h, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k]
  push_cast
  rfl

theorem meanHom_bijective [CharZero k] (N : ℕ) : Function.Bijective (meanHom k N) := by
  have hN : (N : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  constructor
  · -- the inverse homomorphism
    let B : MvPolynomial (Fin (N + 1)) k →ₐ[k] MvPolynomial (Fin (N + 1)) k :=
      aeval (Fin.lastCases (((N : k) + 1)⁻¹ • ∑ p, X p)
        fun q => X (lo (N + 1) q) - X (hi (N + 1) q))
    have h : B.comp (meanHom k N) = AlgHom.id k _ := algHom_ext fun p => by
      have := sum_diffCoeff_smul_sub k (n := N + 1) p
        (fun r => (X r : MvPolynomial (Fin (N + 1)) k))
      simp only [AlgHom.comp_apply, meanHom, aeval_X, map_add, map_sum, map_smul, B,
        Fin.lastCases_last, Fin.lastCases_castSucc, AlgHom.id_apply]
      push_cast at this
      exact (congrArg (· + _) this).trans (sub_add_cancel _ _)
    exact Function.LeftInverse.injective (g := B) (AlgHom.congr_fun h)
  · have hX (p : Fin (N + 1)) : X p ∈ (meanHom k N).range := by
      induction p using Fin.lastCases with
      | last =>
        refine ⟨((N : k) + 1)⁻¹ • ∑ p, X p, ?_⟩
        exact (map_smul (meanHom k N) _ _).trans (by rw [meanHom_sum, inv_smul_smul₀ hN])
      | cast q => exact ⟨_, (map_sub _ _ _).trans (meanHom_lo_sub_hi k q)⟩
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← adjoin_range_X]
    exact Algebra.adjoin_le (Set.range_subset_iff.2 hX)

/-- The polynomials in the variables are polynomials in their mean with coefficients in the
polynomials in the differences. -/
theorem exists_isExpansion_regular [CharZero k] (N : ℕ) :
    ∃ e, IsExpansion k (regular k (N + 1)) (regular k N) e := by
  have hE := IsBimodHom.symm _ (extendRegularEquiv_isBimodHom k N)
  let F : MvPolynomial (Fin (N + 1)) k →ₗ[k] ℕ →₀ MvPolynomial (Fin N) k :=
    (extendRegularEquiv k N).symm.toLinearMap
  have hF (q : Fin N) (v : MvPolynomial (Fin (N + 1)) k) (m : ℕ) :
      F (X q.castSucc * v) m = X q * F v m := by
    have h := hE.xl q.castSucc v
    rw [extend_xl_castSucc] at h
    exact DFunLike.congr_fun (F := ℕ →₀ MvPolynomial (Fin N) k) h m
  have hmul (q : Fin N) (u : MvPolynomial (Fin (N + 1)) k) (m : ℕ) :
      F (meanHom k N (X (lo (N + 1) q) * u)) m - F (meanHom k N (X (hi (N + 1) q) * u)) m =
        X q * F (meanHom k N u) m := by
    rw [← hF, ← Finsupp.sub_apply, ← map_sub, map_mul, map_mul, ← sub_mul, meanHom_lo_sub_hi]
  refine ⟨F ∘ₗ (meanHom k N).toLinearMap, hmul, hmul, fun u m => ?_,
    fun a b (u : MvPolynomial (Fin (N + 1)) k) hu m => ?_, ?_⟩
  · change F (meanHom k N 0) m = 0
    rw [map_zero, map_zero, Finsupp.zero_apply]
  · have h1 : meanHom k N u ∈ (regular k (N + 1)).piece a b := by
      change u ∈ (if b = 0 then polyPiece k (N + 1) a else ⊥) at hu
      change meanHom k N u ∈ (if b = 0 then polyPiece k (N + 1) a else ⊥)
      by_cases hb : b = 0
      · rw [if_pos hb] at hu ⊢
        exact aeval_mem_polyPiece k (fun p => add_mem (sum_mem fun q _ =>
          Submodule.smul_mem _ _ (X_mem_polyPiece k _ _)) (X_mem_polyPiece k _ _)) hu
      · rw [if_neg hb, Submodule.mem_bot] at hu ⊢
        rw [hu, map_zero]
    have h2 := hE.mem a b _ h1 m
    rwa [add_zero, add_zero] at h2
  · exact (extendRegularEquiv k N).symm.bijective.comp (meanHom_bijective k N)

namespace IsExpansion

variable {k} [CharZero k] {M : BimoduleComplex k n} {N : BimoduleComplex k (n - 1)}
  {e : M.carrier →ₗ[k] ℕ →₀ N.carrier}

/-- The tensor product of an expansion with the Rouquier complex of a generator. -/
theorem exists_fp (h : IsExpansion k M N e) (i : Fin (n - 1)) :
    ∃ e' : (Fp (lo n i) (hi n i) M).carrier →ₗ[k]
        ℕ →₀ (CFp (QuantumGroup.glCartan n) i N).carrier,
      IsExpansion k (Fp (lo n i) (hi n i) M) (CFp (QuantumGroup.glCartan n) i N) e' := by
  set a := lo n i with ha
  set b := hi n i with hb
  set C := QuantumGroup.glCartan n with hC
  have hcomm : ∀ p q u, M.xl p (M.xl q u) = M.xl q (M.xl p u) := M.xl_comm_apply
  -- the map, in the bases `1 ⊗ 1`, `x_i ⊗ 1` and `1 ⊗ 1`, `α ⊗ 1`
  let P : (Fp a b M).carrier →ₗ[k] ℕ →₀ (CFp C i N).carrier :=
    Finsupp.mapRange.linearMap (CFp.lift C i LinearMap.id 0 0) ∘ₗ e ∘ₗ
        (Fp.p0 a b + (2⁻¹ : k) • (M.xl a + M.xl b) ∘ₗ Fp.p1 a b) +
      Finsupp.mapRange.linearMap (CFp.lift C i 0 LinearMap.id 0) ∘ₗ e ∘ₗ
        ((2⁻¹ : k) • Fp.p1 a b) +
      Finsupp.mapRange.linearMap (CFp.lift C i 0 0 LinearMap.id) ∘ₗ e ∘ₗ Fp.p2 a b
  have hP0 : ∀ u m, CFp.p0 C i (P u m) = e (Fp.p0 a b u) m +
      (2⁻¹ : k) • (e (M.xl a (Fp.p1 a b u)) m + e (M.xl b (Fp.p1 a b u)) m) := fun u m => by
    simp [P, CFp.p0_lift]
  have hP1 : ∀ u m, CFp.p1 C i (P u m) = (2⁻¹ : k) • e (Fp.p1 a b u) m := fun u m => by
    simp [P, CFp.p1_lift]
  have hP2 : ∀ u m, CFp.p2 C i (P u m) = e (Fp.p2 a b u) m := fun u m => by
    simp [P, CFp.p2_lift]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro q u m
    refine CFp.ext C i ?_ ?_ ?_
    · rw [map_sub, CFp.p0_xl, halfCartan_eq_eps_sub]
      simp only [hP0, hP1, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, ← h.xl,
        Fp.p0_xl, Fp.p1_xl, map_neg, map_sub, Finsupp.neg_apply, Finsupp.sub_apply]
      simp only [hcomm (lo n q) a, hcomm (lo n q) b, hcomm (hi n q) a, hcomm (hi n q) b]
      module
    · rw [map_sub, CFp.p1_xl, halfCartan_eq_eps_sub]
      simp only [hP0, hP1, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, ← h.xl,
        Fp.p1_xl]
      module
    · rw [map_sub, CFp.p2_xl]
      simp only [hP2, ← h.xl, Fp.p2_xl]
  · intro q u m
    refine CFp.ext C i ?_ ?_ ?_
    · rw [map_sub, CFp.p0_xr]
      simp only [hP0, map_add, map_smul, ← h.xr, Fp.p0_xr, Fp.p1_xr, M.xl_xr_comm_apply]
      module
    · rw [map_sub, CFp.p1_xr]
      simp only [hP1, map_smul, ← h.xr, Fp.p1_xr]
      module
    · rw [map_sub, CFp.p2_xr]
      simp only [hP2, ← h.xr, Fp.p2_xr]
  · intro u m
    refine CFp.ext C i ?_ ?_ ?_
    · rw [CFp.p0_d, hP0, hP0]
      simp only [map_add, map_smul, ← h.d, Fp.p0_d, Fp.p1_d, M.d_xl_apply]
    · rw [CFp.p1_d, hP1, hP1]
      simp only [map_smul, ← h.d, Fp.p1_d]
    · rw [CFp.p2_d, hP0, hP1, hP2, hP2, Fp.p2_d]
      simp only [map_add, map_smul, map_sub, Finsupp.add_apply, Finsupp.sub_apply, ← h.d, ← h.xl]
      module
  · intro p q u hu m
    rw [Fp.mem_piece_iff] at hu
    obtain ⟨h0, h1, h3⟩ := hu
    rw [CFp.mem_piece_iff, hP0, hP1, hP2]
    have e : ∀ r, M.xl r (Fp.p1 a b u) ∈ M.piece (p + 1) q := fun r => by
      have := M.xl_mem r _ _ _ h1
      rwa [show p - 1 + 2 = p + 1 by ring] at this
    rw [show p - 2 * m + 1 = p + 1 - 2 * m by ring, show p - 2 * m - 1 = p - 1 - 2 * m by ring,
      show p - 2 * m - -1 = p - -1 - 2 * m by ring]
    exact ⟨add_mem (h.mem _ _ _ h0 m) (Submodule.smul_mem _ _
      (add_mem (h.mem _ _ _ (e a) m) (h.mem _ _ _ (e b) m))),
      Submodule.smul_mem _ _ (h.mem _ _ _ h1 m), h.mem _ _ _ h3 m⟩
  · constructor
    · refine (injective_iff_map_eq_zero P).2 fun u hu => ?_
      have hz : ∀ z, (∀ m, e z m = 0) → z = 0 := fun z hz =>
        (map_eq_zero_iff e h.bijective.1).1 (Finsupp.ext hz)
      have h1 : Fp.p1 a b u = 0 := hz _ fun m => by
        have := hP1 u m
        rw [hu, Finsupp.zero_apply, map_zero] at this
        exact (smul_eq_zero.1 this.symm).resolve_left (inv_ne_zero two_ne_zero)
      refine Fp.ext (hz _ fun m => ?_) h1 (hz _ fun m => ?_)
      · have := hP0 u m
        rw [hu, Finsupp.zero_apply, map_zero, h1] at this
        simpa using this.symm
      · have := hP2 u m
        rwa [hu, Finsupp.zero_apply, map_zero, eq_comm] at this
    · intro v
      obtain ⟨b0, hb0⟩ := h.bijective.2 (Finsupp.mapRange.linearMap (CFp.p0 C i) v)
      obtain ⟨b1, hb1⟩ := h.bijective.2 (Finsupp.mapRange.linearMap (CFp.p1 C i) v)
      obtain ⟨b2, hb2⟩ := h.bijective.2 (Finsupp.mapRange.linearMap (CFp.p2 C i) v)
      refine ⟨Fp.i0 a b (b0 - (M.xl a b1 + M.xl b b1)) + Fp.i1 a b ((2 : k) • b1) + Fp.i2 a b b2,
        Finsupp.ext fun m => CFp.ext C i ?_ ?_ ?_⟩
      · have := DFunLike.congr_fun hb0 m
        rw [hP0]
        simp only [map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, add_zero,
          map_zero, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
          Finsupp.zero_apply]
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
        rw [← this]
        module
      · have := DFunLike.congr_fun hb1 m
        rw [hP1]
        simp only [map_add, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, add_zero, zero_add, map_smul,
          Finsupp.smul_apply]
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
        rw [← this]
        module
      · have := DFunLike.congr_fun hb2 m
        rw [hP2]
        simp only [map_add, Fp.p2_i0, Fp.p2_i1, Fp.p2_i2, zero_add]
        simpa only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] using this

/-- The tensor product of an expansion with the Rouquier complex of the inverse of a generator. -/
theorem exists_fm (h : IsExpansion k M N e) (i : Fin (n - 1)) :
    ∃ e' : (Fm (lo n i) (hi n i) M).carrier →ₗ[k]
        ℕ →₀ (CFm (QuantumGroup.glCartan n) i N).carrier,
      IsExpansion k (Fm (lo n i) (hi n i) M) (CFm (QuantumGroup.glCartan n) i N) e' := by
  set a := lo n i with ha
  set b := hi n i with hb
  set C := QuantumGroup.glCartan n with hC
  have hcomm : ∀ p q u, M.xl p (M.xl q u) = M.xl q (M.xl p u) := M.xl_comm_apply
  -- the map, in the bases `1 ⊗ 1`, `x_i ⊗ 1` and `1 ⊗ 1`, `α ⊗ 1`
  let P : (Fm a b M).carrier →ₗ[k] ℕ →₀ (CFm C i N).carrier :=
    Finsupp.mapRange.linearMap (CFm.lift C i LinearMap.id 0 0) ∘ₗ e ∘ₗ ((2⁻¹ : k) • Fm.p0 a b) +
      Finsupp.mapRange.linearMap (CFm.lift C i 0 LinearMap.id 0) ∘ₗ e ∘ₗ
        (Fm.p1 a b + (2⁻¹ : k) • (M.xl a + M.xl b) ∘ₗ Fm.p2 a b) +
      Finsupp.mapRange.linearMap (CFm.lift C i 0 0 LinearMap.id) ∘ₗ e ∘ₗ ((2⁻¹ : k) • Fm.p2 a b)
  have hP0 : ∀ u m, CFm.p0 C i (P u m) = (2⁻¹ : k) • e (Fm.p0 a b u) m := fun u m => by
    simp [P, CFm.p0_lift]
  have hP1 : ∀ u m, CFm.p1 C i (P u m) = e (Fm.p1 a b u) m +
      (2⁻¹ : k) • (e (M.xl a (Fm.p2 a b u)) m + e (M.xl b (Fm.p2 a b u)) m) := fun u m => by
    simp [P, CFm.p1_lift]
  have hP2 : ∀ u m, CFm.p2 C i (P u m) = (2⁻¹ : k) • e (Fm.p2 a b u) m := fun u m => by
    simp [P, CFm.p2_lift]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro q u m
    refine CFm.ext C i ?_ ?_ ?_
    · rw [map_sub, CFm.p0_xl]
      simp only [hP0, map_smul, ← h.xl, Fm.p0_xl]
      module
    · rw [map_sub, CFm.p1_xl, halfCartan_eq_eps_sub]
      simp only [hP1, hP2, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, ← h.xl,
        Fm.p1_xl, Fm.p2_xl, map_neg, map_sub, Finsupp.neg_apply, Finsupp.sub_apply]
      simp only [hcomm (lo n q) a, hcomm (lo n q) b, hcomm (hi n q) a, hcomm (hi n q) b]
      module
    · rw [map_sub, CFm.p2_xl, halfCartan_eq_eps_sub]
      simp only [hP1, hP2, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, ← h.xl,
        Fm.p2_xl]
      module
  · intro q u m
    refine CFm.ext C i ?_ ?_ ?_
    · rw [map_sub, CFm.p0_xr]
      simp only [hP0, map_smul, ← h.xr, Fm.p0_xr]
      module
    · rw [map_sub, CFm.p1_xr]
      simp only [hP1, map_add, map_smul, ← h.xr, Fm.p1_xr, Fm.p2_xr, M.xl_xr_comm_apply]
      module
    · rw [map_sub, CFm.p2_xr]
      simp only [hP2, map_smul, ← h.xr, Fm.p2_xr]
      module
  · intro u m
    refine CFm.ext C i ?_ ?_ ?_
    · rw [CFm.p0_d, hP0, hP0]
      simp only [map_smul, map_neg, Finsupp.neg_apply, ← h.d, Fm.p0_d]
      module
    · rw [CFm.p1_d, hP0, hP1, hP1, Fm.p1_d, Fm.p2_d]
      simp only [map_add, map_smul, map_neg, Finsupp.add_apply, Finsupp.neg_apply, ← h.d, ← h.xl,
        M.d_xl_apply]
      module
    · rw [CFm.p2_d, hP0, hP2, hP2, Fm.p2_d]
      simp only [map_add, map_smul, Finsupp.add_apply, ← h.d]
      module
  · intro p q u hu m
    rw [Fm.mem_piece_iff] at hu
    obtain ⟨h0, h1, h3⟩ := hu
    rw [CFm.mem_piece_iff, hP0, hP1, hP2]
    have e : ∀ r, M.xl r (Fm.p2 a b u) ∈ M.piece (p + 1) q := fun r => by
      have := M.xl_mem r _ _ _ h3
      rwa [show p - 1 + 2 = p + 1 by ring] at this
    rw [show p - 2 * m + 1 = p + 1 - 2 * m by ring, show p - 2 * m - 1 = p - 1 - 2 * m by ring]
    exact ⟨Submodule.smul_mem _ _ (h.mem _ _ _ h0 m), add_mem (h.mem _ _ _ h1 m)
      (Submodule.smul_mem _ _ (add_mem (h.mem _ _ _ (e a) m) (h.mem _ _ _ (e b) m))),
      Submodule.smul_mem _ _ (h.mem _ _ _ h3 m)⟩
  · constructor
    · refine (injective_iff_map_eq_zero P).2 fun u hu => ?_
      have hz : ∀ z, (∀ m, e z m = 0) → z = 0 := fun z hz =>
        (map_eq_zero_iff e h.bijective.1).1 (Finsupp.ext hz)
      have h2 : Fm.p2 a b u = 0 := hz _ fun m => by
        have := hP2 u m
        rw [hu, Finsupp.zero_apply, map_zero] at this
        exact (smul_eq_zero.1 this.symm).resolve_left (inv_ne_zero two_ne_zero)
      refine Fm.ext (hz _ fun m => ?_) (hz _ fun m => ?_) h2
      · have := hP0 u m
        rw [hu, Finsupp.zero_apply, map_zero] at this
        exact (smul_eq_zero.1 this.symm).resolve_left (inv_ne_zero two_ne_zero)
      · have := hP1 u m
        rw [hu, Finsupp.zero_apply, map_zero, h2] at this
        simpa using this.symm
    · intro v
      obtain ⟨b0, hb0⟩ := h.bijective.2 (Finsupp.mapRange.linearMap (CFm.p0 C i) v)
      obtain ⟨b1, hb1⟩ := h.bijective.2 (Finsupp.mapRange.linearMap (CFm.p1 C i) v)
      obtain ⟨b2, hb2⟩ := h.bijective.2 (Finsupp.mapRange.linearMap (CFm.p2 C i) v)
      refine ⟨Fm.i0 a b ((2 : k) • b0) + Fm.i1 a b (b1 - (M.xl a b2 + M.xl b b2)) +
        Fm.i2 a b ((2 : k) • b2), Finsupp.ext fun m => CFm.ext C i ?_ ?_ ?_⟩
      · have := DFunLike.congr_fun hb0 m
        rw [hP0]
        simp only [map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, add_zero, map_smul, smul_zero,
          Finsupp.smul_apply]
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
        rw [← this]
        module
      · have := DFunLike.congr_fun hb1 m
        rw [hP1]
        simp only [map_add, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, add_zero,
          map_zero, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
          Finsupp.zero_apply]
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
        rw [← this]
        module
      · have := DFunLike.congr_fun hb2 m
        rw [hP2]
        simp only [map_add, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, zero_add, map_smul, smul_zero,
          Finsupp.smul_apply]
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] at this
        rw [← this]
        module

end IsExpansion

/-- The model of a Rouquier complex over all the variables consists of the polynomials in one
variable with coefficients in its model over the differences. -/
theorem exists_isExpansion_rouquierModel [CharZero k] (N : ℕ)
    (w : List (Fin (N + 1 - 1) × Bool)) :
    ∃ e, IsExpansion k (rouquierModel k (N + 1) w) (diffModel k (N + 1) w) e := by
  induction w with
  | nil => exact exists_isExpansion_regular k N
  | cons l w ih =>
    obtain ⟨i, s⟩ := l
    obtain ⟨e, h⟩ := ih
    cases s
    · exact h.exists_fm i
    · exact h.exists_fp i

/-- The sum of the variables acts on both sides of the model of a Rouquier complex in the same
way. -/
theorem sum_theta_rouquierModel (w : List (Fin (n - 1) × Bool)) :
    ∑ p, (rouquierModel k n w).theta p = 0 := by
  have h0 (M : BimoduleComplex k n) (hM : ∑ p, M.theta p = 0) (u : M.carrier) :
      ∑ p, (M.xl p u - M.xr p u) = 0 := by
    have := LinearMap.congr_fun hM u
    rwa [LinearMap.sum_apply] at this
  induction w with
  | nil => exact Finset.sum_eq_zero fun p _ => sub_self _
  | cons l w ih =>
    obtain ⟨i, s⟩ := l
    set M := rouquierModel k n w
    cases s
    · have h (u : (Fm (lo n i) (hi n i) M).carrier) :
          ∑ p, ((Fm (lo n i) (hi n i) M).xl p u - (Fm (lo n i) (hi n i) M).xr p u) = 0 := by
        refine Fm.ext ?_ ?_ ?_
        · simpa only [map_sum, map_sub, Fm.p0_xl, Fm.p0_xr, map_zero] using h0 M ih _
        · simpa only [map_sum, map_sub, Fm.p1_xl, Fm.p1_xr, map_zero, add_sub_right_comm,
            Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul, add_zero] using h0 M ih _
        · simpa only [map_sum, map_sub, Fm.p2_xl, Fm.p2_xr, map_zero, add_sub_right_comm,
            Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul, add_zero] using h0 M ih _
      exact LinearMap.ext fun u => (LinearMap.sum_apply _ _ _).trans (h u)
    · have h (u : (Fp (lo n i) (hi n i) M).carrier) :
          ∑ p, ((Fp (lo n i) (hi n i) M).xl p u - (Fp (lo n i) (hi n i) M).xr p u) = 0 := by
        refine Fp.ext ?_ ?_ ?_
        · simpa only [map_sum, map_sub, Fp.p0_xl, Fp.p0_xr, map_zero, add_sub_right_comm,
            Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul, add_zero] using h0 M ih _
        · simpa only [map_sum, map_sub, Fp.p1_xl, Fp.p1_xr, map_zero, add_sub_right_comm,
            Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul, add_zero] using h0 M ih _
        · simpa only [map_sum, map_sub, Fp.p2_xl, Fp.p2_xr, map_zero] using h0 M ih _
      exact LinearMap.ext fun u => (LinearMap.sum_apply _ _ _).trans (h u)

end FurtherTheorems.TriplyGraded
