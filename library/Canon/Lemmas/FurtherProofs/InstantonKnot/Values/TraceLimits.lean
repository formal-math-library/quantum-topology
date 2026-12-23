/-
The values for surfaces of genus one and two from numbers of closed four-manifolds.
-/
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.GenusTwo

/-!
# Values from traces

If a three-manifold times an interval is closed up to a four-manifold, by an automorphism of the
bundle, then the numbers of the four-manifold are traces on the homology of the three-manifold.  If
they are known in the limit, they determine the operators of the surface and of the point for genus
one and two.

## Main definition

* `FurtherProofs.InstantonKnot.HasTraces R P p q`: the numbers `p` and `q` are traces.

## Main results

* `FurtherProofs.InstantonKnot.hasValues_one_of_tendsto`: genus one.
* `FurtherProofs.InstantonKnot.trace_eq_of_tendsto`: the trace for genus two.
* `FurtherProofs.InstantonKnot.eventually_hasTraces`: numbers whose limits are traces.
-/

open Module Filter InstantonFloer.Admissible
open scoped Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Up to one sign `c`, the numbers `p` and `q` are twice the traces of `P U` and of `R ^ 2 U`, for
an operator `U` with `U ^ 4 = 1` which commutes with `P`. -/
def HasTraces (R P : End ℂ V) (p q : ℝ) : Prop :=
  ∃ (U : End ℂ V) (c : ℂ), U ^ 4 = 1 ∧ c * c = 1 ∧ Commute P U ∧
    2 * LinearMap.trace ℂ V (P * U) = c * p ∧ 2 * LinearMap.trace ℂ V (R * R * U) = c * q

/-- **Numbers whose limits are traces are traces**, if they are constant up to a common sign. -/
theorem eventually_hasTraces {ι : Type*} {l : Filter ι} {R P U : End ℂ V} (hU : U ^ 4 = 1)
    (hPU : Commute P U) {p q : ι → ℝ} {χ : ι → ℤˣ} {p₀ q₀ : ℝ}
    (h : ∀ᶠ i in l, ∃ u : ℤˣ, p i = (u : ℤ) * p₀ ∧ q i = (u : ℤ) * q₀)
    (hp : Tendsto (fun i => ((χ i : ℤ) * p i : ℂ)) l (𝓝 (2 * LinearMap.trace ℂ V (P * U))))
    (hq : Tendsto (fun i => ((χ i : ℤ) * q i : ℂ)) l (𝓝 (2 * LinearMap.trace ℂ V (R * U * R)))) :
    ∀ᶠ i in l, HasTraces R P (p i) (q i) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have h1 : (2 * LinearMap.trace ℂ V (P * U), 2 * LinearMap.trace ℂ V (R * U * R)) ∈
      Set.range fun u : ℤˣ => (((u : ℤ) * p₀ : ℂ), ((u : ℤ) * q₀ : ℂ)) :=
    (Set.finite_range _).isClosed.mem_of_tendsto (hp.prodMk_nhds hq) <| h.mono fun i hi => by
      obtain ⟨u, h1, h2⟩ := hi
      exact ⟨χ i * u, by simp [h1, h2, mul_assoc]⟩
  obtain ⟨c, hc⟩ := h1
  refine h.mono fun i hi => ?_
  obtain ⟨u, h1, h2⟩ := hi
  have hu (u : ℤˣ) : ((u : ℤ) : ℂ) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have key {x y : ℝ} {z : ℂ} (hx : y = (u : ℤ) * x) (h : ((c : ℤ) : ℂ) * x = z) :
      z = (c : ℤ) * (u : ℤ) * y := by
    rw [← h, hx]
    push_cast
    linear_combination -(c * x : ℂ) * hu u
  refine ⟨U, (c : ℤ) * (u : ℤ), hU, ?_, hPU, key h1 (congrArg Prod.fst hc),
    (congrArg (2 * ·) ?_).trans (key h2 (congrArg Prod.snd hc))⟩
  · rw [mul_mul_mul_comm, hu, hu, mul_one]
  · rw [mul_assoc, LinearMap.trace_mul_comm]

/-- The fourth roots of one. -/
private theorem eq_of_pow_four {z : ℂ} (h : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have h1 : (z - 1) * ((z + 1) * ((z - Complex.I) * (z + Complex.I))) = 0 := by
    linear_combination h - (z ^ 2 - 1) * Complex.I_sq
  simpa only [mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero] using h1

/-- If the sum of at most eight fourth roots of one is large, then they are equal. -/
private theorem eq_of_lt_norm_sum {m : Multiset ℂ} (hm : ∀ z ∈ m, z ^ 4 = 1) (h8 : m.card ≤ 8)
    (h : 15 / 2 < ‖m.sum‖) : m.card = 8 ∧ ∃ z, ∀ w ∈ m, w = z := by
  have hn {z : ℂ} (hz : z ^ 4 = 1) : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by norm_num)
  have hs {m : Multiset ℂ} (hm : ∀ z ∈ m, z ^ 4 = 1) : ‖m.sum‖ ≤ m.card := by
    induction m using Multiset.induction with
    | empty => simp
    | cons z m ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ, add_comm]
      exact (norm_add_le _ _).trans (add_le_add (ih fun w hw => hm w (Multiset.mem_cons_of_mem hw))
        (hn (hm z (Multiset.mem_cons_self z m))).le)
  have h7 : 7 < m.card := by
    have h1 : (7 : ℝ) < m.card := (by norm_num : (7 : ℝ) < 15 / 2).trans (h.trans_le (hs hm))
    exact_mod_cast h1
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.zero_lt_of_lt h7)
  refine ⟨by omega, z, fun w hw => ?_⟩
  by_contra hwz
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 hw).resolve_left hwz)
  rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc] at h
  rw [Multiset.card_cons, Multiset.card_cons] at h8
  have h1 : ‖z + w‖ ≤ 3 / 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    obtain rfl | rfl | rfl | rfl := eq_of_pow_four (hm z hz) <;>
      obtain rfl | rfl | rfl | rfl := eq_of_pow_four (hm w hw) <;>
        first | exact (hwz rfl).elim | norm_num
  have h2 : (t.card : ℝ) ≤ 6 := by exact_mod_cast (by omega : t.card ≤ 6)
  have h3 := hs fun u hu => hm u (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hu))
  linarith [norm_add_le (z + w) t.sum]

variable [FiniteDimensional ℂ V] {R P : End ℂ V} {T : V ≃ₗ[ℂ] V} {p q : ℕ → ℝ}

/-- The trace of an operator with the fourth power one is a sum of fourth roots of one. -/
private theorem exists_trace_eq {X : End ℂ V} (hX : X ^ 4 = 1) :
    ∃ m : Multiset ℂ, m.card = finrank ℂ V ∧ LinearMap.trace ℂ V X = m.sum ∧
      (∀ z ∈ m, z ^ 4 = 1) ∧ ∀ z, (∀ w ∈ m, w = z) → X = z • 1 := by
  have hs : X.charpoly.Splits := IsAlgClosed.splits _
  have hr (z : ℂ) : z ∈ X.charpoly.roots ↔ X.HasEigenvalue z := by
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic X).ne_zero,
      ← End.hasEigenvalue_iff_isRoot_charpoly]
  refine ⟨X.charpoly.roots, ?_, End.trace_eq_sum_roots_charpoly_of_splits hs, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  · obtain ⟨x, hx⟩ := ((hr z).1 hz).exists_hasEigenvector
    have h1 := hx.pow_apply 4
    rw [hX] at h1
    exact (smul_left_injective ℂ hx.2 ((one_smul ℂ x).trans h1)).symm
  · have h7 : X.IsSemisimple := End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (n := 4) 1 (by norm_num) (by norm_num)).squarefree (by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hX, map_one, sub_self])
    have h8 : ⊤ ≤ X.eigenspace z := by
      rw [← End.iSup_maxGenEigenspace_eq_top X]
      refine iSup_le fun w => ?_
      rw [h7.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
      by_cases hw : X.HasEigenvalue w
      · rw [hz w ((hr w).2 hw)]
      · exact (not_not.1 hw).le.trans bot_le
    exact LinearMap.ext fun x => End.mem_eigenspace_iff.1 (h8 Submodule.mem_top)

/-- On a plane the product of two commuting operators with the trace zero is a number. -/
private theorem mul_eq_smul_one {X Y : End ℂ V} (h2 : finrank ℂ V = 2) (h : Commute X Y)
    (hX : LinearMap.trace ℂ V X = 0) (hY : LinearMap.trace ℂ V Y = 0) :
    X * Y = (LinearMap.trace ℂ V (X * Y) / 2) • (1 : End ℂ V) := by
  let b := finBasisOfFinrankEq ℂ V h2
  have h1 := congrArg (LinearMap.toMatrix b b) h.eq
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_fin_two] at hX hY ⊢
  refine (LinearMap.toMatrix b b).injective ?_
  rw [map_smul, LinearMap.toMatrix_one, LinearMap.toMatrix_mul]
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul] at h1
  have h3 (i j : Fin 2) := congrFun (congrFun h1 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h3
  have h00 := h3 0 0
  have h01 := h3 0 1
  have h10 := h3 1 0
  generalize LinearMap.toMatrix b b X = A at *
  generalize LinearMap.toMatrix b b Y = B at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h00 / 2 + A 0 0 / 2 * hY - B 1 1 / 2 * hX
  · linear_combination h01 / 2 + A 0 1 / 2 * hY + B 0 1 / 2 * hX
  · linear_combination h10 / 2 + A 1 0 / 2 * hY + B 1 0 / 2 * hX
  · linear_combination -h00 / 2 - A 0 0 / 2 * hY + B 1 1 / 2 * hX

omit [FiniteDimensional ℂ V] in
/-- An automorphism that changes an operator by a factor other than one makes its trace zero. -/
private theorem trace_eq_zero {X : End ℂ V} {c : ℂ} (hc : c ≠ 1) (h : ∀ x, T (X x) = c • X (T x)) :
    LinearMap.trace ℂ V X = 0 := by
  have h1 : (T : V →ₗ[ℂ] V) ∘ₗ X ∘ₗ (T.symm : V →ₗ[ℂ] V) = c • X :=
    LinearMap.ext fun x => (h _).trans (by simp)
  have h2 := LinearMap.trace_conj' X T
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, h1, map_smul, smul_eq_mul] at h2
  by_contra h3
  exact hc ((mul_eq_right₀ h3).1 h2)

omit [FiniteDimensional ℂ V] in
/-- The fourth power of a product of commuting operators, divided by the square of the first. -/
private theorem smul_pow_four {U : End ℂ V} {r : ℂ} (hr0 : r ≠ 0) (hr : P * P = r ^ 2 • 1)
    (hPU : Commute P U) (hU : U ^ 4 = 1) : (r⁻¹ • (P * U)) ^ 4 = 1 := by
  rw [smul_pow, hPU.mul_pow, hU, mul_one, show P ^ 4 = P * P * (P * P) by noncomm_ring, hr,
    smul_mul_smul_comm, one_mul, smul_smul, ← pow_add, ← mul_pow, inv_mul_cancel₀ hr0, one_pow,
    one_smul]

/-- On a plane, an operator which an automorphism multiplies by `i` vanishes if it commutes with an
operator with the square `4` which the automorphism multiplies by `-1`. -/
theorem eq_zero_of_finrank_eq_two (h2 : finrank ℂ V = 2) (hRP : Commute R P)
    (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hT' : ∀ x, T (P x) = -P (T x))
    (hP : ∀ x, P (P x) = (4 : ℂ) • x) : R = 0 := by
  have hPP : P * P = (4 : ℂ) • 1 := LinearMap.ext hP
  have h1 := congrArg (· * P) (mul_eq_smul_one h2 hRP
    (trace_eq_zero (X := R) (by simp [Complex.ext_iff]) hT)
    (trace_eq_zero (X := P) (c := -1) (by norm_num) (by simpa using hT')))
  simp only [mul_assoc, hPP, mul_smul_one, smul_one_mul] at h1
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := T.surjective x
  have h3 : T (R x) = -R (T x) := by
    refine smul_right_injective V (show (4 : ℂ) ≠ 0 by norm_num) ?_
    have h4 (y : V) : (4 : ℂ) • R y = _ := congrArg (· y) h1
    beta_reduce
    rw [← map_smul, smul_neg, h4, h4, LinearMap.smul_apply, map_smul, hT', smul_neg,
      LinearMap.smul_apply]
  have h4 : (Complex.I + 1) • R (T x) = 0 := by
    rw [add_smul, one_smul, ← hT, h3, neg_add_cancel]
  exact (smul_eq_zero.1 h4).resolve_left (by simp [Complex.ext_iff])

/-- **The values for genus one**, if the numbers for a point tend to `8`.  The operator of the point
has the square `r ^ 2` with a real number `r`. -/
theorem hasValues_one_of_tendsto (hRP : Commute R P) (hT : ∀ x, T (R x) = Complex.I • R (T x))
    (hT' : ∀ x, T (P x) = -P (T x)) (h2 : finrank ℂ V ≤ 2) {r : ℝ}
    (hr : ∀ x, P (P x) = (r : ℂ) ^ 2 • x) (hp : Tendsto (fun n => |p n|) atTop (𝓝 8))
    (hpq : ∀ᶠ n in atTop, HasTraces R P (p n) (q n)) :
    finrank ℂ V = 2 ∧ R = 0 ∧ (∀ x, P (P x) = (4 : ℂ) • x) ∧ HasValues R P 1 ∧
      finrank ℂ ↥(topEigenspace R P (1 : ℕ)) = 1 := by
  have hP0 := trace_eq_zero (X := P) (c := -1) (by norm_num) (by simpa using hT')
  have hPP : P * P = (r : ℂ) ^ 2 • 1 := LinearMap.ext hr
  have h1 {n : ℕ} (hn : HasTraces R P (p n) (q n)) (h0 : p n ≠ 0) :
      finrank ℂ V = 2 ∧ |p n| = 4 * |r| := by
    obtain ⟨U, c, hU, hc, hPU, hpU, -⟩ := hn
    have hc0 : c ≠ 0 := by
      rintro rfl
      norm_num at hc
    have hpU0 : LinearMap.trace ℂ V (P * U) ≠ 0 := fun h => by
      rw [h, mul_zero] at hpU
      exact mul_ne_zero hc0 (Complex.ofReal_ne_zero.2 h0) hpU.symm
    have hr0 : (r : ℂ) ≠ 0 := fun h => by
      refine hpU0 (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, ?_⟩).eq_zero
      rw [hPU.mul_pow, sq P, hPP, h, zero_pow two_ne_zero, zero_smul, zero_mul]
    obtain ⟨m, hm, hmX, hm4, -⟩ := exists_trace_eq (smul_pow_four hr0 hPP hPU hU)
    obtain ⟨m', hm', hmP, hm4', -⟩ :=
      exists_trace_eq (smul_pow_four hr0 hPP (Commute.one_right P) (one_pow 4))
    rw [mul_one, map_smul, hP0, smul_zero] at hmP
    rw [map_smul, smul_eq_mul] at hmX
    have h3 : m.sum ≠ 0 := hmX ▸ mul_ne_zero (inv_ne_zero hr0) hpU0
    have h4 : finrank ℂ V ≠ 0 := fun h => h3 (by
      rw [Multiset.card_eq_zero.1 (hm.trans h), Multiset.sum_zero])
    have h5 : finrank ℂ V ≠ 1 := fun h => by
      obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (hm'.trans h)
      have h6 := hm4' z (Multiset.mem_singleton_self z)
      rw [← Multiset.sum_singleton z, ← hmP] at h6
      norm_num at h6
    have h6 : finrank ℂ V = 2 := by omega
    obtain ⟨y, y', rfl⟩ := Multiset.card_eq_two.1 (hm.trans h6)
    have h7 : y + y' = c * (p n / (2 * r) : ℝ) := by
      rw [← Multiset.sum_pair, ← hmX]
      push_cast
      field_simp
      linear_combination hpU
    have h8 : ‖y + y'‖ = 2 := by
      have h9 : (y + y').im = 0 := by
        obtain rfl | rfl := mul_self_eq_one_iff.1 hc <;> simp [h7, -Complex.ofReal_div]
      rw [Multiset.sum_pair] at h3
      obtain rfl | rfl | rfl | rfl := eq_of_pow_four (hm4 y (by simp)) <;>
        obtain rfl | rfl | rfl | rfl := eq_of_pow_four (hm4 y' (by simp)) <;>
          first | (refine (h3 ?_).elim; norm_num; done) | (norm_num at h9; done) | norm_num
    refine ⟨h6, ?_⟩
    have h9 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ((sq c).trans hc) two_ne_zero
    rw [h7, norm_mul, h9, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      div_eq_iff (by simpa using hr0), abs_two] at h8
    linarith
  have h3 : ∀ᶠ n in atTop, finrank ℂ V = 2 ∧ |p n| = 4 * |r| := by
    filter_upwards [hpq, hp.eventually_ne (show (8 : ℝ) ≠ 0 by norm_num)] with n hn h4
    exact h1 hn (abs_ne_zero.1 h4)
  obtain ⟨n, h4, -⟩ := h3.exists
  have h5 : (r : ℂ) ^ 2 = 4 := by
    have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr' (h3.mono fun n hn => hn.2.symm)) hp
    rw [← Complex.ofReal_pow, ← sq_abs, show |r| = 2 by linarith]
    norm_num
  rw [h5] at hPP
  have hP' (x : V) : P (P x) = (4 : ℂ) • x := congrArg (· x) hPP
  have hR : R = 0 := eq_zero_of_finrank_eq_two h4 hRP hT hT' hP'
  refine ⟨h4, hR, hP', fun z w h0 => ?_, ?_⟩
  · obtain ⟨x, hx, hz, hw⟩ := exists_eigenvector (hR ▸ Commute.zero_left P) h0
    rw [hR, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_left hx] at hz
    have h7 := hP' x
    rw [hw, map_smul, hw, smul_smul] at h7
    have h8 : w * w = 4 := smul_left_injective ℂ hx h7
    refine ⟨0, by simp, ?_⟩
    rw [hz, Int.cast_zero, mul_zero, zero_mul, eq_self, true_and, true_and]
    exact mul_self_eq_mul_self_iff.1 (h8.trans (by norm_num))
  · have h7 : P.IsSemisimple := End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (n := 2) 4 (by norm_num) (by norm_num)).squarefree (by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sq, hPP, sub_eq_zero]
        exact (Algebra.algebraMap_eq_smul_one 4).symm)
    have hQ' (x : V) : ((4 : ℂ)⁻¹ • (P + (2 : ℂ) • 1)) x = (4 : ℂ)⁻¹ • (P x + (2 : ℂ) • x) := rfl
    have hQ : IsIdempotentElem ((4 : ℂ)⁻¹ • (P + (2 : ℂ) • 1)) := LinearMap.ext fun x => by
      rw [End.mul_apply, hQ', hQ', map_smul, map_add, map_smul, hP']
      module
    have h8 := (LinearMap.IsIdempotentElem.isProj_range _ hQ).trace
    rw [map_smul, map_add, map_smul, LinearMap.trace_one, hP0, h4] at h8
    have h9 : topEigenspace R P (1 : ℕ) = LinearMap.range ((4 : ℂ)⁻¹ • (P + (2 : ℂ) • 1)) := by
      ext x
      rw [topEigenspace_natCast, jointEigenspace, Submodule.mem_inf,
        h7.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, End.mem_eigenspace_iff,
        LinearMap.mem_range, and_iff_right]
      · refine ⟨fun h => ⟨x, ?_⟩, ?_⟩
        · rw [hQ', h]
          module
        · rintro ⟨y, rfl⟩
          rw [hQ', map_smul, map_add, map_smul, hP']
          module
      · exact (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hR]⟩
    rw [h9]
    refine Nat.cast_injective (R := ℂ) (h8.symm.trans ?_)
    norm_num

/-- **The trace for genus two**, if the numbers for a point tend to `32` and those for two surfaces,
divided by them, to `1`. -/
theorem trace_eq_of_tendsto (hP : ∀ x, P (P x) = (4 : ℂ) • x) (h8 : finrank ℂ V ≤ 8)
    (hp : Tendsto (fun n => |p n|) atTop (𝓝 32)) (hq : Tendsto (fun n => q n / p n) atTop (𝓝 1))
    (hpq : ∀ᶠ n in atTop, HasTraces R P (p n) (q n)) :
    finrank ℂ V = 8 ∧ LinearMap.trace ℂ V (R * R * P) = 32 := by
  have h1 {n : ℕ} (hn : HasTraces R P (p n) (q n)) (h0 : 30 < |p n|) : finrank ℂ V = 8 ∧
      LinearMap.trace ℂ V (R * R * P) = 32 * (q n / p n) := by
    obtain ⟨U, c, hU, hc, hPU, hpU, hqU⟩ := hn
    have hPP : P * P = (2 : ℂ) ^ 2 • 1 := LinearMap.ext fun x => by norm_num [hP]
    obtain ⟨m, hm, hmX, hm4, hmz⟩ := exists_trace_eq (smul_pow_four two_ne_zero hPP hPU hU)
    have h2 : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ((sq c).trans hc) two_ne_zero
    have h3 : m.sum = c * (p n / 4 : ℝ) := by
      rw [← hmX, map_smul, smul_eq_mul]
      push_cast
      linear_combination hpU / 4
    obtain ⟨h4, z, hz⟩ := eq_of_lt_norm_sum hm4 (hm.trans_le h8) (by
      rw [h3, norm_mul, h2, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (four_pos (α := ℝ))]
      linarith)
    rw [hm] at h4
    have h5 := (inv_smul_eq_iff₀ two_ne_zero).1 (hmz z hz)
    have h6 : U = (z / 2) • P := by
      refine smul_right_injective _ (show (4 : ℂ) ≠ 0 by norm_num) ?_
      have h6 := congrArg (P * ·) h5
      simp only [← mul_assoc, hPP, smul_one_mul, mul_smul_comm, mul_one, smul_smul] at h6 ⊢
      convert h6 using 2 <;> ring
    refine ⟨h4, ?_⟩
    rw [h5, map_smul, map_smul, LinearMap.trace_one, h4, smul_eq_mul, smul_eq_mul] at hpU
    rw [h6, mul_smul_comm, map_smul, smul_eq_mul] at hqU
    have hc0 : (p n : ℂ) ≠ 0 := fun h => by
      rw [Complex.ofReal_eq_zero.1 h, abs_zero] at h0
      norm_num at h0
    generalize LinearMap.trace ℂ V (R * R * P) = t at *
    field_simp
    push_cast at hpU
    linear_combination 32 * c * hqU - t * c * hpU - (t * p n - 32 * q n) * hc
  have h3 : ∀ᶠ n in atTop, HasTraces R P (p n) (q n) ∧ 30 < |p n| :=
    hpq.and (hp.eventually_const_lt (by norm_num))
  obtain ⟨n, hn, hn0⟩ := h3.exists
  refine ⟨(h1 hn hn0).1, ?_⟩
  have h4 := (((Complex.continuous_ofReal.tendsto _).comp hq).const_mul (32 : ℂ))
  rw [Complex.ofReal_one, mul_one] at h4
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' (h3.mono fun m hm => ?_)) h4
  rw [(h1 hm.1 hm.2).2, Function.comp_apply, Complex.ofReal_div]

end FurtherProofs.InstantonKnot
