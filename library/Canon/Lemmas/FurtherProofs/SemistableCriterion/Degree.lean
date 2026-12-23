/-
Degrees of the subbundles of a vector bundle on a curve.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Comparison

/-!
# Degrees of subbundles

The degrees of the subbundles of a vector bundle on a curve are bounded, so there is a subbundle of
largest slope, and the largest of these contains all others.

## Main definitions

* `CurveField.bundleDegree`.

## Main results

* `CurveField.exists_forall_bundleDegree_restrict_le`, `CurveField.exists_maximal_slope`.
* `CurveField.bundleDegree_quotient_ker_add_le`: maps from the tensor product of a bundle with a
  line bundle.
* `CurveField.bundleDegree_add_le`: the intersection and the sum of two subbundles.
* `CurveField.IsSemistableFamily.of_restrict_of_quotient`: extensions of semistable bundles.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V]

/-- The degree of a vector bundle. -/
noncomputable def bundleDegree (L : Place k K → Submodule k V) : ℤ :=
  chi L - finrank K V * (1 - genus k K : ℤ)

variable [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
  {L : Place k K → Submodule k V}

/-- **The degrees of the subbundles are bounded.** -/
theorem exists_forall_bundleDegree_restrict_le (hL : IsLatticeFamily L) :
    ∃ C : ℤ, ∀ W : Submodule K V, bundleDegree (restrict L W) ≤ C := by
  have := hL.isFiniteFamily.1
  refine ⟨finrank k (H0 L) + finrank K V * genus k K, fun W => ?_⟩
  have h1 : finrank k (H0 (restrict L W)) ≤ finrank k (H0 L) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (W.subtype.restrictScalars k).restrict (q := H0 L)
        fun v hv => mem_H0.2 fun x => mem_H0.1 hv x)
      fun v w h => Subtype.ext (Subtype.ext (congrArg (fun u => (u.1 : V)) h))
  have h2 : (finrank K W : ℤ) * genus k K ≤ finrank K V * genus k K :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 W.finrank_le) (Nat.cast_nonneg _)
  rw [bundleDegree, chi, mul_sub, mul_one]
  omega

/-- A line bundle is the family of a divisor. -/
theorem IsLatticeFamily.exists_eq_divisorLattice {N : Place k K → Submodule k K}
    (hN : IsLatticeFamily N) : ∃ E : Place k K →₀ ℤ, N = divisorLattice E := by
  have : Unique (Fin (finrank K K)) := finrank_self K ▸ inferInstance
  choose b hb using hN.exists_basis
  have hb0 : ∀ x, b x default ≠ 0 := fun x => (b x).ne_zero default
  have hN' : ∀ x, N x = ordGE x (ord x (b x default)) := fun x => by
    ext f
    have hf : (b x).repr f default * b x default = f := by
      conv_rhs => rw [← (b x).sum_repr f, Fintype.sum_unique, smul_eq_mul]
    rw [hb, mem_basisLattice, Unique.forall_iff, mem_ordGE]
    rcases eq_or_ne f 0 with rfl | hf0
    · simp [zero_mem]
    have hr : (b x).repr f default ≠ 0 := left_ne_zero_of_mul (hf ▸ hf0)
    rw [or_iff_right hf0, mem_ring_iff x hr]
    conv_rhs => rw [← hf, ord_mul x hr (hb0 x)]
    omega
  have hfin : (Function.support fun x => -ord x (b x default)).Finite :=
    (hN.finite_setOf_ne (Basis.singleton (Fin 1) K)).subset fun x hx h => hx <| by
      have h1 : ∀ f, f ∈ ordGE x (ord x (b x default)) ↔ f ∈ x.ring := fun f => by
        rw [← hN', h]
        simp
      have h2 := ((h1 1).2 (one_mem _)).resolve_left one_ne_zero
      have h3 := (mem_ring_iff x (hb0 x)).1 ((h1 _).1 (Or.inr le_rfl))
      rw [ord_one] at h2
      exact neg_eq_zero.2 (le_antisymm h2 h3)
  refine ⟨Finsupp.ofSupportFinite _ hfin, funext fun x => ?_⟩
  rw [hN', divisorLattice, Finsupp.ofSupportFinite_coe, neg_neg]

/-- **Maps from the tensor product of a bundle with a line bundle.** -/
theorem bundleDegree_quotient_ker_add_le {V' : Type*} [AddCommGroup V'] [Module k V'] [Module K V']
    [IsScalarTower k K V'] [FiniteDimensional K V'] {L' : Place k K → Submodule k V'}
    (hL : IsLatticeFamily L) (hL' : IsLatticeFamily L') {N : Place k K → Submodule k K}
    (hN : IsLatticeFamily N) (φ : V →ₗ[K] V')
    (hφ : ∀ x, ∀ c ∈ N x, ∀ v ∈ L x, c • φ v ∈ L' x) :
    bundleDegree (quotient L (LinearMap.ker φ)) +
        finrank K (LinearMap.range φ) * bundleDegree N ≤
      bundleDegree (restrict L' (LinearMap.range φ)) := by
  obtain ⟨E, rfl⟩ := hN.exists_eq_divisorLattice
  let ψ := φ.ker.liftQ φ le_rfl
  have hψ : Function.Injective ψ := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  have h1 : ∀ x, ∀ w ∈ quotient (twist L E) φ.ker x, ψ w ∈ L' x := by
    rintro x _ ⟨v, hv, rfl⟩
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have h2 := hφ x (π ^ (-E x)) (Or.inr (by rw [ord_zpow, hπ, mul_one])) _
      (hv (π ^ E x) (Or.inr (by rw [ord_zpow, hπ, mul_one])))
    rw [map_smul, smul_smul, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, one_smul] at h2
    exact h2
  have h3 := chi_le_chi_restrict_range ((hL.twist E).quotient φ.ker) hL' hψ h1
  rw [Submodule.range_liftQ, ← twist_quotient hL, chi_twist_eq (hL.quotient _),
    φ.quotKerEquivRange.finrank_eq] at h3
  rw [bundleDegree, bundleDegree, bundleDegree, chi_divisorLattice, finrank_self,
    φ.quotKerEquivRange.finrank_eq]
  push_cast
  linarith

/-- The degrees of the intersection and of the sum of two subbundles. -/
theorem bundleDegree_add_le (hL : IsLatticeFamily L) (W W' : Submodule K V) :
    bundleDegree (restrict L W) + bundleDegree (restrict L W') ≤
      bundleDegree (restrict L (W ⊓ W')) + bundleDegree (restrict L (W ⊔ W')) := by
  let φ : W →ₗ[K] V ⧸ W' := W'.mkQ ∘ₗ W.subtype
  have hker : φ.ker.map W.subtype = W ⊓ W' := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comap_subtype]
  have hrange : φ.range.comap W'.mkQ = W ⊔ W' := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.comap_map_mkQ, sup_comm]
  have h1 := bundleDegree_quotient_ker_add_le (hL.restrict W) (hL.quotient W')
    isLatticeFamily_regular φ fun x c hc v hv => ⟨c • (v : V), hL.smul_mem hc hv, rfl⟩
  have h2 := chi_restrict_quotient hL W' φ.range
  have h3 := chi_restrict_add_chi_quotient (hL.restrict W) φ.ker
  rw [chi_restrict_restrict hL, hker] at h3
  rw [hrange] at h2
  have h4 : (finrank K ↥(W ⊔ W') : ℤ) + finrank K ↥(W ⊓ W') = finrank K W + finrank K W' :=
    mod_cast Submodule.finrank_sup_add_finrank_inf_eq W W'
  have h5 := congrArg (· * (1 - genus k K : ℤ)) h4
  simp only [bundleDegree, chi_regular, finrank_self, φ.quotKerEquivRange.finrank_eq, add_mul,
    Nat.cast_one, one_mul, sub_self, mul_zero, add_zero] at h1 h5 ⊢
  linarith

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] in
/-- The zero subbundle has degree zero. -/
theorem bundleDegree_restrict_bot (L : Place k K → Submodule k V) :
    bundleDegree (restrict L ⊥) = 0 := by
  have : Subsingleton (adeles (restrict L ⊥)) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (H1 (restrict L ⊥)) := Quotient.instSubsingletonQuotient _
  rw [bundleDegree, chi, finrank_zero_of_subsingleton, finrank_zero_of_subsingleton,
    finrank_zero_of_subsingleton]
  simp

/-- **The subbundle of largest slope**, and largest among these. -/
theorem exists_maximal_slope (hL : IsLatticeFamily L) [Nontrivial V] :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ ∀ W : Submodule K V,
      bundleDegree (restrict L W) * finrank K U ≤ bundleDegree (restrict L U) * finrank K W ∧
      (bundleDegree (restrict L W) * finrank K U = bundleDegree (restrict L U) * finrank K W →
        W ≤ U) := by
  let d : Submodule K V → ℤ := fun W => bundleDegree (restrict L W)
  let n := finrank K V
  let m : Submodule K V → ℤ := fun W => d W * (n.factorial / finrank K W : ℕ)
  have hpos : ∀ W : Submodule K V, W ≠ ⊥ → 0 < finrank K W := fun W hW =>
    Submodule.one_le_finrank_iff.2 hW
  have hN : ∀ W : Submodule K V, W ≠ ⊥ →
      ((n.factorial / finrank K W : ℕ) : ℤ) * finrank K W = n.factorial := fun W hW =>
    mod_cast Nat.div_mul_cancel (Nat.dvd_factorial (hpos W hW) W.finrank_le)
  have hm : ∀ W W' : Submodule K V, W ≠ ⊥ → W' ≠ ⊥ →
      (m W ≤ m W' ↔ d W * finrank K W' ≤ d W' * finrank K W) := fun W W' hW hW' => by
    have h1 : (0 : ℤ) < finrank K W * finrank K W' :=
      mul_pos (mod_cast hpos W hW) (mod_cast hpos W' hW')
    have h2 : (0 : ℤ) < n.factorial := mod_cast n.factorial_pos
    have h3 : m W * (finrank K W * finrank K W') = d W * finrank K W' * n.factorial := by
      rw [← hN W hW]
      ring
    have h4 : m W' * (finrank K W * finrank K W') = d W' * finrank K W * n.factorial := by
      rw [← hN W' hW']
      ring
    rw [← mul_le_mul_iff_left₀ h1, h3, h4, mul_le_mul_iff_left₀ h2]
  obtain ⟨C, hC⟩ := exists_forall_bundleDegree_restrict_le hL
  obtain ⟨_, ⟨U, hU, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W : Submodule K V, W ≠ ⊥ ∧ m W * (n + 1) + finrank K W = z)
    ⟨|C| * n.factorial * (n + 1) + n, by
      rintro _ ⟨W, hW, rfl⟩
      have h1 : m W ≤ |C| * n.factorial :=
        (mul_le_mul_of_nonneg_right ((hC W).trans (le_abs_self C)) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (mod_cast Nat.div_le_self _ _) (abs_nonneg C))
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) (mod_cast W.finrank_le)⟩
    ⟨_, ⊤, top_ne_bot, rfl⟩
  have h0 : ∀ W, W ≠ ⊥ → m W * (n + 1) + finrank K W ≤ m U * (n + 1) + finrank K U :=
    fun W hW => hmax _ ⟨W, hW, rfl⟩
  have h1 : ∀ W, d W * finrank K U ≤ d U * finrank K W := fun W => by
    rcases eq_or_ne W ⊥ with rfl | hW
    · simp [d, bundleDegree_restrict_bot]
    refine (hm W U hW hU).1 (not_lt.1 fun h => ?_)
    have h2 : (finrank K U : ℤ) ≤ n := mod_cast U.finrank_le
    have h3 := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 h) (by positivity : (0 : ℤ) ≤ n + 1)
    have h4 := h0 W hW
    have h5 : (0 : ℤ) ≤ finrank K W := Nat.cast_nonneg _
    rw [add_mul] at h3
    linarith
  have h2 : ∀ W, W ≠ ⊥ → d W * finrank K U = d U * finrank K W → finrank K W ≤ finrank K U :=
    fun W hW h => by
      have h3 := h0 W hW
      rw [le_antisymm ((hm W U hW hU).2 h.le) ((hm U W hU hW).2 h.ge)] at h3
      exact Nat.cast_le.1 ((add_le_add_iff_left _).1 h3)
  refine ⟨U, hU, fun W => ⟨h1 W, fun hW => ?_⟩⟩
  have h3 := bundleDegree_add_le hL W U
  have h4 := h1 (W ⊓ U)
  have h5 := h1 (W ⊔ U)
  have h6 : (finrank K ↥(W ⊔ U) : ℤ) + finrank K ↥(W ⊓ U) = finrank K W + finrank K U :=
    mod_cast Submodule.finrank_sup_add_finrank_inf_eq W U
  have h7 : d (W ⊔ U) * finrank K U = d U * finrank K ↥(W ⊔ U) := le_antisymm h5 <| by
    have h8 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (finrank K U))
    have h9 := congrArg (d U * ·) h6
    simp only [d, add_mul, mul_add] at h4 h8 h9 hW ⊢
    linarith
  exact (Submodule.eq_of_le_of_finrank_le (le_sup_right : U ≤ W ⊔ U)
    (h2 _ (fun h => hU (sup_eq_bot_iff.1 h).2) h7)).symm ▸ le_sup_left

/-- **Extensions of semistable bundles are semistable.** -/
theorem IsSemistableFamily.of_restrict_of_quotient (hL : IsLatticeFamily L) {W : Submodule K V}
    (h : IsSemistableFamily (CurveField.restrict L W))
    (h' : IsSemistableFamily (CurveField.quotient L W)) :
    IsSemistableFamily L where
  toIsLatticeFamily := hL
  chi_eq := by
    rw [← chi_restrict_add_chi_quotient hL W, h.chi_eq, h'.chi_eq,
      ← W.finrank_quotient_add_finrank]
    push_cast
    ring
  chi_restrict_le U := by
    have h1 := bundleDegree_add_le hL U W
    have h2 := h.chi_restrict_le (U.comap W.subtype)
    have h3 := chi_restrict_quotient hL W (U.map W.mkQ)
    have h4 := h'.chi_restrict_le (U.map W.mkQ)
    have h5 := finrank_comap_mkQ W (U.map W.mkQ)
    rw [Submodule.comap_map_mkQ, sup_comm] at h3 h5
    rw [chi_restrict_restrict hL, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
      inf_comm] at h2
    have h6 := h.chi_eq
    simp only [bundleDegree, h5, h6, Nat.cast_add, add_mul] at h1 h2 h3
    linarith

end CurveField
