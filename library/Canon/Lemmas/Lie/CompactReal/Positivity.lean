/-
The compact conjugation makes the Killing form definite.
-/
import Canon.Lemmas.Lie.CompactReal.Conjugation
import Canon.Lemmas.Lie.Split.Top
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Definiteness for the compact conjugation

Let `τ` be the compact conjugation of Chevalley generators of a complex Lie algebra with
nondegenerate Killing form `B`.  Then `B (x, τ x)` is a negative real number for `x ≠ 0`: on the
Cartan subalgebra it is minus a sum of squares of absolute values of roots, and from a root to a
higher one it passes with a positive factor by the representation theory of the simple
`sl₂`-triples.  The fixed points of `τ` are a compact real form.

## Main results

* `LieAlgebra.Basis.killingForm_conjugation_eq_neg`: the definiteness.
* `LieAlgebra.Basis.exists_regular`: an element of the real Cartan subalgebra with centraliser
  `H`.
* `LieAlgebra.Basis.exists_eq_ad_of_commutes`: derivations that commute with `τ` come from its
  fixed points.
-/

namespace LieAlgebra.Basis

open QuantumGroup

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (b : Basis ι H) [IsKilling ℂ L]
  (τ : L →ₛₗ[starRingEnd ℂ] L) (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆)
  (hτh : ∀ i, τ (b.h i) = -b.h i) (hτe : ∀ i, τ (b.e i) = -b.f i)
  (hτf : ∀ i, τ (b.f i) = -b.e i)

/-- A nonzero vector of the weight space of a nonzero weight spans it. -/
theorem exists_smul_eq_of_mem_weightSpace {β : ι → ℤ} (hβ : β ≠ 0) {x y : L}
    (hx : x ∈ b.weightSpace β) (hx0 : x ≠ 0) (hy : y ∈ b.weightSpace β) :
    ∃ c : ℂ, y = c • x := by
  classical
  let := b.isCartanSubalgebra
  let χ : Module.Dual ℂ H := ∑ i, β i • b.baseSupp i
  have hact : ∀ z ∈ b.weightSpace β, ∀ h : H, ⁅h, z⁆ = χ h • z := fun z hz h => by
    have hh : (h : L) ∈ Submodule.span ℂ (Set.range b.h) := by
      rw [← b.coe_cartan_eq_span]
      exact h.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hh
    have hh' : h = ∑ j, c j • b.h' j := Subtype.ext (by simp [← hc, h'])
    rw [hh', sum_lie, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_lie, map_smul, smul_assoc, show ⁅b.h' j, z⁆ = ⁅b.h j, z⁆ from rfl,
      b.mem_weightSpace_iff.mp hz j, LinearMap.sum_apply, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, baseSupp_apply_h', Int.cast_mul, zsmul_eq_mul]
  have : LieModule.IsTriangularizable ℂ H L := inferInstance
  have hmem : ∀ z ∈ b.weightSpace β, z ∈ LieModule.genWeightSpace L (χ : H → ℂ) := fun z hz => by
    rw [LieModule.mem_genWeightSpace]
    intro h
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieModule.toEnd_apply_apply, hact z hz h, sub_self]
  let α : LieModule.Weight ℂ H L := ⟨χ, fun h => hx0 (by
    have h1 := hmem x hx
    rw [h] at h1
    exact (LieSubmodule.mem_bot x).mp h1)⟩
  have hα : α.IsNonZero := fun h0 => hβ (b.eq_of_forall_sum_mul_eq fun j => by
    have h1 : χ (b.h' j) = 0 := congrFun h0 (b.h' j)
    have h2 : χ (b.h' j) = ((∑ i, β i * b.A i j : ℤ) : ℂ) := by
      rw [LinearMap.sum_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, baseSupp_apply_h', Int.cast_mul, zsmul_eq_mul]
    rw [h2] at h1
    have h3 : ∑ i, β i * b.A i j = 0 := by exact_mod_cast h1
    simpa using h3)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨x, hmem x hx⟩ : LieAlgebra.rootSpace H α) (fun h => hx0 (congrArg Subtype.val h))).mp
    (LieAlgebra.IsKilling.finrank_rootSpace_eq_one α hα) ⟨y, hmem y hy⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
/-- Weight vectors of weights with nonzero sum are orthogonal. -/
theorem killingForm_eq_zero_of_add_ne_zero {β γ : ι → ℤ} (hβγ : β + γ ≠ 0) {x y : L}
    (hx : x ∈ b.weightSpace β) (hy : y ∈ b.weightSpace γ) : killingForm ℂ L x y = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ∑ i, (β + γ) i * b.A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hβγ (b.eq_of_forall_sum_mul_eq fun j => by simpa using h j)
  have h1 := LieModule.traceForm_apply_lie_apply ℂ L L x (b.h j) y
  rw [b.mem_weightSpace_iff.mp hy j, ← lie_skew, b.mem_weightSpace_iff.mp hx j] at h1
  simp only [← Int.cast_smul_eq_zsmul ℂ, map_neg, map_smul, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : ((∑ i, (β + γ) i * b.A i j : ℤ) : ℂ) * killingForm ℂ L x y = 0 := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Int.cast_add] at h1 ⊢
    linear_combination (-1 : ℂ) * h1
  exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hj)

/-- For a vector of weight pairing non-negatively with the `i`-th coroot, the product
`(ad f i) (ad e i)` multiplies it by a non-negative real number. -/
theorem exists_lie_f_lie_e_eq_smul (i : ι) {β : ι → ℤ} (hβ : β ≠ 0)
    (ha : 0 ≤ ∑ l, β l * b.A l i) {y : L} (hy : y ∈ b.weightSpace β) (hy0 : y ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ⁅b.f i, ⁅b.e i, y⁆⁆ = (c : ℂ) • y := by
  classical
  obtain ⟨M, hM⟩ := (b.finite_setOf_weightSpace_ne_bot.image
    fun β => ∑ l, β l * b.A l i).bddAbove
  suffices key : ∀ (n : ℕ) (β : ι → ℤ), β ≠ 0 → 0 ≤ ∑ l, β l * b.A l i →
      (M - ∑ l, β l * b.A l i).toNat < n → ∀ y ∈ b.weightSpace β, y ≠ 0 →
      ∃ c : ℝ, 0 ≤ c ∧ ⁅b.f i, ⁅b.e i, y⁆⁆ = (c : ℂ) • y from
    key _ β hβ ha (Nat.lt_succ_self _) y hy hy0
  intro n
  induction n with
  | zero => intro β _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro β hβ ha hn y hy hy0
    by_cases he : ⁅b.e i, y⁆ = 0
    · exact ⟨0, le_rfl, by simp [he]⟩
    have hmem := b.lie_mem_weightSpace (b.e_mem_weightSpace i) hy
    have hsum : ∑ l, (Pi.single i 1 + β : ι → ℤ) l * b.A l i = 2 + ∑ l, β l * b.A l i := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      simp [Pi.single_apply, b.A_diag_eq_two_of_field]
    have hne : Pi.single i 1 + β ≠ 0 := fun h => by
      rw [h] at hsum
      simp at hsum
      omega
    have hle : ∑ l, (Pi.single i 1 + β : ι → ℤ) l * b.A l i ≤ M :=
      hM ⟨_, fun h => he ((Submodule.eq_bot_iff _).mp h _ hmem), rfl⟩
    obtain ⟨c, hc, hfe⟩ := ih _ hne (by rw [hsum]; omega) (by rw [hsum] at hle ⊢; omega) _ hmem he
    obtain ⟨a, ha'⟩ : ∃ a : ℕ, ∑ l, β l * b.A l i = a := Int.eq_ofNat_of_zero_le ha
    have hz : ⁅b.f i, ⁅b.e i, y⁆⁆ ∈ b.weightSpace β := by
      simpa using b.lie_mem_weightSpace (b.f_mem_weightSpace i) hmem
    obtain ⟨κ, hκ⟩ := b.exists_smul_eq_of_mem_weightSpace hβ hy hy0 hz
    have hef : ⁅b.e i, ⁅b.f i, ⁅b.e i, y⁆⁆⁆ = ((c + (a + 2) : ℝ) : ℂ) • ⁅b.e i, y⁆ := by
      rw [leibniz_lie, (b.sl2 i).lie_e_f, hfe, b.mem_weightSpace_iff.mp hmem i, hsum, ha',
        ← Int.cast_smul_eq_zsmul ℂ, ← add_smul]
      congr 1
      push_cast
      ring
    rw [hκ, lie_smul] at hef
    refine ⟨c + (a + 2), by positivity, ?_⟩
    rw [hκ, smul_left_injective ℂ he hef]

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
include hlie hτh in
/-- The conjugation negates weights. -/
theorem conjugation_mem_weightSpace {β : ι → ℤ} {x : L} (hx : x ∈ b.weightSpace β) :
    τ x ∈ b.weightSpace (-β) := fun j => by
  have h := hlie (b.h j) x
  rw [b.mem_weightSpace_iff.mp hx j, hτh, map_zsmul, neg_lie] at h
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_smul, h, neg_neg]

omit [IsKilling ℂ L] in
/-- `B (f i, e i)` is a positive real number. -/
theorem killingForm_f_e (i : ι) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ L (b.f i) (b.e i) = r := by
  classical
  have h1 := b.apply_h_of_lieInvariant (B := LieModule.traceForm ℂ L L)
    (LieModule.traceForm_lieInvariant ℂ L L) i (b.h' i)
  rw [baseSupp_apply_h', b.A_diag_eq_two_of_field, show ((b.h' i : H) : L) = b.h i from rfl,
    b.traceForm_h_h] at h1
  set G : ℝ := ∑ β ∈ b.finite_setOf_weightSpace_ne_bot.toFinset,
    (Module.finrank ℂ (b.weightSpace β) : ℝ) * ((∑ l, β l * b.A l i : ℤ) : ℝ) ^ 2 with hG
  have hpos : 0 < G := by
    have hne : b.weightSpace (Pi.single i 1) ≠ ⊥ := fun h =>
      (b.sl2 i).e_ne_zero ((Submodule.eq_bot_iff _).1 h _ (b.e_mem_weightSpace i))
    refine Finset.sum_pos' (fun β _ => by positivity) ⟨Pi.single i 1, by simpa using hne, ?_⟩
    have : ∑ l, (Pi.single i 1 : ι → ℤ) l * b.A l i = 2 := by
      simp [Pi.single_apply, b.A_diag_eq_two_of_field]
    rw [this]
    have := Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.1 h)
    positivity
  refine ⟨G / 2, by positivity, ?_⟩
  rw [hG]
  push_cast at h1 ⊢
  simp only [← sq] at h1
  exact eq_div_of_mul_eq two_ne_zero (by rw [mul_comm]; exact h1.symm)

include hlie hτe hτf in
/-- `B (x, τ x)` is a negative real number for a nonzero vector of a nonzero weight `β ≥ 0`. -/
theorem killingForm_conjugation_neg_of_nonneg :
    ∀ (β : ι → ℤ), 0 ≤ β → β ≠ 0 → ∀ x ∈ b.weightSpace β, x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) := by
  classical
  obtain ⟨C, hb, hC⟩ := b.exists_cartanDatum
  suffices key : ∀ (n : ℕ) (β : ι → ℤ), 0 ≤ β → β ≠ 0 → (∑ i, β i).toNat < n →
      ∀ x ∈ b.weightSpace β, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) from
    fun β h1 h2 => key _ β h1 h2 (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro β _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro β hβ hβ0 hn y hy hy0
    obtain ⟨i, hi, ha⟩ : ∃ i, 0 < β i ∧ 0 < ∑ l, β l * b.A l i := by
      by_contra h
      push Not at h
      refine (hC β hβ0).not_ge ?_
      unfold CartanDatum.rootNorm CartanDatum.form
      refine Finset.sum_nonpos fun i _ => ?_
      rcases (hβ i).lt_or_eq with hi | hi
      · refine mul_nonpos_of_nonneg_of_nonpos (hβ i)
          (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) ?_)
        rw [CartanDatum.toWeight_apply]
        simpa only [hb] using h i hi
      · simp [← hi]
    by_cases hsimple : β = Pi.single i 1
    · subst hsimple
      obtain ⟨c, rfl⟩ := b.exists_smul_eq_of_mem_weightSpace hβ0 (b.e_mem_weightSpace i)
        (b.sl2 i).e_ne_zero hy
      obtain ⟨r, hr, hrB⟩ := b.killingForm_f_e i
      refine ⟨r * Complex.normSq c, mul_pos hr (Complex.normSq_pos.2 (smul_ne_zero_iff.1 hy0).1),
        ?_⟩
      simp only [LinearMap.map_smulₛₗ, hτe, LinearMap.smul_apply, map_neg, smul_eq_mul,
        RingHom.id_apply, smul_neg]
      rw [LieModule.traceForm_comm ℂ L L (b.e i) (b.f i), hrB, Complex.ofReal_mul,
        ← Complex.mul_conj]
      ring
    have hz := b.lie_mem_weightSpace (b.f_mem_weightSpace i) hy
    obtain ⟨c, hc, hfe⟩ := b.exists_lie_f_lie_e_eq_smul i hβ0 ha.le hy hy0
    obtain ⟨a, ha'⟩ : ∃ a : ℕ, ∑ l, β l * b.A l i = a := Int.eq_ofNat_of_zero_le ha.le
    have ha0 : 0 < (a : ℝ) := by
      rw [ha'] at ha
      exact_mod_cast ha
    have hef : ⁅b.e i, ⁅b.f i, y⁆⁆ = ((c + a : ℝ) : ℂ) • y := by
      rw [leibniz_lie, (b.sl2 i).lie_e_f, hfe, b.mem_weightSpace_iff.mp hy i, ha',
        ← Int.cast_smul_eq_zsmul ℂ, ← add_smul]
      congr 1
      push_cast
      ring
    have hf0 : ⁅b.f i, y⁆ ≠ 0 := fun h => by
      rw [h, lie_zero, eq_comm, smul_eq_zero, Complex.ofReal_eq_zero] at hef
      rcases hef with h | h
      · linarith
      · exact hy0 h
    have hγ : 0 ≤ -Pi.single i 1 + β := fun l => by
      have := hβ l
      by_cases hl : l = i
      · subst hl
        simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, Pi.zero_apply]
        omega
      · simpa [Pi.single_eq_of_ne hl] using this
    have hγ0 : -Pi.single i 1 + β ≠ 0 := fun h => hsimple (neg_add_eq_zero.mp h).symm
    have hγn : (∑ l, (-Pi.single i 1 + β : ι → ℤ) l).toNat < n := by
      have h3 : (0 : ℤ) ≤ ∑ l, (-Pi.single i 1 + β : ι → ℤ) l :=
        Finset.sum_nonneg fun l _ => hγ l
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_pi_single', Finset.mem_univ, if_true] at h3 ⊢
      omega
    obtain ⟨r, hr, hrB⟩ := ih _ hγ hγ0 hγn _ hz hf0
    refine ⟨r / (c + a), by positivity, ?_⟩
    have h1 := LieModule.traceForm_apply_lie_apply ℂ L L ⁅b.f i, y⁆ (b.e i) (τ y)
    rw [hlie, hτf, neg_lie, map_neg, ← h1, ← lie_skew, hef, map_neg, LinearMap.neg_apply,
      neg_neg, map_smul, LinearMap.smul_apply, smul_eq_mul] at hrB
    have hca : ((c + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast at hrB hca ⊢
    field_simp
    linear_combination hrB

include hlie hτh hτe hτf in
/-- `B (x, τ x)` is a negative real number for a nonzero vector of a nonzero weight. -/
theorem killingForm_conjugation_neg_of_mem (hinv : ∀ x, τ (τ x) = x) {β : ι → ℤ} (hβ : β ≠ 0)
    {x : L} (hx : x ∈ b.weightSpace β) (hx0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) := by
  rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot
    (fun h => hx0 ((Submodule.eq_bot_iff _).mp h x hx)) with h | h
  · exact b.killingForm_conjugation_neg_of_nonneg τ hlie hτe hτf β h hβ x hx hx0
  · have hτx0 : τ x ≠ 0 := fun h => hx0 (by rw [← hinv x, h, map_zero])
    obtain ⟨r, hr, hrB⟩ := b.killingForm_conjugation_neg_of_nonneg τ hlie hτe hτf (-β)
      (neg_nonneg.mpr h) (neg_ne_zero.mpr hβ) (τ x)
      (b.conjugation_mem_weightSpace τ hlie hτh hx) hτx0
    rw [hinv, LieModule.traceForm_comm] at hrB
    exact ⟨r, hr, hrB⟩

omit [IsKilling ℂ L] in
include hτh in
/-- On the Cartan subalgebra `B (h, τ h)` is a negative real number. -/
theorem killingForm_conjugation_neg_of_mem_cartan {x : L} (hx : x ∈ H) (hx0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) := by
  classical
  have hx' : x ∈ Submodule.span ℂ (Set.range b.h) := by
    rwa [← b.coe_cartan_eq_span, LieSubalgebra.mem_toSubmodule]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx'
  set S := b.finite_setOf_weightSpace_ne_bot.toFinset
  let w : (ι → ℤ) → ℂ := fun β => ∑ j, c j * ((∑ l, β l * b.A l j : ℤ) : ℂ)
  refine ⟨∑ β ∈ S, (Module.finrank ℂ (b.weightSpace β) : ℝ) * Complex.normSq (w β), ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, ∑ j, c j * (b.A i j : ℂ) ≠ 0 := by
      by_contra h
      push Not at h
      refine hx0 ?_
      have hc : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero
        (M := (Int.castRingHom ℂ).mapMatrix b.A) (by
          rw [← RingHom.map_det]
          simpa using b.nondegen.det_ne_zero)
        (by ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using h i)
      simp [hc]
    have hne : b.weightSpace (Pi.single i 1) ≠ ⊥ := fun h =>
      (b.sl2 i).e_ne_zero ((Submodule.eq_bot_iff _).1 h _ (b.e_mem_weightSpace i))
    refine Finset.sum_pos' (fun β _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
      ⟨Pi.single i 1, by simpa [S] using hne, mul_pos ?_ (Complex.normSq_pos.2 ?_)⟩
    · exact_mod_cast Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.1 h)
    · simpa [w, Pi.single_apply] using hi
  · simp only [map_sum, LinearMap.map_smulₛₗ, hτh, LinearMap.sum_apply, LinearMap.smul_apply,
      map_neg, smul_eq_mul, smul_neg, RingHom.id_apply, killingForm]
    simp only [b.traceForm_h_h, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← Complex.mul_conj, w, map_sum, map_mul, map_intCast, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring

include hlie hτh hτe hτf in
/-- **Definiteness.**  `B (x, τ x)` is a negative real number for `x ≠ 0`. -/
theorem killingForm_conjugation_eq_neg (hinv : ∀ x, τ (τ x) = x) {x : L} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) := by
  classical
  have hmem : x ∈ ⨆ β, b.weightSpace β := by
    rw [b.iSup_weightSpace]
    exact Submodule.mem_top
  obtain ⟨p, hp, hpx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  have key : ∀ β ∈ p.support, ∃ r : ℝ, 0 < r ∧ killingForm ℂ L (p β) (τ (p β)) = -(r : ℂ) := by
    intro β hβ
    by_cases h0 : β = 0
    · subst h0
      refine b.killingForm_conjugation_neg_of_mem_cartan τ hτh ?_ (Finsupp.mem_support_iff.1 hβ)
      have := hp 0
      rwa [b.weightSpace_zero] at this
    · exact b.killingForm_conjugation_neg_of_mem τ hlie hτh hτe hτf hinv h0 (hp β)
        (Finsupp.mem_support_iff.1 hβ)
  choose! r hr hrB using key
  refine ⟨∑ β ∈ p.support, r β, Finset.sum_pos hr ?_, ?_⟩
  · rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hx (by simpa using hpx.symm)
  · rw [← hpx, Finsupp.sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.sum_eq_single β]
    · exact hrB β hβ
    · intro γ _ hγβ
      refine b.killingForm_eq_zero_of_add_ne_zero ?_ (hp γ)
        (b.conjugation_mem_weightSpace τ hlie hτh (hp β))
      rwa [← sub_eq_add_neg, sub_ne_zero]
    · exact fun h => absurd hβ h

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
/-- An element of the real span of the `h i` whose centraliser is `H`. -/
theorem exists_regular :
    ∃ c : ι → ℝ, ∀ x : L, ⁅∑ j, (c j : ℂ) • b.h j, x⁆ = 0 → x ∈ H := by
  classical
  have hu : IsUnit ((Int.castRingHom ℝ).mapMatrix b.A) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [← RingHom.map_det, isUnit_iff_ne_zero]
      simpa using b.nondegen.det_ne_zero)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu fun _ => (1 : ℝ)
  refine ⟨c, fun x hx => ?_⟩
  have hA : ∀ i, ∑ j, (c j : ℂ) * (b.A i j : ℂ) = 1 := fun i => by
    have h := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast] at h
    exact_mod_cast (Finset.sum_congr rfl fun j _ => mul_comm (c j) (b.A i j : ℝ)).trans h
  have hmem : x ∈ ⨆ β, b.weightSpace β := by
    rw [b.iSup_weightSpace]
    exact Submodule.mem_top
  obtain ⟨p, hp, hpx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  have hact : ∀ β, ⁅∑ j, (c j : ℂ) • b.h j, p β⁆ = ((∑ i, β i : ℤ) : ℂ) • p β := fun β => by
    rw [sum_lie]
    simp only [smul_lie, b.mem_weightSpace_iff.mp (hp β), ← Int.cast_smul_eq_zsmul ℂ,
      smul_smul, ← Finset.sum_smul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← mul_one (β i : ℂ), ← hA i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  let v : (ι → ℤ) → L := fun β => ((∑ i, β i : ℤ) : ℂ) • p β
  have hsum : ∑ β ∈ p.support, v β = 0 := by
    rw [← hpx, Finsupp.sum, lie_sum] at hx
    simpa only [hact] using hx
  have hzero : ∀ β ∈ p.support, v β = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 b.iSupIndep_weightSpace p.support
      v (fun β _ => Submodule.smul_mem _ _ (hp β)) hsum
  rw [← hpx, ← LieSubalgebra.mem_toSubmodule]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hβ0 := Finsupp.mem_support_iff.1 hβ
  have hs : ∑ i, β i = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hzero β hβ)).resolve_right hβ0)
  have : β = 0 := by
    rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot
      (fun h => hβ0 ((Submodule.eq_bot_iff _).mp h _ (hp β))) with h | h
    · exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hs i (Finset.mem_univ i)
    · exact funext fun i => (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h i).1 hs i (Finset.mem_univ i)
  rw [← b.weightSpace_zero, ← this]
  exact hp β

omit [Fintype ι] in
/-- A derivation that commutes with a conjugation is `ad` of one of its fixed points. -/
theorem exists_eq_ad_of_commutes (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆)
    (hinv : ∀ x, τ (τ x) = x) (D : L →ₗ[ℂ] L)
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) (hcomm : ∀ x, D (τ x) = τ (D x)) :
    ∃ z, τ z = z ∧ ∀ x, D x = ⁅z, x⁆ := by
  let D' : LieDerivation ℂ L L :=
    ⟨D, fun x y => by rw [hD, ← lie_skew y (D x), sub_neg_eq_add, add_comm]⟩
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad D'
  have hzx : ∀ x, D x = ⁅z, x⁆ := fun x => by
    have h := LieDerivation.congr_fun hz x
    simp only [LieDerivation.ad_apply_apply] at h
    exact h.symm
  refine ⟨z, ?_, hzx⟩
  have hc : τ z - z ∈ LieAlgebra.center ℂ L := fun x => by
    have h := hcomm (τ x)
    rw [hinv, hzx, hzx, hlie, hinv] at h
    rw [← lie_skew, sub_lie, ← h, sub_self, neg_zero]
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hc
  exact sub_eq_zero.1 hc

end LieAlgebra.Basis
