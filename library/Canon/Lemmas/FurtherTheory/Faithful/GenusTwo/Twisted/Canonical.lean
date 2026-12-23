/-
The zeros of a differential on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GeneralPoint
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.SerreDuality

/-!
# The zeros of a differential in genus two

The holomorphic differentials of a closed surface have no common zero, and if they form a space of
dimension two some differential has no more than two zeros.

## Main results

* `FurtherTheory.Faithful.exists_differentials_apply_ne_zero`: there is no common zero.
* `FurtherTheory.Faithful.exists_differentials_order_le`: a differential with two zeros.
-/

open Complex Set Filter Topology Module
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {x y z : ℂ}

/-- An invariant holomorphic one-form is a differential. -/
theorem exists_differentials_eqOn {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (hi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, φ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = φ z) :
    ∃ ω : differentials ι, EqOn ω.1 φ upperHalfPlaneSet := by
  refine ⟨⟨upperHalfPlaneSet.indicator φ, hφ.congr fun z hz => indicator_of_mem hz _,
    fun γ z hz => ?_, fun z hz => indicator_of_notMem hz _⟩, fun z hz => indicator_of_mem hz _⟩
  rw [indicator_of_mem (moebius_mem _ hz), indicator_of_mem hz, ← hi γ z hz,
    deriv_moebius_eq _ hz, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2
      (automorphyFactor_ne_zero _ hz)), mul_one]

/-- An invariant meromorphic one-form without poles is a differential. -/
theorem exists_differentials_eventuallyEq {q : ℂ → ℂ} (hq : MeromorphicOn q upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
      q (moebius (ι γ) w) * deriv (moebius (ι γ)) w = q w)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt q z) :
    ∃ ω : differentials ι, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ω.1 w = q w := by
  set p := toMeromorphicNFOn q upperHalfPlaneSet with hp
  have hpq : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, p w = q w := fun z hz =>
    hq.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hpa : ∀ z ∈ upperHalfPlaneSet, AnalyticAt ℂ p z := fun z hz =>
    ((meromorphicNFOn_toMeromorphicNFOn q upperHalfPlaneSet
      hz).meromorphicOrderAt_nonneg_iff_analyticAt).1 (by
        rw [meromorphicOrderAt_toMeromorphicNFOn hq hz]
        exact h0 z hz)
  have hinv' : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      p (moebius (ι γ) z) * deriv (moebius (ι γ)) z = p z := fun γ z hz => by
    have h1 : ContinuousAt (fun w => p (moebius (ι γ) w) * deriv (moebius (ι γ)) w - p w) z :=
      (((hpa _ (moebius_mem _ hz)).continuousAt.comp
        (analyticAt_moebius (ι γ) hz).1.continuousAt).mul
          (analyticAt_moebius (ι γ) hz).1.deriv.continuousAt).sub (hpa z hz).continuousAt
    have h2 : ∀ᶠ w in 𝓝[≠] z, p (moebius (ι γ) w) * deriv (moebius (ι γ)) w - p w = 0 := by
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hz).eventually (hpq _ (moebius_mem _ hz)),
        hpq z hz, hinv γ z hz] with w h1 h2 h3
      rw [h1, h2, h3, sub_self]
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm)))
  obtain ⟨ω, hω⟩ := exists_differentials_eqOn
    (fun z hz => (hpa z hz).differentiableAt.differentiableWithinAt) hinv'
  refine ⟨ω, fun z hz => ?_⟩
  filter_upwards [hpq z hz, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
    with w hw hwU
  exact (hω hwU).trans hw

/-- The product of an invariant function with a differential is a differential if it has no
poles. -/
theorem exists_differentials_eq_mul {f : ℂ → ℂ} {D : ℂ → ℤ} (hf : IsMultiplicative ι 1 D f)
    (ω : differentials ι)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (D z : WithTop ℤ) + meromorphicOrderAt ω.1 z) :
    ∃ ω' : differentials ι, (∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ω'.1 w = f w * ω.1 w) ∧
      ∀ z ∈ upperHalfPlaneSet,
        meromorphicOrderAt ω'.1 z = (D z : WithTop ℤ) + meromorphicOrderAt ω.1 z := by
  have h1 : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt (f * ω.1) z =
      (D z : WithTop ℤ) + meromorphicOrderAt ω.1 z := fun z hz => by
    rw [meromorphicOrderAt_mul (hf.meromorphicOn z hz)
      (analyticAt_differentials ω hz).meromorphicAt, hf.order_eq z hz]
  obtain ⟨ω', hω'⟩ := exists_differentials_eventuallyEq (ι := ι) (q := f * ω.1)
    (fun z hz => (hf.meromorphicOn z hz).mul (analyticAt_differentials ω hz).meromorphicAt)
    (fun γ z hz => by
      filter_upwards [hf.apply_moebius γ z hz,
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwU
      rw [Pi.mul_apply, Pi.mul_apply, hw, MonoidHom.one_apply, Circle.coe_one, one_mul, mul_assoc,
        differentials_moebius_mul_deriv ω γ hwU]) fun z hz => by rw [h1 z hz]; exact h0 z hz
  exact ⟨ω', hω', fun z hz => by rw [← h1 z hz, meromorphicOrderAt_congr (hω' z hz)]⟩

/-- A differential that is not zero has a finite order at every point. -/
theorem meromorphicOrderAt_differentials_ne_top {ω : differentials ι} (hω : ω ≠ 0)
    (hz : z ∈ upperHalfPlaneSet) : meromorphicOrderAt ω.1 z ≠ ⊤ := fun h => hω (by
  have h1 : ω.1 =ᶠ[𝓝 z] 0 := (analyticAt_differentials ω hz).frequently_zero_iff_eventually_zero.1
    (meromorphicOrderAt_eq_top_iff.1 h).frequently
  have h0 : AnalyticOnNhd ℂ ω.1 upperHalfPlaneSet := fun z => analyticAt_differentials ω
  have h2 := h0.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz h1
  exact Subtype.ext (funext fun w => by
    by_cases hw : w ∈ upperHalfPlaneSet
    exacts [h2 hw, ω.2.2.2 w hw]))

/-- A differential with a positive order vanishes. -/
theorem differentials_eq_zero_of_one_le {ω : differentials ι} (hz : z ∈ upperHalfPlaneSet)
    (h : 1 ≤ meromorphicOrderAt ω.1 z) : ω.1 z = 0 := by
  have h1 := tendsto_zero_of_meromorphicOrderAt_pos (zero_lt_one.trans_le h)
  exact tendsto_nhds_unique ((analyticAt_differentials ω hz).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) h1

/-- **The differentials have no common zero.** -/
theorem exists_differentials_apply_ne_zero (h : IsProperCocompact ι) [Nontrivial (differentials ι)]
    (hx : x ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) x = x → γ = 1) :
    ∃ ω : differentials ι, ω.1 x ≠ 0 := by
  by_contra! hall
  obtain ⟨D, f, hf, hDx, hD⟩ := exists_isMultiplicative_of_eq_zero (F := (1 : Γ →* Circle)) h hx
    hfree fun φ hφ hφi => by
      obtain ⟨ω, hω⟩ := exists_differentials_eqOn (ι := ι) hφ (by simpa using hφi)
      rw [← hω hx, hall ω]
  rw [inv_one] at hf
  -- a differential of minimal order
  have hex : ∃ n : ℕ, ∃ ω : differentials ι, meromorphicOrderAt ω.1 x = (n : ℤ) := by
    obtain ⟨ω, hω⟩ := exists_ne (0 : differentials ι)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (meromorphicOrderAt_differentials_ne_top hω hx)
    have h0 := (analyticAt_differentials ω hx).meromorphicOrderAt_nonneg
    rw [← hn] at h0
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast h0 : 0 ≤ n)
    exact ⟨m, ω, hn.symm⟩
  classical
  obtain ⟨ω, hω⟩ := Nat.find_spec hex
  have hpos : ∀ z ∈ upperHalfPlaneSet, (∃ γ, moebius (ι γ) x = z) →
      1 ≤ meromorphicOrderAt ω.1 z := fun z hz ⟨γ, hγ⟩ =>
    one_le_meromorphicOrderAt_differentials hz (hγ ▸ differentials_moebius_eq_zero ω γ hx (hall ω))
  obtain ⟨ω', -, hω'⟩ := exists_differentials_eq_mul hf ω fun z hz => by
    by_cases hn : ∃ γ, moebius (ι γ) x = z
    · have h1 := hD z hz
      rw [orbitDivisor_of_mem hn] at h1
      calc (0 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) + (1 : ℤ) := by norm_cast
        _ ≤ _ := add_le_add (by exact_mod_cast (by omega : -1 ≤ D z)) (hpos z hz hn)
    · have h1 := hD z hz
      rw [orbitDivisor_of_notMem hn, add_zero] at h1
      exact add_nonneg (by exact_mod_cast h1)
        (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg
  have h1 := hω' x hx
  have h2 := hpos x hx ⟨1, by rw [map_one, moebius_one hx]⟩
  rw [hω] at h1 h2
  have h3 : (1 : ℤ) ≤ (Nat.find hex : ℤ) := by exact_mod_cast h2
  rw [hDx] at h1
  refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨ω', ?_⟩
  rw [h1]
  norm_cast
  omega

/-- In dimension two a second differential determines all others with given one. -/
theorem exists_eq_smul_add_smul (h2 : finrank ℂ (differentials ι) = 2) {ω ω' : differentials ι}
    (hω : ω ≠ 0) (hx : ω.1 x = 0) (hx' : ω'.1 x ≠ 0) (φ : differentials ι) :
    ∃ a b : ℂ, φ = a • ω + b • ω' := by
  have := finite_of_finrank_pos (by omega : 0 < finrank ℂ (differentials ι))
  have hli : LinearIndependent ℂ ![ω, ω'] := LinearIndependent.pair_iff.2 fun a b hab => by
    have h1 : a * ω.1 x + b * ω'.1 x = 0 := congrFun (congrArg Subtype.val hab) x
    rw [hx, mul_zero, zero_add, mul_eq_zero, or_iff_left hx'] at h1
    rw [h1, zero_smul, add_zero, smul_eq_zero, or_iff_left hω] at hab
    exact ⟨hab, h1⟩
  have h3 := hli.span_eq_top_of_card_eq_finrank' (by simp [h2])
  have h4 : φ ∈ Submodule.span ℂ (Set.range ![ω, ω']) := h3 ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union, Submodule.mem_span_pair] at h4
  obtain ⟨a, b, hab⟩ := h4
  exact ⟨a, b, hab.symm⟩

/-- In dimension two some differential has a simple zero. -/
theorem exists_differentials_order_eq_one (h2 : finrank ℂ (differentials ι) = 2) :
    ∃ x ∈ upperHalfPlaneSet, ∃ ω : differentials ι, meromorphicOrderAt ω.1 x = 1 := by
  have := finite_of_finrank_pos (by omega : 0 < finrank ℂ (differentials ι))
  let e := finBasisOfFinrankEq ℂ (differentials ι) h2
  have hli : LinearIndependent ℂ ![e 0, e 1] := by
    convert e.linearIndependent
    ext i
    fin_cases i <;> rfl
  obtain ⟨z, hz, hW⟩ := exists_wronskian_ne_zero hli
  have h0 := (analyticAt_differentials (e 0) hz).differentiableAt
  have h1 := (analyticAt_differentials (e 1) hz).differentiableAt
  refine ⟨z, hz, (e 0).1 z • e 1 - (e 1).1 z • e 0, ?_⟩
  rw [(analyticAt_differentials _ hz).meromorphicOrderAt_eq,
    (analyticAt_differentials _ hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
  · rfl
  · change (e 0).1 z * (e 1).1 z - (e 1).1 z * (e 0).1 z = 0
    ring
  · change deriv (fun w => (e 0).1 z * (e 1).1 w - (e 1).1 z * (e 0).1 w) z ≠ 0
    rwa [deriv_fun_sub (h1.const_mul _) (h0.const_mul _), deriv_const_mul_field,
      deriv_const_mul_field]

/-- A differential with a simple zero has another zero. -/
theorem exists_differentials_eq_zero_of_order_eq_one (h : IsProperCocompact ι)
    [Nontrivial (differentials ι)] (hx : x ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) x = x → γ = 1) {ω : differentials ι}
    (hω : meromorphicOrderAt ω.1 x = 1) :
    ∃ y ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) x = y) ∧ ω.1 y = 0 := by
  by_contra! hn
  obtain ⟨ω', hω'⟩ := exists_differentials_apply_ne_zero h hx hfree
  have ha : ∀ ω : differentials ι, ∀ z ∈ upperHalfPlaneSet, MeromorphicAt ω.1 z := fun ω z hz =>
    (analyticAt_differentials ω hz).meromorphicAt
  have h0 : ∀ ω : differentials ι, ∀ z ∈ upperHalfPlaneSet, ω.1 z ≠ 0 →
      meromorphicOrderAt ω.1 z = 0 := fun ω z hz hne => by
    rw [(analyticAt_differentials ω hz).meromorphicOrderAt_eq,
      (analyticAt_differentials ω hz).analyticOrderAt_eq_zero.2 hne]
    rfl
  refine meromorphicOrderAt_mul_differentials_ne h (f := ω'.1 / ω.1)
    (fun z hz => (ha ω' z hz).div (ha ω z hz)) (fun γ z hz => ?_) ω' hx hfree
    (fun z hz hzx => ?_) ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
    rw [Pi.div_apply, Pi.div_apply, ← differentials_moebius_mul_deriv ω' γ hw,
      ← differentials_moebius_mul_deriv ω γ hw, mul_div_mul_right _ _ (analyticAt_moebius _ hw).2]
  · rw [meromorphicOrderAt_div (ha ω' z hz) (ha ω z hz), h0 ω z hz (hn z hz (not_exists.1 hzx)),
      sub_zero]
    exact add_nonneg (analyticAt_differentials ω' hz).meromorphicOrderAt_nonneg
      (analyticAt_differentials ω' hz).meromorphicOrderAt_nonneg
  · rw [meromorphicOrderAt_div (ha ω' x hx) (ha ω x hx), h0 ω' x hx hω', hω]
    rfl

/-- **A differential with no more than two zeros** on a surface of genus two. -/
theorem exists_differentials_order_le (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) :
    ∃ ω : differentials ι, ∃ x ∈ upperHalfPlaneSet, ∃ y ∈ upperHalfPlaneSet,
      ∀ z ∈ upperHalfPlaneSet,
        meromorphicOrderAt ω.1 z ≤ ((orbitDivisor ι x z + orbitDivisor ι y z : ℤ) : WithTop ℤ) := by
  have := nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ (differentials ι))
  obtain ⟨x, hx, ω, hω⟩ := exists_differentials_order_eq_one h2
  have hne : ω ≠ 0 := by
    rintro rfl
    have h0 : meromorphicOrderAt (0 : differentials ι).1 x = ⊤ :=
      meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun z => rfl)
    exact WithTop.top_ne_one (h0.symm.trans hω)
  have hωx : ω.1 x = 0 := differentials_eq_zero_of_one_le hx hω.ge
  obtain ⟨y, hy, hxy, hωy⟩ := exists_differentials_eq_zero_of_order_eq_one h hx (hfree · x hx) hω
  obtain ⟨ω', hω'⟩ := exists_differentials_apply_ne_zero h hx (hfree · x hx)
  have hspan := exists_eq_smul_add_smul h2 hne hωx hω'
  -- no zero of the first differential is one of the second
  have hcom : ∀ z ∈ upperHalfPlaneSet, ω.1 z = 0 → ω'.1 z ≠ 0 := fun z hz h1 h3 => by
    obtain ⟨φ, hφ⟩ := exists_differentials_apply_ne_zero h hz (hfree · z hz)
    obtain ⟨a, b, rfl⟩ := hspan φ
    refine hφ ?_
    change a * ω.1 z + b * ω'.1 z = 0
    rw [h1, h3, mul_zero, mul_zero, add_zero]
  obtain ⟨D, f, hf, hDx, hDy, hD⟩ := exists_isMultiplicative_of_add_eq_zero
    (F := (1 : Γ →* Circle)) h hx hy hxy hfree (a := ω'.1 y) (b := -ω'.1 x) (hcom y hy hωy)
    (neg_ne_zero.2 hω') fun φ hφ hφi => by
      obtain ⟨θ, hθ⟩ := exists_differentials_eqOn (ι := ι) hφ (by simpa using hφi)
      obtain ⟨a, b, rfl⟩ := hspan θ
      rw [← hθ hx, ← hθ hy]
      change ω'.1 y * (a * ω.1 x + b * ω'.1 x) + -ω'.1 x * (a * ω.1 y + b * ω'.1 y) = 0
      rw [hωx, hωy]
      ring
  rw [inv_one] at hf
  have hle : ∀ z ∈ upperHalfPlaneSet, ((orbitDivisor ι x z + orbitDivisor ι y z : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt ω.1 z := fun z hz => by
    by_cases hzx : ∃ γ, moebius (ι γ) x = z
    · rw [orbitDivisor_of_mem hzx, orbitDivisor_of_notMem fun hzy =>
        hxy (exists_moebius_trans hx hzx (exists_moebius_symm hy hzy))]
      obtain ⟨γ, rfl⟩ := hzx
      exact one_le_meromorphicOrderAt_differentials hz (differentials_moebius_eq_zero ω γ hx hωx)
    · rw [orbitDivisor_of_notMem hzx, zero_add]
      by_cases hzy : ∃ γ, moebius (ι γ) y = z
      · rw [orbitDivisor_of_mem hzy]
        obtain ⟨γ, rfl⟩ := hzy
        exact one_le_meromorphicOrderAt_differentials hz (differentials_moebius_eq_zero ω γ hy hωy)
      · rw [orbitDivisor_of_notMem hzy]
        exact (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg
  obtain ⟨ω'', -, hω''⟩ := exists_differentials_eq_mul hf ω fun z hz => by
    have h3 := hD z hz
    calc (0 : WithTop ℤ) ≤ ((D z + (orbitDivisor ι x z + orbitDivisor ι y z) : ℤ) : WithTop ℤ) := by
          exact_mod_cast (by omega)
      _ ≤ _ := by
        rw [WithTop.coe_add]
        exact add_le_add le_rfl (hle z hz)
  obtain ⟨a, b, hab⟩ := hspan ω''
  have hb : b ≠ 0 := by
    rintro rfl
    have h3 : ω''.1 x = 0 := by
      rw [hab]
      change a * ω.1 x + 0 * ω'.1 x = 0
      rw [hωx]
      ring
    have h4 := one_le_meromorphicOrderAt_differentials hx h3
    rw [hω'' x hx, hDx, hω] at h4
    exact absurd h4 (by decide)
  refine ⟨ω, x, hx, y, hy, fun z hz => ?_⟩
  by_contra hlt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (meromorphicOrderAt_differentials_ne_top hne hz)
  rw [not_le, ← hm, WithTop.coe_lt_coe] at hlt
  have h3 := hD z hz
  have h4 := orbitDivisor_nonneg (ι := ι) x z
  have h5 := orbitDivisor_nonneg (ι := ι) y z
  have h6 : ω.1 z = 0 := differentials_eq_zero_of_one_le hz (by
    rw [← hm]
    exact_mod_cast (by omega : 1 ≤ m))
  have h7 : ω''.1 z = 0 := differentials_eq_zero_of_one_le hz (by
    rw [hω'' z hz, ← hm]
    exact_mod_cast (by omega : 1 ≤ D z + m))
  rw [hab] at h7
  change a * ω.1 z + b * ω'.1 z = 0 at h7
  rw [h6, mul_zero, zero_add, mul_eq_zero, or_iff_right hb] at h7
  exact hcom z hz h6 h7

end FurtherTheory.Faithful
