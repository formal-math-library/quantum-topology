/-
Lemmas only: infinity homology over the integers that is one tower up to torsion of odd order.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.HomogeneousComponents
import Canon.Lemmas.FloerTheory.InfinityIntegral.OneTower
import Canon.Lemmas.HeegaardFloer.TowerDuality

/-!
# One rational tower

The correction term reads only classes of infinite order, so of `HF^∞` over the integers it needs
three things: no class has order two, some class is not twice a class, and any two homogeneous ones
of infinite order agree up to scalars and powers of `U`.  These hold as soon as the folded complex
modulo two has homology of dimension one, with no input at the odd primes.

## Main definitions

* `FloerTheory.RationalTower.IsRationalTower c M`: the three properties.

## Main results

* `FloerTheory.RationalTower.IsRationalTower.of_folded_two`: they follow from the prime two.
* `FloerTheory.RationalTower.IsRationalTower.exists_two_smul_eq`: torsion classes are doubles.
* `FloerTheory.RationalTower.IsRationalTower.exists_folded_generator`: one rational folded class.
-/

open scoped Polynomial
open Polynomial Module HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology
open FloerTheory.CorrectionTerm

noncomputable section

namespace FloerTheory.RationalTower

variable {G : Type*}

/-- The infinity homology of integral counts is one tower up to torsion of odd order: no element
has order two, some element is not twice one, and two homogeneous ones of infinite order differ
by scalars and powers of `U`. -/
structure IsRationalTower (c : G → G → ℤ → ℤ) (M : G → ℤ) : Prop where
  /-- No element of order two. -/
  two_torsionFree : ∀ h : levelHomology c Flavour.infinity.levels,
    (C (2 : ℤ) : ℤ[X]) • h = 0 → h = 0
  /-- An element that is not twice one. -/
  exists_undoubled : ∃ h : levelHomology c Flavour.infinity.levels,
    ∀ z, (C (2 : ℤ) : ℤ[X]) • z ≠ h
  /-- Rank one over the Laurent polynomials. -/
  dependent : ∀ {n k : ℤ} {h g : levelHomology c Flavour.infinity.levels},
    h ∈ piece c M .infinity n → g ∈ piece c M .infinity k →
    (∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • h ≠ 0) → (∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • g ≠ 0) →
    ∃ (p q : ℤ) (i l : ℕ), p ≠ 0 ∧ q ≠ 0 ∧ n - 2 * i = k - 2 * l ∧
      (C p * X ^ i : ℤ[X]) • h = (C q * X ^ l : ℤ[X]) • g

variable [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ}

/-- The powers of `U` are injective on the infinity homology. -/
theorem eq_zero_of_pow_smul {R : Type*} [CommRing R] {c : G → G → ℤ → R} (H : IsGradedBy c M)
    (i : ℕ) {h : levelHomology c Flavour.infinity.levels} (h0 : (X ^ i : R[X]) • h = 0) :
    h = 0 := by
  induction i generalizing h with
  | zero => simpa using h0
  | succ i ih =>
    rw [pow_succ, mul_smul] at h0
    exact (X_smul_bijective_infinity H.finite H.eq_zero_of_neg).1
      ((ih h0).trans (smul_zero _).symm)

omit [Finite G] in
/-- A class of odd order is twice a class; a class of finite order has odd order when none has
order two. -/
theorem IsRationalTower.exists_two_smul_eq (hQ : IsRationalTower c M) {r : ℤ} (hr : r ≠ 0)
    {h : levelHomology c Flavour.infinity.levels} (h0 : (C r : ℤ[X]) • h = 0) :
    ∃ h', (C (2 : ℤ) : ℤ[X]) • h' = h := by
  induction hn : r.natAbs using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rcases Int.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · refine ih s.natAbs (by omega) (r := s) (by omega) (hQ.two_torsionFree _ ?_) rfl
      rwa [smul_smul, ← map_mul, show (2 : ℤ) * s = s + s by ring]
    · refine ⟨(C (-s) : ℤ[X]) • h, ?_⟩
      rw [smul_smul, ← map_mul, show (2 : ℤ) * -s = 1 - (2 * s + 1) by ring, map_sub, map_one,
        sub_smul, h0, one_smul, sub_zero]

omit [Finite G] in
/-- An element of infinite order. -/
theorem IsRationalTower.exists_free (hQ : IsRationalTower c M) :
    ∃ h : levelHomology c Flavour.infinity.levels, ∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • h ≠ 0 := by
  obtain ⟨h, hh⟩ := hQ.exists_undoubled
  refine ⟨h, fun r hr h0 => ?_⟩
  obtain ⟨z, hz⟩ := hQ.exists_two_smul_eq hr h0
  exact hh z hz

/-- A scalar kills a homogeneous class exactly if it carries the folding of a cycle in the class
to a boundary. -/
theorem C_smul_eq_zero_iff (H : IsGradedBy c M) {n : ℤ}
    {v : G × Flavour.infinity.levels →₀ ℤ} {hv : levelDifferential c Flavour.infinity.levels v = 0}
    (hn : cycleClass (H.commute .infinity) v hv ∈ piece c M .infinity n) (r : ℤ) :
    (C r : ℤ[X]) • cycleClass (H.commute .infinity) v hv = 0 ↔
      r • Finsupp.lmapDomain ℤ ℤ (Prod.fst : G × Flavour.infinity.levels → G) v ∈
        LinearMap.range (foldedDifferential c) := by
  classical
  obtain ⟨v', hv', hs, heq⟩ := exists_of_mem_piece (H.commute .infinity) hn
  obtain ⟨w, hw⟩ := sub_mem_range (H.commute .infinity) heq.symm
  have hfold : Finsupp.lmapDomain ℤ ℤ (Prod.fst : G × Flavour.infinity.levels → G) v -
      Finsupp.lmapDomain ℤ ℤ Prod.fst v' ∈ LinearMap.range (foldedDifferential c) :=
    ⟨Finsupp.lmapDomain ℤ ℤ Prod.fst w,
      by rw [← mapDomain_fst_levelDifferential H, hw, map_sub]⟩
  have hiff : r • Finsupp.lmapDomain ℤ ℤ (Prod.fst : G × Flavour.infinity.levels → G) v ∈
      LinearMap.range (foldedDifferential c) ↔
      r • Finsupp.lmapDomain ℤ ℤ (Prod.fst : G × Flavour.infinity.levels → G) v' ∈
        LinearMap.range (foldedDifferential c) := by
    have h := Submodule.smul_mem _ r hfold
    rw [smul_sub] at h
    exact ⟨fun h₁ => by simpa using sub_mem h₁ h, fun h₁ => by simpa using add_mem h h₁⟩
  rw [← heq, C_smul_cycleClass, cycleClass_eq_zero, hiff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨Finsupp.lmapDomain ℤ ℤ Prod.fst u,
      by rw [← mapDomain_fst_levelDifferential H, hu, map_smul]⟩
  · rintro ⟨u, hu⟩
    let u' := u.filter fun x => (2 : ℤ) ∣ n + 1 - M x
    have hu' : u' ∈ Finsupp.supported ℤ ℤ {x | 2 ∣ n + 1 - M x} :=
      (Finsupp.mem_supported' ℤ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
    have hd := differential_mem H (lift_mem (M := M) hu')
    rw [add_sub_cancel_right] at hd
    refine ⟨liftDegree M (n + 1) u', eq_of_fold_eq hd (Submodule.smul_mem _ r hs) ?_⟩
    rw [mapDomain_fst_levelDifferential H, fold_lift, folded_filter H, hu, add_sub_cancel_right,
      map_smul]
    exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx =>
      Submodule.smul_mem _ r (fold_mem hs) (Finsupp.mem_support_iff.2 hx)

/-- **One rational tower from the prime two**: integral counts that square to zero whose folded
complex modulo two has homology of dimension one. -/
theorem IsRationalTower.of_folded_two (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hq : finrank (ZMod 2) (LinearMap.ker (foldedDifferential fun x y n => (c x y n : ZMod 2))) =
      finrank (ZMod 2)
        (LinearMap.range (foldedDifferential fun x y n => (c x y n : ZMod 2))) + 1) :
    IsRationalTower c M := by
  classical
  have := Fintype.ofFinite G
  have hd := foldedDifferential_foldedDifferential H hsq
  let dq : ∀ q : ℕ, Module.End (ZMod q) (G →₀ ZMod q) := fun q =>
    foldedDifferential fun x y n => (c x y n : ZMod q)
  have hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (foldedDifferential c v) :=
    foldedDifferential_reduceModulo H
  set d := foldedDifferential c
  let Q := ↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Module.Finite ℤ (LinearMap.ker d) := Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
  have hle : LinearMap.range d ≤ LinearMap.ker d := LinearMap.range_le_ker_iff.2 (LinearMap.ext hd)
  have hrank : finrank ℤ Q = 1 := by
    have h₁ : finrank ℤ Q + finrank ℤ ((LinearMap.range d).submoduleOf (LinearMap.ker d)) =
        finrank ℤ (LinearMap.ker d) :=
      Submodule.finrank_quotient_add_finrank _
    rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at h₁
    have h₂ : finrank ℤ (LinearMap.range d) + finrank ℤ (LinearMap.ker d) = Nat.card G := by
      rw [← LinearEquiv.finrank_eq d.quotKerEquivRange, Submodule.finrank_quotient_add_finrank,
        Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
    have := (two_mul_finrank_range hd hdq hq).2
    omega
  have hmk : ∀ {w : G →₀ ℤ} (hw : d w = 0) (r : ℤ),
      r • (Submodule.Quotient.mk ⟨w, hw⟩ : Q) = 0 ↔ r • w ∈ LinearMap.range d := fun hw r => by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rfl
  have hpair : ∀ {v u : G →₀ ℤ}, d v = 0 → d u = 0 →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • v + b • u ∈ LinearMap.range d := by
    intro v u hv hu
    have hdep : ¬ LinearIndependent ℤ
        ![(Submodule.Quotient.mk ⟨v, hv⟩ : Q), Submodule.Quotient.mk ⟨u, hu⟩] := fun hli => by
      have := hli.fintype_card_le_finrank
      rw [hrank, Fintype.card_fin] at this
      omega
    rw [LinearIndependent.pair_iff] at hdep
    push Not at hdep
    obtain ⟨a, b, hab, hne⟩ := hdep
    refine ⟨a, b, or_iff_not_imp_left.2 fun ha => hne (not_not.1 ha), ?_⟩
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero] at hab
    exact hab
  refine ⟨fun h h0 => ?_, ?_, fun {n k h g} hn hk hh hg => ?_⟩
  · obtain ⟨s, hs⟩ := exists_sum_component H .infinity h
    rw [← hs]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h2 : (C (2 : ℤ) : ℤ[X]) • component H .infinity m h = 0 := by
      have := component_monomial_smul H .infinity (2 : ℤ) 0 m h
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero] at this
      rw [← this, h0, map_zero]
    obtain ⟨v, hv, -, hve⟩ :=
      exists_of_mem_piece (H.commute .infinity) (component_mem H .infinity m h)
    have hmem := component_mem H .infinity m h
    rw [← hve] at h2 hmem ⊢
    have h1 := (C_smul_eq_zero_iff H hmem 2).1 h2
    have h := (C_smul_eq_zero_iff H hmem 1).2
      (by rw [one_smul]; exact mem_range_of_prime_smul hd hdq hq (by exact_mod_cast h1))
    rwa [map_one, one_smul] at h
  · obtain ⟨w₂, hw₂, hw₂ne⟩ : ∃ w₂, dq 2 w₂ = 0 ∧ w₂ ∉ LinearMap.range (dq 2) := by
      by_contra! hall
      have := Submodule.finrank_mono (show LinearMap.ker (dq 2) ≤ LinearMap.range (dq 2) from hall)
      have : finrank (ZMod 2) (LinearMap.ker (dq 2)) =
          finrank (ZMod 2) (LinearMap.range (dq 2)) + 1 := hq
      omega
    obtain ⟨w, rfl⟩ := reduceModulo_surjective 2 w₂
    rw [hdq] at hw₂
    obtain ⟨x, hx⟩ := exists_smul_of_reduceModulo_eq_zero hw₂
    obtain ⟨y, hy⟩ := mem_range_of_prime_smul hd hdq hq (w := x) ⟨w, hx⟩
    set w' := w - (2 : ℤ) • y with hw'def
    have hw' : d w' = 0 := by rw [hw'def, map_sub, map_smul, hy, hx]; simp
    have hred : ∀ z, reduceModulo (G := G) 2 ((2 : ℤ) • z) = 0 := fun z => by
      rw [map_smul, ← Int.cast_smul_eq_zsmul (ZMod 2), show ((2 : ℤ) : ZMod 2) = 0 from rfl,
        zero_smul]
    by_contra hall
    push Not at hall
    have hpart : ∀ k : ℤ, ∃ z, (w'.filter fun x => (2 : ℤ) ∣ k - M x) - (2 : ℤ) • z ∈
        LinearMap.range d := fun k => by
      have hs : (w'.filter fun x => (2 : ℤ) ∣ k - M x) ∈
          Finsupp.supported ℤ ℤ {x | 2 ∣ k - M x} :=
        (Finsupp.mem_supported' ℤ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
      have hv := differential_lift H hs (folded_filter_cycle H k hw')
      obtain ⟨z, hz⟩ := hall (cycleClass (H.commute .infinity) _ hv)
      obtain ⟨z', hz', rfl⟩ := exists_cycleClass_eq (H.commute .infinity) z
      have := fold_sub_mem_range H (P := 1) (hw := hv) (hz := hz') (Q := C (2 : ℤ))
        (by rw [one_smul]; exact hz.symm)
      rw [eval_one, one_smul, eval_C, fold_lift] at this
      exact ⟨_, this⟩
    obtain ⟨z₀, h₀⟩ := hpart 0
    obtain ⟨z₁, h₁⟩ := hpart 1
    obtain ⟨u, hu⟩ := add_mem h₀ h₁
    refine hw₂ne ⟨reduceModulo 2 u, ?_⟩
    have hsplit : (w'.filter fun x => (2 : ℤ) ∣ 0 - M x) - (2 : ℤ) • z₀ +
        ((w'.filter fun x => (2 : ℤ) ∣ 1 - M x) - (2 : ℤ) • z₁) =
          w - ((2 : ℤ) • y + (2 : ℤ) • z₀ + (2 : ℤ) • z₁) := by
      ext x
      simp only [hw'def, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.filter_apply]
      by_cases hx : (2 : ℤ) ∣ 0 - M x
      · rw [if_pos hx, if_neg (by omega)]
        ring
      · rw [if_neg hx, if_pos (by omega)]
        ring
    rw [hdq, hu, hsplit, map_sub, map_add, map_add, hred, hred, hred, add_zero, add_zero, sub_zero]
  · obtain ⟨v, hv, hvs, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hn
    obtain ⟨u, hu, hus, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hk
    have hv' : d (Finsupp.lmapDomain ℤ ℤ Prod.fst v) = 0 := by
      rw [← mapDomain_fst_levelDifferential H, hv, map_zero]
    have hu' : d (Finsupp.lmapDomain ℤ ℤ Prod.fst u) = 0 := by
      rw [← mapDomain_fst_levelDifferential H, hu, map_zero]
    obtain ⟨a, b, hne, hab⟩ := hpair hv' hu'
    have hv₀ : ∀ r : ℤ, r • Finsupp.lmapDomain ℤ ℤ Prod.fst v ∈ LinearMap.range d → r = 0 :=
      fun r h => by_contra fun hr => hh r hr ((C_smul_eq_zero_iff H hn r).2 h)
    have hu₀ : ∀ r : ℤ, r • Finsupp.lmapDomain ℤ ℤ Prod.fst u ∈ LinearMap.range d → r = 0 :=
      fun r h => by_contra fun hr => hg r hr ((C_smul_eq_zero_iff H hk r).2 h)
    have ha : a ≠ 0 := fun ha => by
      rw [ha, zero_smul, zero_add] at hab
      exact hne.elim (· ha) (· (hu₀ b hab))
    have hb : b ≠ 0 := fun hb => by
      rw [hb, zero_smul, add_zero] at hab
      exact ha (hv₀ a hab)
    obtain ⟨m, hm⟩ : (2 : ℤ) ∣ n - k := by
      by_contra hodd
      obtain ⟨w, hw⟩ := hab
      refine ha (hv₀ a ⟨w.filter fun x => (2 : ℤ) ∣ n + 1 - M x, ?_⟩)
      rw [folded_filter H, hw, Finsupp.filter_add, add_sub_cancel_right,
        (Finsupp.filter_eq_self_iff (fun x => (2 : ℤ) ∣ n - M x) _).2 fun x hx =>
          Submodule.smul_mem _ a (fold_mem hvs) (Finsupp.mem_support_iff.2 hx),
        (Finsupp.filter_eq_zero_iff (fun x => (2 : ℤ) ∣ n - M x) _).2 fun x hx => ?_, add_zero]
      by_contra hne'
      have : (2 : ℤ) ∣ k - M x :=
        Submodule.smul_mem _ b (fold_mem hus) (Finsupp.mem_support_iff.2 hne')
      omega
    refine ⟨a, -b, m.toNat, (-m).toNat, ha, neg_ne_zero.2 hb, by omega, ?_⟩
    obtain ⟨v', hv'c, hev, hfv⟩ := exists_smul_cycleClass H (C a * X ^ m.toNat) v hv
    obtain ⟨u', hu'c, heu, hfu⟩ := exists_smul_cycleClass H (C b * X ^ (-m).toNat) u hu
    rw [map_neg, neg_mul]
    refine Eq.trans (eq_neg_of_add_eq_zero_left ?_) (neg_smul _ _).symm
    have hp := add_mem (monomial_smul_mem_piece H .infinity hn a m.toNat)
      (show (C b * X ^ (-m).toNat : ℤ[X]) • cycleClass (H.commute .infinity) u hu ∈
          piece c M .infinity (n - 2 * m.toNat) by
        have := monomial_smul_mem_piece H .infinity hk b (-m).toNat
        rwa [show k - 2 * ((-m).toNat : ℤ) = n - 2 * m.toNat by omega] at this)
    have hsum := (congrArg₂ (· + ·) hev heu).trans (cycleClass_add _ v' u' hv'c hu'c).symm
    have hz := (C_smul_eq_zero_iff H (hsum ▸ hp) 1).2 (by
      rw [one_smul, map_add, hfv, hfu]
      simpa using hab)
    rw [map_one, one_smul] at hz
    exact hsum.trans hz

/-- **One rational folded class.** -/
theorem IsRationalTower.exists_folded_generator (H : IsGradedBy c M) (hQ : IsRationalTower c M) :
    ∃ w₀, ∀ w, foldedDifferential c w = 0 →
      ∃ r s : ℤ, r ≠ 0 ∧ r • w - s • w₀ ∈ LinearMap.range (foldedDifferential c) := by
  classical
  obtain ⟨h₀, h₀ne⟩ := hQ.exists_free
  obtain ⟨k, g, hk, hg⟩ := exists_mem_piece_forall_C_smul_ne_zero (H.commute .infinity)
    (H.lowersByOne _) h₀ne
  obtain ⟨u, hu, -, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hk
  refine ⟨Finsupp.lmapDomain ℤ ℤ Prod.fst u, fun w hw => ?_⟩
  have hpart : ∀ n : ℤ, ∃ r s : ℤ, r ≠ 0 ∧
      r • (w.filter fun x => (2 : ℤ) ∣ n - M x) - s • Finsupp.lmapDomain ℤ ℤ Prod.fst u ∈
        LinearMap.range (foldedDifferential c) := fun n => by
    have hs : (w.filter fun x => (2 : ℤ) ∣ n - M x) ∈ Finsupp.supported ℤ ℤ {x | 2 ∣ n - M x} :=
      (Finsupp.mem_supported' ℤ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
    have hv := differential_lift H hs (folded_filter_cycle H n hw)
    have hn := cycleClass_mem_piece (H.commute .infinity) (hv := hv) (lift_mem hs)
    by_cases htor : ∃ r : ℤ, r ≠ 0 ∧ (C r : ℤ[X]) • cycleClass (H.commute .infinity) _ hv = 0
    · obtain ⟨r, hr, hr0⟩ := htor
      refine ⟨r, 0, hr, ?_⟩
      have := (C_smul_eq_zero_iff H hn r).1 hr0
      rwa [fold_lift, ← sub_zero (r • _), ← zero_smul ℤ] at this
    · push Not at htor
      obtain ⟨p, q, i, l, hp, -, -, hrel⟩ := hQ.dependent hn hk htor hg
      have := fold_sub_mem_range H hrel
      simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, fold_lift] at this
      exact ⟨p, q, hp, this⟩
  obtain ⟨r₀, s₀, hr₀, h₀⟩ := hpart 0
  obtain ⟨r₁, s₁, hr₁, h₁⟩ := hpart 1
  refine ⟨r₀ * r₁, r₁ * s₀ + r₀ * s₁, mul_ne_zero hr₀ hr₁, ?_⟩
  have hsplit : (r₀ * r₁) • w - (r₁ * s₀ + r₀ * s₁) • Finsupp.lmapDomain ℤ ℤ Prod.fst u =
      r₁ • (r₀ • (w.filter fun x => (2 : ℤ) ∣ 0 - M x) - s₀ • Finsupp.lmapDomain ℤ ℤ Prod.fst u) +
      r₀ • (r₁ • (w.filter fun x => (2 : ℤ) ∣ 1 - M x) -
        s₁ • Finsupp.lmapDomain ℤ ℤ Prod.fst u) := by
    ext x
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.filter_apply]
    by_cases hx : (2 : ℤ) ∣ 0 - M x
    · rw [if_pos hx, if_neg (by omega)]
      ring
    · rw [if_neg hx, if_pos (by omega)]
      ring
  rw [hsplit]
  exact add_mem (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)

end FloerTheory.RationalTower

end
