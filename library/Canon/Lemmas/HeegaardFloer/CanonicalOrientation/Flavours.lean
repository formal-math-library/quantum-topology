/-
Polynomials that kill the homology of one flavour and those that kill another.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Untwisting
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Towers in the flavours of Floer homology

Over the integers the homology `HF^∞` of a complex with levels is compared with `HF⁻` and `HF⁺` by
their exact triangle: what kills one nearly kills the others.

## Main definitions and results

* `HeegaardFloer.IsKilledNearOne`: a polynomial whose value at one is a power of two kills a module.
* `HeegaardFloer.HasNoTowers`: a power of two times a power of the variable kills it.
* `HeegaardFloer.isKilledNearOne_iff`: the first condition is the same for `HF⁻` and `HF^∞`.
* `HeegaardFloer.hasNoTowers_and_nonempty_equiv`: when `HF^∞` is killed by a polynomial with
  constant term one, `HF⁺` is the torsion of `HF⁻`.
-/

open FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace HeegaardFloer

/-- Some polynomial whose value at one is a power of two kills the module. -/
def IsKilledNearOne (V : Type*) [AddCommGroup V] [Module ℤ[X] V] : Prop :=
  ∃ (a : ℤ[X]) (N : ℕ), a.eval 1 = 2 ^ N ∧ ∀ v : V, a • v = 0

/-- A power of two times a power of `U` kills the module. -/
def HasNoTowers (V : Type*) [AddCommGroup V] [Module ℤ[X] V] : Prop :=
  ∃ N m : ℕ, ∀ v : V, (2 ^ N * Polynomial.X ^ m : ℤ[X]) • v = 0

theorem IsKilledNearOne.congr {V W : Type*} [AddCommGroup V] [Module ℤ[X] V] [AddCommGroup W]
    [Module ℤ[X] W] (e : V ≃ₗ[ℤ[X]] W) (h : IsKilledNearOne V) : IsKilledNearOne W := by
  obtain ⟨a, N, ha, h⟩ := h
  exact ⟨a, N, ha, fun w => by rw [← e.apply_symm_apply w, ← map_smul, h, map_zero]⟩

theorem HasNoTowers.congr {V W : Type*} [AddCommGroup V] [Module ℤ[X] V] [AddCommGroup W]
    [Module ℤ[X] W] (e : V ≃ₗ[ℤ[X]] W) (h : HasNoTowers V) : HasNoTowers W := by
  obtain ⟨N, m, h⟩ := h
  exact ⟨N, m, fun w => by rw [← e.apply_symm_apply w, ← map_smul, h, map_zero]⟩

/-- A finitely generated module whose elements are killed by powers of an element of the ring is
killed by one of them. -/
theorem exists_forall_pow_smul_eq_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Finite R V] {x : R} (h : ∀ v : V, ∃ n : ℕ, x ^ n • v = 0) :
    ∃ n : ℕ, ∀ v : V, x ^ n • v = 0 := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := V)
  choose n hn using h
  refine ⟨S.sup n, fun v => ?_⟩
  induction (hS ▸ Submodule.mem_top : v ∈ Submodule.span R (S : Set V)) using
    Submodule.span_induction with
  | mem v hv =>
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := n) hv), pow_add, mul_smul, hn, smul_zero]
  | zero => exact smul_zero _
  | add v w _ _ hv hw => rw [smul_add, hv, hw, add_zero]
  | smul r v _ hv => rw [smul_comm, hv, smul_zero]

open FloerAnalysis in
/-- On the levels of `∞` the variable commutes with the differential. -/
private theorem commute_lowerLevel {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel ℤ G Flavour.infinity.levels)
      (levelDifferential c Flavour.infinity.levels) := by
  have hc : HasFiniteSupport c := ⟨hneg, hf⟩
  refine LinearMap.ext fun v => ?_
  change lowerLevel ℤ G Flavour.infinity.levels (levelMap c Flavour.infinity.levels v) =
    levelMap c Flavour.infinity.levels (lowerLevel ℤ G Flavour.infinity.levels v)
  exact lowerLevel_levelMap Flavour.infinity (hc.isSummable _) hc.neg v

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

section Levels

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
  (hneg : ∀ x y n, n < 0 → c x y n = 0)

include hf hneg

/-- A polynomial kills the homology `HF^∞` when it carries cycles to boundaries. -/
theorem kills_iff (a : ℤ[X]) :
    Kills (levelDifferential c Flavour.infinity.levels) (fun p => (p.1, ⟨p.2 - 1, trivial⟩)) a ↔
      ∀ v : levelHomology c Flavour.infinity.levels, a • v = 0 := by
  have h := commute_lowerLevel hf hneg
  have hU : lowerLevel ℤ G Flavour.infinity.levels =
      Finsupp.lmapDomain ℤ ℤ fun p => (p.1, ⟨p.2 - 1, trivial⟩) := by
    refine Finsupp.lhom_ext fun p r => ?_
    rw [lowerLevel, Finsupp.linearCombination_single,
      dif_pos (show (p.2 : ℤ) - 1 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have key (v : G × Flavour.infinity.levels →₀ ℤ) (hv : levelDifferential c _ v = 0) :
      a • PolynomialHomology.cycleClass h v hv = 0 ↔
        Polynomial.aeval (lowerLevel ℤ G Flavour.infinity.levels) a v ∈
          LinearMap.range (levelDifferential c Flavour.infinity.levels) := by
    rw [← PolynomialHomology.cycleClass_eq_zero h (hv := by
      rw [← Module.End.mul_apply, ← (PolynomialHomology.aeval_commute h a).eq,
        Module.End.mul_apply, hv, map_zero])]
    rfl
  rw [Kills, ← hU]
  refine ⟨fun hk v => ?_, fun hk x hx => (key x hx).1 (hk _)⟩
  obtain ⟨x, hx, rfl⟩ := PolynomialHomology.exists_cycleClass_eq h v
  exact (key x hx).2 (hk x hx)

variable (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
  levelDifferential c Flavour.infinity.levels = 0)

include hsq

/-- The triangle of `-`, `∞` and `+`, with one power of the variable that kills the kernel of the
first map. -/
theorem exists_exact_and_pow :
    ∃ (i : levelHomology c Flavour.minus.levels →ₗ[ℤ[X]] levelHomology c Flavour.infinity.levels)
      (p : levelHomology c Flavour.infinity.levels →ₗ[ℤ[X]] levelHomology c Flavour.plus.levels)
      (k : levelHomology c Flavour.plus.levels →ₗ[ℤ[X]] levelHomology c Flavour.minus.levels)
      (m : ℕ), Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
        ∀ w, i w = 0 → (Polynomial.X : ℤ[X]) ^ m • w = 0 := by
  obtain ⟨i, p, k, h₁, h₂, h₃⟩ := exists_exact_infinity hf hneg hsq
  have := finite_levelHomology_minus (c := c)
  have : Module.Finite ℤ[X] (LinearMap.ker i) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  obtain ⟨m, hm⟩ := exists_forall_pow_smul_eq_zero (x := (Polynomial.X : ℤ[X]))
    (V := LinearMap.ker i) fun ⟨w, hw⟩ => by
      obtain ⟨v, rfl⟩ := (h₃ w).1 hw
      obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero bddBelow_levels.2 v
      exact ⟨n, Subtype.ext (by
        rw [Submodule.coe_smul, Submodule.coe_zero, ← map_smul, hn, map_zero])⟩
  exact ⟨i, p, k, m, h₁, h₂, h₃, fun w hw => congrArg Subtype.val (hm ⟨w, hw⟩)⟩

omit hsq in
/-- Powers of the variable are injective on `HF^∞`. -/
theorem eq_zero_of_pow_smul (n : ℕ) {v : levelHomology c Flavour.infinity.levels}
    (h : (Polynomial.X : ℤ[X]) ^ n • v = 0) : v = 0 := by
  induction n with
  | zero => rwa [pow_zero, one_smul] at h
  | succ n ih =>
    refine ih ((X_smul_bijective_infinity hf hneg).1 ?_)
    rw [pow_succ', mul_smul] at h
    exact h.trans (smul_zero _).symm

/-- `HF⁻` is killed near one exactly when `HF^∞` is. -/
theorem isKilledNearOne_iff :
    IsKilledNearOne (levelHomology c Flavour.minus.levels) ↔
      IsKilledNearOne (levelHomology c Flavour.infinity.levels) := by
  obtain ⟨i, p, k, m, h₁, h₂, h₃, hm⟩ := exists_exact_and_pow hf hneg hsq
  refine ⟨fun ⟨a, N, ha, h⟩ => ⟨a, N, ha, fun v => ?_⟩, fun ⟨a, N, ha, h⟩ =>
    ⟨Polynomial.X ^ m * a, N, by simp [ha], fun w => ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero bddBelow_levels.2 (p v)
    obtain ⟨w, hw⟩ := (h₁ _).1 ((map_smul p _ _).trans hn)
    refine eq_zero_of_pow_smul hf hneg n ?_
    rw [smul_comm, ← hw, ← map_smul, h, map_zero]
  · rw [mul_smul]
    exact hm _ (by rw [map_smul, h])

/-- If a power of two kills `HF^∞`, then `HF⁺` has no towers. -/
theorem hasNoTowers_of_infinity {N : ℕ}
    (h : ∀ v : levelHomology c Flavour.infinity.levels, (2 ^ N : ℤ[X]) • v = 0) :
    HasNoTowers (levelHomology c Flavour.plus.levels) := by
  obtain ⟨i, p, k, m, h₁, h₂, h₃, hm⟩ := exists_exact_and_pow hf hneg hsq
  refine ⟨N, m, fun v => ?_⟩
  obtain ⟨w, hw⟩ := (h₂ (Polynomial.X ^ m • v)).1 (by
    rw [map_smul]
    exact hm _ ((h₃ _).2 ⟨v, rfl⟩))
  rw [mul_smul, ← hw, ← map_smul, h, map_zero]

/-- If `HF⁺` has no towers, then a power of two times a polynomial with constant term one kills
`HF^∞`. -/
theorem HasNoTowers.exists_infinity (h : HasNoTowers (levelHomology c Flavour.plus.levels)) :
    ∃ (N : ℕ) (r : ℤ[X]), r.coeff 0 = 1 ∧
      ∀ v : levelHomology c Flavour.infinity.levels, (2 ^ N * r : ℤ[X]) • v = 0 := by
  obtain ⟨i, p, k, -, h₁, h₂, h₃, -⟩ := exists_exact_and_pow hf hneg hsq
  obtain ⟨N, m, h⟩ := h
  have := finite_levelHomology_minus (c := c)
  have hX : ∀ (n : ℕ) (v : levelHomology c Flavour.infinity.levels),
      ∃ w, (Polynomial.X : ℤ[X]) ^ n • w = v := fun n => by
    induction n with
    | zero => exact fun v => ⟨v, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro v
      obtain ⟨u, hu⟩ := (X_smul_bijective_infinity hf hneg).2 v
      obtain ⟨w, rfl⟩ := ih u
      exact ⟨w, by rw [pow_succ', mul_smul]; exact hu⟩
  let K : Submodule ℤ[X] (levelHomology c Flavour.infinity.levels) :=
    LinearMap.range (LinearMap.lsmul ℤ[X] _ (2 ^ N : ℤ[X]))
  have hK : K ≤ LinearMap.range i := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hX m v
    exact (h₁ _).1 (by
      rw [LinearMap.lsmul_apply, smul_smul, map_smul, h])
  have hfg : K.FG := by
    rw [← Submodule.map_comap_eq_of_le hK]
    exact (IsNoetherian.noetherian _).map i
  obtain ⟨r, hr, h5⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(Polynomial.X : ℤ[X])}) K hfg (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨w, rfl⟩ := hX 1 v
      rw [LinearMap.lsmul_apply, pow_one, smul_comm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨w, rfl⟩)
  refine ⟨N, r, ?_, fun v => ?_⟩
  · rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_sub,
      Polynomial.coeff_one_zero] at hr
    exact sub_eq_zero.1 hr
  · rw [mul_comm, mul_smul]
    exact h5 _ ⟨v, rfl⟩

/-- If a polynomial with constant term one kills `HF^∞`, then `HF⁺` is the torsion of `HF⁻` for
the powers of `U`, and it has no towers. -/
theorem hasNoTowers_and_nonempty_equiv {r : ℤ[X]} (hr : r.coeff 0 = 1)
    (h : ∀ v : levelHomology c Flavour.infinity.levels, r • v = 0) :
    HasNoTowers (levelHomology c Flavour.plus.levels) ∧
      Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[ℤ[X]]
        Submodule.torsion' ℤ[X] (levelHomology c Flavour.minus.levels)
          (Submonoid.powers (Polynomial.X : ℤ[X]))) := by
  obtain ⟨i, p, k, m, h₁, h₂, h₃, hm⟩ := exists_exact_and_pow hf hneg hsq
  have hp : ∀ v, p v = 0 := fun v => by
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero bddBelow_levels.2 (p v)
    have h4 : IsCoprime r (Polynomial.X ^ n : ℤ[X]) := by
      refine IsCoprime.pow_right ⟨1, -r.divX, ?_⟩
      nth_rw 1 [← Polynomial.divX_mul_X_add r]
      rw [hr, map_one]
      ring
    obtain ⟨s, t, hst⟩ := h4
    rw [← one_smul ℤ[X] (p v), ← hst, add_smul, mul_smul, mul_smul, ← map_smul, h, map_zero]
    exact (congrArg₂ (· + ·) (smul_zero s) (congrArg (t • ·) hn)).trans
      (by rw [smul_zero, add_zero])
  have hk : Function.Injective k := (injective_iff_map_eq_zero k).2 fun v hv => by
    obtain ⟨w, rfl⟩ := (h₂ v).1 hv
    exact hp w
  refine ⟨⟨0, m, fun v => hk ?_⟩, ⟨LinearEquiv.ofInjective k hk ≪≫ₗ LinearEquiv.ofEq _ _ ?_⟩⟩
  · rw [pow_zero, one_mul, map_zero, map_smul]
    exact hm _ ((h₃ _).2 ⟨v, rfl⟩)
  · ext w
    rw [Submodule.mem_torsion'_iff]
    refine ⟨fun hw => ⟨⟨Polynomial.X ^ m, m, rfl⟩, hm w ((h₃ w).2 hw)⟩, ?_⟩
    rintro ⟨⟨_, n, rfl⟩, hn⟩
    refine (h₃ w).1 (eq_zero_of_pow_smul hf hneg n ?_)
    rw [← map_smul]
    exact (congrArg i hn).trans (map_zero i)

end Levels

end HeegaardFloer

end
