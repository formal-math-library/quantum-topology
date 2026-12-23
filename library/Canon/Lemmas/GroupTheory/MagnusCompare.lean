/-
Comparison of an expansion of a free group with the Magnus expansion, degree by degree.
-/
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.GroupTheory.MagnusGeneral
import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Comparing an expansion of a free group with the Magnus expansion

Let `φ` be a homomorphism from the free group on `X` to the units of the completed free algebra
which sends every generator `x` to a series with constant term `1` and linear term `x`.  Then the
differences `φ g - φ g'` and `magnus g - magnus g'` start in the same degree and with the same
term: two words have the same image under `φ` up to a degree exactly when their Magnus expansions
agree up to that degree.  The proof runs through the powers of the augmentation ideal of the group
algebra, by Magnus' theorem.

## Main results

* `FreeGroup.component_sub_eq_magnus`: the first term of a difference.
* `FreeGroup.agree_iff_magnus_agree`: agreement up to a degree.
* `FreeGroup.wordCoeff_magnus_pow_eq_zero`: a word in which the generator `x` has exponent sum
  zero has no coefficient on the powers of `x` in its Magnus expansion.
-/

open GradedCompletion

noncomputable section

namespace FreeGroup

variable {R : Type*} [CommRing R] {X : Type*}

variable (φ : FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ)

/-- An expansion of a free group, extended linearly to the group algebra. -/
def expansionAlg :
    MonoidAlgebra R (FreeGroup X) →ₐ[R] GradedCompletion (FreeAlgebra.gradedPart R X) :=
  MonoidAlgebra.lift R _ _ ((Units.coeHom _).comp φ)

/-- The linear extension takes the multiple `r • g` of a group element to `r` times its series. -/
theorem expansionAlg_single (g : FreeGroup X) (r : R) :
    expansionAlg φ (MonoidAlgebra.single g r) =
      r • (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) := by
  rw [expansionAlg, MonoidAlgebra.lift_single]
  rfl

variable {φ}
  (h0 : ∀ x, component (FreeAlgebra.gradedPart R X) 0
    (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart R X)) = 1)
  (h1 : ∀ x, component (FreeAlgebra.gradedPart R X) 1
    (φ (of x) : GradedCompletion (FreeAlgebra.gradedPart R X)) = FreeAlgebra.ι R x)

include h0 h1

/-- On the augmentation ideal the extension has no constant term and the linear term of the
Magnus expansion. -/
theorem expansionAlg_augSub {y : MonoidAlgebra R (FreeGroup X)}
    (hy : y ∈ GroupAlgebra.augSub R (FreeGroup X)) :
    expansionAlg φ y ∈ degreeGE (FreeAlgebra.gradedPart R X) 1 ∧
      component (FreeAlgebra.gradedPart R X) 1 (expansionAlg φ y) =
        component (FreeAlgebra.gradedPart R X) 1 (magnusAlg R X y) := by
  rw [GroupAlgebra.augSub_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_leadsIn_leadsWith_one (q := (1 : R)) h0
      (fun x => by rw [h1, one_smul]) g
    have e : expansionAlg φ (MonoidAlgebra.single g 1 - 1) =
        (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) - 1 := by
      rw [map_sub, expansionAlg_single, one_smul, _root_.map_one]
    have e' : magnusAlg R X (MonoidAlgebra.single g 1 - 1) =
        (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - 1 := by
      rw [map_sub, magnusAlg_single, one_smul, _root_.map_one]
    rw [e, e']
    refine ⟨hℓ'.1, ?_⟩
    rw [hℓ'.2, ← hℓ.2.2, one_pow, one_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, map_add, hx.2, hy.2]
    exact ⟨add_mem hx.1 hy.1, rfl⟩
  | smul r x _ hx =>
    rw [map_smul, map_smul, map_smul, map_smul, hx.2]
    exact ⟨Submodule.smul_mem _ r hx.1, rfl⟩

/-- On the `n`-th power of the augmentation ideal the extension has no term of degree less than
`n` and, in degree `n`, the term of the Magnus expansion. -/
theorem expansionAlg_augPow {n : ℕ} {y : MonoidAlgebra R (FreeGroup X)}
    (hy : y ∈ GroupAlgebra.augPow R (FreeGroup X) n) :
    expansionAlg φ y ∈ degreeGE (FreeAlgebra.gradedPart R X) n ∧
      component (FreeAlgebra.gradedPart R X) n (expansionAlg φ y) =
        component (FreeAlgebra.gradedPart R X) n (magnusAlg R X y) := by
  induction n generalizing y with
  | zero =>
    refine ⟨by simp, ?_⟩
    clear hy
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single g r =>
      rw [expansionAlg_single, magnusAlg_single, map_smul, map_smul,
        component_zero_eq_one h0 g, component_zero_eq_one (fun x => by
          rw [component_magnus_of, if_pos rfl]) g]
  | succ n ih =>
    rw [GroupAlgebra.augPow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨ha1, ha2⟩ := expansionAlg_augSub h0 h1 ha
      obtain ⟨hb1, hb2⟩ := ih hb
      rw [_root_.map_mul (expansionAlg φ), _root_.map_mul (magnusAlg R X), add_comm n 1]
      refine ⟨mul_mem_degreeGE ha1 hb1, ?_⟩
      rw [component_add_mul_of_mem_degreeGE ha1 hb1, component_add_mul_of_mem_degreeGE
        (magnusAlg_mem_degreeGE_one R X ha) (magnusAlg_mem_degreeGE R X hb), ha2, hb2]
    | add x _ y _ hx hy =>
      rw [map_add, map_add, map_add, map_add, hx.2, hy.2]
      exact ⟨add_mem hx.1 hy.1, rfl⟩

/-- **The first term of a difference.**  If the Magnus expansions of `g` and `g'` differ in no
degree less than `n`, then neither do their series under `φ`, and in degree `n` the differences
are equal. -/
theorem component_sub_eq_magnus {n : ℕ} {g g' : FreeGroup X}
    (h : (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - magnus R X g' ∈
      degreeGE (FreeAlgebra.gradedPart R X) n) :
    (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) - φ g' ∈
        degreeGE (FreeAlgebra.gradedPart R X) n ∧
      component (FreeAlgebra.gradedPart R X) n
          ((φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) - φ g') =
        component (FreeAlgebra.gradedPart R X) n
          ((magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - magnus R X g') := by
  have em : magnusAlg R X (MonoidAlgebra.single g 1 - MonoidAlgebra.single g' 1) =
      (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - magnus R X g' := by
    rw [map_sub, magnusAlg_single, magnusAlg_single, one_smul, one_smul]
  have ep : expansionAlg φ (MonoidAlgebra.single g 1 - MonoidAlgebra.single g' 1) =
      (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) - φ g' := by
    rw [map_sub, expansionAlg_single, expansionAlg_single, one_smul, one_smul]
  rw [← em] at h ⊢
  rw [← ep]
  exact expansionAlg_augPow h0 h1 ((mem_augPow_iff_magnusAlg_mem_degreeGE R X).2 h)

/-- **Agreement up to a degree.**  The series of `g` and `g'` under `φ` agree in the degrees less
than `n` exactly when their Magnus expansions do. -/
theorem agree_iff_magnus_agree {n : ℕ} {g g' : FreeGroup X} :
    (φ g : GradedCompletion (FreeAlgebra.gradedPart R X)) - φ g' ∈
        degreeGE (FreeAlgebra.gradedPart R X) n ↔
      (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) - magnus R X g' ∈
        degreeGE (FreeAlgebra.gradedPart R X) n := by
  refine ⟨fun h => ?_, fun h => (component_sub_eq_magnus h0 h1 h).1⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := ih (degreeGE_antitone _ n.le_succ h)
    refine mem_degreeGE.mpr fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact mem_degreeGE.mp hm d hlt
    · rw [← (component_sub_eq_magnus h0 h1 hm).2]
      exact mem_degreeGE.mp h d d.lt_succ_self

omit h0 h1

/-- The coefficients of a series on the powers of the variable `x`, as a power series in one
variable. -/
def powerCoeffs (x : X) (u : GradedCompletion (FreeAlgebra.gradedPart R X)) : PowerSeries R :=
  PowerSeries.mk fun n => FreeAlgebra.wordCoeffL R (FreeMonoid.ofList (List.replicate n x)) u

/-- The series on the powers of one variable of a product is the product of the series. -/
theorem powerCoeffs_mul (x : X) (u v : GradedCompletion (FreeAlgebra.gradedPart R X)) :
    powerCoeffs x (u * v) = powerCoeffs x u * powerCoeffs x v := by
  ext n
  rw [PowerSeries.coeff_mul, powerCoeffs, PowerSeries.coeff_mk, FreeAlgebra.wordCoeffL_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr (by
    change Finset.range ((List.replicate n x).length + 1) = _
    rw [List.length_replicate]) fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [powerCoeffs, List.take_replicate, List.drop_replicate, min_eq_left hi']

/-- The series on the powers of one variable of `1` is `1`. -/
theorem powerCoeffs_one (x : X) :
    powerCoeffs x (1 : GradedCompletion (FreeAlgebra.gradedPart R X)) = 1 := by
  classical
  ext n
  rw [powerCoeffs, PowerSeries.coeff_mk, FreeAlgebra.wordCoeffL_one, PowerSeries.coeff_one]
  refine if_congr ?_ rfl rfl
  rw [← FreeMonoid.length_eq_zero]
  change (List.replicate n x).length = 0 ↔ n = 0
  rw [List.length_replicate]

variable (R) in
/-- The Magnus expansion read on the powers of one variable, as a homomorphism of monoids. -/
def powerCoeffsMagnus (x : X) : FreeGroup X →* PowerSeries R where
  toFun g := powerCoeffs x (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X))
  map_one' := by rw [_root_.map_one, Units.val_one, powerCoeffs_one]
  map_mul' g h := by rw [_root_.map_mul, Units.val_mul, powerCoeffs_mul]

/-- Read on the powers of `x`, the Magnus expansion of a generator is `1 + T` for `x` itself
and `1` for another generator. -/
theorem powerCoeffsMagnus_of [DecidableEq X] (x y : X) :
    powerCoeffsMagnus R x (of y) = if y = x then 1 + PowerSeries.X else 1 := by
  classical
  change powerCoeffs x (magnus R X (of y) : GradedCompletion (FreeAlgebra.gradedPart R X)) = _
  ext n
  rw [powerCoeffs, PowerSeries.coeff_mk, magnus_of, map_add, FreeAlgebra.wordCoeffL_one,
    FreeAlgebra.wordCoeffL_magnusVar]
  have e1 : FreeMonoid.ofList (List.replicate n x) = 1 ↔ n = 0 := by
    rw [← FreeMonoid.length_eq_zero]
    change (List.replicate n x).length = 0 ↔ n = 0
    rw [List.length_replicate]
  have e2 : FreeMonoid.ofList (List.replicate n x) = FreeMonoid.of y ↔ y = x ∧ n = 1 := by
    change List.replicate n x = [y] ↔ _
    constructor
    · intro h
      have h' : n = 1 := by simpa using congrArg List.length h
      subst h'
      exact ⟨(List.singleton_injective h).symm, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases hy : y = x
  · subst hy
    simp [e1, e2, PowerSeries.coeff_one, PowerSeries.coeff_X]
  · simp [e1, e2, hy, PowerSeries.coeff_one]

/-- **No power of a variable with exponent sum zero.**  If the generator `x` has exponent sum zero
in `g`, the Magnus expansion of `g` has coefficient zero on every positive power of `x`. -/
theorem wordCoeff_magnus_pow_eq_zero [DecidableEq X] {x : X} {g : FreeGroup X}
    (hg : lift (fun i => Multiplicative.ofAdd (if i = x then (1 : ℤ) else 0)) g = 1) {n : ℕ}
    (hn : 0 < n) :
    FreeAlgebra.wordCoeffL R (FreeMonoid.ofList (List.replicate n x))
      (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) = 0 := by
  -- the image is a power of the image of the generator, to the exponent sum
  set ε := lift (fun i => Multiplicative.ofAdd (if i = x then (1 : ℤ) else 0)) with hε
  set a : (PowerSeries R)ˣ := ((powerCoeffsMagnus R x).toHomUnits) (of x) with ha
  have key : (powerCoeffsMagnus R x).toHomUnits = (zpowersHom _ a).comp ε := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rw [MonoidHom.comp_apply, hε, lift_apply_of, zpowersHom_apply, toAdd_ofAdd]
    by_cases hy : y = x
    · rw [if_pos hy, zpow_one, ha, hy]
    · rw [if_neg hy, zpow_zero]
      refine Units.ext ?_
      rw [MonoidHom.coe_toHomUnits, powerCoeffsMagnus_of, if_neg hy, Units.val_one]
  have h1 := congrArg Units.val (DFunLike.congr_fun key g)
  rw [MonoidHom.comp_apply, hg, _root_.map_one, Units.val_one, MonoidHom.coe_toHomUnits] at h1
  have h2 := congrArg (PowerSeries.coeff n) h1
  rw [PowerSeries.coeff_one, if_neg hn.ne'] at h2
  rw [← h2]
  exact (PowerSeries.coeff_mk n fun i => FreeAlgebra.wordCoeffL R
    (FreeMonoid.ofList (List.replicate i x))
    (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X))).symm

end FreeGroup

end
