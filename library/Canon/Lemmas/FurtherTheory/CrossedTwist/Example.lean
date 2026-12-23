/-
Twists of extensions by the cocycles of finite cyclic groups.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Torsor
import Canon.Lemmas.FurtherTheory.CrossedTwist.Values
import Canon.Lemmas.GroupCohomology.CarryCocycleZMod
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.Picard.BicharacterGauge
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The twists by the carry cocycles

* `FurtherTheory.CrossedTwist.prod_coboundary_cycle`: the product of a coboundary over the cycle
  `(g, g ^ j, g)` of `ℤ/n` is `1`.
* `FurtherTheory.CrossedTwist.cocycleTwist_carry_isEquivalent_iff`: the twists of an extension by
  the carry cocycles of two `n`th roots of unity are equivalent only for equal roots.
* `FurtherTheory.CrossedTwist.exists_directed_twist`, `exists_isTwist_and_not_isTwist`,
  `exists_associator_ne`: twists depend on the class and its sign, and multiply associators by
  the cocycle, not its inverse.
* `FurtherTheory.CrossedTwist.exists_two_pointExtensions`: two inequivalent extensions of vector
  spaces by `ℤ/2` with the trivial lift, each the twist of the other by the sign cocycle.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open TensorCat.trivialUnitsModule

/-- The product of a coboundary over the cycle `(g, g ^ j, g)` of `ℤ/n` is `1`. -/
theorem prod_coboundary_cycle {n : ℕ} [NeZero n] {M : Type*} [CommGroup M]
    (ψ : Multiplicative (ZMod n) → Multiplicative (ZMod n) → M) :
    ∏ j ∈ Finset.range n,
      (ψ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (j : ZMod n)) *
          ψ (Multiplicative.ofAdd 1 * Multiplicative.ofAdd (j : ZMod n)) (Multiplicative.ofAdd 1) *
        (ψ (Multiplicative.ofAdd (j : ZMod n)) (Multiplicative.ofAdd 1) *
          ψ (Multiplicative.ofAdd 1)
            (Multiplicative.ofAdd (j : ZMod n) * Multiplicative.ofAdd 1))⁻¹) = 1 := by
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  let a : ℕ → M := fun j =>
    ψ (Multiplicative.ofAdd (j : ZMod n)) g * (ψ g (Multiplicative.ofAdd (j : ZMod n)))⁻¹
  have h : ∀ j : ℕ, ψ g (Multiplicative.ofAdd (j : ZMod n)) *
      ψ (g * Multiplicative.ofAdd (j : ZMod n)) g *
        (ψ (Multiplicative.ofAdd (j : ZMod n)) g *
          ψ g (Multiplicative.ofAdd (j : ZMod n) * g))⁻¹ = a (j + 1) / a j := fun j => by
    have e : Multiplicative.ofAdd ((j + 1 : ℕ) : ZMod n) =
        Multiplicative.ofAdd (j : ZMod n) * g := by
      rw [Nat.cast_add, Nat.cast_one, ofAdd_add]
    simp only [a, e, mul_comm g]
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_range_div]
  simp [a]

/-- A class represented by a carry cocycle is zero only for the root `1`. -/
theorem eq_one_of_π_eq_zero {n : ℕ} [NeZero n] {ζ : ℂˣ} (hζ : ζ ^ n = 1)
    {z : cocycles (trivialUnitsModule.{0, 0} ℂ (Multiplicative (ZMod n))) 3}
    (hz : cocycleValue z = carryCocycle₃ n ζ)
    (h : π (trivialUnitsModule.{0, 0} ℂ (Multiplicative (ZMod n))) 3 z = 0) : ζ = 1 := by
  obtain ⟨ψ, hψ⟩ := (π_eq_iff 0 z).1 ((map_zero _).trans h.symm)
  have hp := Finset.prod_congr (rfl : Finset.range n = Finset.range n) fun j _ =>
    hψ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (j : ZMod n)) (Multiplicative.ofAdd 1)
  rwa [Finset.prod_mul_distrib, prod_coboundary_cycle, mul_one, hz, cocycleValue_zero,
    Finset.prod_const_one, prod_carryCocycle₃_one hζ] at hp

variable {C : FinTensorCat.{0, 0, 1} ℂ} [BraidedCategory C.carrier] [IsFusion ℂ C.carrier]
  {n : ℕ} [NeZero n]
  {L : MonoidalFunctor (Discrete (Multiplicative (ZMod n))) (BraidedAutGroupoid ℂ C.carrier)}

/-- **The twists by different carry cocycles differ.** -/
theorem cocycleTwist_carry_isEquivalent_iff (hC : HasTrivialMugerCenter C.carrier)
    (E : LiftedExtension L) {ζ ξ : ℂˣ} (hζ : ζ ^ n = 1) (hξ : ξ ^ n = 1) :
    (E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)).IsEquivalent
        (E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hξ)) ↔ ζ = ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := exists_cocycleValue_eq (isMulCocycle₃_carryCocycle₃ hζ)
    obtain ⟨z', hz'⟩ := exists_cocycleValue_eq (isMulCocycle₃_carryCocycle₃ hξ)
    have h₁ := isTwist_twist E (isNormalizedMulCocycle₃_carryCocycle₃ hζ) z hz
    have h₂ := isTwist_twist E (isNormalizedMulCocycle₃_carryCocycle₃ hξ) z' hz'
    obtain ⟨T, hT⟩ := exists_addTorsor_isTwist.{0, 0} hC ⟨E⟩
    have e : π (trivialUnitsModule.{0, 0} ℂ (Multiplicative (ZMod n))) 3 z =
        π (trivialUnitsModule.{0, 0} ℂ (Multiplicative (ZMod n))) 3 z' :=
      vadd_right_cancel _ (((hT _ E _).2 h₁).trans ((Quot.sound h).trans ((hT _ E _).2 h₂).symm))
    obtain ⟨ψ, hψ⟩ := (π_eq_iff z z').1 e
    have hp := Finset.prod_congr (rfl : Finset.range n = Finset.range n) fun j _ =>
      hψ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (j : ZMod n)) (Multiplicative.ofAdd 1)
    rw [Finset.prod_mul_distrib, prod_coboundary_cycle, mul_one, hz, hz',
      prod_carryCocycle₃_one hζ, prod_carryCocycle₃_one hξ] at hp
    exact hp.symm
  · subst h
    exact (nonempty_twistEquiv_iff (hω := isNormalizedMulCocycle₃_carryCocycle₃ hζ)).1
      ⟨twistSelfEquiv E _⟩

/-- **A twist by a non-trivial carry cocycle moves every extension.** -/
theorem not_isEquivalent_cocycleTwist_carry (hC : HasTrivialMugerCenter C.carrier)
    (E : LiftedExtension L) {ζ : ℂˣ} (hζ : ζ ^ n = 1) (h1 : ζ ≠ 1) :
    ¬ E.IsEquivalent (E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)) := fun h => by
  obtain ⟨z, hz⟩ := exists_cocycleValue_eq (isMulCocycle₃_carryCocycle₃ hζ)
  obtain ⟨T, hT⟩ := exists_addTorsor_isTwist.{0, 0} hC ⟨E⟩
  have h₁ := (hT _ E _).2 (isTwist_twist E (isNormalizedMulCocycle₃_carryCocycle₃ hζ) z hz)
  have h₀ := (hT 0 E E).2 ((isTwist_zero_iff E E).2 (h.trans h.symm))
  have e := vadd_right_cancel _ (h₁.trans ((Quot.sound h).symm.trans h₀.symm))
  exact h1 (eq_one_of_π_eq_zero hζ hz e)

section Point

attribute [local instance] VecG.pointBraided

/-- The lines of a point are fusion. -/
theorem pointCat_isFusion : IsFusion ℂ VecG.pointCat.carrier :=
  VecG.isFusion

/-- The lines of a point have trivial Müger centre. -/
theorem pointCat_hasTrivialMugerCenter : HasTrivialMugerCenter VecG.pointCat.carrier :=
  VecG.hasTrivialMugerCenter fun _ _ => Subsingleton.elim _ _

/-- The sign as a root of unity. -/
theorem neg_one_sq_units : (-1 : ℂˣ) ^ 2 = 1 := neg_one_sq

/-- **The two symmetry protected phases of `ℤ/2`.** The extension of vector spaces by `ℤ/2` with
trivial bicharacter and its twist by the carry cocycle of `-1` are not equivalent, and twisting
once more leads back to the first. -/
theorem exists_two_pointExtensions :
    let E := VecG.bicharacterExtension (A := Multiplicative (ZMod 2)) 1
    let hω := isNormalizedMulCocycle₃_carryCocycle₃ (n := 2) neg_one_sq_units
    ¬ E.IsEquivalent (E.cocycleTwist _ hω) ∧
      ((E.cocycleTwist _ hω).cocycleTwist _ hω).IsEquivalent E := by
  have := pointCat_isFusion
  intro E hω
  refine ⟨not_isEquivalent_cocycleTwist_carry pointCat_hasTrivialMugerCenter E neg_one_sq_units
    (fun h => ?_), ?_⟩
  · have := congrArg Units.val h
    norm_num at this
  · have e : (fun g h l : Multiplicative (ZMod 2) =>
        carryCocycle₃ 2 (-1 : ℂˣ) g h l * carryCocycle₃ 2 (-1 : ℂˣ) g h l) = fun _ _ _ => 1 := by
      funext g h l
      rw [carryCocycle₃, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    let F := (E.cocycleTwist _ hω).cocycleTwist _ hω
    have := F.extension.total.isFusion
    obtain ⟨a⟩ := F.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := ℂ)
      F.extension.isFaithful
    exact (((twistSelfEquiv E hω).trans
      (twistSelfEquiv (E.cocycleTwist _ hω) hω)).isEquivalent
        (fun g h l => congrFun (congrFun (congrFun e g) h) l) a).symm

/-- A primitive cube root of unity, as a unit. -/
def root₃ : ℂˣ := ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

theorem root₃_isPrimitiveRoot : IsPrimitiveRoot root₃ 3 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 3 (by norm_num))

/-- **Twists depend on the class.** An extension is a twist of another by one class and not by
another class. -/
theorem exists_isTwist_and_not_isTwist :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E E' : LiftedExtension L) (x y : groupCohomology (trivialUnitsModule.{0, 0} ℂ G) 3),
      LiftedExtension.IsTwist.{0, 0, 1, 0} x E E' ∧
        ¬ LiftedExtension.IsTwist.{0, 0, 1, 0} y E E' := by
  have := pointCat_isFusion
  obtain ⟨z, hz⟩ := exists_cocycleValue_eq
    (isMulCocycle₃_carryCocycle₃ (n := 2) neg_one_sq_units)
  let E := VecG.bicharacterExtension (A := Multiplicative (ZMod 2)) 1
  let hω := isNormalizedMulCocycle₃_carryCocycle₃ (n := 2) neg_one_sq_units
  refine ⟨VecG.pointCat, inferInstance, _, inferInstance, _, E, E.cocycleTwist _ hω, _, 0,
    isTwist_twist E hω z hz, fun h => (exists_two_pointExtensions).1 ?_⟩
  exact (isTwist_zero_iff E _).1 h

/-- **The direction of a twist.** A twist by a class need not be a twist back by the same
class. -/
theorem exists_directed_twist :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E : LiftedExtension L) (ω : G → G → G → ℂˣ) (hω : IsNormalizedMulCocycle₃ ω)
      (z : cocycles (trivialUnitsModule.{0, 0} ℂ G) 3), cocycleValue z = ω ∧
      LiftedExtension.IsTwist.{0, 0, 1, 0} (π (trivialUnitsModule.{0, 0} ℂ G) 3 z) E
          (E.cocycleTwist ω hω) ∧
        ¬ LiftedExtension.IsTwist.{0, 0, 1, 0} (π (trivialUnitsModule.{0, 0} ℂ G) 3 z)
          (E.cocycleTwist ω hω) E := by
  have := pointCat_isFusion
  have hr := root₃_isPrimitiveRoot
  let hω := isNormalizedMulCocycle₃_carryCocycle₃ (n := 3) hr.pow_eq_one
  obtain ⟨z, hz⟩ := exists_cocycleValue_eq hω.1
  let E := VecG.bicharacterExtension (A := Multiplicative (ZMod 3)) 1
  refine ⟨VecG.pointCat, inferInstance, _, inferInstance, _, E, _, hω, z, hz,
    isTwist_twist E hω z hz, fun h => ?_⟩
  have h2 := isTwist_eq_zero_of_self.{0, 0} pointCat_hasTrivialMugerCenter
    (isTwist_add (isTwist_twist E hω z hz) h)
  rw [← map_add] at h2
  have hp : (root₃ ^ 2) ^ 3 = 1 := by rw [← pow_mul, pow_mul', hr.pow_eq_one, one_pow]
  have h3 := eq_one_of_π_eq_zero hp (z := z + z) (by
    rw [cocycleValue_add, hz]
    funext a b c
    simp only [carryCocycle₃, ← pow_add, ← pow_mul]
    congr 1
    omega) h2
  exact absurd ((hr.pow_eq_one_iff_dvd 2).1 h3) (by decide)

/-- **The twist multiplies by the cocycle.** Some twist has an associativity constraint
multiplied by the cocycle and not by its inverse. -/
theorem exists_associator_ne :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E : LiftedExtension L) (ω : G → G → G → ℂˣ) (hω : IsNormalizedMulCocycle₃ ω) (g h l : G)
      (X Y Z : E.extension.total.carrier),
      E.extension.total.crossed.grading.component g X ∧
      E.extension.total.crossed.grading.component h Y ∧
      E.extension.total.crossed.grading.component l Z ∧
      @Eq ((X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
        (MonoidalCategoryStruct.associator (C := (E.cocycleTwist ω hω).extension.total.carrier)
          X Y Z).hom
        ((ω g h l : ℂ) • (α_ X Y Z).hom) ∧
      (ω g h l : ℂ) • (α_ X Y Z).hom ≠ (((ω g h l)⁻¹ : ℂˣ) : ℂ) • (α_ X Y Z).hom := by
  have := pointCat_isFusion
  have hr := root₃_isPrimitiveRoot
  let hω := isNormalizedMulCocycle₃_carryCocycle₃ (n := 3) hr.pow_eq_one
  let E := VecG.bicharacterExtension (A := Multiplicative (ZMod 3)) 1
  have := E.extension.total.isFusion
  obtain ⟨X, hX, hX0⟩ := E.extension.isFaithful (Multiplicative.ofAdd 1)
  obtain ⟨Y, hY, hY0⟩ := E.extension.isFaithful (Multiplicative.ofAdd 2)
  refine ⟨VecG.pointCat, inferInstance, _, inferInstance, _, E, _, hω, _, _, _, X, Y, X,
    hX, hY, hX, associator_cocycleTwist E hω hX hY hX, fun e => ?_⟩
  have hv : carryCocycle₃ 3 root₃ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
      (Multiplicative.ofAdd 1) = root₃ := by
    exact pow_one root₃
  rw [hv] at e
  have hne : (root₃ : ℂ) - ((root₃⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun h => by
    have h' : root₃ = root₃⁻¹ := Units.ext (sub_eq_zero.1 h)
    have : root₃ ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [h']; exact mul_inv_cancel _
    exact absurd ((hr.pow_eq_one_iff_dvd 2).1 this) (by decide)
  have h0 : (α_ X Y X).hom = 0 :=
    (smul_eq_zero.1 (by rw [sub_smul, e, sub_self] :
      ((root₃ : ℂ) - ((root₃⁻¹ : ℂˣ) : ℂ)) • (α_ X Y X).hom = 0)).resolve_left hne
  exact not_isZero_tensor_of_isFusion (k := ℂ)
    (not_isZero_tensor_of_isFusion (k := ℂ) hX0 hY0) hX0
    ((Limits.IsZero.iff_id_eq_zero _).2 (by rw [← (α_ X Y X).hom_inv_id, h0, Limits.zero_comp]))

end Point

end FurtherTheory.CrossedTwist

end
