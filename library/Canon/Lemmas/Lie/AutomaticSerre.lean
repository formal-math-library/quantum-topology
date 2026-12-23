/-
Serre relations that hold automatically on finite-dimensional modules.
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Automatic Serre relations

If `E`, `F`, `H` are endomorphisms of a finite-dimensional vector space that satisfy the
relations of `𝔰𝔩₂` and `X` commutes with `F` and has weight `-n` for `H`, then
`(ad E)^(n + 1) X = 0`: the endomorphisms form a finite-dimensional representation of `𝔰𝔩₂` in
which `X` is a lowest weight vector.

* `LieAlgebra.ad_pow_succ_eq_zero_of_sl2`: that statement.
-/

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the endomorphisms of a finite-dimensional space, a vector killed by `ad F` of weight `-n`
for an `𝔰𝔩₂`-triple `H`, `E`, `F` is killed by `(ad E)^(n + 1)`. -/
theorem ad_pow_succ_eq_zero_of_sl2 {k M : Type*} [Field k] [CharZero k] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] {E F H X : Module.End k M}
    (hEF : ⁅E, F⁆ = H) (hHE : ⁅H, E⁆ = (2 : k) • E) (hHF : ⁅H, F⁆ = -((2 : k) • F))
    (hFX : ⁅F, X⁆ = 0) {n : ℕ} (hHX : ⁅H, X⁆ = -((n : k) • X)) :
    (LieAlgebra.ad k (Module.End k M) E ^ (n + 1)) X = 0 := by
  by_cases hH : H = 0
  · rw [hH, zero_lie] at hHE
    have hE : E = 0 := (smul_eq_zero.1 hHE.symm).resolve_left two_ne_zero
    rw [hE, pow_succ, Module.End.mul_apply]
    simp
  by_cases hX : X = 0
  · rw [hX, map_zero]
  have t : IsSl2Triple H E F :=
    ⟨hH, hEF, hHE.trans (two_smul k E) |>.trans (two_nsmul E).symm,
      hHF.trans (congrArg Neg.neg ((two_smul k F).trans (two_nsmul F).symm))⟩
  have P : IsSl2Triple.HasPrimitiveVectorWith t.symm X (n : k) :=
    ⟨hX, by rw [neg_lie, hHX, neg_neg], hFX⟩
  exact P.pow_toEnd_f_eq_zero_of_eq_nat rfl

/-- The same where the space need not be finite-dimensional, but every vector lies in a
finite-dimensional subspace stable under the four endomorphisms. -/
theorem ad_pow_succ_eq_zero_of_sl2_of_forall_exists {k M : Type*} [Field k] [CharZero k]
    [AddCommGroup M] [Module k M] {E F H X : Module.End k M}
    (hEF : ⁅E, F⁆ = H) (hHE : ⁅H, E⁆ = (2 : k) • E) (hHF : ⁅H, F⁆ = -((2 : k) • F))
    (hFX : ⁅F, X⁆ = 0) {n : ℕ} (hHX : ⁅H, X⁆ = -((n : k) • X))
    (hfin : ∀ v, ∃ P : Submodule k M, v ∈ P ∧ FiniteDimensional k P ∧ (∀ w ∈ P, E w ∈ P) ∧
      (∀ w ∈ P, F w ∈ P) ∧ (∀ w ∈ P, H w ∈ P) ∧ ∀ w ∈ P, X w ∈ P) :
    (LieAlgebra.ad k (Module.End k M) E ^ (n + 1)) X = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨P, hv, _, hE, hF, hH, hX⟩ := hfin v
  have hbr : ∀ {A B : Module.End k M} (hA : ∀ w ∈ P, A w ∈ P) (hB : ∀ w ∈ P, B w ∈ P),
      ∀ w : P, ((⁅A.restrict hA, B.restrict hB⁆ : Module.End k P) w : M) = ⁅A, B⁆ (w : M) :=
    fun _ _ _ => rfl
  have h1 : ⁅E.restrict hE, F.restrict hF⁆ = H.restrict hH :=
    LinearMap.ext fun w => Subtype.ext ((hbr hE hF w).trans (LinearMap.congr_fun hEF w))
  have h2 : ⁅H.restrict hH, E.restrict hE⁆ = (2 : k) • E.restrict hE :=
    LinearMap.ext fun w => Subtype.ext ((hbr hH hE w).trans (LinearMap.congr_fun hHE w))
  have h3 : ⁅H.restrict hH, F.restrict hF⁆ = -((2 : k) • F.restrict hF) :=
    LinearMap.ext fun w => Subtype.ext ((hbr hH hF w).trans (LinearMap.congr_fun hHF w))
  have h4 : ⁅F.restrict hF, X.restrict hX⁆ = 0 :=
    LinearMap.ext fun w => Subtype.ext ((hbr hF hX w).trans (LinearMap.congr_fun hFX w))
  have h5 : ⁅H.restrict hH, X.restrict hX⁆ = -((n : k) • X.restrict hX) :=
    LinearMap.ext fun w => Subtype.ext ((hbr hH hX w).trans (LinearMap.congr_fun hHX w))
  have key : ∀ m : ℕ, ∀ w : P,
      (((LieAlgebra.ad k (Module.End k P) (E.restrict hE) ^ m) (X.restrict hX)) w : M) =
        ((LieAlgebra.ad k (Module.End k M) E ^ m) X) (w : M) := by
    intro m
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
        Submodule.coe_sub, LinearMap.coe_restrict_apply, ih, ih, LinearMap.coe_restrict_apply]
  have h := ad_pow_succ_eq_zero_of_sl2 h1 h2 h3 h4 h5
  rw [← key (n + 1) ⟨v, hv⟩, h]
  rfl

end LieAlgebra
