/-
A 3-cocycle with values in the units of an algebraically closed field becomes a coboundary on a
finite extension of the group.
-/
import Canon.Lemmas.FusionFieldTheory.Cocycle.Inflation
import Canon.Lemmas.TensorCat.VecG.Comap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Trivialising a 3-cocycle on a finite extension

For a finite group `G` of order `n` and a 3-cocycle `ω` on `G` with values in the units of a
field with all roots, the product over the first argument shows that `ω ^ n` is a coboundary, so
`ω` is cohomologous to a cocycle whose values are `n`-th roots of unity and whose products over
the first argument form a coboundary. The extension `FusionFieldTheory.CocycleExtension` of that
cocycle, read in the roots of unity of degree `12 * n`, is a finite group `E` mapping onto `G` on
which `ω` is a coboundary. A 2-cochain on `G` that becomes a coboundary on `E` is one already,
the centre of `E` maps to `1`, and a character of `E` of square one on the kernel comes from `G`
up to one of square one.

* `FusionFieldTheory.exists_cochain_pow_card_eq_one`: the change to roots of unity.
* `FusionFieldTheory.exists_finite_surjective_comap_eq_coboundary`: the trivialisation.
-/

universe u v

namespace FusionFieldTheory

open groupCohomology

variable {G : Type v} [Group G]

/-- For a 3-cocycle on a finite group of order `n`, the `n`-th power is the coboundary of the
product over the first argument. -/
theorem pow_card_mul_prod_eq {M : Type*} [CommGroup M] [Fintype G] {ω : G → G → G → M}
    (h : IsMulCocycle₃B ω) (a b c : G) :
    ω a b c ^ Fintype.card G * (∏ x, ω x a b) * ∏ x, ω x (a * b) c =
      (∏ x, ω x b c) * ∏ x, ω x a (b * c) := by
  have e : ∏ x, ω (x * a) b c = ∏ x, ω x b c :=
    Fintype.prod_equiv (Equiv.mulRight a) _ _ fun _ => rfl
  rw [← e, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun x _ => h x a b c,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- A 3-cocycle on a finite group with values in a group with all roots of degree the order of
the group is cohomologous to one with values killed by that order whose product over the first
argument is a coboundary. -/
theorem exists_cochain_pow_card_eq_one {M : Type*} [CommGroup M] [Fintype G]
    {ω : G → G → G → M} (h : IsMulCocycle₃B ω) (hroot : ∀ m : M, ∃ r, r ^ Fintype.card G = m) :
    ∃ (ψ : G → G → M) (R : G → M), IsMulCocycle₃B
        (fun a b c => ω a b c * (ψ a b * ψ (a * b) c) * (ψ b c * ψ a (b * c))⁻¹) ∧
      (∀ a b c,
        (ω a b c * (ψ a b * ψ (a * b) c) * (ψ b c * ψ a (b * c))⁻¹) ^ Fintype.card G = 1) ∧
      ∀ a b, (∏ x, ω x a b * (ψ x a * ψ (x * a) b) * (ψ a b * ψ x (a * b))⁻¹) * R (a * b) =
        R a * R b := by
  choose ψ hψ using fun a b => hroot (∏ x, ω x a b)
  refine ⟨ψ, fun a => ∏ x, ψ x a, fun a b c d => ?_, fun a b c => ?_, fun a b => ?_⟩
  · beta_reduce
    rw [eq_mul_inv_of_mul_eq (h a b c d)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, mul_assoc a b c, mul_assoc b c d]
    abel
  · simp only [mul_pow, inv_pow, hψ]
    rw [← mul_assoc, pow_card_mul_prod_eq h, mul_inv_cancel]
  · have e : ∏ x, ψ (x * a) b = ∏ x, ψ x b :=
      Fintype.prod_equiv (Equiv.mulRight a) _ _ fun _ => rfl
    simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
      Finset.card_univ, hψ, e]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- A 3-cocycle on a finite group `G` with values in the units of an algebraically closed field
becomes a coboundary after pullback along a surjection `p` onto `G` from a finite group `E`, and
`E` can be chosen so that a 2-cochain on `G` is a coboundary as soon as its pullback is one, and
so that a character of `E` of square one on the kernel of `p` is the product of one of square
one and one pulled back from `G`, and so that `p` kills the centre of `E`. The relation between
the cochain `φ` and the pullback is the one of
`TensorCat.VecG.isTensorEquivalent_of_cohomologous`. -/
theorem exists_finite_surjective_comap_eq_coboundary {k : Type u} [Field k] [IsAlgClosed k]
    [Finite G] (ω : mulCocycles₃ G kˣ) :
    ∃ (E : Type (max u v)) (_ : Group E) (_ : Finite E) (p : E →* G) (φ : E → E → kˣ),
      Function.Surjective p ∧
        (∀ a b c, (mulCocycles₃.comap p ω).1 a b c * φ b c * φ a (b * c) =
          (1 : mulCocycles₃ E kˣ).1 a b c * φ a b * φ (a * b) c) ∧
        (∀ (β : G → G → kˣ) (μ : E → kˣ), (∀ a b, μ a * μ b = β (p a) (p b) * μ (a * b)) →
          ∃ ρ : G → kˣ, ∀ g g', β g g' * ρ (g * g') = ρ g * ρ g') ∧
        (∀ f : E →* kˣ, (∀ e, p e = 1 → f e ^ 2 = 1) →
          ∃ (ε : E →* kˣ) (ρ : G →* kˣ), (∀ e, ε e ^ 2 = 1) ∧ ∀ e, f e = ε e * ρ (p e)) ∧
        ∀ e ∈ Subgroup.center E, p e = 1 := by
  have := Fintype.ofFinite G
  have hroot : ∀ {d : ℕ}, 0 < d → ∀ m : kˣ, ∃ r, r ^ d = m := fun {d} hd m => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (m : k) hd
    refine ⟨Units.mk0 r ?_, Units.ext hr⟩
    rintro rfl
    rw [zero_pow hd.ne'] at hr
    exact m.ne_zero hr.symm
  obtain ⟨ψ, R, hc, hpow, hR⟩ :=
    exists_cochain_pow_card_eq_one (mem_mulCocycles₃.1 ω.2) (hroot Fintype.card_pos)
  have : NeZero (12 * Fintype.card G) := ⟨by positivity⟩
  let ω' : G → G → G → rootsOfUnity (12 * Fintype.card G) k := fun a b c =>
    ⟨_, (mem_rootsOfUnity _ _).2 (by rw [pow_mul', hpow a b c, one_pow])⟩
  have hω' : IsMulCocycle₃B ω' := fun a b c d => Subtype.ext (hc a b c d)
  have hsquare : ∀ a b c, IsSquare (ω' a b c) := fun a b c => by
    obtain ⟨r, hr⟩ := hroot two_pos (ω' a b c : kˣ)
    refine ⟨⟨r, (mem_rootsOfUnity _ _).2 ?_⟩, Subtype.ext ((pow_two r).symm.trans hr).symm⟩
    rw [show 12 * Fintype.card G = 2 * Fintype.card G * 6 by omega, pow_mul, pow_mul, hr,
      show ((ω' a b c : rootsOfUnity _ k) : kˣ) ^ Fintype.card G = 1 from hpow a b c, one_pow]
  have hχ : ∀ χ : rootsOfUnity (12 * Fintype.card G) k →* kˣ,
      ∃ R' : G → kˣ, ∀ g g', χ (∏ x, ω' x g g') * R' (g * g') = R' g * R' g' := fun χ => by
    obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (χ.codRestrict (rootsOfUnity _ k) fun a =>
      (mem_rootsOfUnity _ _).2 <| by
        rw [← map_pow, show a ^ (12 * Fintype.card G) = 1 from Subtype.ext a.2, map_one])
    refine ⟨fun g => R g ^ m, fun g g' => ?_⟩
    have e : χ (∏ x, ω' x g g') = ((∏ x, ω' x g g' : rootsOfUnity _ k) : kˣ) ^ m := by
      simpa using congrArg Subtype.val (hm (∏ x, ω' x g g'))
    rw [e, Subgroup.val_finsetProd, ← mul_zpow, ← mul_zpow, hR]
  obtain ⟨z, hz⟩ : ∃ z : rootsOfUnity (12 * Fintype.card G) k, z ^ 2 ≠ 1 := by
    suffices ∃ r : k, r ^ 12 = 1 ∧ r ^ 2 ≠ 1 by
      obtain ⟨r, h12, h2⟩ := this
      refine ⟨⟨Units.ofPowEqOne r 12 h12 (by norm_num), (mem_rootsOfUnity _ _).2 ?_⟩, fun h0 =>
        h2 (by simpa using congrArg (fun x : rootsOfUnity _ k => ((x : kˣ) : k)) h0)⟩
      rw [pow_mul, Units.pow_ofPowEqOne, one_pow]
    by_cases h2 : (2 : k) = 0
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial k) (by
          rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial k).degree = 2 by
            compute_degree!]
          decide)
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hr
      have h3 : r ^ 3 = 1 := by linear_combination (r - 1) * hr
      refine ⟨r, by rw [show 12 = 3 * 4 from rfl, pow_mul, h3, one_pow], fun hr2 => ?_⟩
      exact one_ne_zero (α := k) (by linear_combination hr - hr2 - h3 + r * hr2 - h2)
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) two_pos
      refine ⟨r, by rw [show 12 = 2 * 6 from rfl, pow_mul, hr]; norm_num, fun hr2 => h2 ?_⟩
      linear_combination hr - hr2
  refine ⟨CocycleExtension hω', inferInstance, inferInstance, CocycleExtension.proj hω',
    fun (a b : CocycleExtension hω') => ((CocycleExtension.cochain a b : rootsOfUnity _ k) : kˣ)⁻¹ *
      (ψ a.deg b.deg)⁻¹,
    CocycleExtension.proj_surjective, fun a b c => ?_,
    fun β μ hμ => CocycleExtension.exists_coboundary_of_comap (fun χ _ => hχ χ) hμ,
    fun f hf => CocycleExtension.exists_sq_eq_one_mul_comap hsquare f hf,
    fun e he => CocycleExtension.proj_eq_one_of_mem_center hz he⟩
  have key := congrArg Subtype.val (CocycleExtension.cocycle_mul_cochain a b c)
  simp only [Subgroup.coe_mul, ω', CocycleExtension.proj, MonoidHom.mk'_apply] at key
  simp only [mulCocycles₃.comap_apply, OneMemClass.coe_one, Pi.one_apply,
    CocycleExtension.proj, MonoidHom.mk'_apply, CocycleExtension.deg_mul]
  rw [mul_assoc (ω.1 a.deg b.deg c.deg * _), mul_assoc (ω.1 a.deg b.deg c.deg),
    mul_assoc] at key
  rw [eq_mul_inv_of_mul_eq key]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

end FusionFieldTheory
