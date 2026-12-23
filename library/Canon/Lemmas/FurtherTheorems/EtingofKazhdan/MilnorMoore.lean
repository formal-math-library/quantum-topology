/-
Primitive elements of cocommutative deformations of enveloping algebras.
-/
import Canon.Lemmas.FurtherTheorems.Enveloping.Doubling
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitivePart
import Canon.Lemmas.Quantization.BimonQUE
import Canon.Lemmas.Quantization.SeriesModuleLinear
import Mathlib.Algebra.Algebra.Rat

/-!
# Primitive elements of cocommutative deformations of enveloping algebras

Let `k` be a field of characteristic zero and `g` a Lie algebra over `k`.  A cocommutative bimonoid
structure on `U(g)⟦ħ⟧` that reduces to the one of `U(g)` modulo `ħ` has an object of primitive
elements, which is `g⟦ħ⟧` as a module.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.IsEnvelopingModH`: the structure maps reduce to those of `U(g)`.

## Main results

* `FurtherTheorems.EtingofKazhdan.exists_primitivePart_envObj`: the object of primitive elements.
-/

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open UniversalEnvelopingAlgebra (hopfAlgebra.comul hopfAlgebra.counit)
open scoped ComonObj MonObj TensorProduct

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

section ConstantTerm

variable {k : Type u} [CommRing k] {X Y Z X' Y' : SeriesModule.{u, v} k}

/-- The constant term of a composite. -/
theorem series_comp_zero (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).series 0 = g.series 0 ∘ₗ f.series 0 := by
  simp [FormalHom.comp_apply]

/-- The constant term of a tensor product of morphisms. -/
theorem series_tensorHom_zero (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).series 0 = TensorProduct.map (f.series 0) (g.series 0) := by
  rw [SeriesModule.series_tensorHom]
  simp [FormalLinearMap.seriesTensor]

end ConstantTerm

/-- The structure maps of a bimonoid of series on `U(g)` reduce to those of `U(g)` modulo `ħ`. -/
structure IsEnvelopingModH (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]
    [BimonObj (envObj k g)] : Prop where
  mul : (μ[envObj k g]).series 0 = LinearMap.mul' k (UniversalEnvelopingAlgebra k g)
  one : (η[envObj k g]).series 0 (ULift.up 1) = (1 : UniversalEnvelopingAlgebra k g)
  comul : (Δ[envObj k g]).series 0 = (hopfAlgebra.comul k g).toLinearMap
  counit : ∀ a, ((ε[envObj k g]).series 0 a).down = hopfAlgebra.counit k g a

namespace IsEnvelopingModH

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [BimonObj (envObj k g)]

/-- The counit followed by the unit, modulo `ħ`. -/
theorem counit_one (h : IsEnvelopingModH k g) (a : UniversalEnvelopingAlgebra k g) :
    (ε[envObj k g] ≫ η[envObj k g]).series 0 a =
      algebraMap k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.counit k g a) := by
  rw [series_comp_zero, LinearMap.comp_apply, ← h.counit, Algebra.algebraMap_eq_smul_one,
    ← h.one, ← map_smul]
  exact congrArg _ (ULift.down_injective (mul_one _).symm)

/-- The doubling map, modulo `ħ`. -/
theorem comul_mul (h : IsEnvelopingModH k g) (a : UniversalEnvelopingAlgebra k g) :
    (Δ[envObj k g] ≫ μ[envObj k g]).series 0 a =
      LinearMap.mul' k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.comul k g a) := by
  rw [series_comp_zero, h.mul, h.comul]
  rfl

/-- The elements of `g` are primitive modulo `ħ`. -/
theorem primitiveDefect_ι (h : IsEnvelopingModH k g) (x : g) :
    (primitiveDefect (envObj k g)).series 0 (UniversalEnvelopingAlgebra.ι k x) = 0 := by
  have h1 : (inl (envObj k g)).series 0 (UniversalEnvelopingAlgebra.ι k x) =
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1 := by
    rw [inl, series_comp_zero, LinearMap.comp_apply, ← h.one]
    refine congrArg ((envObj k g ◁ η[envObj k g]).series 0)
      (?_ : (SeriesModule.ridEquiv _).symm _ = _ ⊗ₜ[k] ULift.up 1)
    rw [LinearEquiv.symm_apply_eq, SeriesModule.ridEquiv_tmul, one_smul]
    rfl
  have h2 : (inr (envObj k g)).series 0 (UniversalEnvelopingAlgebra.ι k x) =
      1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x := by
    rw [inr, series_comp_zero, LinearMap.comp_apply, ← h.one]
    refine congrArg ((η[envObj k g] ▷ envObj k g).series 0)
      (?_ : (SeriesModule.lidEquiv _).symm _ = ULift.up 1 ⊗ₜ[k] _)
    rw [LinearEquiv.symm_apply_eq, SeriesModule.lidEquiv_tmul, one_smul]
    rfl
  rw [primitiveDefect, SeriesModule.series_sub, SeriesModule.series_sub, Pi.sub_apply,
    Pi.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, h1, h2, h.comul]
  change hopfAlgebra.comul k g (UniversalEnvelopingAlgebra.ι k x) - _ - _ = _
  rw [UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι]
  abel

end IsEnvelopingModH

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- A cocommutative bimonoid of series on `U(g)` that reduces to `U(g)` modulo `ħ` has an object of
primitive elements whose inclusion reduces to the inclusion of `g` in `U(g)`. -/
theorem exists_primitivePart_envObj [BimonObj (envObj k g)] [IsCommComonObj (envObj k g)]
    (h : IsEnvelopingModH k g) {V : SeriesModule.{u, v} k} (e : V.carrier ≃ₗ[k] g) :
    ∃ P : PrimitivePart (envObj k g) V,
      ∀ x, P.incl.series 0 x = UniversalEnvelopingAlgebra.ι k (e x) := by
  have hpow : ∀ n : ℕ, (2 : k) ^ (n + 2) - 2 ≠ 0 := fun n => by
    have h1 : 2 ^ (n + 2) ≠ 2 := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_add]
      omega
    rw [sub_ne_zero]
    exact_mod_cast h1
  obtain ⟨p, hp⟩ := Enveloping.exists_projection k g
  have hp1 : ∀ x, p (UniversalEnvelopingAlgebra.ι k x) = x := fun x => by
    have := hp 1 x
    rwa [pow_one, if_pos rfl] at this
  have hspan := UniversalEnvelopingAlgebra.span_range_ι_pow k g
  let B := envObj k g
  -- an approximate inclusion and a projection
  obtain ⟨j, hjε, hj⟩ : ∃ j : V ⟶ B, j ≫ ε[B] = 0 ∧
      ∀ x, j.series 0 x = UniversalEnvelopingAlgebra.ι k (e x) := by
    let j₀ : V ⟶ B := ⟨const ((UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ _).toLinearMap ∘ₗ e)⟩
    have hj₀ : ∀ x, j₀.series 0 x = UniversalEnvelopingAlgebra.ι k (e x) := fun x => rfl
    refine ⟨j₀ ≫ (𝟙 B - ε[B] ≫ η[B]), by simp, fun x => ?_⟩
    rw [series_comp_zero, LinearMap.comp_apply, hj₀, SeriesModule.series_sub, Pi.sub_apply,
      LinearMap.sub_apply, h.counit_one, UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι, map_zero]
    exact sub_zero _
  obtain ⟨r, hr⟩ : ∃ r : B ⟶ V, ∀ a, r.series 0 a = e.symm (p a) :=
    ⟨⟨const (e.symm ∘ₗ p)⟩, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : B ⊗ B ⟶ B,
    s = μ[B] - (2 : ℤ) • ((ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ _)).hom ≫ η[B]) := ⟨_, rfl⟩
  -- the two morphisms that have to be invertible
  obtain ⟨T, hT⟩ : ∃ T : B ≅ B, T.hom = primitiveDefect B ≫ s + r ≫ j := by
    have h1 : primitiveDefect B ≫ s + r ≫ j =
        Δ[B] ≫ μ[B] - (2 : ℤ) • 𝟙 B + (2 : ℤ) • (ε[B] ≫ η[B]) + r ≫ j := by
      have h2 : primitiveDefect B ≫ (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ _)).hom ≫ η[B] =
          -(ε[B] ≫ η[B]) := by
        rw [← Preadditive.neg_comp, ← primitiveDefect_counit B]
        simp only [Category.assoc]
      rw [hs, Preadditive.comp_sub, primitiveDefect_mul, Preadditive.comp_zsmul, h2, smul_neg,
        sub_neg_eq_add]
    have h2 : ∀ a : UniversalEnvelopingAlgebra k g, (primitiveDefect B ≫ s + r ≫ j).series 0 a =
        LinearMap.mul' k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.comul k g a) - (2 : k) • a +
          (2 : k) • algebraMap k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.counit k g a) +
          UniversalEnvelopingAlgebra.ι k (p a) := fun a => by
      have h3 : j.series 0 (r.series 0 a) = UniversalEnvelopingAlgebra.ι k (p a) := by
        rw [hj, hr, e.apply_symm_apply]
      rw [two_smul, two_smul, h1, ← h.counit_one, ← h.comul_mul, ← h3]
      simp only [two_zsmul, SeriesModule.series_add, SeriesModule.series_sub, Pi.add_apply,
        Pi.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, series_comp_zero r j]
      rfl
    have : IsIso (primitiveDefect B ≫ s + r ≫ j) := by
      refine SeriesModule.isIso_of_bijective _ (Enveloping.bijective_of_eigenvectors
        ((primitiveDefect B ≫ s + r ≫ j).series 0) hspan fun ⟨x, n⟩ => ?_)
      change ∃ c : k, c ≠ 0 ∧ (primitiveDefect B ≫ s + r ≫ j).series 0
        (UniversalEnvelopingAlgebra.ι k x ^ n) = c • UniversalEnvelopingAlgebra.ι k x ^ n
      simp only [h2, hp, Enveloping.mul_comul_ι_pow, Enveloping.counit_ι_pow]
      match n with
      | 0 => exact ⟨1, one_ne_zero, by simp⟩
      | 1 => exact ⟨1, one_ne_zero, by simp⟩
      | n + 2 =>
        refine ⟨2 ^ (n + 2) - 2, hpow n, ?_⟩
        simp
        module
    exact ⟨asIso (primitiveDefect B ≫ s + r ≫ j), rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : B ⊗ B ≅ B ⊗ B, R.hom = ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) -
      (2 : ℤ) • 𝟙 (B ⊗ B) + (2 : ℤ) • ((ε[B] ≫ η[B]) ▷ B) + (2 : ℤ) • (B ◁ (ε[B] ≫ η[B])) := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : B ⊗ B ⟶ B ⊗ B, ρ = ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) -
      (2 : ℤ) • 𝟙 (B ⊗ B) + (2 : ℤ) • ((ε[B] ≫ η[B]) ▷ B) + (2 : ℤ) • (B ◁ (ε[B] ≫ η[B])) :=
      ⟨_, rfl⟩
    have h1 : ∀ a b : UniversalEnvelopingAlgebra k g, ρ.series 0 (a ⊗ₜ[k] b) =
        LinearMap.mul' k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.comul k g a) ⊗ₜ[k]
            LinearMap.mul' k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.comul k g b) -
          (2 : k) • (a ⊗ₜ[k] b) +
          (2 : k) •
            (algebraMap k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.counit k g a) ⊗ₜ[k] b) +
          (2 : k) •
            (a ⊗ₜ[k] algebraMap k (UniversalEnvelopingAlgebra k g) (hopfAlgebra.counit k g b)) :=
      fun a b => by
        rw [two_smul, two_smul, two_smul, ← h.counit_one, ← h.counit_one, ← h.comul_mul,
          ← h.comul_mul, hρ]
        simp only [two_zsmul, SeriesModule.series_add, SeriesModule.series_sub, Pi.add_apply,
          Pi.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, series_tensorHom_zero]
        rfl
    have h2 : Submodule.span k (Set.range fun q : (g × ℕ) × (g × ℕ) =>
        (UniversalEnvelopingAlgebra.ι k q.1.1 ^ q.1.2) ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k q.2.1 ^ q.2.2)) = ⊤ := by
      rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hspan, Submodule.map₂_span_span,
        Set.image2_range]
      rfl
    have : IsIso ρ := by
      refine SeriesModule.isIso_of_bijective _ (Enveloping.bijective_of_eigenvectors
        (ρ.series 0) h2 fun ⟨⟨x, n⟩, ⟨y, m⟩⟩ => ?_)
      change ∃ c : k, c ≠ 0 ∧ ρ.series 0 ((UniversalEnvelopingAlgebra.ι k x ^ n) ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y ^ m)) = c • ((UniversalEnvelopingAlgebra.ι k x ^ n) ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y ^ m))
      simp only [h1, Enveloping.mul_comul_ι_pow, Enveloping.counit_ι_pow]
      match n, m with
      | 0, 0 => exact ⟨3, by norm_num, by simp; module⟩
      | 0, m + 1 => exact ⟨2 ^ (m + 1), pow_ne_zero _ two_ne_zero, by simp⟩
      | n + 1, 0 =>
        exact ⟨2 ^ (n + 1), pow_ne_zero _ two_ne_zero, by simp [TensorProduct.smul_tmul']⟩
      | n + 1, m + 1 =>
        refine ⟨2 ^ (n + m + 2) - 2, hpow (n + m), ?_⟩
        have h3 : (2 : k) ^ (m + 1) * 2 ^ (n + 1) = 2 ^ (n + m + 2) := by ring
        simp [TensorProduct.smul_tmul', smul_smul, sub_smul, h3]
    exact ⟨asIso ρ, hρ⟩
  have hK : IsIso ((j - j ≫ primitiveDefect B ≫ R.inv ≫ s) ≫ r) := by
    have h1 : ((j - j ≫ primitiveDefect B ≫ R.inv ≫ s) ≫ r).series 0 = LinearMap.id := by
      ext x
      rw [series_comp_zero, LinearMap.comp_apply, SeriesModule.series_sub, Pi.sub_apply,
        LinearMap.sub_apply, series_comp_zero j, series_comp_zero (primitiveDefect B),
        LinearMap.comp_apply, LinearMap.comp_apply, hj, h.primitiveDefect_ι, map_zero, sub_zero,
        hr, hp1, e.symm_apply_apply]
      rfl
    refine SeriesModule.isIso_of_bijective _ ?_
    rw [h1]
    exact Function.bijective_id
  obtain ⟨P, hP, -⟩ := exists_primitivePart j r s T R hjε hs hT hR hK
  refine ⟨P, fun x => ?_⟩
  have h1 : T.hom.series 0 (UniversalEnvelopingAlgebra.ι k (e x)) =
      UniversalEnvelopingAlgebra.ι k (e x) := by
    rw [hT, SeriesModule.series_add, Pi.add_apply, LinearMap.add_apply, series_comp_zero,
      series_comp_zero, LinearMap.comp_apply, LinearMap.comp_apply, h.primitiveDefect_ι, map_zero,
      hr, hp1, hj, e.apply_symm_apply]
    exact zero_add _
  rw [hP, series_comp_zero, LinearMap.comp_apply, hj, ← h1, ← LinearMap.comp_apply,
    ← series_comp_zero, Iso.hom_inv_id, h1]
  rfl

end FurtherTheorems.EtingofKazhdan
