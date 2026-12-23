/-
Functions without common divisors on smooth schemes.
-/
import Canon.Lemmas.FurtherProofs.LineExtension.PrimitiveFunctions
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Functions without common divisors on smooth schemes

Finitely many functions on an open part of a smooth scheme are, near each point of the scheme,
proportional to primitive functions.

## Main results

* `LineExtension.exists_isPrimitiveFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace LineExtension

/-- Functions on an open part of an integral affine scheme have a common denominator. -/
theorem exists_appTop_eq_mul {V W : Scheme.{u}} [IsAffine V] [IsIntegral V] [Nonempty W]
    (m : W ⟶ V) [IsOpenImmersion m] {ι : Type*} [Finite ι] (ρ : ι → Γ(W, ⊤)) :
    ∃ d : Γ(V, ⊤), m.appTop d ≠ 0 ∧ ∃ τ : ι → Γ(V, ⊤), ∀ i, m.appTop (τ i) = m.appTop d * ρ i := by
  let x := m (Classical.arbitrary W)
  have : Nonempty (m ''ᵁ ⊤ : V.Opens) := ⟨⟨x, ⟨_, trivial, rfl⟩⟩⟩
  have : Nonempty (⊤ : V.Opens) := ⟨⟨x, trivial⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V ⊤ (isAffineOpen_top V)
  let σ (i : ι) : Γ(V, m ''ᵁ ⊤) := (m.appIso ⊤).inv (ρ i)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(V, ⊤)) fun i ↦ V.germToFunctionField (m ''ᵁ ⊤) (σ i)
  choose τ hτ using hd
  let res (s : Γ(V, ⊤)) : Γ(V, m ''ᵁ ⊤) := V.presheaf.map (homOfLE le_top).op s
  have hres (s : Γ(V, ⊤)) : V.germToFunctionField (m ''ᵁ ⊤) (res s) =
      algebraMap Γ(V, ⊤) V.functionField s := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have happ (s : Γ(V, ⊤)) : m.appTop s = (m.appIso ⊤).hom (res s) := by
    rw [m.appIso_hom', ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]
    exact congr($(m.appLE_eq_app (U := ⊤)) s).symm
  refine ⟨d, fun h ↦ nonZeroDivisors.ne_zero d.2 ?_, τ, fun i ↦ ?_⟩
  · rw [happ] at h
    have h1 : res d = 0 := by simpa using congrArg (m.appIso ⊤).inv h
    exact IsFractionRing.injective Γ(V, ⊤) V.functionField (by rw [← hres, h1, map_zero, map_zero])
  · have h : res (τ i) = res d * σ i := V.germToFunctionField_injective _ (by
      rw [map_mul, hres, hres, hτ, Algebra.smul_def])
    rw [happ, h, map_mul, happ]
    simp [σ]

/-- **Functions on an open part of a smooth scheme without common divisor**: near each point
functions on an open part, one of which is one, are proportional to primitive functions. -/
theorem exists_isPrimitiveFamily {k : Type u} [Field k] {V W : Scheme.{u}} [IsAffine V]
    [IsIntegral V] (q : V ⟶ Spec (.of k)) [Smooth q] [Nonempty W] (m : W ⟶ V) [IsOpenImmersion m]
    {ι : Type*} [Finite ι] {ρ : ι → Γ(W, ⊤)} {l : ι} (hl : ρ l = 1) (s : V) :
    ∃ b : ι → Γ(V, ⊤), (∀ i j, m.appTop (b i) * ρ j = m.appTop (b j) * ρ i) ∧
      ∃ U : V.Opens, s ∈ U ∧ ∀ {T : Scheme.{u}} [IsAffine T] (g : T ⟶ V) [IsOpenImmersion g],
        Set.range g ⊆ U → IsPrimitiveFamily fun i ↦ g.appTop (b i) := by
  obtain ⟨d, hd, τ, hτ⟩ := exists_appTop_eq_mul m ρ
  have : IsIntegral W := isIntegral_of_isOpenImmersion m
  have hl : τ l ≠ 0 := fun h ↦ hd (by rw [← mul_one (m.appTop d), ← hl, ← hτ, h, map_zero])
  let φ : k →+* Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom
  let _ := φ.toAlgebra
  have hφ : φ.Smooth := RingHom.Smooth.propertyIsLocal.respectsIso.2 q.appTop.hom
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    (HasRingHomProperty.appTop @Smooth q inferInstance)
  have : Algebra.Smooth k Γ(V, ⊤) := hφ
  have : IsNoetherianRing Γ(V, ⊤) := Algebra.FiniteType.isNoetherianRing k _
  let P := (IsLocalRing.maximalIdeal (V.presheaf.stalk s)).comap (V.presheaf.germ ⊤ s trivial).hom
  have := Algebra.Smooth.uniqueFactorizationMonoid_atPrime k Γ(V, ⊤) P
  obtain ⟨b, hb, f, hf, hfb⟩ := exists_isPrimitive P hl
  refine ⟨b, fun i j ↦ mul_left_cancel₀ hd ?_, V.basicOpen f, ?_, fun {T} _ g _ hg ↦
    isPrimitiveFamily_of_isAffine
      (hfb.of_away (HasRingHomProperty.appTop @Flat g inferInstance) ?_)⟩
  · have h := congrArg m.appTop (hb i j)
    rw [map_mul, map_mul, hτ, hτ] at h
    linear_combination -h
  · rw [V.mem_basicOpen_top]
    exact not_not.1 fun h ↦ hf ((IsLocalRing.mem_maximalIdeal _).2 h)
  · refine RingedSpace.isUnit_of_isUnit_germ _ _ _ fun x _ ↦ (Scheme.mem_basicOpen_top T _ x).1 ?_
    rw [← Scheme.preimage_basicOpen_top]
    exact hg ⟨x, rfl⟩

end LineExtension
