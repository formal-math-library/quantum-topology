/-
Points of a subring reached over finite extensions.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.CommonDenominator
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RingHom.Finite

/-!
# Points over finite extensions

Let `S` be a domain of finite type over an algebraically closed field and `R` a subring.  Not every
point of `R` is the image of a point of `S`, but there is a finite extension `T` of `R` with a
non-empty open part over which there is a map from `S`, and every point of `R` extends to `T`.

## Main results

* `BundleQuotient.exists_algHom_comp_eq_of_isIntegral`: points extend along integral maps.
* `BundleQuotient.exists_finite_algHom_away`: the extension `T`.
-/

open TensorProduct

universe u

namespace BundleQuotient

/-- A point with values in an algebraically closed field that kills the kernel of an integral map
extends along it. -/
theorem exists_algHom_comp_eq_of_isIntegral {K R T : Type*} [Field K] [IsAlgClosed K] [CommRing R]
    [Algebra K R] [CommRing T] [Algebra K T] {f : R →ₐ[K] T} (hi : f.toRingHom.IsIntegral)
    {z : R →ₐ[K] K} (hz : RingHom.ker f ≤ RingHom.ker z) : ∃ t : T →ₐ[K] K, t.comp f = z := by
  algebraize [f.toRingHom]
  have : (RingHom.ker z).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective z fun c ↦ ⟨algebraMap K R c, z.commutes c⟩
  obtain ⟨Q, hQ, hQz⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := T) (RingHom.ker z) hz
  have hfz (r : R) : Ideal.Quotient.mk Q (f r) = algebraMap K (T ⧸ Q) (z r) := by
    have h : r - algebraMap K R (z r) ∈ RingHom.ker z := by simp [RingHom.mem_ker]
    rw [← hQz, Ideal.mem_comap] at h
    have := Ideal.Quotient.eq_zero_iff_mem.2 h
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this.trans (congrArg (Ideal.Quotient.mk Q) (f.commutes (z r)))
  have : Algebra.IsIntegral K (T ⧸ Q) := ⟨fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp, hpy⟩ := hi y
    refine ⟨p.map z.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h : (algebraMap K (T ⧸ Q)).comp z.toRingHom = (Ideal.Quotient.mk Q).comp f.toRingHom :=
      RingHom.ext fun r ↦ (hfz r).symm
    rw [h, ← Polynomial.hom_eval₂, hpy, map_zero]⟩
  let e : K ≃ₐ[K] T ⧸ Q := AlgEquiv.ofBijective (Algebra.ofId K (T ⧸ Q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K Q), AlgHom.ext fun r ↦
    (congrArg e.symm (hfz r)).trans (e.symm_apply_apply (z r))⟩

/-- Let `S` be a domain of finite type over the field `K` and `R` a subring.  There is a domain `T`
that is finite over `R` and has a non-empty open part with a map from `S`. -/
theorem exists_finite_algHom_away {K R S : Type u} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [IsDomain S] [Algebra K S] [Algebra.FiniteType K S] (φ : R →ₐ[K] S)
    (hφ : Function.Injective φ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra K T) (f : R →ₐ[K] T) (s : T)
      (g : S →ₐ[K] Localization.Away s), Function.Injective f ∧ f.toRingHom.Finite ∧ s ≠ 0 ∧
        ∀ r, g (φ r) = algebraMap T (Localization.Away s) (f r) := by
  algebraize [φ.toRingHom]
  have : IsDomain R := hφ.isDomain φ.toRingHom
  have : IsScalarTower K R S := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.of_restrictScalars_finiteType K R S).out
  let F := FractionRing R
  have : Nontrivial (F ⊗[R] S) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left R F S hφ
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (F ⊗[R] S)
  let L := (F ⊗[R] S) ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Algebra.FiniteType R S := ⟨G, hG⟩
  have : Algebra.FiniteType F L := .of_surjective (Ideal.Quotient.mkₐ F m)
    Ideal.Quotient.mk_surjective
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  have hRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  have : Algebra.IsAlgebraic R L :=
    IsFractionRing.comap_isAlgebraic_iff.2 (inferInstance : Algebra.IsAlgebraic F L)
  let h : S →ₐ[R] L := (Ideal.Quotient.mkₐ R m).comp Algebra.TensorProduct.includeRight
  classical
  obtain ⟨c, hc, hcG⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (G.image h)
  let T := Algebra.adjoin R ((G.image h).image (c • ·) : Set L)
  have hT : Module.Finite R T := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Finset.finite_toSet _) fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hcG y hy
  have hRT : Function.Injective (algebraMap R T) := fun a b hab ↦ hRL (congrArg Subtype.val hab)
  have hcT : algebraMap R T c ≠ 0 := (map_ne_zero_iff _ hRT).2 hc
  obtain ⟨g, -⟩ := CurveTorsor.exists_algHom_away_of_mul (A := T) h hG hcT fun x hx ↦
    ⟨⟨c • h x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hx)))⟩, Algebra.smul_def c (h x)⟩
  exact ⟨T, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom K R T,
    algebraMap R T c, g.restrictScalars K, hRT, RingHom.finite_algebraMap.2 hT, hcT, g.commutes⟩

end BundleQuotient
