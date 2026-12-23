/-
The vanishing ideal of the image of an irreducible affine variety.
-/
import Mathlib.RingTheory.Nullstellensatz

/-!
# Images of irreducible varieties are irreducible

Let `A` be a domain of finite type over an algebraically closed field `k` and `Φ` a family of
elements of `A`.  The polynomials that vanish at the image of all points of `A` are the relations
between the `Φ i`, a prime ideal; so the image has irreducible closure.  This applies to a domain
`H` of functions and a family of polynomials over it, whose points are a point of `H` with a
vector.

## Main results

* `MvPolynomial.vanishingIdeal_range_eval`: the vanishing ideal of the image is the kernel.
* `MvPolynomial.isPrime_vanishingIdeal_range_eval₂`: it is prime.
-/

namespace MvPolynomial

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [IsReduced A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- An element of a reduced affine algebra that vanishes at all points is zero. -/
theorem eq_zero_of_forall_algHom_apply_eq_zero {a : A} (h : ∀ χ : A →ₐ[k] k, χ a = 0) : a = 0 := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  have ha : a ∈ (⊥ : Ideal A).jacobson := Ideal.mem_sInf.2 fun {m} hm => by
    have : m.IsMaximal := hm.2
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
    let e : k ≃ₐ[k] A ⧸ m :=
      AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (e.symm.injective ((h (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m))).trans (map_zero _).symm))
  rwa [IsJacobsonRing.out hJ ((Ideal.isRadical_bot_iff).2 ‹_›), Ideal.mem_bot] at ha

variable {ι : Type*}

/-- The polynomials vanishing on the image of the points of an affine variety are the relations
between the coordinates of the map. -/
theorem vanishingIdeal_range_eval (Φ : ι → A) :
    vanishingIdeal k (Set.range fun (χ : A →ₐ[k] k) (i : ι) => χ (Φ i)) =
      RingHom.ker (aeval Φ) := by
  have h : ∀ (χ : A →ₐ[k] k) F, χ (aeval Φ F) = aeval (fun i => χ (Φ i)) F := fun χ F => by
    rw [← AlgHom.comp_apply, comp_aeval]
  refine Ideal.ext fun F => ?_
  rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
  refine ⟨fun hF => eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun χ => ?_, ?_⟩
  · rw [h]
    exact hF _ ⟨χ, rfl⟩
  · rintro hF _ ⟨χ, rfl⟩
    rw [← h, hF, map_zero]

/-- The image of the product of an irreducible affine variety with an affine space under a
polynomial map has prime vanishing ideal. -/
theorem isPrime_vanishingIdeal_range_eval₂ {H β : Type*} [CommRing H] [IsDomain H] [Algebra k H]
    [Algebra.FiniteType k H] [Finite β] (Φ : ι → MvPolynomial β H) :
    (vanishingIdeal k (Set.range fun (p : (H →ₐ[k] k) × (β → k)) (i : ι) =>
      eval₂ p.1.toRingHom p.2 (Φ i))).IsPrime := by
  have hrange : (Set.range fun (p : (H →ₐ[k] k) × (β → k)) (i : ι) =>
      eval₂ p.1.toRingHom p.2 (Φ i)) =
      Set.range fun (χ : MvPolynomial β H →ₐ[k] k) (i : ι) => χ (Φ i) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨g, x⟩, rfl⟩
      exact ⟨AlgHom.mk' (eval₂Hom g.toRingHom x) fun c F => by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k H (MvPolynomial β H)], rfl⟩
    · rintro _ ⟨χ, rfl⟩
      refine ⟨(χ.comp (IsScalarTower.toAlgHom k H (MvPolynomial β H)), fun b => χ (X b)),
        _root_.funext fun i => ?_⟩
      exact DFunLike.congr_fun
        (ringHom_ext (f := eval₂Hom _ _) (g := χ.toRingHom) (fun r => by simp [algebraMap_eq])
          fun b => by simp) (Φ i)
  have : Algebra.FiniteType k (MvPolynomial β H) :=
    Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  rw [hrange, vanishingIdeal_range_eval]
  exact RingHom.ker_isPrime _

end MvPolynomial
