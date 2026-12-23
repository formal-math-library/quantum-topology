import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Homogeneous affine varieties

A reduced affine variety over an algebraically closed field on whose points automorphisms act
transitively is smooth, because it has a smooth point.  A smooth affine domain is normal, since
its local rings are factorial.

## Main results

* `FurtherTheory.GinzburgKazhdan.smooth_of_forall_exists_comp_eq`: homogeneous varieties are smooth.
* `FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_of_smooth`: smooth domains are normal.
-/

open HopfAlgebra

universe u

namespace FurtherTheory.GinzburgKazhdan

variable (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B]

/-- A reduced affine variety with a transitive action of automorphisms on the points is smooth. -/
theorem smooth_of_forall_exists_comp_eq [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k B]
    [IsReduced B] [Nontrivial B]
    (h : ∀ φ ψ : B →ₐ[k] k, ∃ e : B ≃ₐ[k] B, φ.comp e.toAlgHom = ψ) : Algebra.Smooth k B := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k) (B := B)
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 ?_, inferInstance⟩
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal B)) bot_ne_top
  have : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have hne : (Algebra.smoothLocus k B).Nonempty :=
    ⟨⟨p, ‹_›⟩, isSmoothAt_of_mem_minimalPrimes p hp⟩
  by_contra hU
  have hclosed : IsClosed (Algebra.smoothLocus k B)ᶜ := Algebra.isOpen_smoothLocus.isClosed_compl
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.2 hU)
    hclosed.isLocallyClosed
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hne
    Algebra.isOpen_smoothLocus.isLocallyClosed
  rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hxc hyc
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_ker_eq (k := k) x.asIdeal
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_ker_eq (k := k) y.asIdeal
  obtain ⟨e, he⟩ := h ψ φ
  refine hx ?_
  have : Algebra.IsSmoothAt k y.asIdeal := hy
  refine isSmoothAt_comap_of_algEquiv e _ y.asIdeal ?_
  ext f
  rw [Ideal.mem_comap, ← hφ, ← hψ, RingHom.mem_ker, RingHom.mem_ker, ← he]
  rfl

/-- A smooth affine domain is normal. -/
theorem isIntegrallyClosed_of_smooth [Algebra.Smooth k B] [IsDomain B] : IsIntegrallyClosed B := by
  refine .of_localization_maximal fun m _ hm ↦ ?_
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have := Algebra.Smooth.uniqueFactorizationMonoid_atPrime k B m
  infer_instance

end FurtherTheory.GinzburgKazhdan
