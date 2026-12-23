/-
Étale algebras over regular rings.
-/
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Étale algebras over regular rings

## Main results

* `FurtherNotions.TorusCentre.isRegularRing_of_formallyUnramified`: a flat unramified algebra over a
  regular ring is regular.
* `FurtherNotions.TorusCentre.isRegularRing_range`: so is its image in a field that contains the ring.
-/

open IsLocalRing

namespace FurtherNotions.TorusCentre

/-- **A flat unramified algebra over a regular ring is regular.** -/
theorem isRegularRing_of_formallyUnramified (D S : Type*) [CommRing D] [CommRing S] [Algebra D S]
    [IsRegularRing D] [Module.Flat D S] [Algebra.FormallyUnramified D S]
    [Algebra.EssFiniteType D S] : IsRegularRing S := by
  have : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing D S
  refine ⟨fun q _ => ?_⟩
  let p := q.under D
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq D p q).1 inferInstance).2
  rw [IsScalarTower.algebraMap_eq D (Localization.AtPrime p), ← Ideal.map_map,
    Localization.AtPrime.map_eq_maximalIdeal] at h
  refine .of_spanFinrank_maximalIdeal_le _ ?_
  rw [← h, IsLocalization.AtPrime.ringKrullDim_eq_height q]
  refine (Nat.cast_le.2 (Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _))).trans ?_
  rw [IsRegularLocalRing.spanFinrank_maximalIdeal, IsLocalization.AtPrime.ringKrullDim_eq_height p,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
  exact_mod_cast le_self_add

/-- An unramified extension of domains, essentially of finite type, is algebraic. -/
theorem isAlgebraic_of_formallyUnramified (D B : Type*) [CommRing D] [IsDomain D] [CommRing B]
    [IsDomain B] [Algebra D B] [FaithfulSMul D B] [Algebra.FormallyUnramified D B]
    [Algebra.EssFiniteType D B] : Algebra.IsAlgebraic D B := by
  let F := FractionRing D
  let E := FractionRing B
  let _ := FractionRing.liftAlgebra D E
  have : Algebra.FormallyUnramified B E := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyUnramified D E := .comp D B E
  have : Algebra.FormallyUnramified F E := .of_restrictScalars D F E
  have : Algebra.EssFiniteType D E := .comp D B E
  have : Algebra.EssFiniteType F E := .of_comp D F E
  have : Module.Finite F E := Algebra.FormallyUnramified.finite_of_free F E
  have : Algebra.IsAlgebraic D E := (IsFractionRing.comap_isAlgebraic_iff (K := F)).2 inferInstance
  exact .tower_bot_of_injective (A := E) (FaithfulSMul.algebraMap_injective B E)

/-- The image of an étale algebra over a regular domain in a field that contains the domain is
regular. -/
theorem isRegularRing_range {D S K : Type*} [CommRing D] [IsDomain D] [CommRing S] [Algebra D S]
    [IsRegularRing D] [Module.Flat D S] [Algebra.FormallyUnramified D S]
    [Algebra.EssFiniteType D S] [Field K] [Algebra D K] [FaithfulSMul D K] (f : S →ₐ[D] K) :
    IsRegularRing f.range := by
  have : IsRegularRing S := isRegularRing_of_formallyUnramified D S
  have : IsNoetherianRing f.range := isNoetherianRing_of_surjective S _ f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective
  refine ⟨fun Q _ => ?_⟩
  let q := Q.comap f.rangeRestrict.toRingHom
  let θ := Localization.localRingHom q Q f.rangeRestrict.toRingHom rfl
  have hq (s : S) (hs : s ∉ q) : f s ≠ 0 := fun h => hs (Ideal.mem_comap.2 (by
    rw [show f.rangeRestrict.toRingHom s = 0 from Subtype.ext h]
    exact zero_mem Q))
  let B := Localization.AtPrime q
  have : IsDomain B := IsRegularLocalRing.isDomain B
  have hB (x : S) (hx : algebraMap S B x = 0) : f x = 0 := by
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl B x).1 hx
    exact (mul_eq_zero.1 ((map_mul f _ _).symm.trans ((congrArg f ht).trans
      (map_zero f)))).resolve_left (hq t t.2)
  have : FaithfulSMul D B := by
    refine (faithfulSMul_iff_algebraMap_injective D B).2 ((injective_iff_map_eq_zero _).2
      fun d hd => FaithfulSMul.algebraMap_injective D K ?_)
    rw [IsScalarTower.algebraMap_apply D S B] at hd
    rw [map_zero, ← f.commutes, hB _ hd]
  have : Algebra.FormallyUnramified S B := .of_isLocalization q.primeCompl
  have : Algebra.FormallyUnramified D B := .comp D S B
  have : Algebra.EssFiniteType S B := .of_isLocalization _ q.primeCompl
  have : Algebra.EssFiniteType D B := .comp D S B
  have := isAlgebraic_of_formallyUnramified D B
  have hθ : Function.Injective θ := by
    refine (injective_iff_map_eq_zero θ).2 fun x hx => ?_
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    have ha : f a = 0 := by
      rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
      obtain ⟨t, ht⟩ := hx
      refine (mul_eq_zero.1 (congrArg Subtype.val ht)).resolve_left fun h => t.2 ?_
      rw [show (t : f.range) = 0 from Subtype.ext h]
      exact zero_mem Q
    suffices h : algebraMap S B a = 0 by rw [IsLocalization.mk'_eq_iff_eq_mul, h, zero_mul]
    by_contra h
    obtain ⟨r, hr, ⟨b, hb⟩⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := D)
      (algebraMap S B a)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h)
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl b
    have h1 := hB (algebraMap D S r * t - a * b) (by
      rw [map_sub, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, hb, mul_assoc,
        IsLocalization.mk'_spec, sub_self])
    rw [map_sub, map_mul, map_mul, ha, zero_mul, sub_zero, f.commutes] at h1
    exact hr (FaithfulSMul.algebraMap_injective D K
      (((mul_eq_zero.1 h1).resolve_right (hq t t.2)).trans (map_zero _).symm))
  refine IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective θ ⟨hθ, fun y => ?_⟩)
  obtain ⟨⟨_, a, rfl⟩, ⟨⟨_, s, rfl⟩, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl y
  exact ⟨IsLocalization.mk' _ a ⟨s, hs⟩, Localization.localRingHom_mk' ..⟩

end FurtherNotions.TorusCentre
