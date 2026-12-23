import Canon.Lemmas.LanglandsStatement.Whittaker.ConnectionExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.InjectiveDimension

/-!
# The operators on a smooth algebra have finite global dimension

The differential operators on a smooth algebra over a field of characteristic zero form a noetherian
ring of finite global dimension.  There need not be coordinates: there are some on a cover.

## Main results

* `DerivedGeometry.isNoetherianRing_operators_of_smooth`
* `DerivedGeometry.exists_hasProjectiveDimensionLT_operators`: finite modules.
* `DerivedGeometry.exists_hasInjectiveDimensionLT_operators`: all modules.
-/

universe u

open CategoryTheory

/-- Modules of fractions of finite modules are finite. -/
theorem LinearMap.IsFractionsAt.finite {D E L N : Type*} [Ring D] [Ring E] {ε : D →+* E} {a : D}
    [AddCommGroup L] [Module D L] [AddCommGroup N] [Module E N] {v : L →ₛₗ[ε] N}
    (hv : v.IsFractionsAt a) (ha : IsUnit (ε a)) [Module.Finite D L] : Module.Finite E N := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := D) (M := L)
  refine ⟨t.image v, top_unique fun y _ => ?_⟩
  obtain ⟨n, m, h⟩ := hv.surj y
  rw [map_pow] at h
  refine ((Submodule.span E (t.image v : Set N)).smul_mem_iff_of_isUnit (ha.pow n)).1 (h ▸ ?_)
  refine Submodule.span_induction (p := fun m _ => v m ∈ Submodule.span E (t.image v : Set N))
    (fun m hm => Submodule.subset_span (Finset.mem_image_of_mem v hm)) ?_
    (fun m m' _ _ hm hm' => ?_) (fun c m _ hm => ?_) (ht.ge (Submodule.mem_top (x := m)))
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hm hm'
  · rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hm

namespace DerivedGeometry

open SmoothCrystals SatakeTheory.CoarseFunctor.Spencer

variable (k C : Type u) [Field k] [CharZero k] [CommRing C] [Algebra k C] [Algebra.Smooth k C]

omit [CharZero k] in
/-- There are coordinates on a finite cover. -/
theorem exists_finset_coordinateSystem : ∃ (s : Finset C) (d : ℕ), Ideal.span (s : Set C) = ⊤ ∧
    ∀ g ∈ s, ∃ n ≤ d, Nonempty (CoordinateSystem k (Localization.Away g) (Fin n)) := by
  have hs : Ideal.span {g : C | ∃ n, Nonempty (CoordinateSystem k (Localization.Away g)
      (Fin n))} = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, H⟩ := exists_coordinateSystem_away (k := k) m
    exact hf (hle (Ideal.subset_span (H (Localization.Away f))))
  obtain ⟨s, hs', hs⟩ := (Ideal.span_eq_top_iff_finite _).1 hs
  choose! n hn using fun g (hg : g ∈ s) => hs' hg
  exact ⟨s, s.sup n, hs, fun g hg => ⟨n g, Finset.le_sup hg, hn g hg⟩⟩

/-- **The operators on a smooth algebra are noetherian.** -/
theorem isNoetherianRing_operators_of_smooth : IsNoetherianRing (differentialOperators k C) := by
  obtain ⟨s, d, hs, hc⟩ := exists_finset_coordinateSystem k C
  have (g : C) : Algebra.FormallyEtale C (Localization.Away g) :=
    .of_isLocalization (Submonoid.powers g)
  have (g : C) : Algebra.Smooth k (Localization.Away g) := .comp k C _
  refine RingHom.IsFractionsAt.isNoetherianRing (D := differentialOperators k C)
    (φ := (mulOperator (k := k) (A := C)).toRingHom) (s := s)
    (E := fun g => differentialOperators k (Localization.Away g))
    (ε := fun g => extendOperator k C (Localization.Away g)) hs
    (fun g _ => isFractionsAt_extendOperator g) s.finite_toSet fun g hg => ?_
  obtain ⟨n, -, ⟨c⟩⟩ := hc g hg
  exact c.isNoetherianRing_differentialOperators.1

/-- **Finite modules over the operators** have bounded projective dimension. -/
theorem exists_hasProjectiveDimensionLT_operators :
    ∃ n, ∀ (M : ModuleCat.{u} (differentialOperators k C))
      [Module.Finite (differentialOperators k C) M], HasProjectiveDimensionLT M n := by
  obtain ⟨s, d, hs, hc⟩ := exists_finset_coordinateSystem k C
  have (g : C) : Algebra.FormallyEtale C (Localization.Away g) :=
    .of_isLocalization (Submonoid.powers g)
  have (g : C) : Algebra.Smooth k (Localization.Away g) := .comp k C _
  refine ⟨d + 1 + 1, fun M _ => RingHom.IsFractionsAt.hasProjectiveDimensionLT
    (D := differentialOperators k C) (φ := (mulOperator (k := k) (A := C)).toRingHom) (s := s)
    (E := fun g => differentialOperators k (Localization.Away g))
    (ε := fun g => extendOperator k C (Localization.Away g)) hs
    (fun g _ => isFractionsAt_extendOperator g) s.finite_toSet
    (fun g _ L => ⟨_, exists_isFractionsAt g L⟩) (fun g hg => ?_) fun g hg => ?_⟩
  · obtain ⟨n, -, ⟨c⟩⟩ := hc g hg
    exact c.isNoetherianRing_differentialOperators.1
  · obtain ⟨n, hn, ⟨c⟩⟩ := hc g hg
    obtain ⟨v, hv⟩ := exists_isFractionsAt (k := k) (B := Localization.Away g) g M
    have h := hv.finite (isFractionsAt_extendOperator g).isUnit
    have : IsRegularRing (Localization.Away g) :=
      (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
    have : IsNoetherianRing (Localization.Away g) := Algebra.FiniteType.isNoetherianRing k _
    have := DifferentialFrame.hasProjectiveDimensionLT c.isCoordinate_differentialFrame
      (fun _ _ => inferInstance) (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P)
      ((inverseImage k C (Localization.Away g)).obj M)
    exact ⟨_, v, hv, hasProjectiveDimensionLT_of_ge _ (n + 2) _ (by omega)⟩

/-- **Modules over the operators** have bounded injective dimension. -/
theorem exists_hasInjectiveDimensionLT_operators :
    ∃ n, ∀ M : ModuleCat.{u} (differentialOperators k C), HasInjectiveDimensionLT M n := by
  obtain ⟨n, hn⟩ := exists_hasProjectiveDimensionLT_operators k C
  exact ⟨n + 1, fun M => SatakeTheory.CoarseFunctor.hasInjectiveDimensionLT_of_quotient n M
    fun I i hi => (hn _).subsingleton _ n i hi.le M⟩

end DerivedGeometry
