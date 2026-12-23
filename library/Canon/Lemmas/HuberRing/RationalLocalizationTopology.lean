import Canon.AlgebraicGeometry.Adic.Spectrum
import Canon.Lemmas.HuberRing.RationalLocalization

/-!
# Values of the rational localisation topology

For a topological ring `A`, a finite subset `T` and a unit `s` of `A`, the rational localisation
`A(T/s)` is computed in two cases.

* If every neighbourhood of `0` in `A` contains an open additive subgroup and every fraction
  `t / s` with `t ∈ T` is power-bounded in `A`, the topology of `A(T/s)` is that of `A`, carried
  along the bijection `A → A[1/s]`.
* If some fraction `t / s` with `t ∈ T` has a topologically nilpotent inverse, the topology of
  `A(T/s)` is indiscrete.
* If `A` is discrete, so is `A(T/s)`.

In a Huber ring `A` each of whose elements is power-bounded or has a topologically nilpotent
inverse, one of the two cases holds for every `T` and every unit `s`. If moreover every element
of `A` is a unit or nilpotent, as in a nonarchimedean field or in the dual numbers over one, every
`A(T/s)` is a Huber ring, and a uniform one when `A` is uniform.
-/

open Filter Topology

universe u

namespace Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- If `s` is a unit with inverse `u`, every neighbourhood of `0` in `A` contains an open
additive subgroup and every `t * u` with `t ∈ T` is power-bounded, the rational localisation
topology is the topology of `A` carried to `A[1/s]`. -/
theorem rationalLocalizationTopology_eq_unitRingTopology
    (hA : ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, IsOpen (G : Set A) ∧ (G : Set A) ⊆ U)
    (T : Finset A) {s u : A} (hu : s * u = 1) (hT : ∀ t ∈ T, IsPowerBounded (t * u)) :
    rationalLocalizationTopology T s =
      Localization.Away.unitRingTopology (IsUnit.of_mul_eq_one _ hu) := by
  have hs : IsUnit s := IsUnit.of_mul_eq_one _ hu
  refine le_antisymm (sInf_le ⟨fun U hU => ?_, ?_, fun t ht => ?_⟩)
    (le_sInf fun τ hτ => Localization.Away.unitRingTopology_le hs hτ.2.1)
  · exact Localization.Away.exists_addSubgroup_subset_unitRingTopology hs hA hU
  · exact @IsHomeomorph.continuous _ _ _ (_) _
      (Localization.Away.isHomeomorph_algebraMap_unitRingTopology hs)
  · rw [Localization.Away.mk'_eq_algebraMap_mul hu,
      Localization.Away.isPowerBounded_algebraMap_unitRingTopology_iff]
    exact hT t ht

/-- If `s` is a unit with inverse `u` and, for some `t ∈ T`, the fraction `t * u` has a
topologically nilpotent inverse `y`, the rational localisation topology is indiscrete. -/
theorem rationalLocalizationTopology_eq_top_of_mul_eq_one (T : Finset A) {s u t y : A}
    (hu : s * u = 1) (ht : t ∈ T) (hy : t * u * y = 1) (hnil : IsTopologicallyNilpotent y) :
    rationalLocalizationTopology T s = ⊤ := by
  refine sInf_eq_top.2 fun τ hτ => ?_
  refine Localization.Away.eq_top_of_isPowerBounded_of_isTopologicallyNilpotent
    (IsUnit.of_mul_eq_one _ hu) τ hτ.2.1 hy hnil ?_
  rw [← Localization.Away.mk'_eq_algebraMap_mul hu]
  exact hτ.2.2 t ht

omit [IsTopologicalRing A] in
/-- Over a discrete ring the rational localisation topology is discrete. -/
theorem rationalLocalizationTopology_eq_bot [DiscreteTopology A] (T : Finset A) (s : A) :
    rationalLocalizationTopology T s = ⊥ :=
  le_antisymm (sInf_le ⟨fun _ hU => RingTopology.exists_addSubgroup_subset_bot hU,
    @continuous_of_discreteTopology A _ _ (Localization.Away s) (_) _,
    fun _ _ => RingTopology.isBounded_bot _⟩) bot_le

/-- For a Huber ring `A`, the rational localisation `A({1}/1)` is a uniform Huber ring exactly
when `A` is. -/
theorem isUniformHuberRing_rationalLocalizationTopology_one_iff (h : IsHuberRing A) :
    @IsUniformHuberRing (Localization.Away (1 : A)) _
      (rationalLocalizationTopology {1} (1 : A)).toTopologicalSpace ↔ IsUniformHuberRing A := by
  have h1 : rationalLocalizationTopology {1} (1 : A) =
      Localization.Away.unitRingTopology isUnit_one :=
    rationalLocalizationTopology_eq_unitRingTopology
      (fun _ hU => h.exists_addSubgroup_subset hU) {1} (mul_one 1) fun t ht => by
        rw [Finset.mem_singleton.1 ht, mul_one]
        exact isPowerBounded_one
  rw [h1]
  exact Localization.Away.isUniformHuberRing_unitRingTopology_iff isUnit_one

/-- Let every neighbourhood of `0` in `A` contain an open additive subgroup, and let every
element of `A` be power-bounded or have a topologically nilpotent inverse. For a unit `s`, the
rational localisation topology is the topology of `A` carried to `A[1/s]`, or it is
indiscrete. -/
theorem rationalLocalizationTopology_eq_unitRingTopology_or_eq_top
    (hA : ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, IsOpen (G : Set A) ∧ (G : Set A) ⊆ U)
    (hdich : ∀ x : A, IsPowerBounded x ∨ ∃ y, x * y = 1 ∧ IsTopologicallyNilpotent y)
    (T : Finset A) {s : A} (hs : IsUnit s) :
    rationalLocalizationTopology T s = Localization.Away.unitRingTopology hs ∨
      rationalLocalizationTopology T s = ⊤ := by
  obtain ⟨u, hu⟩ := hs.exists_right_inv
  by_cases hT : ∀ t ∈ T, IsPowerBounded (t * u)
  · exact Or.inl (rationalLocalizationTopology_eq_unitRingTopology hA T hu hT)
  · push Not at hT
    obtain ⟨t, ht, hnb⟩ := hT
    obtain ⟨y, hy, hnil⟩ := (hdich (t * u)).resolve_left hnb
    exact Or.inr (rationalLocalizationTopology_eq_top_of_mul_eq_one T hu ht hy hnil)

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The localisation of a ring at a nilpotent element has one element. -/
theorem subsingleton_away_of_isNilpotent {s : A} (hs : IsNilpotent s) :
    Subsingleton (Localization.Away s) := by
  obtain ⟨n, hn⟩ := hs
  exact IsLocalization.subsingleton (M := Submonoid.powers s) ⟨n, hn⟩

/-- Let `A` be a uniform Huber ring each of whose elements is power-bounded or has a
topologically nilpotent inverse. For `s` a unit or nilpotent, the rational localisation `A(T/s)`
is a uniform Huber ring. -/
theorem isUniformHuberRing_rationalLocalizationTopology (h : IsUniformHuberRing A)
    (hdich : ∀ x : A, IsPowerBounded x ∨ ∃ y, x * y = 1 ∧ IsTopologicallyNilpotent y)
    (T : Finset A) {s : A} (hs : IsUnit s ∨ IsNilpotent s) :
    @IsUniformHuberRing (Localization.Away s) _
      (rationalLocalizationTopology T s).toTopologicalSpace := by
  rcases hs with hs | hs
  · rcases rationalLocalizationTopology_eq_unitRingTopology_or_eq_top
      (fun _ hU => h.toIsHuberRing.exists_addSubgroup_subset hU) hdich T hs with h1 | h1
    · rw [h1]
      exact (Localization.Away.isUniformHuberRing_unitRingTopology_iff hs).2 h
    · rw [h1, RingTopology.toTopologicalSpace_top]
      exact IsUniformHuberRing.of_indiscrete _
  · have := subsingleton_away_of_isNilpotent hs
    exact @IsUniformHuberRing.of_subsingleton _ _
      (rationalLocalizationTopology T s).toTopologicalSpace _

/-- Let `A` be a Huber ring each of whose elements is power-bounded or has a topologically
nilpotent inverse. For `s` a unit or nilpotent, the rational localisation `A(T/s)` is a Huber
ring. -/
theorem isHuberRing_rationalLocalizationTopology (h : IsHuberRing A)
    (hdich : ∀ x : A, IsPowerBounded x ∨ ∃ y, x * y = 1 ∧ IsTopologicallyNilpotent y)
    (T : Finset A) {s : A} (hs : IsUnit s ∨ IsNilpotent s) :
    @IsHuberRing (Localization.Away s) _
      (rationalLocalizationTopology T s).toTopologicalSpace := by
  rcases hs with hs | hs
  · rcases rationalLocalizationTopology_eq_unitRingTopology_or_eq_top
      (fun _ hU => h.exists_addSubgroup_subset hU) hdich T hs with h1 | h1
    · rw [h1]
      exact (Localization.Away.isHuberRing_unitRingTopology_iff hs).2 h
    · rw [h1, RingTopology.toTopologicalSpace_top]
      exact (IsUniformHuberRing.of_indiscrete _).toIsHuberRing
  · have := subsingleton_away_of_isNilpotent hs
    exact (@IsUniformHuberRing.of_subsingleton _ _
      (rationalLocalizationTopology T s).toTopologicalSpace _).toIsHuberRing

end Spa
