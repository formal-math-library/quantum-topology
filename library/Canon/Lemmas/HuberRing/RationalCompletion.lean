import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Canon.Lemmas.HuberRing.RationalLocalizationTopology

/-!
# Completed rational localisations in the computed cases

The completed rational localisation `A⟨T/s⟩` of a topological ring `A` is determined in the
cases in which the topology of `A(T/s)` is known.

* If the topology of `A(T/s)` is indiscrete, in particular if `A[1/s]` has one element, the ring
  `A⟨T/s⟩` has one element.
* If `A(T/s)` is complete and separated, the map `A(T/s) → A⟨T/s⟩` is an isomorphism of
  topological rings. This is so when `A` is discrete, and then `A⟨T/s⟩` is discrete.
* If `s` is a unit, the topology of `A(T/s)` is that of `A`, and `A` is complete and separated,
  then `A → A⟨T/s⟩` is an isomorphism of topological rings.

In a complete separated Huber ring `A` each of whose elements is power-bounded or has a
topologically nilpotent inverse, and each of whose elements is a unit or nilpotent, every
`A⟨T/s⟩` is therefore `A` or the zero ring: a Huber ring, and a uniform one when `A` is uniform.
-/

open Filter Topology

universe u

namespace Spa

section Indiscrete

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- If the rational localisation topology is indiscrete, the completed rational localisation
has one element. -/
theorem subsingleton_rationalCompletion_of_eq_top (T : Finset A) (s : A)
    (h : rationalLocalizationTopology T s = ⊤) : Subsingleton (RationalCompletion T s) := by
  have key : ∀ t : TopologicalSpace (RationalLocalization T s), t = ⊤ →
      ∀ x y : RationalLocalization T s, @Inseparable _ t x y := by
    rintro _ rfl x y
    unfold Inseparable
    rw [nhds_top, nhds_top]
  have htop : (inferInstance : TopologicalSpace (RationalLocalization T s)) = ⊤ := by
    change @Eq (TopologicalSpace (Localization.Away s))
      (rationalLocalizationTopology T s).toTopologicalSpace ⊤
    rw [h, RingTopology.toTopologicalSpace_top]
  have hins : ∀ x y : RationalLocalization T s,
      (x : RationalCompletion T s) = (y : RationalCompletion T s) := fun x y =>
    ((key _ htop x y).map (UniformSpace.Completion.continuous_coe _)).eq
  have hconst : ∀ a : RationalCompletion T s,
      a = ((0 : RationalLocalization T s) : RationalCompletion T s) := fun a =>
    UniformSpace.Completion.induction_on a (isClosed_eq continuous_id continuous_const)
      fun x => hins x 0
  exact ⟨fun a b => by rw [hconst a, hconst b]⟩

/-- If `A[1/s]` has one element, so has the completed rational localisation. -/
theorem subsingleton_rationalCompletion (T : Finset A) (s : A)
    [Subsingleton (Localization.Away s)] : Subsingleton (RationalCompletion T s) :=
  subsingleton_rationalCompletion_of_eq_top T s
    (RingTopology.toTopologicalSpace_injective (Subsingleton.elim _ _))

end Indiscrete

section CompleteLocalization

variable {A : Type u} [CommRing A] [TopologicalSpace A] (T : Finset A) (s : A)
  [CompleteSpace (RationalLocalization T s)] [T0Space (RationalLocalization T s)]

/-- If the rational localisation `A(T/s)` is complete and separated, the map from it to its
completion `A⟨T/s⟩` is a ring isomorphism that is continuous with continuous inverse. -/
theorem exists_ringEquiv_rationalCompletion_of_completeSpace :
    ∃ e : RationalLocalization T s ≃+* RationalCompletion T s,
      Continuous e ∧ Continuous e.symm ∧ ∀ x, e x = (x : RationalCompletion T s) := by
  have hcoe : Function.Bijective
      (UniformSpace.Completion.coeRingHom : RationalLocalization T s →+* RationalCompletion T s) := by
    refine ⟨UniformSpace.Completion.coe_injective _, fun y => ?_⟩
    have hclosed : IsClosed (Set.range ((↑) : RationalLocalization T s → RationalCompletion T s)) :=
      (UniformSpace.Completion.isUniformInducing_coe _).isComplete_range.isClosed
    have hrange := (UniformSpace.Completion.denseRange_coe
      (α := RationalLocalization T s)).closure_range
    rw [hclosed.closure_eq] at hrange
    have hy : y ∈ Set.range ((↑) : RationalLocalization T s → RationalCompletion T s) := by
      rw [hrange]
      exact Set.mem_univ y
    exact hy
  let e : RationalLocalization T s ≃+* RationalCompletion T s := RingEquiv.ofBijective _ hcoe
  refine ⟨e, UniformSpace.Completion.continuous_coe _, ?_, fun _ => rfl⟩
  refine (UniformSpace.Completion.isUniformInducing_coe _).isInducing.continuous_iff.2 ?_
  have : ((↑) : RationalLocalization T s → RationalCompletion T s) ∘ e.symm = id :=
    funext e.apply_symm_apply
  rw [this]
  exact continuous_id

/-- If the rational localisation `A(T/s)` is complete and separated, its completion `A⟨T/s⟩` is
a uniform Huber ring exactly when `A(T/s)` is. -/
theorem isUniformHuberRing_rationalCompletion_iff_of_completeSpace :
    IsUniformHuberRing (RationalCompletion T s) ↔ IsUniformHuberRing (RationalLocalization T s) := by
  obtain ⟨e, he, he', -⟩ := exists_ringEquiv_rationalCompletion_of_completeSpace T s
  exact ⟨fun hU => e.symm.isUniformHuberRing he' (by simpa only [RingEquiv.symm_symm] using he) hU,
    fun hU => e.isUniformHuberRing he he' hU⟩

end CompleteLocalization

section Discrete

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]

/-- Over a discrete ring every rational localisation is discrete. -/
theorem discreteTopology_rationalLocalization (T : Finset A) (s : A) :
    DiscreteTopology (RationalLocalization T s) := by
  refine ⟨?_⟩
  change @Eq (TopologicalSpace (Localization.Away s))
    (rationalLocalizationTopology T s).toTopologicalSpace ⊥
  rw [rationalLocalizationTopology_eq_bot, RingTopology.toTopologicalSpace_bot]

/-- Over a discrete ring every completed rational localisation is a uniform Huber ring. -/
theorem isUniformHuberRing_rationalCompletion_of_discreteTopology (T : Finset A) (s : A) :
    IsUniformHuberRing (RationalCompletion T s) := by
  have hd := discreteTopology_rationalLocalization T s
  have hu : DiscreteUniformity (RationalLocalization T s) := by
    rw [discreteUniformity_iff_setRelId_mem_uniformity,
      uniformity_eq_comap_nhds_zero (RationalLocalization T s)]
    refine ⟨{0}, (isOpen_discrete _).mem_nhds rfl, ?_⟩
    rintro ⟨x, y⟩ hxy
    have h0 : y - x = 0 := hxy
    exact (sub_eq_zero.1 h0).symm
  rw [isUniformHuberRing_rationalCompletion_iff_of_completeSpace]
  exact IsUniformHuberRing.of_discreteTopology _

end Discrete

section Complete

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A]

/-- Let `A` be a complete separated topological ring and `s` a unit of `A` such that the
rational localisation topology on `A[1/s]` is the topology of `A`. Then the map from `A` to the
completed rational localisation `A⟨T/s⟩` is a ring isomorphism that is continuous with continuous
inverse. -/
theorem exists_ringEquiv_rationalCompletion (T : Finset A) {s : A} (hs : IsUnit s)
    (h : rationalLocalizationTopology T s = Localization.Away.unitRingTopology hs) :
    ∃ e : A ≃+* RationalCompletion T s,
      Continuous e ∧ Continuous e.symm ∧ ∀ a, e a = toRationalCompletion T s a := by
  have hbij : Function.Bijective (algebraMap A (RationalLocalization T s)) :=
    Localization.Away.bijective_algebraMap_of_isUnit hs
  have hhom : IsHomeomorph (algebraMap A (RationalLocalization T s)) := by
    have := Localization.Away.isHomeomorph_algebraMap_unitRingTopology hs
    rw [← h] at this
    exact this
  let e₁ : A ≃+* RationalLocalization T s := RingEquiv.ofBijective _ hbij
  have hc₁ : Continuous e₁ := hhom.continuous
  have hc₁' : Continuous e₁.symm :=
    hhom.isInducing.continuous_iff.2 (by
      have : (algebraMap A (RationalLocalization T s)) ∘ e₁.symm = id :=
        funext e₁.apply_symm_apply
      rw [this]
      exact continuous_id)
  have hu₁ : UniformContinuous e₁ :=
    uniformContinuous_addMonoidHom_of_continuous (f := e₁.toAddMonoidHom) hc₁
  have hu₁' : UniformContinuous e₁.symm :=
    uniformContinuous_addMonoidHom_of_continuous (f := e₁.symm.toAddMonoidHom) hc₁'
  have hcomplete : CompleteSpace (RationalLocalization T s) :=
    (UniformEquiv.mk e₁.toEquiv hu₁ hu₁').completeSpace_iff.1 inferInstance
  have ht0 : T0Space (RationalLocalization T s) :=
    (hhom.homeomorph _).symm.isEmbedding.t0Space
  obtain ⟨e₂, hc₂, hc₂', he₂⟩ := exists_ringEquiv_rationalCompletion_of_completeSpace T s
  exact ⟨e₁.trans e₂, hc₂.comp hc₁, hc₁'.comp hc₂', fun a => he₂ _⟩

/-- In the situation of `exists_ringEquiv_rationalCompletion`, the completed rational
localisation is a uniform Huber ring exactly when `A` is. -/
theorem isUniformHuberRing_rationalCompletion_iff (T : Finset A) {s : A} (hs : IsUnit s)
    (h : rationalLocalizationTopology T s = Localization.Away.unitRingTopology hs) :
    IsUniformHuberRing (RationalCompletion T s) ↔ IsUniformHuberRing A := by
  obtain ⟨e, he, he', -⟩ := exists_ringEquiv_rationalCompletion T hs h
  exact ⟨fun hU => e.symm.isUniformHuberRing he' (by simpa only [RingEquiv.symm_symm] using he) hU,
    fun hU => e.isUniformHuberRing he he' hU⟩

/-- In the situation of `exists_ringEquiv_rationalCompletion`, the completed rational
localisation is a Huber ring as soon as `A` is. -/
theorem isHuberRing_rationalCompletion_of_eq_unitRingTopology (T : Finset A) {s : A}
    (hs : IsUnit s)
    (h : rationalLocalizationTopology T s = Localization.Away.unitRingTopology hs)
    (hA : IsHuberRing A) : IsHuberRing (RationalCompletion T s) := by
  obtain ⟨e, he, he', -⟩ := exists_ringEquiv_rationalCompletion T hs h
  exact e.isHuberRing he he' hA

/-- Let `A` be a complete separated uniform Huber ring each of whose elements is power-bounded
or has a topologically nilpotent inverse. For `s` a unit or nilpotent, the completed rational
localisation `A⟨T/s⟩` is a uniform Huber ring. -/
theorem isUniformHuberRing_rationalCompletion (h : IsUniformHuberRing A)
    (hdich : ∀ x : A, IsPowerBounded x ∨ ∃ y, x * y = 1 ∧ IsTopologicallyNilpotent y)
    (T : Finset A) {s : A} (hs : IsUnit s ∨ IsNilpotent s) :
    IsUniformHuberRing (RationalCompletion T s) := by
  rcases hs with hs | hs
  · rcases rationalLocalizationTopology_eq_unitRingTopology_or_eq_top
      (fun _ hU => h.toIsHuberRing.exists_addSubgroup_subset hU) hdich T hs with h1 | h1
    · exact (isUniformHuberRing_rationalCompletion_iff T hs h1).2 h
    · have := subsingleton_rationalCompletion_of_eq_top T s h1
      exact IsUniformHuberRing.of_subsingleton _
  · have := subsingleton_away_of_isNilpotent hs
    have := subsingleton_rationalCompletion T s
    exact IsUniformHuberRing.of_subsingleton _

/-- Let `A` be a complete separated Huber ring each of whose elements is power-bounded or has a
topologically nilpotent inverse. For `s` a unit or nilpotent, the completed rational localisation
`A⟨T/s⟩` is a Huber ring. -/
theorem isHuberRing_rationalCompletion (h : IsHuberRing A)
    (hdich : ∀ x : A, IsPowerBounded x ∨ ∃ y, x * y = 1 ∧ IsTopologicallyNilpotent y)
    (T : Finset A) {s : A} (hs : IsUnit s ∨ IsNilpotent s) :
    IsHuberRing (RationalCompletion T s) := by
  rcases hs with hs | hs
  · rcases rationalLocalizationTopology_eq_unitRingTopology_or_eq_top
      (fun _ hU => h.exists_addSubgroup_subset hU) hdich T hs with h1 | h1
    · exact isHuberRing_rationalCompletion_of_eq_unitRingTopology T hs h1 h
    · have := subsingleton_rationalCompletion_of_eq_top T s h1
      exact (IsUniformHuberRing.of_subsingleton _).toIsHuberRing
  · have := subsingleton_away_of_isNilpotent hs
    have := subsingleton_rationalCompletion T s
    exact (IsUniformHuberRing.of_subsingleton _).toIsHuberRing

end Complete

end Spa
