import Canon.Topology.Algebra.HuberRing

/-!
# Huber rings along an isomorphism of topological rings

Let `e : A ≃+* B` be a ring isomorphism between topological rings that is continuous with
continuous inverse. Boundedness, power-boundedness, rings of definition and
pseudo-uniformizers correspond along `e`, and so `B` is a Huber ring, a Tate ring or a uniform
Huber ring as soon as `A` is one.

The file also records that every neighbourhood of `0` in a Huber ring contains an open additive
subgroup, that `1` is power-bounded, that a Tate ring is analytic, and that a ring with the
indiscrete topology, in particular a ring with one element, is a uniform Huber ring, as is a ring
with the discrete topology.
-/

open Filter Topology

universe u

namespace RingEquiv

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]
  (e : A ≃+* B)

/-- The image of a bounded set under a bicontinuous ring isomorphism is bounded. -/
theorem isBounded_image (he : Continuous e) (he' : Continuous e.symm) {S : Set A}
    (hS : TopologicalRing.IsBounded S) : TopologicalRing.IsBounded (e '' S) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := hS (e ⁻¹' U) (he.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
  refine ⟨e.symm ⁻¹' V, he'.continuousAt.preimage_mem_nhds (by rwa [map_zero]), ?_⟩
  rintro v hv _ ⟨x, hx, rfl⟩
  have := hVU _ hv x hx
  simpa only [Set.mem_preimage, map_mul, apply_symm_apply] using this

/-- A set is bounded exactly when its image under a bicontinuous ring isomorphism is. -/
theorem isBounded_image_iff (he : Continuous e) (he' : Continuous e.symm) {S : Set A} :
    TopologicalRing.IsBounded (e '' S) ↔ TopologicalRing.IsBounded S := by
  refine ⟨fun h => ?_, e.isBounded_image he he'⟩
  have := e.symm.isBounded_image he' (by simpa only [symm_symm] using he) h
  rwa [← Set.image_comp, show (e.symm ∘ e : A → A) = id from funext e.symm_apply_apply,
    Set.image_id] at this

/-- An element is power-bounded exactly when its image under a bicontinuous ring isomorphism
is. -/
theorem isPowerBounded_apply_iff (he : Continuous e) (he' : Continuous e.symm) {x : A} :
    IsPowerBounded (e x) ↔ IsPowerBounded x := by
  have himg : Set.range (fun n : ℕ => e x ^ n) = e '' Set.range (fun n : ℕ => x ^ n) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨x ^ n, ⟨n, rfl⟩, map_pow _ _ _⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (map_pow _ _ _).symm⟩
  unfold IsPowerBounded
  rw [himg]
  exact e.isBounded_image_iff he he'

/-- A bicontinuous ring isomorphism carries the power-bounded elements onto the power-bounded
elements. -/
theorem image_powerBounded (he : Continuous e) (he' : Continuous e.symm) :
    e '' powerBounded A = powerBounded B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (e.isPowerBounded_apply_iff he he').2 hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    refine (e.isPowerBounded_apply_iff he he').1 ?_
    rw [e.apply_symm_apply]
    exact hy

/-- A bicontinuous ring isomorphism carries pseudo-uniformizers to pseudo-uniformizers. -/
theorem isPseudoUniformizer_apply (he : Continuous e) {ϖ : A} (h : IsPseudoUniformizer ϖ) :
    IsPseudoUniformizer (e ϖ) := by
  refine ⟨h.1.map e, ?_⟩
  have h2 : Tendsto (fun n : ℕ => e (ϖ ^ n)) atTop (𝓝 (e 0)) :=
    (he.tendsto 0).comp (h.2 : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0))
  change Tendsto (fun n : ℕ => e ϖ ^ n) atTop (𝓝 0)
  simpa only [map_pow, map_zero] using h2

/-- A bicontinuous ring isomorphism carries rings of definition to rings of definition. -/
theorem isRingOfDefinition_map [IsTopologicalRing A] [IsTopologicalRing B] (he : Continuous e)
    (he' : Continuous e.symm) {A₀ : Subring A} (h : A₀.IsRingOfDefinition) :
    (A₀.map e.toRingHom).IsRingOfDefinition := by
  obtain ⟨hopen, I, hfg, hI⟩ := h
  have himage : ((A₀.map e.toRingHom : Subring B) : Set B) = e.symm ⁻¹' (A₀ : Set A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ A₀
      rw [e.symm_apply_apply]
      exact hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  refine ⟨by rw [himage]; exact hopen.preimage he', ?_⟩
  let e₀ : A₀ ≃+* A₀.map e.toRingHom := e.subringMap
  have he₀ : Continuous e₀ :=
    Continuous.subtype_mk (he.comp continuous_subtype_val) _
  have he₀' : Continuous e₀.symm := by
    have hval : (fun y : A₀.map e.toRingHom => ((e₀.symm y : A₀) : A)) =
        fun y : A₀.map e.toRingHom => e.symm (y : B) := by
      funext y
      obtain ⟨x, rfl⟩ := e₀.surjective y
      rw [e₀.symm_apply_apply]
      exact (e.symm_apply_apply (x : A)).symm
    refine continuous_induced_rng.2 ?_
    change Continuous (fun y : A₀.map e.toRingHom => ((e₀.symm y : A₀) : A))
    rw [hval]
    exact he'.comp continuous_subtype_val
  have hpow : ∀ n : ℕ, ((I.map (e₀ : A₀ →+* A₀.map e.toRingHom) ^ n : Ideal _) : Set _) =
      e₀.symm ⁻¹' ((I ^ n : Ideal A₀) : Set A₀) := by
    intro n
    rw [← Ideal.map_pow]
    ext y
    change y ∈ Ideal.map e₀ (I ^ n) ↔ _
    rw [Ideal.mem_map_of_equiv e₀]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e₀.symm (e₀ x) ∈ I ^ n
      rw [e₀.symm_apply_apply]
      exact hx
    · intro hy
      exact ⟨e₀.symm y, hy, e₀.apply_symm_apply y⟩
  refine ⟨I.map (e₀ : A₀ →+* A₀.map e.toRingHom), hfg.map _, ?_⟩
  rw [isAdic_iff] at hI ⊢
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hpow]
    exact (hI.1 n).preimage he₀'
  · obtain ⟨n, hn⟩ := hI.2 (e₀ ⁻¹' s) (he₀.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    refine ⟨n, ?_⟩
    rw [hpow]
    intro y hy
    have := hn hy
    simpa only [Set.mem_preimage, apply_symm_apply] using this

/-- A topological ring isomorphic, by a bicontinuous ring isomorphism, to a Huber ring is a
Huber ring. -/
theorem isHuberRing [IsTopologicalRing B] (he : Continuous e) (he' : Continuous e.symm)
    (h : IsHuberRing A) : IsHuberRing B := by
  obtain ⟨A₀, hA₀⟩ := h.exists_isRingOfDefinition
  have := h.toIsTopologicalRing
  exact ⟨⟨_, e.isRingOfDefinition_map he he' hA₀⟩⟩

/-- A topological ring isomorphic, by a bicontinuous ring isomorphism, to a Tate ring is a Tate
ring. -/
theorem isTateRing [IsTopologicalRing B] (he : Continuous e) (he' : Continuous e.symm)
    (h : IsTateRing A) : IsTateRing B := by
  obtain ⟨ϖ, hϖ⟩ := h.exists_isPseudoUniformizer
  exact { e.isHuberRing he he' h.toIsHuberRing with
    exists_isPseudoUniformizer := ⟨e ϖ, e.isPseudoUniformizer_apply he hϖ⟩ }

/-- A topological ring isomorphic, by a bicontinuous ring isomorphism, to a uniform Huber ring
is a uniform Huber ring. -/
theorem isUniformHuberRing [IsTopologicalRing B] (he : Continuous e) (he' : Continuous e.symm)
    (h : IsUniformHuberRing A) : IsUniformHuberRing B :=
  { e.isHuberRing he he' h.toIsHuberRing with
    isBounded_powerBounded := by
      rw [← e.image_powerBounded he he']
      exact e.isBounded_image he he' h.isBounded_powerBounded }

end RingEquiv

namespace IsHuberRing

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- Every neighbourhood of `0` in a Huber ring contains an open additive subgroup: a power of an
ideal of definition of a ring of definition. -/
theorem exists_addSubgroup_subset (h : IsHuberRing A) {U : Set A} (hU : U ∈ 𝓝 (0 : A)) :
    ∃ G : AddSubgroup A, IsOpen (G : Set A) ∧ (G : Set A) ⊆ U := by
  obtain ⟨A₀, hA₀, I, -, hI⟩ := h.exists_isRingOfDefinition
  obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (by rwa [ZeroMemClass.coe_zero]))
  refine ⟨(I ^ n).toAddSubgroup.map A₀.subtype.toAddMonoidHom, ?_, ?_⟩
  · exact hA₀.isOpenMap_subtype_val _ ((isAdic_iff.1 hI).1 n)
  · rintro _ ⟨y, hy, rfl⟩
    exact hn hy

end IsHuberRing

/-- In any topological ring the element `1` is power-bounded. -/
theorem isPowerBounded_one {A : Type u} [CommRing A] [TopologicalSpace A] :
    IsPowerBounded (1 : A) := by
  intro U hU
  refine ⟨U, hU, ?_⟩
  rintro v hv _ ⟨n, rfl⟩
  simpa only [one_pow, mul_one] using hv

/-- A Tate ring is an analytic Huber ring: a topologically nilpotent unit generates the unit
ideal. -/
theorem IsTateRing.isAnalyticHuberRing {A : Type u} [CommRing A] [TopologicalSpace A]
    (h : IsTateRing A) : IsAnalyticHuberRing A := by
  obtain ⟨ϖ, hu, hnil⟩ := h.exists_isPseudoUniformizer
  exact { h.toIsHuberRing with
    span_isTopologicallyNilpotent :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span hnil) hu }

namespace IsUniformHuberRing

variable (A : Type u) [CommRing A]

/-- A ring with the indiscrete topology is a uniform Huber ring: the whole ring is a ring of
definition, with the unit ideal as ideal of definition, and every subset is bounded. -/
theorem of_indiscrete : @IsUniformHuberRing A _ ⊤ := by
  let _ : TopologicalSpace A := ⊤
  have huniv : ∀ {x : A} {U : Set A}, U ∈ 𝓝 x → U = Set.univ := fun {x U} hU => by
    rwa [nhds_top, Filter.mem_top] at hU
  have hring : IsTopologicalRing A :=
    { continuous_add := continuous_top
      continuous_mul := continuous_top
      continuous_neg := continuous_top }
  have hbdd : ∀ S : Set A, TopologicalRing.IsBounded S := fun S U hU =>
    ⟨U, hU, fun v _ s _ => by rw [huniv hU]; exact Set.mem_univ _⟩
  refine { toIsHuberRing := ⟨⟨⊤, isOpen_univ, ⊤, ⟨{1}, by simp⟩, ?_⟩⟩,
           isBounded_powerBounded := hbdd _ }
  rw [isAdic_iff]
  refine ⟨fun n => by rw [Ideal.top_pow]; exact isOpen_univ, fun s hs => ⟨0, ?_⟩⟩
  have h𝓝 : 𝓝 (0 : (⊤ : Subring A)) = ⊤ := by
    rw [nhds_induced, nhds_top, Filter.comap_top]
  rw [h𝓝, Filter.mem_top] at hs
  simp [hs]

/-- A ring whose topology is the indiscrete one is a uniform Huber ring. -/
theorem of_eq_top [t : TopologicalSpace A] (ht : t = ⊤) : IsUniformHuberRing A := by
  subst ht
  exact of_indiscrete A

/-- A ring with one element, with its only topology, is a uniform Huber ring. -/
theorem of_subsingleton [TopologicalSpace A] [Subsingleton A] : IsUniformHuberRing A :=
  of_eq_top A (Subsingleton.elim _ _)

/-- A ring with the discrete topology is a uniform Huber ring: the whole ring is a ring of
definition, with the zero ideal as ideal of definition, and every subset is bounded. -/
theorem of_discreteTopology [TopologicalSpace A] [DiscreteTopology A] : IsUniformHuberRing A := by
  have hring : IsTopologicalRing A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have hbdd : ∀ S : Set A, TopologicalRing.IsBounded S := fun S U hU =>
    ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv s _ => by
      rw [Set.mem_singleton_iff.1 hv, zero_mul]
      exact mem_of_mem_nhds hU⟩
  refine { toIsHuberRing := ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, ?_⟩⟩,
           isBounded_powerBounded := hbdd _ }
  exact isAdic_iff.2 ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
    simpa only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff] using mem_of_mem_nhds hs⟩⟩

end IsUniformHuberRing
