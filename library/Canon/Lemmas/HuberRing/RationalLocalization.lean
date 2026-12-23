import Canon.Lemmas.HuberRing.Transport
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Ring topologies on the localisation of a topological ring at one element

For a topological ring `A` and an element `s`, the topology of a rational localisation `A(T/s)`
is singled out among the ring topologies on `A[1/s]` for which `A → A[1/s]` is continuous. This
file collects what can be said about such topologies one at a time.

* The indiscrete ring topology is the greatest one and the discrete one the least; in both every
  set is bounded, and a ring topology all of whose neighbourhoods of `0` are the whole ring is
  indiscrete.
* If `s` is a unit, `A → A[1/s]` is a bijection. The topology of `A` carried along it is a ring
  topology `Localization.Away.unitRingTopology`, the finest one for which `A → A[1/s]` is
  continuous; boundedness and power-boundedness for it are those of `A`, and with it `A[1/s]` is
  a Huber ring, or a uniform Huber ring, exactly when `A` is.
* If moreover a unit `x` of `A` has a topologically nilpotent inverse, the only ring topology
  on `A[1/s]` that makes `A → A[1/s]` continuous and the image of `x` power-bounded is the
  indiscrete one. The same holds for any topologically nilpotent `s` and the fraction `1 / s`.
* Boundedness, and the existence of small open additive subgroups, pass to the infimum of a
  family of ring topologies and to the ring topology `RingTopology.induced` induced by a ring
  homomorphism to a topological ring.
* A ring topology on `A[1/s]` for which `A → A[1/s]` is open is finer than every ring topology
  for which that map is continuous.
-/

open Filter Topology

universe u

namespace RingTopology

variable {R : Type u} [CommRing R]

/-- The greatest ring topology is the indiscrete topology. -/
theorem toTopologicalSpace_top : (⊤ : RingTopology R).toTopologicalSpace = ⊤ :=
  top_le_iff.1 (le_top : (default : RingTopology R) ≤ ⊤)

/-- A neighbourhood of a point for the greatest ring topology is the whole ring. -/
theorem eq_univ_of_mem_nhds_top {x : R} {U : Set R}
    (hU : U ∈ @nhds R (⊤ : RingTopology R).toTopologicalSpace x) : U = Set.univ := by
  rwa [toTopologicalSpace_top, nhds_top, Filter.mem_top] at hU

/-- Every set is bounded for the greatest ring topology. -/
theorem isBounded_top (S : Set R) :
    @TopologicalRing.IsBounded R _ (⊤ : RingTopology R).toTopologicalSpace S := fun U hU =>
  ⟨U, hU, fun v _ s _ => by rw [eq_univ_of_mem_nhds_top hU]; exact Set.mem_univ _⟩

/-- Every neighbourhood of `0` for the greatest ring topology contains an open additive
subgroup, namely the whole ring. -/
theorem exists_addSubgroup_subset_top {U : Set R}
    (hU : U ∈ @nhds R (⊤ : RingTopology R).toTopologicalSpace 0) :
    ∃ G : AddSubgroup R, @IsOpen R (⊤ : RingTopology R).toTopologicalSpace (G : Set R) ∧
      (G : Set R) ⊆ U :=
  ⟨⊤, @isOpen_univ R (⊤ : RingTopology R).toTopologicalSpace, by
    rw [eq_univ_of_mem_nhds_top hU]; exact Set.subset_univ _⟩

/-- Every map into a ring with the greatest ring topology is continuous. -/
theorem continuous_top {X : Type*} [TopologicalSpace X] (f : X → R) :
    @Continuous X R _ (⊤ : RingTopology R).toTopologicalSpace f := by
  rw [toTopologicalSpace_top]
  exact _root_.continuous_top

/-- A ring topology for which the only neighbourhood of `0` is the whole ring is the greatest
ring topology. -/
theorem eq_top_of_forall_mem_nhds_zero (τ : RingTopology R)
    (h : ∀ U ∈ @nhds R τ.toTopologicalSpace 0, U = Set.univ) : τ = ⊤ := by
  apply toTopologicalSpace_injective
  rw [toTopologicalSpace_top]
  refine top_unique fun U hU => ?_
  let _ := τ.toTopologicalSpace
  have := τ.toIsTopologicalRing
  rw [TopologicalSpace.isOpen_top_iff]
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact Or.inl rfl
  · refine Or.inr (Set.eq_univ_of_forall fun b => ?_)
    have hmem : (fun x : R => a + x) ⁻¹' U ∈ 𝓝 (0 : R) :=
      (continuous_const_add a).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa only [add_zero] using ha))
    have hb : b - a ∈ (fun x : R => a + x) ⁻¹' U := by
      rw [h _ hmem]; exact Set.mem_univ _
    simpa only [Set.mem_preimage, add_sub_cancel] using hb

/-- The greatest ring topology is not the topology of a ring with two distinct points that can
be separated by an open set. -/
theorem ne_top_of_isOpen (τ : RingTopology R) {U : Set R}
    (hU : @IsOpen R τ.toTopologicalSpace U) {a b : R} (ha : a ∈ U) (hb : b ∉ U) : τ ≠ ⊤ := by
  rintro rfl
  rw [toTopologicalSpace_top, TopologicalSpace.isOpen_top_iff] at hU
  rcases hU with rfl | rfl
  · exact ha
  · exact hb (Set.mem_univ _)

/-- If a map from a space `X` to the ring is a homeomorphism for a ring topology, and some open
set of `X` separates two points, the ring topology is not the greatest one. -/
theorem ne_top_of_isHomeomorph {X : Type*} [TopologicalSpace X] {τ : RingTopology R} {f : X → R}
    (hf : @IsHomeomorph X R _ τ.toTopologicalSpace f) {U : Set X} (hU : IsOpen U) {a b : X}
    (ha : a ∈ U) (hb : b ∉ U) : τ ≠ ⊤ :=
  ne_top_of_isOpen τ (@IsHomeomorph.isOpenMap _ _ _ (_) _ hf _ hU) (Set.mem_image_of_mem _ ha)
    (b := f b) (by
      rintro ⟨x, hx, hxb⟩
      exact hb ((@IsHomeomorph.bijective _ _ _ (_) _ hf).1 hxb ▸ hx))

/-- The least ring topology is the discrete topology. -/
theorem toTopologicalSpace_bot : (⊥ : RingTopology R).toTopologicalSpace = ⊥ := by
  let d : RingTopology R :=
    { toTopologicalSpace := ⊥
      toIsTopologicalRing := by
        let _ : TopologicalSpace R := ⊥
        have : DiscreteTopology R := ⟨rfl⟩
        infer_instance }
  exact le_bot_iff.1 (bot_le : (⊥ : RingTopology R) ≤ d)

/-- Every set is bounded for the least ring topology. -/
theorem isBounded_bot (S : Set R) :
    @TopologicalRing.IsBounded R _ (⊥ : RingTopology R).toTopologicalSpace S := by
  rw [toTopologicalSpace_bot]
  intro U hU
  refine ⟨{0}, @IsOpen.mem_nhds R ⊥ 0 {0} trivial rfl, fun v hv s _ => ?_⟩
  rw [Set.mem_singleton_iff.1 hv, zero_mul]
  exact @mem_of_mem_nhds R ⊥ _ _ hU

/-- Every neighbourhood of `0` for the least ring topology contains an open additive subgroup,
namely the zero subgroup. -/
theorem exists_addSubgroup_subset_bot {U : Set R}
    (hU : U ∈ @nhds R (⊥ : RingTopology R).toTopologicalSpace 0) :
    ∃ G : AddSubgroup R, @IsOpen R (⊥ : RingTopology R).toTopologicalSpace (G : Set R) ∧
      (G : Set R) ⊆ U := by
  refine ⟨⊥, ?_, ?_⟩
  · rw [toTopologicalSpace_bot]
    trivial
  · intro x hx
    rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hx
    rw [hx]
    exact @mem_of_mem_nhds R (⊥ : RingTopology R).toTopologicalSpace _ _ hU

/-- If an injective map from a space `X` to the ring is continuous for a ring topology, and
some point of `X` is not isolated, the ring topology is not the least one. -/
theorem ne_bot_of_continuous {X : Type*} [TopologicalSpace X] {τ : RingTopology R} {f : X → R}
    (hf : @Continuous X R _ τ.toTopologicalSpace f) (hinj : Function.Injective f) {a : X}
    (ha : ¬ IsOpen ({a} : Set X)) : τ ≠ ⊥ := by
  rintro rfl
  rw [toTopologicalSpace_bot] at hf
  apply ha
  have h : ({a} : Set X) = f ⁻¹' {f a} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage, hinj.eq_iff]
  rw [h]
  exact @IsOpen.preimage X R _ ⊥ f hf _ trivial

/-- The infimum of a family of ring topologies has the infimum of the underlying topologies. -/
theorem toTopologicalSpace_sInf (S : Set (RingTopology R)) :
    (sInf S).toTopologicalSpace = sInf (toTopologicalSpace '' S) := rfl

/-- A filter below the neighbourhood filters of a point for all ring topologies of a family is
below its neighbourhood filter for their infimum. -/
theorem le_nhds_sInf {S : Set (RingTopology R)} {x : R} {F : Filter R}
    (h : ∀ τ ∈ S, F ≤ @nhds R τ.toTopologicalSpace x) :
    F ≤ @nhds R (sInf S).toTopologicalSpace x := by
  rw [toTopologicalSpace_sInf, nhds_sInf]
  refine le_iInf₂ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact h τ hτ

/-- A neighbourhood of a point for a ring topology of a family is a neighbourhood for the
infimum of the family. -/
theorem nhds_sInf_le {S : Set (RingTopology R)} {τ : RingTopology R} (hτ : τ ∈ S) (x : R) :
    @nhds R (sInf S).toTopologicalSpace x ≤ @nhds R τ.toTopologicalSpace x :=
  nhds_mono (sInf_le hτ : sInf S ≤ τ)

/-- A set that is bounded for every ring topology of a family is bounded for their infimum. -/
theorem isBounded_sInf {S : Set (RingTopology R)} {B : Set R}
    (h : ∀ τ ∈ S, @TopologicalRing.IsBounded R _ τ.toTopologicalSpace B) :
    @TopologicalRing.IsBounded R _ (sInf S).toTopologicalSpace B := by
  let M : Set R → Set R := fun U => {v | ∀ b ∈ B, v * b ∈ U}
  let F : Filter R :=
    { sets := {U | M U ∈ @nhds R (sInf S).toTopologicalSpace 0}
      univ_sets := by
        have : M Set.univ = Set.univ := Set.eq_univ_of_forall fun v b _ => Set.mem_univ _
        change M Set.univ ∈ @nhds R (sInf S).toTopologicalSpace 0
        rw [this]
        exact Filter.univ_mem
      sets_of_superset := fun {U V} hU hUV =>
        Filter.mem_of_superset hU fun v hv b hb => hUV (hv b hb)
      inter_sets := fun {U V} hU hV =>
        Filter.mem_of_superset (Filter.inter_mem hU hV) fun v hv b hb =>
          ⟨hv.1 b hb, hv.2 b hb⟩ }
  have hF : F ≤ @nhds R (sInf S).toTopologicalSpace 0 := le_nhds_sInf fun τ hτ U hU => by
    obtain ⟨V, hV, hVU⟩ := h τ hτ U hU
    change M U ∈ @nhds R (sInf S).toTopologicalSpace 0
    exact Filter.mem_of_superset (nhds_sInf_le hτ 0 hV) fun v hv b hb => hVU v hv b hb
  intro U hU
  exact ⟨M U, hF hU, fun v hv b hb => hv b hb⟩

/-- If for every ring topology of a family each neighbourhood of `0` contains an open additive
subgroup, the same holds for the infimum of the family. -/
theorem exists_addSubgroup_subset_sInf {S : Set (RingTopology R)}
    (h : ∀ τ ∈ S, ∀ U ∈ @nhds R τ.toTopologicalSpace 0, ∃ G : AddSubgroup R,
      @IsOpen R τ.toTopologicalSpace (G : Set R) ∧ (G : Set R) ⊆ U)
    {U : Set R} (hU : U ∈ @nhds R (sInf S).toTopologicalSpace 0) :
    ∃ G : AddSubgroup R, @IsOpen R (sInf S).toTopologicalSpace (G : Set R) ∧ (G : Set R) ⊆ U := by
  let F : Filter R :=
    { sets := {U | ∃ G : AddSubgroup R,
        @IsOpen R (sInf S).toTopologicalSpace (G : Set R) ∧ (G : Set R) ⊆ U}
      univ_sets := ⟨⊤, @isOpen_univ R (sInf S).toTopologicalSpace, Set.subset_univ _⟩
      sets_of_superset := fun {U V} ⟨G, hG, hGU⟩ hUV => ⟨G, hG, hGU.trans hUV⟩
      inter_sets := fun {U V} ⟨G, hG, hGU⟩ ⟨H, hH, hHV⟩ =>
        ⟨G ⊓ H, @IsOpen.inter R (sInf S).toTopologicalSpace _ _ hG hH,
          fun x hx => ⟨hGU hx.1, hHV hx.2⟩⟩ }
  have hF : F ≤ @nhds R (sInf S).toTopologicalSpace 0 := le_nhds_sInf fun τ hτ U hU => by
    obtain ⟨G, hG, hGU⟩ := h τ hτ U hU
    exact ⟨G, (sInf_le hτ : sInf S ≤ τ) _ hG, hGU⟩
  exact hF hU

section Induced

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- The ring topology induced on a ring by a ring homomorphism to a topological ring. -/
def induced (ψ : R →+* B) : RingTopology R where
  toTopologicalSpace := TopologicalSpace.induced ψ ‹_›
  toIsTopologicalRing := by
    let _ : TopologicalSpace R := TopologicalSpace.induced ψ ‹_›
    have := topologicalAddGroup_induced ψ
    have := continuousMul_induced ψ
    exact { toContinuousAdd := inferInstance, toContinuousMul := inferInstance,
            toContinuousNeg := inferInstance }

/-- A ring homomorphism is continuous for the ring topology that it induces. -/
theorem continuous_induced (ψ : R →+* B) :
    @Continuous R B (induced ψ).toTopologicalSpace _ ψ :=
  continuous_induced_dom

/-- A ring topology for which a ring homomorphism is continuous is finer than the ring topology
that the homomorphism induces. -/
theorem le_induced {τ : RingTopology R} {ψ : R →+* B}
    (h : @Continuous R B τ.toTopologicalSpace _ ψ) : τ ≤ induced ψ :=
  continuous_iff_le_induced.1 h

/-- If every neighbourhood of `0` in the target contains an open additive subgroup, the same
holds for the induced ring topology. -/
theorem exists_addSubgroup_subset_induced (ψ : R →+* B)
    (hB : ∀ U ∈ 𝓝 (0 : B), ∃ G : AddSubgroup B, IsOpen (G : Set B) ∧ (G : Set B) ⊆ U)
    {U : Set R} (hU : U ∈ @nhds R (induced ψ).toTopologicalSpace 0) :
    ∃ G : AddSubgroup R, @IsOpen R (induced ψ).toTopologicalSpace (G : Set R) ∧
      (G : Set R) ⊆ U := by
  change U ∈ @nhds R (TopologicalSpace.induced ψ ‹_›) 0 at hU
  rw [nhds_induced, map_zero] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨G, hG, hGW⟩ := hB W hW
  exact ⟨G.comap ψ.toAddMonoidHom, isOpen_induced hG, fun y hy => hWU (hGW hy)⟩

/-- A set whose image is bounded is bounded for the induced ring topology. -/
theorem isBounded_induced (ψ : R →+* B) {S : Set R} (h : TopologicalRing.IsBounded (ψ '' S)) :
    @TopologicalRing.IsBounded R _ (induced ψ).toTopologicalSpace S := by
  intro U hU
  change U ∈ @nhds R (TopologicalSpace.induced ψ ‹_›) 0 at hU
  rw [nhds_induced, map_zero] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨V, hV, hVW⟩ := h W hW
  refine ⟨ψ ⁻¹' V, ?_, fun v hv x hx => hWU ?_⟩
  · change ψ ⁻¹' V ∈ @nhds R (TopologicalSpace.induced ψ ‹_›) 0
    rw [nhds_induced, map_zero]
    exact ⟨V, hV, subset_rfl⟩
  · have := hVW _ hv _ (Set.mem_image_of_mem ψ hx)
    simpa only [Set.mem_preimage, map_mul] using this

/-- An element whose image is power-bounded is power-bounded for the induced ring topology. -/
theorem isPowerBounded_induced (ψ : R →+* B) {x : R} (h : IsPowerBounded (ψ x)) :
    @IsPowerBounded R _ (induced ψ).toTopologicalSpace x := by
  refine isBounded_induced ψ ?_
  have himg : ψ '' Set.range (fun n : ℕ => x ^ n) = Set.range (fun n : ℕ => ψ x ^ n) := by
    ext y
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (map_pow _ _ _).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨x ^ n, ⟨n, rfl⟩, map_pow _ _ _⟩
  rw [himg]
  exact h

/-- A bijective ring homomorphism to a topological ring is a homeomorphism for the ring
topology that it induces. -/
theorem isHomeomorph_induced (ψ : R →+* B) (hψ : Function.Bijective ψ) :
    @IsHomeomorph R B (induced ψ).toTopologicalSpace _ ψ := by
  let _ : TopologicalSpace R := (induced ψ).toTopologicalSpace
  refine ⟨continuous_induced ψ, fun U hU => ?_, hψ⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  rwa [Set.image_preimage_eq V hψ.2]

end Induced

end RingTopology

namespace Localization.Away

variable {A : Type u} [CommRing A] {s : A}

/-- For a unit `s`, the map `A → A[1/s]` is a bijection. -/
theorem bijective_algebraMap_of_isUnit (hs : IsUnit s) :
    Function.Bijective (algebraMap A (Localization.Away s)) := by
  let e : A ≃ₐ[A] Localization.Away s :=
    IsLocalization.atUnits A (Submonoid.powers s) (S := Localization.Away s) (by
      rintro _ ⟨n, rfl⟩
      exact hs.pow n)
  have he : ⇑e = algebraMap A (Localization.Away s) := funext e.commutes
  rw [← he]
  exact e.bijective

/-- For a unit `s`, the ring isomorphism `A[1/s] → A` inverse to `A → A[1/s]`. -/
noncomputable def unitInv (hs : IsUnit s) : Localization.Away s ≃+* A :=
  (RingEquiv.ofBijective (algebraMap A (Localization.Away s))
    (bijective_algebraMap_of_isUnit hs)).symm

/-- `unitInv` is a left inverse of `A → A[1/s]`. -/
@[simp]
theorem unitInv_algebraMap (hs : IsUnit s) (a : A) :
    unitInv hs (algebraMap A (Localization.Away s) a) = a :=
  (RingEquiv.ofBijective (algebraMap A (Localization.Away s))
    (bijective_algebraMap_of_isUnit hs)).symm_apply_apply a

/-- `unitInv` is a right inverse of `A → A[1/s]`. -/
@[simp]
theorem algebraMap_unitInv (hs : IsUnit s) (y : Localization.Away s) :
    algebraMap A (Localization.Away s) (unitInv hs y) = y :=
  (RingEquiv.ofBijective (algebraMap A (Localization.Away s))
    (bijective_algebraMap_of_isUnit hs)).apply_symm_apply y

/-- The fraction `t / s` of `A[1/s]` is the image of `t * u` when `u` is an inverse of `s`. -/
theorem mk'_eq_algebraMap_mul {u : A} (hu : s * u = 1) (t : A) :
    IsLocalization.mk' (Localization.Away s) t
      (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) =
      algebraMap A (Localization.Away s) (t * u) := by
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc, mul_comm u s, hu, mul_one]

section Topology

variable [TopologicalSpace A] [IsTopologicalRing A]

/-- For a unit `s`, the topology of `A` carried to `A[1/s]` along the bijection `A → A[1/s]`, as
a ring topology. -/
noncomputable def unitRingTopology (hs : IsUnit s) : RingTopology (Localization.Away s) where
  toTopologicalSpace := TopologicalSpace.induced (unitInv hs) ‹_›
  toIsTopologicalRing := by
    let _ : TopologicalSpace (Localization.Away s) := TopologicalSpace.induced (unitInv hs) ‹_›
    have := topologicalAddGroup_induced (unitInv hs)
    have := continuousMul_induced (unitInv hs)
    exact { toContinuousAdd := inferInstance, toContinuousMul := inferInstance,
            toContinuousNeg := inferInstance }

/-- For a unit `s`, the map `A → A[1/s]` is a homeomorphism for the carried topology. -/
theorem isHomeomorph_algebraMap_unitRingTopology (hs : IsUnit s) :
    @IsHomeomorph A (Localization.Away s) _ (unitRingTopology hs).toTopologicalSpace
      (algebraMap A (Localization.Away s)) := by
  let _ : TopologicalSpace (Localization.Away s) := (unitRingTopology hs).toTopologicalSpace
  refine ⟨continuous_induced_rng.2 ?_, fun U hU => ?_, bijective_algebraMap_of_isUnit hs⟩
  · have : (unitInv hs) ∘ algebraMap A (Localization.Away s) = id :=
      funext (unitInv_algebraMap hs)
    rw [this]
    exact continuous_id
  · have : algebraMap A (Localization.Away s) '' U = (unitInv hs) ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa only [Set.mem_preimage, unitInv_algebraMap] using ha
      · intro hy
        exact ⟨unitInv hs y, hy, algebraMap_unitInv hs y⟩
    rw [this]
    exact isOpen_induced hU

/-- The carried topology is finer than every ring topology on `A[1/s]` for which `A → A[1/s]`
is continuous. -/
theorem unitRingTopology_le (hs : IsUnit s) {τ : RingTopology (Localization.Away s)}
    (hτ : @Continuous A (Localization.Away s) _ τ.toTopologicalSpace
      (algebraMap A (Localization.Away s))) : unitRingTopology hs ≤ τ := by
  intro W hW
  have hpre : IsOpen (algebraMap A (Localization.Away s) ⁻¹' W) :=
    @IsOpen.preimage A (Localization.Away s) _ τ.toTopologicalSpace _ hτ W hW
  have : W = (unitInv hs) ⁻¹' (algebraMap A (Localization.Away s) ⁻¹' W) := by
    ext y
    simp only [Set.mem_preimage, algebraMap_unitInv]
  rw [this]
  exact isOpen_induced hpre

/-- If every neighbourhood of `0` in `A` contains an open additive subgroup, the same holds for
the carried topology on `A[1/s]`. -/
theorem exists_addSubgroup_subset_unitRingTopology (hs : IsUnit s)
    (hA : ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, IsOpen (G : Set A) ∧ (G : Set A) ⊆ U)
    {U : Set (Localization.Away s)}
    (hU : U ∈ @nhds _ (unitRingTopology hs).toTopologicalSpace 0) :
    ∃ G : AddSubgroup (Localization.Away s),
      @IsOpen _ (unitRingTopology hs).toTopologicalSpace (G : Set (Localization.Away s)) ∧
        (G : Set (Localization.Away s)) ⊆ U := by
  change U ∈ @nhds _ (TopologicalSpace.induced (unitInv hs) ‹_›) 0 at hU
  rw [nhds_induced, map_zero] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨G, hG, hGW⟩ := hA W hW
  exact ⟨G.comap (unitInv hs).toRingHom.toAddMonoidHom, isOpen_induced hG,
    fun y hy => hWU (hGW hy)⟩

/-- A subset of `A` is bounded exactly when its image in `A[1/s]` is bounded for the carried
topology. -/
theorem isBounded_image_unitRingTopology_iff (hs : IsUnit s) (S : Set A) :
    @TopologicalRing.IsBounded _ _ (unitRingTopology hs).toTopologicalSpace
      (algebraMap A (Localization.Away s) '' S) ↔ TopologicalRing.IsBounded S := by
  let _ : TopologicalSpace (Localization.Away s) := (unitRingTopology hs).toTopologicalSpace
  have hf := isHomeomorph_algebraMap_unitRingTopology hs
  have hc : Continuous (algebraMap A (Localization.Away s)) := hf.continuous
  have hg : Continuous (unitInv hs) := continuous_induced_dom
  constructor
  · intro h U hU
    obtain ⟨V, hV, hVU⟩ := h ((unitInv hs) ⁻¹' U)
      (hg.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    refine ⟨algebraMap A (Localization.Away s) ⁻¹' V,
      hc.continuousAt.preimage_mem_nhds (by rwa [map_zero]), fun v hv x hx => ?_⟩
    have := hVU _ hv _ (Set.mem_image_of_mem _ hx)
    simpa only [Set.mem_preimage, ← map_mul, unitInv_algebraMap] using this
  · intro h U hU
    obtain ⟨V, hV, hVU⟩ := h (algebraMap A (Localization.Away s) ⁻¹' U)
      (hc.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    refine ⟨(unitInv hs) ⁻¹' V, hg.continuousAt.preimage_mem_nhds (by rwa [map_zero]), ?_⟩
    rintro v hv _ ⟨x, hx, rfl⟩
    have := hVU _ hv x hx
    simpa only [Set.mem_preimage, map_mul, algebraMap_unitInv] using this

/-- An element of `A` is power-bounded exactly when its image in `A[1/s]` is power-bounded for
the carried topology. -/
theorem isPowerBounded_algebraMap_unitRingTopology_iff (hs : IsUnit s) (x : A) :
    @IsPowerBounded _ _ (unitRingTopology hs).toTopologicalSpace
      (algebraMap A (Localization.Away s) x) ↔ IsPowerBounded x := by
  have himg : Set.range (fun n : ℕ => algebraMap A (Localization.Away s) x ^ n) =
      algebraMap A (Localization.Away s) '' Set.range (fun n : ℕ => x ^ n) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨x ^ n, ⟨n, rfl⟩, map_pow _ _ _⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (map_pow _ _ _).symm⟩
  unfold IsPowerBounded
  rw [himg]
  exact isBounded_image_unitRingTopology_iff hs _

/-- Let `s` be a unit of `A` and `x` a unit of `A` whose inverse `y` is topologically nilpotent.
A ring topology on `A[1/s]` for which `A → A[1/s]` is continuous and the image of `x` is
power-bounded is the greatest ring topology. -/
theorem eq_top_of_isPowerBounded_of_isTopologicallyNilpotent (hs : IsUnit s)
    (τ : RingTopology (Localization.Away s))
    (hτ : @Continuous A (Localization.Away s) _ τ.toTopologicalSpace
      (algebraMap A (Localization.Away s)))
    {x y : A} (hxy : x * y = 1) (hy : IsTopologicallyNilpotent y)
    (hb : @IsPowerBounded _ _ τ.toTopologicalSpace (algebraMap A (Localization.Away s) x)) :
    τ = ⊤ := by
  refine RingTopology.eq_top_of_forall_mem_nhds_zero τ fun W hW => ?_
  let _ : TopologicalSpace (Localization.Away s) := τ.toTopologicalSpace
  obtain ⟨V, hV, hVW⟩ := hb W hW
  have hV' : algebraMap A (Localization.Away s) ⁻¹' V ∈ 𝓝 (0 : A) :=
    hτ.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  refine Set.eq_univ_of_forall fun l => ?_
  obtain ⟨a, rfl⟩ := (bijective_algebraMap_of_isUnit hs).2 l
  have hlim : Tendsto (fun n : ℕ => a * y ^ n) atTop (𝓝 (0 : A)) := by
    have := (hy : Tendsto (fun n : ℕ => y ^ n) atTop (𝓝 0)).const_mul a
    rwa [mul_zero] at this
  obtain ⟨n, hn⟩ := (hlim.eventually hV').exists
  have := hVW _ hn (algebraMap A (Localization.Away s) x ^ n) ⟨n, rfl⟩
  rw [← map_pow, ← map_mul, mul_assoc, mul_comm (y ^ n), ← mul_pow, hxy, one_pow, mul_one] at this
  exact this

/-- For a unit `s`, the ring `A[1/s]` with the carried topology is a Huber ring exactly when
`A` is. -/
theorem isHuberRing_unitRingTopology_iff (hs : IsUnit s) :
    @IsHuberRing (Localization.Away s) _ (unitRingTopology hs).toTopologicalSpace ↔
      IsHuberRing A := by
  let _ : TopologicalSpace (Localization.Away s) := (unitRingTopology hs).toTopologicalSpace
  have hring : IsTopologicalRing (Localization.Away s) := (unitRingTopology hs).toIsTopologicalRing
  have hf : Continuous (unitInv hs).symm :=
    (isHomeomorph_algebraMap_unitRingTopology hs).continuous
  have hg : Continuous (unitInv hs) := continuous_induced_dom
  exact ⟨(unitInv hs).isHuberRing hg hf, (unitInv hs).symm.isHuberRing hf hg⟩

/-- For a unit `s`, the ring `A[1/s]` with the carried topology is a uniform Huber ring exactly
when `A` is. -/
theorem isUniformHuberRing_unitRingTopology_iff (hs : IsUnit s) :
    @IsUniformHuberRing (Localization.Away s) _ (unitRingTopology hs).toTopologicalSpace ↔
      IsUniformHuberRing A := by
  let _ : TopologicalSpace (Localization.Away s) := (unitRingTopology hs).toTopologicalSpace
  have hring : IsTopologicalRing (Localization.Away s) := (unitRingTopology hs).toIsTopologicalRing
  have hf : Continuous (unitInv hs).symm :=
    (isHomeomorph_algebraMap_unitRingTopology hs).continuous
  have hg : Continuous (unitInv hs) := continuous_induced_dom
  exact ⟨(unitInv hs).isUniformHuberRing hg hf, (unitInv hs).symm.isUniformHuberRing hf hg⟩

omit [IsTopologicalRing A] in
/-- A ring topology on `A[1/s]` for which `A → A[1/s]` is an open map is finer than every
ring topology for which `A → A[1/s]` is continuous. -/
theorem le_of_isOpenMap {τ₁ τ : RingTopology (Localization.Away s)}
    (ho : @IsOpenMap A (Localization.Away s) _ τ₁.toTopologicalSpace
      (algebraMap A (Localization.Away s)))
    (hτ : @Continuous A (Localization.Away s) _ τ.toTopologicalSpace
      (algebraMap A (Localization.Away s))) : τ₁ ≤ τ := by
  intro W hW
  have hcont : ∀ x : Localization.Away s,
      @Continuous _ _ τ.toTopologicalSpace τ.toTopologicalSpace fun y => x + y := fun x =>
    let _ := τ.toTopologicalSpace
    have := τ.toIsTopologicalRing
    continuous_const_add x
  have hcont₁ : ∀ x : Localization.Away s,
      @Continuous _ _ τ₁.toTopologicalSpace τ₁.toTopologicalSpace fun y => -x + y := fun x =>
    let _ := τ₁.toTopologicalSpace
    have := τ₁.toIsTopologicalRing
    continuous_const_add (-x)
  refine (@isOpen_iff_mem_nhds _ τ₁.toTopologicalSpace W).2 fun x hx => ?_
  have hpre : IsOpen (algebraMap A (Localization.Away s) ⁻¹' ((fun y => x + y) ⁻¹' W)) :=
    @IsOpen.preimage A _ _ τ.toTopologicalSpace _ hτ _
      (@IsOpen.preimage _ _ τ.toTopologicalSpace τ.toTopologicalSpace _ (hcont x) W hW)
  have himg := ho _ hpre
  have hsub : (fun y => -x + y) ⁻¹' (algebraMap A (Localization.Away s) ''
      (algebraMap A (Localization.Away s) ⁻¹' ((fun y => x + y) ⁻¹' W))) ⊆ W := by
    rintro z ⟨a, ha, haz⟩
    have : x + algebraMap A (Localization.Away s) a ∈ W := ha
    rw [haz] at this
    simpa only [add_neg_cancel_left] using this
  refine Filter.mem_of_superset (@IsOpen.mem_nhds _ τ₁.toTopologicalSpace x _
    (@IsOpen.preimage _ _ τ₁.toTopologicalSpace τ₁.toTopologicalSpace _ (hcont₁ x) _ himg) ?_) hsub
  refine ⟨0, ?_, by simp only [map_zero, neg_add_cancel]⟩
  simpa only [Set.mem_preimage, map_zero, add_zero] using hx

/-- Let `s` be topologically nilpotent in `A`. A ring topology on `A[1/s]` for which
`A → A[1/s]` is continuous and the fraction `1 / s` is power-bounded is the greatest ring
topology. -/
theorem eq_top_of_isPowerBounded_mk'_one (hs : IsTopologicallyNilpotent s)
    (τ : RingTopology (Localization.Away s))
    (hτ : @Continuous A (Localization.Away s) _ τ.toTopologicalSpace
      (algebraMap A (Localization.Away s)))
    (hb : @IsPowerBounded _ _ τ.toTopologicalSpace (IsLocalization.mk' (Localization.Away s)
      (1 : A) (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s))) : τ = ⊤ := by
  refine RingTopology.eq_top_of_forall_mem_nhds_zero τ fun W hW => ?_
  let _ : TopologicalSpace (Localization.Away s) := τ.toTopologicalSpace
  obtain ⟨V, hV, hVW⟩ := hb W hW
  have hV' : algebraMap A (Localization.Away s) ⁻¹' V ∈ 𝓝 (0 : A) :=
    hτ.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  refine Set.eq_univ_of_forall fun l => ?_
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hl⟩ :=
    IsLocalization.surj (Submonoid.powers s) (S := Localization.Away s) l
  have hlim : Tendsto (fun n : ℕ => a * s ^ n) atTop (𝓝 (0 : A)) := by
    have := (hs : Tendsto (fun n : ℕ => s ^ n) atTop (𝓝 0)).const_mul a
    rwa [mul_zero] at this
  obtain ⟨n, hn⟩ := (hlim.eventually hV').exists
  have hmem := hVW _ hn (IsLocalization.mk' (Localization.Away s) (1 : A)
    (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) ^ (n + k)) ⟨n + k, rfl⟩
  have hunit : algebraMap A (Localization.Away s) s *
      IsLocalization.mk' (Localization.Away s) (1 : A)
        (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) = 1 := by
    rw [mul_comm]
    exact (IsLocalization.mk'_spec (Localization.Away s) (1 : A)
      (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)).trans (map_one _)
  have hkey : algebraMap A (Localization.Away s) (a * s ^ n) *
      IsLocalization.mk' (Localization.Away s) (1 : A)
        (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) ^ (n + k) = l := by
    have hl' : l * algebraMap A (Localization.Away s) s ^ k =
        algebraMap A (Localization.Away s) a := by simpa only [map_pow] using hl
    rw [map_mul, map_pow, ← hl', pow_add]
    calc l * algebraMap A (Localization.Away s) s ^ k * algebraMap A (Localization.Away s) s ^ n *
          (IsLocalization.mk' (Localization.Away s) (1 : A)
            (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) ^ n *
          IsLocalization.mk' (Localization.Away s) (1 : A)
            (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) ^ k)
        = l * (algebraMap A (Localization.Away s) s *
            IsLocalization.mk' (Localization.Away s) (1 : A)
              (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)) ^ k *
          (algebraMap A (Localization.Away s) s *
            IsLocalization.mk' (Localization.Away s) (1 : A)
              (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)) ^ n := by ring
      _ = l := by rw [hunit, one_pow, one_pow, mul_one, mul_one]
  rwa [hkey] at hmem

end Topology

end Localization.Away
