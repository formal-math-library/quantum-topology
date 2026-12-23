/-
The parity of the Euler characteristic of the surface of a lasagna diagram.
-/
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.OpenClosedTFT.Boundary.SurfaceEuler
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.EulerUnion

/-!
# The parity of surfaces of lasagna diagrams

A compact oriented surface has Euler characteristic congruent modulo two to the number of its
boundary circles, and the boundary of the surface of a lasagna diagram consists of the links of
its balls and of the outer link.

## Main definitions

* `KhovanovStudies.LasagnaOne.componentCount K`: the number of components of a link of the sphere.

## Main results

* `KhovanovStudies.LasagnaOne.componentCount_of_isVerticalLink`
* `KhovanovStudies.LasagnaOne.componentCount_of_isMappedTo`
* `KhovanovStudies.LasagnaOne.even_eulerCharacteristic_add_componentCount`
-/

open scoped Manifold ContDiff
open Metric Set Function AlgebraicTopology Lasagna

noncomputable section

namespace KhovanovStudies.LasagnaOne

/-- The number of components of a link of the sphere. -/
def componentCount (K : SphereLink) : ℕ :=
  Nat.card (ConnectedComponents K.carrier)

/-- A homeomorphism matches the components. -/
theorem nonempty_equiv_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nonempty (ConnectedComponents X ≃ ConnectedComponents Y) :=
  ⟨{ toFun := e.continuous.connectedComponentsMap
     invFun := e.symm.continuous.connectedComponentsMap
     left_inv := fun c => by
       obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
       exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)
     right_inv := fun c => by
       obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
       exact congrArg ConnectedComponents.mk (e.apply_symm_apply x) }⟩

/-- An injective continuous map of a compact set matches the components. -/
theorem nonempty_equiv_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {A : Set X} (hA : IsCompact A) (hf : ContinuousOn f A)
    (hi : InjOn f A) :
    Nonempty (ConnectedComponents A ≃ ConnectedComponents (f '' A)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hc : Continuous (A.domRestrict f) := hf.domRestrict
  exact nonempty_equiv_of_homeomorph
    ((hc.isClosedEmbedding hi.injective).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Set.range_domRestrict f A)))

/-- The components of a finite disjoint union of compact sets are those of the parts. -/
theorem nonempty_equiv_iUnion {ι Y : Type*} [Fintype ι] [TopologicalSpace Y] [T2Space Y]
    {A : ι → Set Y} (hA : ∀ i, IsCompact (A i)) (hd : Pairwise (Disjoint on A)) :
    Nonempty ((Σ i, ConnectedComponents (A i)) ≃ ConnectedComponents ↥(⋃ i, A i)) := by
  have : ∀ i, CompactSpace (A i) := fun i => isCompact_iff_compactSpace.1 (hA i)
  have hc : Continuous fun x : Σ i, A i => (x.2 : Y) :=
    continuous_sigma fun i => continuous_subtype_val
  have hi : Injective fun x : Σ i, A i => (x.2 : Y) := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    obtain rfl : x = y := h
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) hx hy
    rfl
  have hr : range (fun x : Σ i, A i => (x.2 : Y)) = ⋃ i, A i := by
    ext y
    simp
  refine (nonempty_equiv_of_homeomorph
    ((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))).map
      (Equiv.trans (Equiv.ofBijective
        (fun p : Σ i, ConnectedComponents (A i) =>
          (continuous_sigmaMk (σ := fun i => ↥(A i)) (i := p.1)).connectedComponentsMap p.2)
        ⟨?_, fun c => ?_⟩))
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    have h' : (⟨i, x⟩ : Σ i, A i) ∈ connectedComponent (⟨j, y⟩ : Σ i, A i) :=
      connectedComponent_eq_iff_mem.1 (ConnectedComponents.coe_eq_coe.1 h)
    obtain ⟨k, t, ht, hk⟩ := Sigma.isConnected_iff.1
      (isConnected_connectedComponent (x := (⟨j, y⟩ : Σ i, A i)))
    rw [hk] at h'
    obtain ⟨y', hy', e'⟩ := h'
    obtain ⟨y'', hy'', e''⟩ : (⟨j, y⟩ : Σ i, A i) ∈ Sigma.mk k '' t := hk ▸ mem_connectedComponent
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj_iff.1 e'
    obtain rfl : y' = x := eq_of_heq e₁
    obtain ⟨rfl, e₂⟩ := Sigma.mk.inj_iff.1 e''
    obtain rfl : y'' = y := eq_of_heq e₂
    exact congrArg (Sigma.mk k) (ConnectedComponents.coe_eq_coe.2
      (connectedComponent_eq (ht.isPreconnected.subset_connectedComponent hy'' hy')).symm)
  · obtain ⟨⟨i, x⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨⟨i, ConnectedComponents.mk x⟩, rfl⟩

/-- Carrying a link along a diffeomorphism keeps the number of components. -/
theorem componentCount_of_isMappedTo
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {K K' : SphereLink} (h : K.IsMappedTo g K') :
    componentCount K' = componentCount K := by
  have hc : g '' K.carrier = K'.carrier := by
    rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← h.1, image_image, image_image]
    rfl
  obtain ⟨e⟩ := nonempty_equiv_of_homeomorph
    ((g.toHomeomorph.image K.carrier).trans (Homeomorph.setCongr hc))
  exact (Nat.card_congr e).symm

/-- A link of the sphere has finitely many components. -/
theorem finite_connectedComponents (K : SphereLink) : Finite (ConnectedComponents K.carrier) := by
  obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
  have : Surjective (fun i : Fin n => ConnectedComponents.mk (e (1, i))) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨z, i⟩, rfl⟩ := e.surjective x
    refine ⟨i, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    exact (isPreconnected_range (f := fun w : Circle => e (w, i)) (by fun_prop)
      ).subset_connectedComponent (mem_range_self z) (mem_range_self (1 : Circle))
  exact Finite.of_surjective _ this

/-- The vertically framed link of a link of space has as many components as that link. -/
theorem componentCount_of_isVerticalLink {n : ℕ} {K : SphereLink}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsVerticalLink K L) :
    componentCount K = n := by
  have hcar : K.carrier = ⋃ i, range (L.toSphere i) := by
    ext p
    simp only [OrientedFramedLink.carrier, h.1, mem_image, mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨v, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hone : ∀ i, Nat.card (ConnectedComponents (range (L.toSphere i))) = 1 := fun i => by
    have : ConnectedSpace (range (L.toSphere i)) :=
      isConnected_iff_connectedSpace.1 (isConnected_range (L.toSphere.contMDiff i).continuous)
    exact Nat.card_unique
  obtain ⟨e⟩ := nonempty_equiv_iUnion (A := fun i => range (L.toSphere i)) (fun i => by
      rw [← (L.toSphere.periodic i).image_Icc Real.two_pi_pos 0]
      exact isCompact_Icc.image (L.toSphere.contMDiff i).continuous)
    (fun i j hij => Set.disjoint_left.2 <| by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (L.toSphere.injective ht).1.symm)
  have : ∀ i, Finite (ConnectedComponents (range (L.toSphere i))) := fun i =>
    Nat.finite_of_card_ne_zero (by rw [hone i]; exact one_ne_zero)
  rw [componentCount, hcar, ← Nat.card_congr e, Nat.card_sigma]
  simp [hone]

/-- **The parity of a compact oriented surface.** -/
theorem even_eulerCharacteristic_add_boundary {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S)
    [Finite (ConnectedComponents ((𝓡∂ 2).boundary S))] :
    Even (eulerCharacteristic S + Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S))) := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  have hfin : ∀ c : ConnectedComponents S,
      ∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N := fun c => by
    let U : TopologicalSpace.Opens S :=
      ⟨_, (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1
      (((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact)
    exact exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) U
  choose N hN using hfin
  choose g hg using OpenClosedTFT.exists_genus_component o
  rw [eulerCharacteristic_eq_sum_components (N := ∑ c, N c) fun c =>
    (hN c).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))]
  simp only [hg, Finset.sum_sub_distrib]
  have := Fintype.ofFinite (ConnectedComponents ((𝓡∂ 2).boundary S))
  rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _),
    ← Finset.sum_sub_distrib, sub_add_cancel]
  exact Finset.even_sum _ fun c _ => ⟨1 - g c, by ring⟩

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The parity of the surface of a lasagna diagram.** -/
theorem even_eulerCharacteristic_add_componentCount (D : Diagram L T) :
    Even (eulerCharacteristic D.surface.carrier +
      (∑ i, (componentCount (L i) : ℤ) + componentCount T)) := by
  classical
  obtain ⟨S, _, _, _, _, _, o, j, ν, hj, hji, -, -, -, -, hcar, hbdy, -, -⟩ :=
    D.surface.exists_parametrization'
  have hχ : eulerCharacteristic D.surface.carrier = eulerCharacteristic S :=
    (eulerCharacteristic_eq_of_homeomorph
      ((hj.continuous.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hcar.symm))).symm
  let A : Option ι → Set (EuclideanSpace ℝ (Fin 4)) := fun a =>
    a.elim (Ball.standard.sphereMap '' T.carrier) fun i => (D.ball i).sphereMap '' (L i).carrier
  have hK : ∀ K : SphereLink, IsCompact K.carrier := fun K => by
    obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have hm : ∀ φ : Ball (Manifold.Orientation.euclidean 4),
      Continuous φ.sphereMap ∧ Injective φ.sphereMap := fun φ => by
    obtain ⟨U, -, hU, hs, hUi, -⟩ := φ.exists_open'
    exact ⟨(hs.continuousOn.mono hU).comp_continuous continuous_subtype_val fun p =>
      sphere_subset_closedBall p.2, fun p q hpq => Subtype.ext
        (hUi (hU (sphere_subset_closedBall p.2)) (hU (sphere_subset_closedBall q.2)) hpq)⟩
  have him : ∀ (φ : Ball (Manifold.Orientation.euclidean 4)) (K : SphereLink),
      Nat.card (ConnectedComponents (φ.sphereMap '' K.carrier)) = componentCount K ∧
        Finite (ConnectedComponents (φ.sphereMap '' K.carrier)) := fun φ K => by
    obtain ⟨e⟩ := nonempty_equiv_image (hK K) (hm φ).1.continuousOn (hm φ).2.injOn
    have := finite_connectedComponents K
    exact ⟨(Nat.card_congr e).symm, Finite.of_equiv _ e⟩
  have hsub : ∀ i p, (D.ball i).sphereMap p ∈ (D.ball i).image := fun i p =>
    ⟨p, sphere_subset_closedBall p.2, rfl⟩
  have hout : ∀ i p q, Ball.standard.sphereMap p ≠ (D.ball i).sphereMap q := fun i p q e => by
    have h1 := D.image_subset' i (hsub i q)
    rw [← e, mem_ball_zero_iff] at h1
    have : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    simp only [Ball.sphereMap, Ball.standard, id_eq] at h1
    linarith
  obtain ⟨e⟩ := nonempty_equiv_iUnion (A := A) (by
      rintro (_ | i)
      · exact (hK T).image (hm Ball.standard).1
      · exact (hK (L i)).image (hm (D.ball i)).1)
    (by
      rintro (_ | a) (_ | b) hne
      · exact absurd rfl hne
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, e⟩
        exact hout b p q e.symm
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, e⟩
        exact hout a q p e
      · refine Set.disjoint_left.2 ?_
        rintro _ ⟨p, -, rfl⟩ ⟨q, -, e⟩
        exact Set.disjoint_left.1 (D.disjoint' fun e => hne (congrArg some e)) (hsub a p)
          (e ▸ hsub b q))
  obtain ⟨e'⟩ := nonempty_equiv_image
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)).isCompact hj.continuous.continuousOn hji.injOn
  have hU : (⋃ a, A a) = j '' (𝓡∂ 2).boundary S := by
    rw [iUnion_option, ← hbdy, D.boundary_eq']
    rfl
  obtain ⟨e''⟩ := nonempty_equiv_of_homeomorph (Homeomorph.setCongr hU)
  have hA : ∀ a : Option ι, Finite (ConnectedComponents (A a)) := by
    rintro (_ | i)
    exacts [(him _ _).2, (him _ _).2]
  have : Finite (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
    Finite.of_equiv _ ((e.trans e'').trans e'.symm)
  have h := even_eulerCharacteristic_add_boundary o
  rw [← Nat.card_congr ((e.trans e'').trans e'.symm), Nat.card_sigma, Fintype.sum_option,
    ← hχ] at h
  push_cast at h
  rw [show Nat.card (ConnectedComponents (A none)) = componentCount T from (him _ _).1,
    Finset.sum_congr rfl fun i _ => congrArg Nat.cast
      (show Nat.card (ConnectedComponents (A (some i))) = componentCount (L i) from (him _ _).1),
    add_comm (componentCount T : ℤ)] at h
  exact h

end KhovanovStudies.LasagnaOne

end
