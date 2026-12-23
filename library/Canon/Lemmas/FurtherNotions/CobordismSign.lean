/-
The sign of a link cobordism.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.SurfaceOrientation
import Canon.Lemmas.OpenClosedTFT.Boundary.SurfaceEuler
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SingularHomology.EulerUnion
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The sign of a link cobordism

A compact oriented surface has an Euler characteristic of the parity of its number of boundary
circles.  So the Euler characteristic of a link cobordism, with the number of components of its
lower link less that of its upper link, is twice an integer `e`, and the sign `(-1) ^ e` is kept by
isotopies and multiplied when cobordisms are stacked.

## Main definitions

* `FurtherNotions.CobordismSign.sign S`: the sign of a link cobordism.

## Main results

* `FurtherNotions.CobordismSign.even_eulerCharacteristic_add`: the parity.
* `FurtherNotions.CobordismSign.sign_congr`, `FurtherNotions.CobordismSign.sign_stack`.
* `FurtherNotions.CobordismSign.sign_of_traced`, `FurtherNotions.CobordismSign.sign_of_isTrackOf`: a traced
  cobordism has sign one.
* `FurtherNotions.CobordismSign.smul_comp_smul`: signs come out of composites of maps.
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology Knot

noncomputable section

namespace FurtherNotions.CobordismSign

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

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- **The parity of a link cobordism.** -/
theorem even_eulerCharacteristic_add (S : LinkCobordism L₀ L₁) :
    Even (eulerCharacteristic S.surface + n₀ + n₁) := by
  classical
  obtain ⟨cs, hman, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have := hman
  have := LinkCobordism.compactSpace_surface S
  obtain ⟨o, -⟩ := exists_orientation_of_wedge_neg (S := S.carrier) (c := S.coframe)
    (F := S.surface) (fun _ hy => hy.1) hsd.contMDiff hinj fun x => S.exists_chart' x.1 x.2.1
  let A : Fin n₀ ⊕ Fin n₁ → Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    Sum.elim (fun i => (fun x => (x, 0)) '' range (L₀ i)) fun i => (fun x => (x, 1)) '' range (L₁ i)
  have hA : ∀ i, IsCompact (A i) ∧ IsConnected (A i) := by
    rintro (i | i)
    exacts [⟨(L₀.isCompact_range i).image (by fun_prop),
        (L₀.isConnected_range i).image _ (by fun_prop)⟩,
      ⟨(L₁.isCompact_range i).image (by fun_prop), (L₁.isConnected_range i).image _ (by fun_prop)⟩]
  obtain ⟨e⟩ := nonempty_equiv_iUnion (fun i => (hA i).1) <| by
    rintro (i | i) (j | j) hij <;> refine Set.disjoint_left.2 ?_ <;>
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, ht⟩ <;> obtain ⟨h, h'⟩ := Prod.mk.inj ht
    · exact hij (congrArg Sum.inl (L₀.injective h).1.symm)
    · exact one_ne_zero h'
    · exact zero_ne_one h'
    · exact hij (congrArg Sum.inr (L₁.injective h).1.symm)
  have hone : ∀ i, Nat.card (ConnectedComponents (A i)) = 1 := fun i => by
    have := isConnected_iff_connectedSpace.1 (hA i).2
    exact Nat.card_unique
  have hU : Subtype.val '' (𝓡∂ 2).boundary S.surface = ⋃ i, A i := by
    obtain ⟨ε, hε, h₀⟩ := S.bottom'
    obtain ⟨ε', hε', h₁⟩ := S.top'
    rw [hbd, iUnion_sum]
    ext ⟨x, t⟩
    simp only [A, Sum.elim_inl, Sum.elim_inr, ← image_iUnion]
    constructor
    · rintro ⟨⟨z, hz, hz'⟩, h, rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl ⟨x, ((h₀ 0 hε).1 x).1 hz, rfl⟩
      · exact Or.inr ⟨x, ((h₁ 1 (by linarith)).1 x).1 hz, rfl⟩
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨⟨(y, 0), ((h₀ 0 hε).1 y).2 hy, le_rfl, zero_le_one⟩, Or.inl rfl, h⟩
      · exact ⟨⟨(y, 1), ((h₁ 1 (by linarith)).1 y).2 hy, zero_le_one, le_rfl⟩, Or.inr rfl, h⟩
  obtain ⟨e'⟩ := nonempty_equiv_of_homeomorph
    ((Topology.IsEmbedding.subtypeVal.homeomorphImage ((𝓡∂ 2).boundary S.surface)).trans
      (Homeomorph.setCongr hU))
  have : ∀ i, Finite (ConnectedComponents (A i)) := fun i =>
    Nat.finite_of_card_ne_zero (by rw [hone i]; exact one_ne_zero)
  have : Finite (ConnectedComponents ((𝓡∂ 2).boundary S.surface)) :=
    Finite.of_equiv _ (e.trans e'.symm)
  have h := even_eulerCharacteristic_add_boundary o
  rw [← Nat.card_congr (e.trans e'.symm), Nat.card_sigma] at h
  simpa [hone, add_assoc] using h

/-- The sign `(-1) ^ e` of a link cobordism, where `2 e` is its Euler characteristic with the
number of components of its lower link less that of its upper link. -/
def sign (S : LinkCobordism L₀ L₁) : ℤˣ :=
  ((eulerCharacteristic S.surface + n₀ - n₁) / 2).negOnePow

/-- A sign is its own inverse. -/
theorem sign_mul_self (S : LinkCobordism L₀ L₁) : sign S * sign S = 1 :=
  Int.units_mul_self _

/-- Isotopic cobordisms have one sign. -/
theorem sign_congr {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') : sign S = sign S' := by
  rw [sign, sign, LinkCobordism.eulerCharacteristic_congr h]

/-- **Signs multiply when cobordisms are stacked.** -/
theorem sign_stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    sign (S.stack S') = sign S' * sign S := by
  obtain ⟨a, ha⟩ := even_eulerCharacteristic_add S
  obtain ⟨b, hb⟩ := even_eulerCharacteristic_add S'
  rw [sign, sign, sign, LinkCobordism.eulerCharacteristic_surface_stack, ← Int.negOnePow_add]
  congr 1
  omega

/-- **A traced cobordism has sign one.** -/
theorem sign_of_traced (S : LinkCobordism L₀ L₁)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) :
    sign S = 1 := by
  have hn : n₀ = n₁ := by
    obtain ⟨ε, hε, h₁⟩ := S.top'
    rw [← (Φ 1).card_connectedComponents_carrier, ← L₁.card_connectedComponents_carrier,
      Set.ext fun x => (hS 1 ⟨zero_le_one, le_rfl⟩ x).symm.trans ((h₁ 1 (by linarith)).1 x)]
  subst hn
  rw [sign, LinkCobordism.eulerCharacteristic_of_traced S Φ hΦ hS]
  simp

/-- **The track of an isotopy has sign one.** -/
theorem sign_of_isTrackOf {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : LinkCobordism L₀ L₁} {f : L.Isotopy L'} (hS : S.IsTrackOf f) : sign S = 1 := by
  obtain ⟨⟨e, -⟩, hS⟩ := hS
  obtain rfl : n = n₀ := by simpa using Fintype.card_congr e
  exact sign_of_traced S f.toFun f.contDiff_apply fun t _ x => hS t x

/-- Signs come out of composites of linear maps. -/
theorem smul_comp_smul {k M₀ M₁ M₂ : Type*} [CommRing k] [AddCommGroup M₀] [AddCommGroup M₁]
    [AddCommGroup M₂] [Module k M₀] [Module k M₁] [Module k M₂] (u v : ℤˣ) (g : M₁ →ₗ[k] M₂)
    (f : M₀ →ₗ[k] M₁) : (u • g).comp (v • f) = (u * v) • g.comp f := by
  ext x
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [Units.smul_def]

end FurtherNotions.CobordismSign

end
