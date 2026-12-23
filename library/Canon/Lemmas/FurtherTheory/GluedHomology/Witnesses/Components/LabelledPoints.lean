import Canon.FactorizationHomology.Models.ComponentsProductKan

/-!
# Labelled points and labelled components

Let a space `M` be covered by open subspaces such that every finite set of points lies in one of
them, and in the intersection of two of them only if it lies in a third one contained in both.  For
a commutative monoid `A` the finitely supported functions to `A` on the components of the open
subspaces have those on the components of `M` for colimit: a compatible family of functions on them
gives a function of the finite sets of labelled points of `M`, which does not change when a point
moves inside its component.

## Main results

* `FurtherTheory.GluedHomology.existsUnique_components_desc`
-/

open Set Topology FactorizationHomology

namespace FurtherTheory.GluedHomology

variable {M : Type*} [TopologicalSpace M] {A b : Type*} [AddCommMonoid A]

/-- The components of the pushforward of labelled points are the pushforward of their
components. -/
theorem mapDomain_connectedComponentsMap_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (ν : X →₀ A) :
    Finsupp.mapDomain hf.connectedComponentsMap (Finsupp.mapDomain ConnectedComponents.mk ν) =
      Finsupp.mapDomain ConnectedComponents.mk (Finsupp.mapDomain f ν) := by
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Labelled components are the components of labelled points. -/
theorem exists_mapDomain_mk_eq (c : ConnectedComponents M →₀ A) :
    ∃ ν : M →₀ A, Finsupp.mapDomain ConnectedComponents.mk ν = c := by
  have h : (ConnectedComponents.mk : M → ConnectedComponents M) ∘
      Function.surjInv ConnectedComponents.surjective_coe = id :=
    funext (Function.surjInv_eq _)
  exact ⟨Finsupp.mapDomain (Function.surjInv ConnectedComponents.surjective_coe) c, by
    rw [← Finsupp.mapDomain_comp, h, Finsupp.mapDomain_id]⟩

/-- **Labelled components from open subspaces.**  Let `φ i : X i → M` be open embeddings of spaces
in which every point has a connected neighbourhood, such that every finite set of points of `M` lies
in one of the images.  Let `γ i` be functions of the finitely supported functions to a commutative
monoid `A` on the components of `X i`.  If two of them agree, for every finite set of points in both
images, with a third one on a smaller open subspace that contains the points, then they come from
exactly one function of the finitely supported functions to `A` on the components of `M`. -/
theorem existsUnique_components_desc {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {φ : ∀ i, X i → M} (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hX : ∀ i (x : X i), ∃ N ∈ 𝓝 x, IsPreconnected N)
    (hM : ∀ S : Set M, S.Finite → ∃ i, S ⊆ range (φ i))
    (γ : ∀ i, (ConnectedComponents (X i) →₀ A) → b)
    (hγ : ∀ (i j : ι) (S : Set M), S.Finite → S ⊆ range (φ i) → S ⊆ range (φ j) →
      ∃ (k : ι) (f : C(X k, X i)) (g : C(X k, X j)), S ⊆ range (φ k) ∧
        (∀ x, φ i (f x) = φ k x) ∧ (∀ x, φ j (g x) = φ k x) ∧
        (∀ c, γ i (Finsupp.mapDomain f.continuous.connectedComponentsMap c) = γ k c) ∧
        ∀ c, γ j (Finsupp.mapDomain g.continuous.connectedComponentsMap c) = γ k c) :
    ∃! F : (ConnectedComponents M →₀ A) → b, ∀ i c,
      F (Finsupp.mapDomain (hφ i).continuous.connectedComponentsMap c) = γ i c := by
  classical
  -- labelled points of `M` in the image of `φ i`, as labelled points of `X i`
  let pull : ∀ i, (M →₀ A) → (X i →₀ A) := fun i ω =>
    Finsupp.comapDomain (φ i) ω (hφ i).injective.injOn
  have hpull : ∀ (i) (ω : M →₀ A), (ω.support : Set M) ⊆ range (φ i) →
      Finsupp.mapDomain (φ i) (pull i ω) = ω := fun i ω h =>
    Finsupp.mapDomain_comapDomain (φ i) (hφ i).injective ω h
  -- the value at labelled points does not depend on the open subspace
  have hval : ∀ (i j) (ν : X i →₀ A) (ν' : X j →₀ A),
      Finsupp.mapDomain (φ i) ν = Finsupp.mapDomain (φ j) ν' →
      γ i (Finsupp.mapDomain ConnectedComponents.mk ν) =
        γ j (Finsupp.mapDomain ConnectedComponents.mk ν') := by
    intro i j ν ν' h
    have hr : ∀ (i) (ν : X i →₀ A),
        ((Finsupp.mapDomain (φ i) ν).support : Set M) ⊆ range (φ i) := fun i ν x hx => by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      exact ⟨y, hy⟩
    obtain ⟨k, f, g, hk, hf, hg, hγf, hγg⟩ :=
      hγ i j _ (Finsupp.mapDomain (φ i) ν).support.finite_toSet (hr i ν) (by rw [h]; exact hr j ν')
    have key : ∀ (l) (μ : X l →₀ A) (p : C(X k, X l)), (∀ x, φ l (p x) = φ k x) →
        Finsupp.mapDomain (φ l) μ = Finsupp.mapDomain (φ i) ν →
        Finsupp.mapDomain p (pull k (Finsupp.mapDomain (φ i) ν)) = μ := by
      intro l μ p hp hμ
      refine Finsupp.mapDomain_injective (hφ l).injective ?_
      rw [← Finsupp.mapDomain_comp, hμ, show φ l ∘ p = φ k from funext hp, hpull k _ hk]
    rw [← key i ν f hf rfl, ← key j ν' g hg h.symm,
      ← mapDomain_connectedComponentsMap_mk f.continuous,
      ← mapDomain_connectedComponentsMap_mk g.continuous, hγf, hγg]
  -- the function of labelled points
  choose i₀ hi₀ using fun ω : M →₀ A => hM _ ω.support.finite_toSet
  let Λ : (M →₀ A) → b := fun ω =>
    γ (i₀ ω) (Finsupp.mapDomain ConnectedComponents.mk (pull (i₀ ω) ω))
  have hΛ : ∀ (i) (ν : X i →₀ A), Λ (Finsupp.mapDomain (φ i) ν) =
      γ i (Finsupp.mapDomain ConnectedComponents.mk ν) := fun i ν =>
    hval _ _ _ _ (hpull _ _ (hi₀ _))
  -- it does not change when a point moves inside its component
  have hmove : ∀ (u : M →₀ A) (a : A) (x y : M),
      (ConnectedComponents.mk x : ConnectedComponents M) = ConnectedComponents.mk y →
      Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
    intro u a x y hxy
    have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ y ∈ N,
        Λ (u + Finsupp.single x a) = Λ (u + Finsupp.single y a) := by
      intro x
      obtain ⟨i, hi⟩ := hM (insert x (u.support : Set M)) (u.support.finite_toSet.insert x)
      obtain ⟨x', rfl⟩ := hi (mem_insert x _)
      obtain ⟨N, hN, hNc⟩ := hX i x'
      refine ⟨φ i '' N, (hφ i).isOpenMap.image_mem_nhds hN, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      have h1 : ∀ z : X i, u + Finsupp.single (φ i z) a =
          Finsupp.mapDomain (φ i) (pull i u + Finsupp.single z a) := fun z => by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          hpull i u ((subset_insert _ _).trans hi)]
      rw [h1, h1, hΛ, hΛ, Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, ConnectedComponents.coe_eq_coe'.2
          (hNc.subset_connectedComponent hy' (mem_of_mem_nhds hN))]
    exact (isPreconnected_connectedComponent (x := x)).induction₂'
      (fun p q => Λ (u + Finsupp.single p a) = Λ (u + Finsupp.single q a))
      (fun p _ => by
        obtain ⟨N, hN, hNq⟩ := hloc p
        exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hN) fun q hq =>
          ⟨hNq q hq, (hNq q hq).symm⟩)
      (fun p q r _ _ _ h1 h2 => h1.trans h2) mem_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 hxy.symm)
  have hsurj : Function.Surjective (ConnectedComponents.mk : M → ConnectedComponents M) :=
    ConnectedComponents.surjective_coe
  refine ⟨fun c => Λ (exists_mapDomain_mk_eq c).choose, fun i c => ?_, fun F hF => ?_⟩
  · obtain ⟨ν, rfl⟩ := exists_mapDomain_mk_eq c
    refine (finsupp_apply_eq_of_mapDomain_eq _ hsurj Λ hmove ?_).trans (hΛ i ν)
    exact (exists_mapDomain_mk_eq _).choose_spec.trans
      (mapDomain_connectedComponentsMap_mk (hφ i).continuous ν)
  · funext c
    have h := (exists_mapDomain_mk_eq c).choose_spec
    generalize (exists_mapDomain_mk_eq c).choose = ω at h ⊢
    obtain rfl := h
    rw [← hpull _ ω (hi₀ ω), ← mapDomain_connectedComponentsMap_mk (hφ _).continuous, hF, hΛ]

end FurtherTheory.GluedHomology
