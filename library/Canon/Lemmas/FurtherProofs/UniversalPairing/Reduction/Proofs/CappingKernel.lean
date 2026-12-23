/-
Cappings keep the contractible paths.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.CollarExtension
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Capping
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.RemovePoints
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# Contractible paths in cappings

A manifold `A` is cut along disjoint spheres and properly embedded discs, and its ends are capped
by points of `A'`.  A closed path off the cut is contractible in `A` exactly when it is contractible
in `A'`.  In one direction the map to the component of `A'` extends over the collars of the cut,
because it converges there to the missing points.  In the other direction the contraction is moved
off finitely many points.  So for cuts along spheres the same loops of the boundary are
contractible in `A` and in `A'`.

## Main results

* `UniversalPairing.homotopic_refl_iff_of_isPuncturing`: closed paths off the cut.
* `UniversalPairing.IsCapping.homotopic_refl_iff`: closed paths on the boundary, off the cut.
* `UniversalPairing.IsCapping.map_boundaryInclusion_eq_one_iff`: cuts along spheres.
* `UniversalPairing.IsCapping.exists_continuous`: maps to the components of the capping.
-/

open Set Filter Function Topology BordismB KneserMilnor
open FieldTheoryResults.UniversalPairing (boundaryInclusion)
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

section Topological

variable {X Y F : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [CompactSpace Y] {K : Set X} {f : X → Y}

/-- A puncturing converges at the positive side of a collar of the cut. -/
theorem exists_tendsto_of_isPuncturing [TopologicalSpace F] [CompactSpace F] [ConnectedSpace F]
    (hf : IsPuncturing Kᶜ f) {c : F × ℝ → X} (hc : Continuous c) (h0 : ∀ u, c (u, 0) ∈ K)
    (hpos : ∀ u t, 0 < t → c (u, t) ∉ K) :
    ∃ q, Tendsto (f ∘ c) (comap Prod.snd (𝓝[>] 0)) (𝓝 q) := by
  obtain ⟨u₀⟩ : Nonempty F := inferInstance
  have hne : (comap (Prod.snd : F × ℝ → ℝ) (𝓝[>] 0)).NeBot :=
    (inferInstance : (𝓝[>] (0 : ℝ)).NeBot).comap_of_surj fun t => ⟨(u₀, t), rfl⟩
  have hcK : MapsTo c {p | 0 < p.2} Kᶜ := fun p hp => hpos p.1 p.2 hp
  refine (exists_tendsto_of_eventually_notMem hf.2 (φ := f ∘ c)
    (l := comap Prod.snd (𝓝[>] 0)) (S := {p | 0 < p.2}) (preimage_mem_comap self_mem_nhdsWithin)
    (hf.continuousOn.comp hc.continuousOn hcK) (fun s hs => ?_) fun L hL hLZ => ?_).imp
      fun q hq => hq.2
  · obtain ⟨U, hU, hUs⟩ := hs
    obtain ⟨ε, hε, hεU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    exact ⟨univ ×ˢ Ioo 0 ε, ⟨Ioo 0 ε, Ioo_mem_nhdsGT hε, fun p hp => ⟨trivial, hp⟩⟩,
      fun p hp => hUs (hεU hp.2), isPreconnected_univ.prod isPreconnected_Ioo⟩
  · -- the preimage of a compact set stays away from the cut
    have hLr : L ⊆ range (Kᶜ.domRestrict f) := by
      rw [range_domRestrict]
      exact fun y hy => not_not.1 fun h => disjoint_left.1 hLZ hy h
    have hC := (hf.1.isInducing.isCompact_preimage' hL hLr).image continuous_subtype_val
    obtain ⟨ε, hε, hεC⟩ := exists_pos_forall_notMem hc hC.isClosed fun u ⟨z, _, hz⟩ =>
      z.2 (hz ▸ h0 u)
    refine ⟨Ioo 0 ε, Ioo_mem_nhdsGT hε, fun p hp hpL => ?_⟩
    exact hεC p (by rw [abs_of_pos hp.1]; exact hp.2) ⟨⟨c p, hcK hp.1⟩, hpL, rfl⟩

variable [ChartedSpace (EuclideanHalfSpace 3) Y] {ι : Type*} [Finite ι] {E : ι → Type*}
  [∀ i, TopologicalSpace (E i)] [∀ i, CompactSpace (E i)] [∀ i, ConnectedSpace (E i)]
  {c : ∀ i, E i × ℝ → X}

/-- **Maps to a component of the capping.**  On a closed set off the cut, the map to the capping
agrees with a continuous map of the whole space to a component, as far as its values lie there. -/
theorem exists_continuous_of_isPuncturing (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hK : K = ⋃ i, range fun u => c i (u, 0)) (hf : IsPuncturing Kᶜ f) {Q : Set X}
    (hQ : IsClosed Q) (hQK : Disjoint Q K) {C : Set Y} (hCo : IsClopen C) (hC : IsConnected C) :
    ∃ r : X → C, Continuous r ∧ ∀ x ∈ Q, f x ∈ C → r x = f x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) Y
  have := isPathConnected_iff_pathConnectedSpace.1
    (hCo.isOpen.isConnected_iff_isPathConnected.1 hC)
  obtain ⟨y, hy⟩ := hC.nonempty
  obtain ⟨ρ, hρ, hρC, -⟩ := exists_retraction_of_isClopen hCo hy
  have h0 : ∀ i u, c i (u, 0) ∈ K := fun i u => hK ▸ mem_iUnion.2 ⟨i, u, rfl⟩
  have hne : ∀ i u t, t ≠ 0 → c i (u, t) ∉ K := by
    intro i u t ht h
    rw [hK] at h
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, hv⟩ ⟨_, rfl⟩
    exact ht (congrArg Prod.snd ((hc j).injective hv)).symm
  choose q hq using fun i => exists_tendsto_of_isPuncturing hf (hc i).continuous (h0 i)
    fun u t ht => hne i u t (ne_of_gt ht)
  choose q' hq' using fun i => exists_tendsto_of_isPuncturing hf
    (c := fun p => c i (p.1, -p.2)) ((hc i).continuous.comp (by fun_prop))
    (fun u => by simpa using h0 i u) fun u t ht => hne i u _ (neg_ne_zero.2 (ne_of_gt ht))
  have hq'' : ∀ i, Tendsto (f ∘ c i) (comap Prod.snd (𝓝[<] 0)) (𝓝 (q' i)) := by
    intro i
    have h1 : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
    have h2 : Tendsto (fun p : E i × ℝ => (p.1, -p.2)) (comap Prod.snd (𝓝[<] 0))
        (comap Prod.snd (𝓝[>] 0)) := tendsto_comap_iff.2 (h1.comp tendsto_comap)
    refine ((hq' i).comp h2).congr fun p => ?_
    simp
  obtain ⟨r, hr, hrg⟩ := exists_continuous_eqOn_of_collars (g := ρ ∘ f) hc hd
    (hρ.comp_continuousOn (hK ▸ hf.continuousOn)) (fun i => (hρ.tendsto _).comp (hq i))
    (fun i => (hρ.tendsto _).comp (hq'' i)) (fun i => PathConnectedSpace.joined _ _) hQ
    fun i u h => disjoint_left.1 hQK h (h0 i u)
  refine ⟨r, hr, fun x hx hxC => ?_⟩
  rw [hrg hx]
  exact congrArg Subtype.val (hρC ⟨f x, hxC⟩)

/-- **Closed paths off the cut.**  Let a space be cut along disjoint compact connected sets with
collars and let the ends be capped by finitely many points of a compact three-manifold.  A closed
path off the cut is contractible exactly when its image is. -/
theorem homotopic_refl_iff_of_isPuncturing (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hK : K = ⋃ i, range fun u => c i (u, 0)) (hf : IsPuncturing Kᶜ f) {x : X} {γ : Path x x}
    (hγ : ∀ t, γ t ∉ K) {y : Y} {δ : Path y y} (hδ : ∀ t, δ t = f (γ t)) :
    γ.Homotopic (Path.refl x) ↔ δ.Homotopic (Path.refl y) := by
  constructor
  · intro h
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) Y
    obtain ⟨r, hr, hrf⟩ := exists_continuous_of_isPuncturing hc hd hK hf
      (isCompact_range γ.continuous).isClosed (disjoint_left.2 fun _ ⟨t, ht⟩ => ht ▸ hγ t)
      (isClopen_connectedComponent (x := y)) isConnected_connectedComponent
    refine homotopic_refl_of_apply_eq (continuous_subtype_val.comp hr) h fun t => ?_
    rw [comp_apply, hrf _ ⟨t, rfl⟩ (hδ t ▸ (isPreconnected_range
      δ.continuous).subset_connectedComponent ⟨0, δ.source⟩ ⟨t, rfl⟩), hδ]
  · intro h
    have hmem : ∀ t, δ t ∈ (f '' Kᶜ)ᶜᶜ := fun t => by
      rw [compl_compl, hδ]
      exact ⟨γ t, hγ t, rfl⟩
    let e := hf.1.isEmbedding.toHomeomorph
    let s : ↥((f '' Kᶜ)ᶜ)ᶜ → X := fun z => e.symm ⟨z, by
      rw [range_domRestrict]
      exact not_not.1 z.2⟩
    have hs : Continuous s := continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hsf : ∀ x (hx : x ∉ K) (hx' : f x ∈ (f '' Kᶜ)ᶜᶜ), s ⟨f x, hx'⟩ = x := fun x hx hx' =>
      congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    let δ' : Path (⟨y, δ.source ▸ hmem 0⟩ : ↥((f '' Kᶜ)ᶜ)ᶜ) ⟨y, δ.source ▸ hmem 0⟩ :=
      { toFun := fun t => ⟨δ t, hmem t⟩
        continuous_toFun := δ.continuous.subtype_mk _
        source' := Subtype.ext δ.source
        target' := Subtype.ext δ.target }
    refine homotopic_refl_of_apply_eq hs
      (homotopic_refl_of_compl_finite hf.2 h δ' fun _ => rfl) fun t => ?_
    rw [show δ' t = ⟨f (γ t), hδ t ▸ hmem t⟩ from Subtype.ext (hδ t), hsf _ (hγ t)]

end Topological

/-- The spheres of a family have collars which are disjoint. -/
theorem exists_disjoint_collars {X : Type*} [TopologicalSpace X] [T2Space X] {Fs : Set (Set X)}
    (hF : IsSphereFamily Fs) : ∃ c : Fs → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → X,
      (∀ T, IsOpenEmbedding (c T)) ∧ (∀ T, (range fun u => c T (u, 0)) = T) ∧
        Pairwise fun T T' => Disjoint (range (c T)) (range (c T')) := by
  have := hF.finite.to_subtype
  have hsep : ∀ T T' : Fs, ∃ U U' : Set X, IsOpen U ∧ IsOpen U' ∧
      (T ≠ T' → (T : Set X) ⊆ U ∧ (T' : Set X) ⊆ U' ∧ Disjoint U U') := by
    intro T T'
    by_cases h : T = T'
    · exact ⟨∅, ∅, isOpen_empty, isOpen_empty, fun h' => absurd h h'⟩
    · obtain ⟨U, U', hU, hU', h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact
        (hF.isBicollared T T.2).isCompact (hF.isBicollared T' T'.2).isCompact
        (hF.pairwiseDisjoint T.2 T'.2 fun h' => h (Subtype.ext h'))
      exact ⟨U, U', hU, hU', fun _ => ⟨h1, h2, h3⟩⟩
  choose U U' hU hU' hUU using hsep
  have hΩ : ∀ T : Fs, IsOpen (⋂ T' : {T' : Fs // T ≠ T'}, U T T' ∩ U' T' T) := fun T =>
    isOpen_iInter_of_finite fun T' => (hU T T').inter (hU' T' T)
  choose c hc hcT hcU using fun T : Fs => (hF.isBicollared T T.2).exists_collar_subset (hΩ T)
    (subset_iInter fun T' => subset_inter (hUU T T' T'.2).1 (hUU T' T T'.2.symm).2.1)
  refine ⟨c, hc, hcT, fun T T' h => (hUU T T' h).2.2.mono ((hcU T).trans ?_) ((hcU T').trans ?_)⟩
  · exact (iInter_subset _ ⟨T', h⟩).trans inter_subset_left
  · exact (iInter_subset _ ⟨T, h.symm⟩).trans inter_subset_right

variable {S S' : ClosedOrientedManifold 2} {L : Set S.carrier} {e : S.carrier → S'.carrier}

/-- **Closed paths on the boundary, off the cut**, are contractible in a manifold exactly when
their images are contractible in its capping. -/
theorem IsCapping.homotopic_refl_iff {A : SigmaManifold S} {A' : SigmaManifold S'}
    {K : Set A.carrier} {f : A.carrier → A'.carrier} (hf : IsCapping L e K f) {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, CompactSpace (E i)]
    [∀ i, ConnectedSpace (E i)] {c : ∀ i, E i × ℝ → A.carrier} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hK : K = ⋃ i, range fun u => c i (u, 0)) {p : S.carrier} {γ : Path p p} (hγ : ∀ t, γ t ∉ L)
    {q : S'.carrier} {δ : Path q q} (hδ : ∀ t, δ t = e (γ t)) :
    (γ.map (boundaryInclusion A).continuous).Homotopic (Path.refl _) ↔
      (δ.map (boundaryInclusion A').continuous).Homotopic (Path.refl _) := by
  refine homotopic_refl_iff_of_isPuncturing hc hd hK hf.isPuncturing
    (fun t h => hγ t ((hf.boundaryMap_mem_iff _).1 h)) fun t => ?_
  exact (congrArg A'.boundaryMap (hδ t)).trans (hf.apply_boundaryMap _ (hγ t)).symm

section Spheres

variable {A A' : SigmaManifold S} {K : Set A.carrier} {f : A.carrier → A'.carrier}
  (hf : IsCapping ∅ id K f) {Fs : Set (Set A.carrier)} (hF : IsSphereFamily Fs) (hK : K = ⋃₀ Fs)

include hf hF hK

/-- **Cuts along spheres keep the contractible loops of the boundary.** -/
theorem IsCapping.map_boundaryInclusion_eq_one_iff (p : S.carrier)
    (l : FundamentalGroup S.carrier p) :
    FundamentalGroup.map (boundaryInclusion A) p l = 1 ↔
      FundamentalGroup.map (boundaryInclusion A') p l = 1 := by
  obtain ⟨c, hc, hcT, hd⟩ := exists_disjoint_collars hF
  have := hF.finite.to_subtype
  have : ConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  induction l using Quotient.inductionOn with
  | _ γ =>
    have := hf.homotopic_refl_iff hc hd
      (hK.trans (sUnion_eq_iUnion.trans (iUnion_congr fun T => (hcT T).symm))) (γ := γ) (δ := γ)
      (fun _ => id) fun _ => rfl
    exact ⟨fun h => Quotient.sound (this.1 (Quotient.exact h)),
      fun h => Quotient.sound (this.2 (Quotient.exact h))⟩

/-- A manifold maps to every component of its capping, on the boundary as the boundary does. -/
theorem IsCapping.exists_continuous {C : Set A'.carrier} (hCo : IsClopen C) (hC : IsConnected C) :
    ∃ r : A.carrier → C, Continuous r ∧
      ∀ p, A'.boundaryMap p ∈ C → r (A.boundaryMap p) = A'.boundaryMap p := by
  obtain ⟨c, hc, hcT, hd⟩ := exists_disjoint_collars hF
  have := hF.finite.to_subtype
  have : ConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  obtain ⟨r, hr, hrf⟩ := exists_continuous_of_isPuncturing hc hd
    (hK.trans (sUnion_eq_iUnion.trans (iUnion_congr fun T => (hcT T).symm))) hf.isPuncturing
    (isCompact_range A.contMDiff_boundaryMap.continuous).isClosed
    (disjoint_left.2 fun _ ⟨p, hp⟩ h => (hf.boundaryMap_mem_iff p).1 (hp ▸ h)) hCo hC
  exact ⟨r, hr, fun p hp => (hrf _ ⟨p, rfl⟩ (hf.apply_boundaryMap p (notMem_empty p) ▸ hp)).trans
    (hf.apply_boundaryMap p (notMem_empty p))⟩

end Spheres

end UniversalPairing
