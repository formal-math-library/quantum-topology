import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SameSideDiagrams
import Canon.Lemmas.Links2.Proofs.AttachingCircles.Systems
import Canon.Lemmas.Topology.DiscCone
import Canon.Published2.BoundingDiscs

/-!
# Sets of attaching circles of one handlebody are joined by Heegaard moves

The proofs state that on the middle surface of a splitting that carries a knot any two systems of
circles are joined when all their circles bound maps of discs into the closed lower side off the
knot.  In official words: two sets of attaching circles away from the knot whose circles are
null-homotopic in the lower side off the knot are joined by isotopies and handleslides.

## Main results

* `Published2.Links.AttachingCircles.hasJoinedSystems_iff`: the statement of the proofs in terms of
  the official sets of attaching circles and Heegaard moves.
* `Published2.Links.AttachingCircles.areJoined_of_boundsDiscIn`: it applies to sets of attaching
  circles that bound smoothly embedded discs on the lower side off the knot.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff
open Canon FloerAnalysis FloerAnalysis.MOV Published2.AttachingCircles

namespace Published2.Links.AttachingCircles

/-- A curve bounds a map of a disc with values in `A` exactly when it is a null-homotopic loop of
`A`. -/
theorem exists_disc_iff {M : Type*} [TopologicalSpace M] {A : Set M} {c : Circle → M} :
    (∃ F : C(closedBall (0 : ℂ) 1, M), range F ⊆ A ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) ↔
      ∃ γ : C(Circle, A), (∀ u, (γ u : M) = c u) ∧ γ.Nullhomotopic := by
  constructor
  · rintro ⟨F, hF, h⟩
    let G : C(closedBall (0 : ℂ) 1, A) :=
      ⟨fun ζ => ⟨F ζ, hF (mem_range_self ζ)⟩, F.continuous.subtype_mk _⟩
    exact ⟨G.comp Circle.toClosedBall, fun u => h _ u rfl,
      (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨G, fun _ => rfl⟩⟩
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨G, hG⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1 h
    refine ⟨⟨fun ζ => G ζ, continuous_subtype_val.comp G.continuous⟩, ?_, fun ζ u hu => ?_⟩
    · rintro _ ⟨ζ, rfl⟩
      exact (G ζ).2
    · rw [← hγ, ← hG]
      exact congrArg (fun z => (G z : M)) (Subtype.ext hu)

/-- **Systems on one side of a splitting are joined**: the statement of the proofs says that, for a
knot carried by the splitting, two sets of attaching circles on the middle surface are joined by
isotopies and handleslides off the knot as soon as all their circles are null-homotopic in the
closed lower side off the knot. -/
theorem hasJoinedSystems_iff : HasJoinedSystems ↔
    ∀ (M : Canon.ClosedOrientedManifold 3) (N : SplittingNode M) (K : Circle → M.carrier),
      N.flow.toLinearZeroFlow.CarriesKnot K → ∀ (P : PointedDiagram)
        (e : P.Surface → M.carrier), P.k = 1 →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e → range e = frontier N.middle.lowSide →
      ∀ γ γ' : Fin P.d → Circle → P.Surface,
        IsAttachingSet γ → IsAttachingSet γ' →
        (∀ i, ∃ c : C(Circle, ↥(closure N.middle.lowSide \ range K)),
          (∀ u, (c u : M.carrier) = e (γ i u)) ∧ c.Nullhomotopic) →
        (∀ i, ∃ c : C(Circle, ↥(closure N.middle.lowSide \ range K)),
          (∀ u, (c u : M.carrier) = e (γ' i u)) ∧ c.Nullhomotopic) →
        AreJoined (e ⁻¹' range K) γ γ' := by
  simp only [← exists_disc_iff]
  refine forall₅_congr fun M N K hK P => forall₄_congr fun e hk he hr =>
    forall₂_congr fun γ γ' => ?_
  have hc : IsClosed (e ⁻¹' range K) :=
    (isCompact_range hK.continuous).isClosed.preimage he.isEmbedding.continuous
  have hS : Surface.IsOfType P.Surface P.d 0 0 := by
    have hg : P.genus = P.d := by have := P.d_add_one; omega
    exact hg ▸ P.isOfType
  have hoff {δ : Fin P.d → Circle → P.Surface} (h : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ closure N.middle.lowSide \ range K ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (δ i u)) (i) :
      Disjoint (range (δ i)) (e ⁻¹' range K) := disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ hu
    obtain ⟨F, hF, hFu⟩ := h i
    refine (hF (mem_range_self ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩)).2 ?_
    rwa [hFu _ u rfl]
  rw [← isAttachingSet_iff hS, ← isAttachingSet_iff hS, systemsJoined_iff hS hc]
  refine ⟨fun hj h h' hd hd' => ?_, fun hj h h' hd hd' => .inr ⟨h, h', hj h.1 h'.1 hd hd'⟩⟩
  exact (hj ⟨h, hoff hd⟩ ⟨h', hoff hd'⟩ hd hd').elim (fun e => e ▸ .refl) fun hj => hj.2.2

/-- A curve that bounds a smoothly embedded disc in `U` is a null-homotopic loop of every set that
contains `U` and the curve. -/
theorem exists_nullhomotopic_of_boundsDiscIn {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {A U : Set M} (hU : U ⊆ A) {c : Circle → M}
    (hc : Continuous c) (hcA : range c ⊆ A) (h : BoundingDiscs.BoundsDiscIn U (range c)) :
    ∃ γ : C(Circle, A), (∀ u, (γ u : M) = c u) ∧ γ.Nullhomotopic := by
  obtain ⟨D, ⟨f, ⟨W, -, hBW, hf⟩, hinj, -, rfl, hfc⟩, hDU⟩ := h
  have hD : ∀ ζ : closedBall (0 : ℂ) 1, f ζ ∈ A := fun ζ =>
    (em (f ζ ∈ range c)).elim (fun h => hcA h) fun h => hU (hDU ⟨mem_image_of_mem f ζ.2, h⟩)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hfc' : Continuous fun ζ : closedBall (0 : ℂ) 1 => f ζ :=
    (hf.continuousOn.mono hBW).domRestrict
  have hemb : IsEmbedding fun ζ : closedBall (0 : ℂ) 1 => f ζ :=
    (hfc'.isClosedEmbedding fun a b hab => Subtype.ext (hinj a.2 b.2 hab)).isEmbedding
  have hmem : ∀ u, ∃ ζ : closedBall (0 : ℂ) 1, f ζ = c u := fun u => by
    obtain ⟨z, hz, e⟩ := hfc.superset (mem_range_self u)
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, e⟩
  choose g hg using hmem
  have hgc : Continuous g := hemb.isInducing.continuous_iff.2 (hc.congr fun u => (hg u).symm)
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let F : C(closedBall (0 : ℂ) 1, A) := ⟨fun ζ => ⟨f ζ, hD ζ⟩, hfc'.subtype_mk _⟩
  exact ⟨F.comp ⟨g, hgc⟩, hg,
    ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left ⟨g, hgc⟩).comp_right F⟩

/-- The statement of the proofs applies to sets of attaching circles that bound smoothly embedded
discs on the lower side off the knot: they are joined by isotopies and handleslides off the knot. -/
theorem areJoined_of_boundsDiscIn (h : HasJoinedSystems) {M : Canon.ClosedOrientedManifold 3}
    {N : SplittingNode M} {K : Circle → M.carrier} (hK : N.flow.toLinearZeroFlow.CarriesKnot K)
    {P : PointedDiagram} (hk : P.k = 1) {e : P.Surface → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hr : range e = frontier N.middle.lowSide)
    {γ γ' : Fin P.d → Circle → P.Surface} (hγ : IsAttachingSet γ) (hγ' : IsAttachingSet γ')
    (hK₁ : ∀ i, Disjoint (range (γ i)) (e ⁻¹' range K))
    (hK₂ : ∀ i, Disjoint (range (γ' i)) (e ⁻¹' range K))
    (hd : ∀ i, BoundingDiscs.BoundsDiscIn (N.middle.lowSide \ range K) (range (e ∘ γ i)))
    (hd' : ∀ i, BoundingDiscs.BoundsDiscIn (N.middle.lowSide \ range K) (range (e ∘ γ' i))) :
    AreJoined (e ⁻¹' range K) γ γ' := by
  have key {δ : Fin P.d → Circle → P.Surface} (hδ : IsAttachingSet δ)
      (hδK : ∀ i, Disjoint (range (δ i)) (e ⁻¹' range K))
      (hd : ∀ i, BoundingDiscs.BoundsDiscIn (N.middle.lowSide \ range K) (range (e ∘ δ i))) (i) :
      ∃ c : C(Circle, ↥(closure N.middle.lowSide \ range K)),
        (∀ u, (c u : M.carrier) = e (δ i u)) ∧ c.Nullhomotopic := by
    refine exists_nullhomotopic_of_boundsDiscIn (sdiff_subset_sdiff_left subset_closure)
      (he.isEmbedding.continuous.comp (hδ.isCircleSystem.1 i).isEmbedding.continuous) ?_ (hd i)
    rintro _ ⟨u, rfl⟩
    exact ⟨frontier_subset_closure (hr.subset (mem_range_self _)), fun hu =>
      disjoint_left.1 (hδK i) (mem_range_self u) hu⟩
  exact hasJoinedSystems_iff.1 h M N K hK P e hk he hr γ γ' hγ hγ' (key hγ hK₁ hd)
    (key hγ' hK₂ hd')

end Published2.Links.AttachingCircles
