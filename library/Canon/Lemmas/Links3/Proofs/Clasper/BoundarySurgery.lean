import Canon.Lemmas.Clasper.CompositionMove
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Links3.Proofs.Clasper.AdmissibleSurgery
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PushTaming
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model

/-!
# Surgery on admissible claspers in 3-manifolds with boundary

The claspers of a 3-manifold with boundary lie in its interior, which is the image of a 3-manifold
without boundary.  So the comparison of admissible claspers in star charts and in hairpin charts
passes from there to all 3-manifolds.

## Main results

* `Published3.Links.ClasperSurgery.exists_interior_push`: the interior as a manifold of its own.
* `Published3.Links.ClasperSurgery.exists_isTamingMap`: admissible claspers are tame.
* `Published3.Links.ClasperSurgery.exists_boxClasper_of_isAdmissible`: from star charts to hairpin
  charts.
* `Published3.Links.ClasperSurgery.exists_graphClasper_of_isAdmissible`: from hairpin charts to star
  charts.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClasperSurgery

universe u

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- The interior of a 3-manifold is the image of one without boundary. -/
theorem exists_interior_push (o : Manifold.Orientation J M) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (_ : IsManifold (𝓡 3) ∞ X)
      (o₁ : Manifold.Orientation (𝓡 3) X) (ι : X → M) (k : M → X),
      IsOpenEmbedding ι ∧ range ι = J.interior M ∧ (∀ x, k (ι x) = x) ∧
        Canon.IsOpenPush o₁.toOther o.toOther univ ι ∧
        Canon.IsOpenPush o.toOther o₁.toOther (range ι) k := by
  obtain ⟨X, _, _, _, _, o₀, ι, hι, he, hr, hor⟩ := Canon.exists_interiorModel_of_equiv
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) o.toOther
  obtain ⟨k, hk⟩ : ∃ k : M → X, ∀ x, k (ι x) = x := by
    rcases isEmpty_or_nonempty X with hX | hX
    · have hM : IsEmpty M := by
        have hd := J.dense_interior (M := M)
        rw [← hr, range_eq_empty] at hd
        exact ⟨fun m => by simpa using hd m⟩
      exact ⟨fun m => isEmptyElim m, fun x => isEmptyElim x⟩
    · exact ⟨invFun ι, leftInverse_invFun he.injective⟩
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
    Manifold.Orientation.ofOther o₀, ι, k, he, hr, hk, ?_, ?_⟩
  · rw [Manifold.Orientation.toOther_ofOther]
    exact ⟨isOpen_univ, he.injective.injOn, fun p _ => hι p, fun p _ => hor p⟩
  · rw [Manifold.Orientation.toOther_ofOther]
    have hloc : ∀ p ∈ range ι, IsLocalDiffeomorphAt J (𝓡 3) ∞ k p := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨Φ, hx, hΦ⟩ := hι x
      refine ⟨Φ.symm, ?_, fun y hy => ?_⟩
      · rw [hΦ hx]
        exact Φ.map_source hx
      · have hy' : Φ.symm y ∈ Φ.source := Φ.map_target hy
        conv_lhs => rw [← Φ.right_inv hy]
        exact (congrArg k (hΦ hy').symm).trans (hk _)
    refine ⟨he.isOpen_range, ?_, hloc, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      rw [hk, hk] at h
      rw [h]
    · rintro _ ⟨x, rfl⟩
      refine Canon.PreservesOrientationAt.of_comp_right (hor x) ?_
        ((hloc _ ⟨x, rfl⟩).mdifferentiableAt (by simp)) ((hι x).mdifferentiableAt (by simp))
      rw [show k ∘ ι = id from funext hk]
      exact Canon.isOrientationPreserving_id o₀ x

/-- A graph clasper read on a manifold whose image is the interior. -/
theorem exists_graphClasper_map_eq {o : Manifold.Orientation J M} {γ : Set M}
    (G : Clasper.GraphClasper o γ) {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o₁ : Manifold.Orientation (𝓡 3) X} {ι : X → M} {k : M → X}
    (hr : range ι = J.interior M) (hk : ∀ x, k (ι x) = x)
    (hι : Canon.IsOpenPush o₁.toOther o.toOther univ ι)
    (hk' : Canon.IsOpenPush o.toOther o₁.toOther (range ι) k) :
    ∃ G₁ : Clasper.GraphClasper o₁ (ι ⁻¹' γ), (G.IsAdmissible → G₁.IsAdmissible) ∧
      G₁.aDegree = G.aDegree ∧ ∀ f₁ : X → X, G₁.IsSurgeryMap f₁ →
        G.IsSurgeryMap (extend ι (ι ∘ f₁) id) := by
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  have hmem : ∀ c, ∀ p ∈ Clasper.chartDomain c, χ c p ∈ range ι := fun c p hp =>
    hr ▸ (hχ.2.1 c p hp).1
  have hχ₁ := hχ.mapOn (o' := o₁) (γ' := ι ⁻¹' γ) (j := k) hmem
    (fun x hx => (hk'.isLocalDiffeomorphAt x hx).contMDiffAt) hk'.injOn
    (fun x hx => (o.preservesAt_iff_other o₁ k x).2 (hk'.preservesOrientationAt x hx))
    (fun x _ => BoundarylessManifold.isInteriorPoint) (by
      rintro _ ⟨x, rfl⟩
      rw [hk]
      rfl)
  let G₁ : Clasper.GraphClasper o₁ (ι ⁻¹' γ) :=
    { numLeaves := G.numLeaves, numDiskLeaves := G.numDiskLeaves, numNodes := G.numNodes,
      numEdges := G.numEdges, leaf := fun l => k '' G.leaf l,
      diskLeaf := fun d => k '' G.diskLeaf d, node := fun v => k '' G.node v,
      edge := fun e => k '' G.edge e, exists_atlas' := ⟨ends, twist, _, hχ₁⟩ }
  refine ⟨G₁, fun h =>
      (G₁.isAdmissible_iff_reachable hχ₁).2 ((G.isAdmissible_iff_reachable hχ).1 h),
    (G₁.aDegree_eq_reachable hχ₁).trans (G.aDegree_eq_reachable hχ).symm, fun f₁ hf₁ => ?_⟩
  have hsub : (⋃ l, G.leaf l) ∪ (⋃ d, G.diskLeaf d) ∪ (⋃ v, G.node v) ∪ (⋃ e, G.edge e) ⊆
      range ι := by
    rw [← hχ.iUnion_image_stdStar]
    refine iUnion_subset fun c => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmem c p (Clasper.stdStar_subset_chartDomain c hp)
  have hback : ∀ {S : Set M}, S ⊆ range ι → ι '' (k '' S) = S := fun {S} hS => by
    rw [image_image]
    refine (image_congr fun x hx => ?_).trans (image_id' S)
    obtain ⟨y, rfl⟩ := hS hx
    rw [hk]
  have h := hf₁.map (o' := o) (γ' := γ) (j := ι)
    (fun x => (hι.isLocalDiffeomorphAt x (mem_univ x)).contMDiffAt) (injOn_univ.1 hι.injOn)
    (fun x => (o₁.preservesAt_iff_other o ι x).2 (hι.preservesOrientationAt x (mem_univ x)))
    (fun x => hr ▸ mem_range_self x) fun x => Iff.rfl
  have e : G₁.map o γ ι
    (fun x => (hι.isLocalDiffeomorphAt x (mem_univ x)).contMDiffAt) (injOn_univ.1 hι.injOn)
    (fun x => (o₁.preservesAt_iff_other o ι x).2 (hι.preservesOrientationAt x (mem_univ x)))
    (fun x => hr ▸ mem_range_self x) (fun x => Iff.rfl) = G := by
    obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hG⟩ := G
    simp only [union_subset_iff, iUnion_subset_iff] at hsub
    simp only [Clasper.GraphClasper.map, G₁, hback (hsub.1.1.1 _), hback (hsub.1.1.2 _),
      hback (hsub.1.2 _), hback (hsub.2 _)]
  exact e ▸ h

variable {o : Manifold.Orientation J M} {γ : Set M}

omit [T2Space M] in
/-- The part of a set that a map from the interior reaches. -/
theorem inter_region_eq {X : Type*} {ι : X → M} (P : Canon.GraphClasper o.toOther)
    (hr : range ι = J.interior M) : ι '' (ι ⁻¹' γ) ∩ P.region = γ ∩ P.region := by
  rw [image_preimage_eq_inter_range, inter_assoc, hr,
    inter_eq_right.2 (show P.region ⊆ J.interior M from
      fun x hx => P.isInteriorPoint_of_mem_region hx)]

/-- **An admissible graph clasper in a 3-manifold** with or without boundary has an admissible
clasper in hairpin charts with the same A-degree and with a taming map that agrees on the given set
with a map that realises surgery on it. -/
theorem exists_boxClasper_of_isAdmissible (G : Clasper.GraphClasper o γ) (hG : G.IsAdmissible)
    (hγ : IsClosed γ) :
    ∃ (P : Canon.GraphClasper o.toOther) (f ψ : M → M), P.IsAdmissible ∧ P.aDegree = G.aDegree ∧
      P.IsFor γ ∧ G.IsSurgeryMap f ∧ P.IsTamingMap ψ ∧ ∀ x ∈ γ, f x = ψ x := by
  obtain ⟨X, _, _, _, _, o₁, ι, k, he, hr, hk, hι, hk'⟩ := exists_interior_push o
  obtain ⟨G₁, hG₁, hd₁, hmap⟩ := exists_graphClasper_map_eq G hr hk hι hk'
  obtain ⟨P₁, f₁, ψ₁, hA₁, hP₁, hfor, hf₁, hψ₁, hfψ⟩ :=
    exists_isTamingMap_isSurgeryMap G₁ (hG₁ hG) (hγ.preimage he.continuous)
  obtain ⟨ψ, hψ, hψι, hout⟩ := hψ₁.exists_transport hι (subset_univ _)
  refine ⟨P₁.transport hι (subset_univ _), _, ψ, hA₁, hP₁.trans hd₁,
    ((P₁.isFor_transport hι (subset_univ _) (subset_univ _)).1 hfor).congr
      (inter_region_eq _ hr), hmap f₁ hf₁, hψ, fun x hx => ?_⟩
  by_cases hxr : x ∈ range ι
  · obtain ⟨y, rfl⟩ := hxr
    rw [he.injective.extend_apply, comp_apply, hfψ y hx, hψι y (mem_univ y)]
  · rw [extend_apply' _ _ _ hxr, hout x fun ⟨y, _, hy⟩ => hxr ⟨y, hy⟩]
    rfl

/-- **An admissible clasper in hairpin charts in a 3-manifold** with or without boundary has an
admissible graph clasper with the same A-degree and with a map that realises surgery on it and
differs from each taming map by an isotopy on the given set. -/
theorem exists_graphClasper_of_isAdmissible {P : Canon.GraphClasper o.toOther}
    (hA : P.IsAdmissible) (hP : P.IsFor γ) (hγ : IsClosed γ) {n : ℕ} {c : Fin n → ℝ → M}
    {D : Fin n → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (c i) (D i)) (hcov : γ ∩ J.interior M ⊆ ⋃ i, c i '' D i) :
    ∃ (G : Clasper.GraphClasper o γ) (f : M → M), G.IsAdmissible ∧ G.aDegree = P.aDegree ∧
      G.IsSurgeryMap f ∧ ∀ ψ, P.IsTamingMap ψ →
        ∃ B : Clasper.SupportedIsotopy J M, ∀ x ∈ γ, B.toFun 1 (ψ x) = f x := by
  obtain ⟨X, _, _, _, _, o₁, ι, k, he, hr, hk, hι, hk'⟩ := exists_interior_push o
  have hreg : P.region ⊆ range ι := hr ▸ fun x hx => P.isInteriorPoint_of_mem_region hx
  have hpre : k '' (γ ∩ range ι) = ι ⁻¹' γ := by
    ext x
    constructor
    · rintro ⟨_, ⟨hy, ⟨y, rfl⟩⟩, rfl⟩
      rwa [hk]
    · exact fun hx => ⟨ι x, ⟨hx, x, rfl⟩, hk x⟩
  have hfor : (P.transport hk' hreg).IsFor (ι ⁻¹' γ) :=
    hpre ▸ (P.isFor_transport hk' hreg inter_subset_right).1
      (hP.congr (by rw [inter_assoc, inter_eq_right.2 hreg]))
  obtain ⟨G₁, f₁, hG₁, hd₁, hf₁, hB₁⟩ := exists_isSurgeryMap_isotopy
    (P := P.transport hk' hreg) hA hfor (hγ.preimage he.continuous) (c := fun i => k ∘ c i)
    (D := fun i => D i ∩ c i ⁻¹' range ι)
    (fun i => (hc i).continuousOn.isOpen_inter_preimage (hD i) he.isOpen_range)
    (fun i => ContMDiffOn.comp (t := range ι)
      (fun x hx => (hk'.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt)
      ((hc i).mono inter_subset_left) fun t ht => ht.2) (by
      intro x hx
      obtain ⟨i, t, ht, htx⟩ := mem_iUnion.1 (hcov ⟨hx, hr ▸ mem_range_self x⟩)
      exact mem_iUnion.2 ⟨i, t, ⟨ht, by rw [mem_preimage, htx]; exact mem_range_self x⟩, by
        rw [comp_apply, htx, hk]⟩)
  have hιs : ContMDiff (𝓡 3) J ∞ ι := fun x =>
    (hι.isLocalDiffeomorphAt x (mem_univ x)).contMDiffAt
  obtain ⟨G, hf, hG, hd, -, -⟩ := Clasper.GraphClasper.exists_isSurgeryMap_image (o' := o) (γ' := γ)
    (k := k) hf₁ hιs he.isEmbedding
    (fun x _ => (o₁.preservesAt_iff_other o ι x).2 (hι.preservesOrientationAt x (mem_univ x)))
    (fun x _ => hr ▸ mem_range_self x)
    (fun x _ => ⟨(hk'.isLocalDiffeomorphAt _ (mem_range_self x)).contMDiffAt, hk x, by
      filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)]
      rintro _ ⟨y, rfl⟩
      rw [hk]⟩) fun x _ => Iff.rfl
  refine ⟨G, _, hG hG₁, hd.trans hd₁, hf, fun ψ hψ => ?_⟩
  obtain ⟨ψ₁, hψ₁, hψk, -⟩ := hψ.exists_transport hk' hreg
  obtain ⟨B₁, hB₁⟩ := hB₁ ψ₁ hψ₁
  obtain ⟨B, hBs, hB, -⟩ := B₁.exists_push (I := J) (j := ι) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) hιs.contMDiffOn hι.injOn
    (fun x _ => ((hι.isLocalDiffeomorphAt x (mem_univ x)).mfderivToContinuousLinearEquiv
      (by simp)).bijective) (subset_univ _)
  obtain ⟨τ, σ, hτ, g, hout⟩ := hψ
  have hfix : ∀ x ∉ range ι, ψ x = x := fun x hx => hout x fun h => hx (hreg h)
  -- interior points keep interior values
  have hψι : ∀ x, ι x ∈ γ → ι (ψ₁ x) = ψ (ι x) := fun x hx => by
    have h := hψk (ι x) (mem_range_self x)
    rw [hk] at h
    by_cases hxr : ψ (ι x) ∈ range ι
    · obtain ⟨y, hy⟩ := hxr
      rw [h, ← hy, hk]
    · refine absurd ⟨x, g.injOn (fun hm => ?_) (fun hm => ?_) (hfix _ hxr).symm⟩ hxr
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        rw [(hτ.2 i).2.1] at hi
        exact Canon.GraphClasper.notMem_halfEdgeImage_hairpin hP i hi hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact hxr (hreg (interior_subset ((hτ.2 i).1 (Canon.coreCircle_subset_range _ hi))))
  refine ⟨B, fun x hx => ?_⟩
  by_cases hxr : x ∈ range ι
  · obtain ⟨y, rfl⟩ := hxr
    rw [he.injective.extend_apply, comp_apply, ← hB₁ y hx, ← hψι y hx, hB 1 _ (mem_univ _)]
  · rw [extend_apply' _ _ _ hxr, hfix x hxr, B.fixed 1 x fun h => ?_]
    · rfl
    · rw [hBs] at h
      exact hxr (image_subset_range _ _ h)

/-- Admissible claspers in hairpin charts are tame. -/
theorem exists_isTamingMap {P : Canon.GraphClasper o.toOther}
    (hA : P.IsAdmissible) : ∃ ψ, P.IsTamingMap ψ := by
  obtain ⟨X, _, _, _, _, o₁, ι, k, he, hr, hk, hι, hk'⟩ := exists_interior_push o
  have hreg : P.region ⊆ range ι := hr ▸ fun x hx => P.isInteriorPoint_of_mem_region hx
  obtain ⟨φ, hφ⟩ := exists_isTamingMap_of_isAdmissible (G := P.transport hk' hreg) hA
  obtain ⟨ψ, ⟨τ, σ, hτ, g, hout⟩, -, -⟩ := hφ.exists_transport hι (subset_univ _)
  have hback : ∀ {S : Set M}, S ⊆ P.region → ι '' (k '' S) = S := fun {S} hS => by
    rw [image_image]
    refine (image_congr fun x hx => ?_).trans (image_id' S)
    obtain ⟨y, rfl⟩ := hreg (hS hx)
    rw [hk]
  have hh : ∀ (i : Fin P.numEdges × Bool) {S},
      S ⊆ Canon.Clasper.hairpin ∪ Canon.Clasper.framingPlane →
      ((P.transport hk' hreg).transport hι (subset_univ _)).halfEdgeImage i S =
        P.halfEdgeImage i S := fun i S hS =>
    ((P.transport hk' hreg).transport_halfEdgeImage hι (subset_univ _) hS i).trans
      ((congrArg (ι '' ·) (P.transport_halfEdgeImage hk' hreg hS i)).trans
        (hback (Canon.GraphClasper.halfEdgeImage_subset hS i)))
  have hr' : ((P.transport hk' hreg).transport hι (subset_univ _)).region = P.region := by
    rw [Canon.GraphClasper.transport_region, Canon.GraphClasper.transport_region, hback subset_rfl]
  refine ⟨ψ, τ, σ, ⟨hτ.1, fun i => ⟨?_, ?_, ?_⟩⟩, g, fun x hx => hout x (hr' ▸ hx)⟩
  · exact hr' ▸ (hτ.2 i).1
  · exact (hτ.2 i).2.1.trans (hh i subset_union_left)
  · exact fun z t ht => hh i subset_union_right ▸ (hτ.2 i).2.2 z t ht

end Published3.Links.ClasperSurgery
