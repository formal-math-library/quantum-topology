/-
Y-graphs given by embedded handlebodies are the official Y-links, with the same surgery links.
-/
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Links2.Proofs.Clasper.YGraphTubes

/-!
# Families of disjoint Y-graphs and their surgery links

In `Canon.IsYGraphFamily` a Y-graph is an embedded handlebody, in which the six curves of the
surgery link are given.  Officially a Y-graph is a clasper with one node and three leaves, and its
surgery link is the image of a standard one.  The two give the same framed links.

## Main definitions and results

* `Published2.Links.Clasper.IsSameFramedLink`: the solid tori of the two kinds agree.
* `Published2.Links.Clasper.exists_isSurgeryLink`: the surgery link of embedded handlebodies is an
  official one.
* `Published2.Links.Clasper.exists_isYGraphSurgeryLink`: conversely.
* `Published2.Links.Clasper.isYGraphFamily_iff`, `Published2.Links.Clasper.isYLink_iff`: the two
  notions of a family of disjoint Y-graphs.
-/

open Set Function Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Clasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {ι : Type*}

/-- The closed solid tori `κ i x`, one for each end `x` of an edge of the clasper `G i`, are those
of the tubes `τ (i, c)`, in some order and some of them run backwards. -/
def IsSameFramedLink (G : ι → GraphClasper o γ) (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M)
    (τ : ι × Bool × Fin 3 → Circle × ℂ → M) : Prop :=
  ∀ i, ∃ (σ : Bool × Fin 3 ≃ Fin (G i).numEdges × Bool) (s : Bool × Fin 3 → Bool),
    ∀ c t (w : ℂ), ‖w‖ ≤ 1 →
      κ i (σ c) (t, w) = Canon.solidTorusCover (τ (i, c)) (Clasper.turn (s c) (t, w))

/-- A Y-graph is one for every set off its neighbourhood. -/
private theorem exists_isYGraph_of_disjoint {G : GraphClasper o (∅ : Set M)} (hG : G.IsYGraph)
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ)
    (hU : Disjoint U γ) :
    ∃ (G' : GraphClasper o γ) (σ : Fin G'.numEdges × Bool ≃ Fin G.numEdges × Bool),
      G'.IsYGraph ∧ G'.IsSurgeryTube U fun x => κ (σ x) := by
  obtain ⟨ends, twist, χ, ⟨h1, h2, h3, h4, h5, h6, h7, -⟩, rfl, hκ⟩ := hκ
  have hγ : ∀ c, ∀ p ∈ chartDomain c, χ c p ∉ γ := fun c p hp =>
    disjoint_left.1 hU (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩)
  have hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ :=
    ⟨h1, h2, h3, h4, h5, h6, h7, fun l p hp => hγ (Sum.inl l) p hp,
      fun v p hp => hγ (Sum.inr (Sum.inr v)) p hp, fun d => ⟨∅, by simp, fun p hp => by
        simpa using hγ (Sum.inr (Sum.inl d)) p hp⟩⟩
  exact ⟨⟨_, _, _, _, _, _, _, _, ⟨_, _, _, hA⟩⟩, Equiv.refl _, hG, ends, twist, χ, hA, rfl, hκ⟩

/-- The surgery link of disjoint embedded handlebodies is the official surgery link of a Y-link in
them, for every set off the handlebodies. -/
theorem exists_isSurgeryLink [Finite ι] {e : ι → EuclideanSpace ℝ (Fin 3) → M}
    {τ : ι × Bool × Fin 3 → Circle × ℂ → M} (h : Canon.IsYGraphSurgeryLink o.toOther e τ)
    (hγ : ∀ i, Disjoint (e i '' Canon.yGraphDomain) γ) :
    ∃ (G : ι → GraphClasper o γ) (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M),
      YGraph.IsSurgeryLink G κ ∧ IsSameFramedLink G κ τ ∧
        ∀ i, (G i).carrier ⊆ e i '' Canon.yGraphDomain := by
  obtain ⟨he, θ, hθ, hτ⟩ := h
  obtain ⟨-, K, s, hK, hKθ⟩ := isStandardYGraphTubes_iff.1 hθ
  have hKD : ∀ y ∈ flatYDomain, K y ∈ Canon.yGraphDomain := fun y hy =>
    (hK.mem_yGraphDomain_iff y).2 (flatYDomain_subset_flatYPunctured hy)
  have hei : ∀ i, InjOn (e i) Canon.yGraphDomain := fun i p hp q hq h =>
    congrArg Subtype.val ((he.yGraph i).isOpenEmbedding.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
  have heo : ∀ i, ∀ p ∈ Canon.yGraphDomain,
      (Manifold.Orientation.euclidean 3).PreservesAt o (e i) p := fun i p hp => by
    refine ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o (e i) p).2 ?_
    show Canon.PreservesOrientation _ ((Manifold.Orientation.euclidean 3).toOther.orient p) _
    rw [Manifold.Orientation.toOther_euclidean]
    exact (he.yGraph i).orientation p hp
  choose G₀ σ₀ hG₀ hκ₀ using fun i => exists_isYGraph_isSurgeryTube (o := o) (J := e i ∘ K)
    ((hei i).comp K.injective.injOn hKD)
    (fun y hy => (((he.yGraph i).isLocalDiffeomorphAt _ (hKD y hy)).contMDiffAt.comp (f := K) y
      K.contMDiff.contMDiffAt).contMDiffWithinAt)
    fun y hy => Manifold.Orientation.PreservesAt.comp (g := e i) (f := K) (heo i _ (hKD y hy))
      (hK.preservesAt y) (((he.yGraph i).isLocalDiffeomorphAt _ (hKD y hy)).mdifferentiableAt
        (by simp)) (K.mdifferentiable (by simp) y)
  have hsub : ∀ i, (e i ∘ K) '' flatYDomain ⊆ e i '' Canon.yGraphDomain := fun i =>
    image_subset_iff.2 fun y hy => mem_image_of_mem _ (hKD y hy)
  choose G σ hG hκ using fun i =>
    exists_isYGraph_of_disjoint (γ := γ) (hG₀ i) (hκ₀ i) ((hγ i).mono_left (hsub i))
  have hcar : ∀ i, (G i).carrier ⊆ e i '' Canon.yGraphDomain := fun i =>
    (hκ i).carrier_subset_tube.trans (hsub i)
  refine ⟨G, _, ⟨⟨inferInstance, hG, fun i j hij => (he.disjoint hij).mono (hcar i) (hcar j)⟩, _,
    hκ, fun i j hij => (he.disjoint hij).mono (hsub i) (hsub j)⟩,
    fun i => ⟨((σ i).trans (σ₀ i)).symm, s, fun c t w hw => ?_⟩, hcar⟩
  show e i (K (flatYTube (((σ i).trans (σ₀ i)) (((σ i).trans (σ₀ i)).symm c)) (t, w))) = _
  rw [Equiv.apply_symm_apply, flatYTube_eq_standardTube c t hw, hKθ c t w hw, hτ]
  rfl

/-- The official surgery link of a Y-link is the surgery link of disjoint embedded handlebodies. -/
theorem exists_isYGraphSurgeryLink [T2Space M] {G : ι → GraphClasper o γ}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M} (h : YGraph.IsSurgeryLink G κ) :
    ∃ (e : ι → EuclideanSpace ℝ (Fin 3) → M) (τ : ι × Bool × Fin 3 → Circle × ℂ → M),
      Canon.IsYGraphSurgeryLink o.toOther e τ ∧ IsSameFramedLink G κ τ := by
  obtain ⟨⟨-, hG, -⟩, U, hκ, hU⟩ := h
  choose F σ s hFinj hF hFo hFU hFκ using fun i => (hκ i).exists_flatYModel (hG i)
  obtain ⟨K, hK, hc⟩ := exists_isYGraphModel
  obtain ⟨S, hSi, hS, hSo, hSD, hSid⟩ := exists_flatYSqueeze
  have hKD : ∀ p ∈ Canon.yGraphDomain, K.symm p ∈ flatYPunctured := fun p hp => by
    rwa [← hK.mem_yGraphDomain_iff, K.apply_symm_apply]
  have hKo : (Manifold.Orientation.euclidean 3).Preserves stdOr K.symm :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hK.preservesAt).symm_diffeomorph
  let J : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := S ∘ K.symm
  have hJinj : InjOn J Canon.yGraphDomain := fun p hp q hq h =>
    K.symm.injective (hSi (hKD p hp) (hKD q hq) h)
  have hJ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ J Canon.yGraphDomain :=
    hS.comp K.symm.contMDiff.contMDiffOn hKD
  have hJD : MapsTo J Canon.yGraphDomain flatYDomain := fun p hp => hSD (hKD p hp)
  have hJo : ∀ p ∈ Canon.yGraphDomain, (Manifold.Orientation.euclidean 3).PreservesAt stdOr J p :=
    fun p hp => Manifold.Orientation.PreservesAt.comp (g := S) (f := K.symm) (hSo _ (hKD p hp))
      (hKo p) ((hS.contMDiffAt (isOpen_flatYPunctured.mem_nhds (hKD p hp))).mdifferentiableAt
        (by simp)) (K.symm.mdifferentiable (by simp) p)
  have hθ := hK.isStandardYGraphTubes hc
  have he : Canon.IsYGraphFamily o.toOther fun i => F i ∘ J := by
    refine ⟨fun i => isYGraph_of_preservesAt ((hFinj i).comp hJinj hJD)
      ((hF i).comp hJ hJD) fun p hp => ?_, fun i j hij => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (hFo i _ (hJD hp)) (hJo p hp)
        (((hF i).contMDiffAt (isOpen_flatYDomain.mem_nhds (hJD hp))).mdifferentiableAt (by simp))
        ((hJ.contMDiffAt (Canon.isOpen_yGraphDomain.mem_nhds hp)).mdifferentiableAt (by simp))
    · refine (hU hij).mono ?_ ?_ <;>
        · rw [← hFU, image_comp]
          exact image_mono hJD.image_subset
  refine ⟨_, fun x => (F x.1 ∘ J) ∘ K ∘ tubeCircleForm flatYTube x.2, ⟨he, _, hθ, fun _ _ => rfl⟩,
    fun i => ⟨σ i, s i, fun c t w hw => ?_⟩⟩
  rw [hFκ i c t w hw]
  generalize Clasper.turn (s i c) (t, w) = q
  show _ = F i (S (K.symm (K (flatYTube c _))))
  rw [K.symm_apply_apply, hSid (flatYTube_mem_flatYTubeRegion _ _)]
  exact congrArg (F i) (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _).symm

/-- A Y-link has a surgery link. -/
theorem exists_isSurgeryLink_of_isYLink [T2Space M] {G : ι → GraphClasper o γ}
    (hG : YGraph.IsYLink G) :
    ∃ κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M, YGraph.IsSurgeryLink G κ := by
  have := hG.1
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun i => 𝓝ˢ (G i).carrier) fun i j hij => (SeparatedNhds.of_isCompact_isCompact
      (G i).isCompact_carrier (G j).isCompact_carrier (hG.2.2 hij)).disjoint_nhdsSet
  choose O hO hsub hOV using fun i => mem_nhdsSet_iff_exists.1 (hV i)
  choose U₀ κ₀ hκ₀ _ using fun i => (G i).exists_isSurgeryTube_tube
  choose U κ hκ hU using fun i => (hκ₀ i).exists_isSurgeryTube_subset (hO i) (hsub i)
  exact ⟨κ, hG, U, hκ, fun i j hij => (hVd hij).mono
    ((hU i).trans (inter_subset_left.trans (hOV i)))
    ((hU j).trans (inter_subset_left.trans (hOV j)))⟩

/-- The Y-graphs `G i` and the embedded handlebodies `e i` have a surgery link in common. -/
def IsSameYGraphs (G : ι → GraphClasper o γ) (e : ι → EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ∃ κ τ, YGraph.IsSurgeryLink G κ ∧ Canon.IsYGraphSurgeryLink o.toOther e τ ∧
    IsSameFramedLink G κ τ

/-- **Disjoint embedded handlebodies are Y-links**: finitely many maps are disjoint embedded
handlebodies exactly when they have a surgery link in common with a Y-link. -/
theorem isYGraphFamily_iff [Finite ι] {e : ι → EuclideanSpace ℝ (Fin 3) → M} :
    Canon.IsYGraphFamily o.toOther e ↔
      ∃ G : ι → GraphClasper o (∅ : Set M), IsSameYGraphs G e := by
  refine ⟨fun he => ?_, fun ⟨_, _, _, _, h, _⟩ => h.1⟩
  obtain ⟨K, hK, hc⟩ := exists_isYGraphModel
  have h : Canon.IsYGraphSurgeryLink o.toOther e fun x =>
      e x.1 ∘ K ∘ tubeCircleForm flatYTube x.2 :=
    ⟨he, _, hK.isStandardYGraphTubes hc, fun _ _ => rfl⟩
  obtain ⟨G, κ, hκ, hs, -⟩ := exists_isSurgeryLink (γ := ∅) h fun _ => disjoint_bot_right
  exact ⟨G, κ, _, hκ, h, hs⟩

/-- **Y-links are disjoint embedded handlebodies**: graph claspers form a Y-link exactly when they
have a surgery link in common with disjoint embedded handlebodies. -/
theorem isYLink_iff [T2Space M] {G : ι → GraphClasper o γ} :
    YGraph.IsYLink G ↔ ∃ e, IsSameYGraphs G e := by
  refine ⟨fun hG => ?_, fun ⟨_, _, _, h, _⟩ => h.1⟩
  obtain ⟨κ, hκ⟩ := exists_isSurgeryLink_of_isYLink hG
  obtain ⟨e, τ, hτ, hs⟩ := exists_isYGraphSurgeryLink hκ
  exact ⟨e, κ, τ, hκ, hτ, hs⟩

end Published2.Links.Clasper

end
