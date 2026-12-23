/-
Every cube of links in the 3-sphere has an orbifold of all its changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RingGround
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.SliceOfBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.ChartEquation
import Canon.Lemmas.FurtherProofs.SingularCube.CubeEquations
import Canon.Lemmas.FurtherProofs.SingularCube.Realization

/-!
# The orbifold of all changes of a cube exists

## Main results

* `FurtherProofs.SingularCube.SaddleCube.exists_realization_of_frames`: over a given ground, with
  given metrics.
* `FurtherProofs.SingularCube.SaddleCube.exists_realization_of_ground`: over a given ground.
* `FurtherProofs.SingularCube.SaddleCube.exists_realization`: with the bundles of model
  connections.
-/

open Metric Set Manifold SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {N : ℕ}

/-- **The orbifold of all changes with given metrics** of the links and of the surface. -/
theorem SaddleCube.exists_realization_of_frames (X : SaddleCube N) {m : ℕ} {Q : SaddleEquations}
    (Z : CubeEquations Q (fun v => (X.link v).link.carrier) X.ball)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hG : G.base = sphereFrame)
    (hGX : ∀ v, (X.link v).arc '' Icc 0 1 ⊆ interior G.core)
    (hGB : ∀ i, Disjoint (closure G.region) (X.ball i '' closedBall 0 2))
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : X.IsRing G τ)
    (hZ : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (Z.equation v) (G.link.equation k) y)
    (hGF : G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
      (.ofSet (G.point ⁻¹' (G.region \ G.core))
        ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)))
    {S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold (Z.surface X.isSaddleCube m)) 4} (hR : R.IsPositiveOver G.base.cylinder)
    (hGR : G.frame.cylinder.IsIdentification R (G.still _))
    (hS : ∀ v, (S v).IsPositiveOver G.base ∧ G.frame.IsIdentification (S v) (G.part _))
    (hSR : ∀ v : Fin N → Fin (m + 1), ∀ p ∈ stillRegion X.ball v,
      (S (pictures v)).cylinder.AgreesAt R (ConeManifold.cylinderChange _ _) p)
    (hK : ∀ {v : Fin N → Fin 3} {S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
      {F : QuaternionBundle S}, G.IsLink F →
        ∃ (K : FloerSlice) (q : K.Space ≃ₜ ConeManifold (Z.cone v)),
          K.bundle.toMetricBundle.IsIdentification F.toMetricBundle q.toOpenPartialHomeomorph) :
    ∃ R' : X.Realization m, R'.ground = G ∧ R'.saddles = Q ∧ HEq R'.equations Z ∧
      (∃ R₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (ConeManifold (Z.surface X.isSaddleCube m)) 4,
          R₁.IsIdentification R (.refl _) ∧ HEq R'.frame R₁) ∧
      ∀ v, ∃ (S₁ : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3) (F : QuaternionBundle S₁)
        (q : (R'.slice v).Space ≃ₜ ConeManifold (Z.cone v)), S₁.IsIdentification (S v) (.refl _) ∧
          G.IsLink F ∧ (R'.slice v).bundle.toMetricBundle.IsIdentification F.toMetricBundle
            q.toOpenPartialHomeomorph ∧ ∀ x, R'.homeo v x = q x := by
  have hX := X.isSaddleCube
  -- the bundles
  choose S₁ F hSS hF hGF' hSF using fun v => G.exists_isLink_isIdentification (hS v).1 (hS v).2 hGF
  obtain ⟨R₁, B, hRR, hB, hGB', hRB⟩ := G.exists_isTotal_isIdentification hR hGR hGF
  -- the slices
  choose K q hKq using fun v => hK (hF v)
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := hX.exists_graphs (m := m)
  refine ⟨{
    ground := G
    base_ground := hG
    image_arc_subset := hGX
    disjoint_region := hGB
    exists_isRing := ⟨τ, hτ⟩
    saddles := Q
    equations := Z
    frame := R₁
    bundle := B
    isTotal := hB
    slice := K
    homeo := q
    isLocalDiffeomorphAt v x := by
      obtain ⟨e, he⟩ := (hKq v).toIsIdentification x trivial
      exact ⟨_, e, he.toIsLift, .rfl⟩
    subset_agreeSet v y hy := by
      obtain ⟨k, hk⟩ := G.link.exists_mem_source y
      exact ⟨k, (), hk, trivial, hZ v k y ⟨hk, hy⟩⟩
    isSlice v := (hF v).isSlice (hKq v)
    isStill v := by
      have h1 := (hKq (pictures v)).cylinder.trans (G.isIdentification_cylinder (hGF' _) (hSF _)
        hGB' hRB (isOpen_stillRegion hX v) fun p hp => hSR v p hp)
      exact h1.of_eqOnSource ⟨ext fun p => ⟨fun hp => ⟨⟨trivial, trivial⟩, hp⟩, And.right⟩,
        fun _ _ => rfl⟩
    graph := f
    mem_stillRegion := hf1
    eventually_graph_eq_outerLevel := hf2
    eventually_graph_eq_innerLevel := hf3
    graph_mem := hf4
    graph_add_two_le := hf5 }, rfl, rfl, .rfl, ⟨R₁, hRR, .rfl⟩,
      fun v => ⟨_, F v, q v, hSS v, hF v, hKq v, fun _ => rfl⟩⟩

/-- **The orbifold of all changes over a given ground**, if there are data of instanton homology for
all links on the ground. -/
theorem SaddleCube.exists_realization_of_ground (X : SaddleCube N) (m : ℕ) {Q : SaddleEquations}
    (Z : CubeEquations Q (fun v => (X.link v).link.carrier) X.ball)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hG : G.base = sphereFrame)
    (hGX : ∀ v, (X.link v).arc '' Icc 0 1 ⊆ interior G.core)
    (hGB : ∀ i, Disjoint (closure G.region) (X.ball i '' closedBall 0 2))
    {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : X.IsRing G τ)
    (hZ : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (Z.equation v) (G.link.equation k) y)
    (hGF : G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
      (.ofSet (G.point ⁻¹' (G.region \ G.core))
        ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)))
    (hK : ∀ {v : Fin N → Fin 3} {S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
      {F : QuaternionBundle S}, G.IsLink F →
        ∃ (K : FloerSlice) (q : K.Space ≃ₜ ConeManifold (Z.cone v)),
          K.bundle.toMetricBundle.IsIdentification F.toMetricBundle q.toOpenPartialHomeomorph) :
    ∃ R : X.Realization m, R.ground = G ∧ R.saddles = Q ∧ HEq R.equations Z ∧
      ∀ v, ∃ (S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3) (F : QuaternionBundle S)
        (q : (R.slice v).Space ≃ₜ ConeManifold (Z.cone v)), G.IsLink F ∧
          (R.slice v).bundle.toMetricBundle.IsIdentification F.toMetricBundle
            q.toOpenPartialHomeomorph := by
  obtain ⟨S, R₀, hR₀, hGR, hS, hSR⟩ := exists_metricFrame G X.isSaddleCube Z m hGB hZ
  obtain ⟨R, h1, h2, h3, -, h4⟩ :=
    X.exists_realization_of_frames Z hG hGX hGB hτ hZ hGF hR₀ hGR hS hSR hK
  refine ⟨R, h1, h2, h3, fun v => ?_⟩
  obtain ⟨S₁, F, q, -, hF, hq, -⟩ := h4 v
  exact ⟨S₁, F, q, hF, hq⟩

/-- **The orbifold of all changes of a cube**, with the bundles of model connections of its links.
Also the bundles of other links with the same arc which stand on its ground are those of model
connections. -/
theorem SaddleCube.exists_realization (X : SaddleCube N) (m : ℕ) (Q : SaddleEquations)
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hOX : ∀ v, (X.link v).arc '' Icc 0 1 ⊆ O) :
    ∃ R : X.Realization m, R.saddles = Q ∧ R.ground.core ⊆ O ∧
      (∀ v, (R.slice v).bundle.IsModelled (X.link v)) ∧
      (∃ f, ∀ v, R.ground.IsMarkedBy ((X.link v).arc '' Icc 0 1) f) ∧
      ∀ {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
        (hRU : R.ground.core ⊆ U)
        {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T},
        (R.ground.restrict hU hRU).IsLink F →
        ∀ {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form},
        IsSingularModel Γ A → C.zeros = Γ.link.carrier →
        (∀ v, Γ.arc '' Icc 0 1 = (X.link v).arc '' Icc 0 1) → F.IsModelledBy Γ A := by
  have hX := X.isSaddleCube
  obtain ⟨Ψ, τ, hτ, hτB⟩ := X.exists_isRingTube
  obtain ⟨C, hC, hCτ⟩ := hτ.exists_coneStructure
  have hB : IsOpen (⋃ i, X.ball i '' closedBall 0 2)ᶜ := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image
      (hX.isLocalDiffeomorph i).contMDiff.continuous).isClosed).isOpen_compl
  have hτO : (X.link 0).arc '' Icc 0 1 ∪ τ '' {x | ‖x.2‖ ≤ 1} ⊆
      (⋃ i, X.ball i '' closedBall 0 2)ᶜ := by
    refine union_subset (fun y hy h => ?_) fun y hy h => ?_ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact disjoint_left.1 (X.disjoint_arc 0 i) hy hi
    · exact disjoint_left.1 (hτB i) (image_subset_range _ _ hy) hi
  obtain ⟨G, j, h1, rfl, h2, h3, h4, h5, h6, h7, ⟨f, hf⟩, h8, h9, h10⟩ :=
    exists_ground_ring hτ hC hCτ hO (hOX 0) hB hτO
  have hGB (i) : Disjoint (closure G.region) (X.ball i '' closedBall 0 2) :=
    disjoint_left.2 fun y hy hi => h5 hy (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨Z, hZ⟩ := hX.exists_cubeEquations Q (v₀ := 0) (hC ▸ G.link.isEquationSystem)
    isClosed_closure hGB fun y hy => mem_iUnion.2 (G.link.exists_mem_source y)
  have key {v : Fin N → Fin 3} {S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
      {F : QuaternionBundle S} (hF : G.IsLink F) : F.IsModelled (X.link v) := by
    obtain ⟨A, hA⟩ := X.exists_isSingularModel v
    exact (h7 isOpen_univ (subset_univ _) (hF.restrict isOpen_univ (subset_univ _)) hA rfl
      (X.image_arc v 0)).isModelled hA
  obtain ⟨R, rfl, hR, -, hRF⟩ := X.exists_realization_of_ground m Z h1
    (fun v => X.image_arc v 0 ▸ h2) hGB (X.isRing_of_isRingTube hτ hτB h4 h8 h9 h10) hZ h6
    fun {v S F} hF => by
      obtain ⟨ζ, T', F', j, U, hF', hs, ht, hj, hU, hFU⟩ := key hF
      exact FloerSlice.exists_isIdentification hF' hs ht hj hU hFU
  refine ⟨R, hR, h3, fun v => ?_, ⟨f, fun v => X.image_arc v 0 ▸ hf⟩,
    fun hU hRU _ _ _ hF _ _ _ hA hC ha => h7 hU hRU hF hA hC (ha 0)⟩
  obtain ⟨S, F, q, hF, hq⟩ := hRF v
  obtain ⟨ζ, T', F', j, U, hF', hs, ht, hj, hU, hFU⟩ := key hF
  exact ⟨ζ, T', F', q.toOpenPartialHomeomorph.trans j, fun x => U (q x), hF', by simp [hs],
    by simp [ht], hq.toIsIdentification.isPositive.trans hj, fun x => hU _, hq.isCovered.trans hFU⟩

end FurtherProofs.SingularCube
