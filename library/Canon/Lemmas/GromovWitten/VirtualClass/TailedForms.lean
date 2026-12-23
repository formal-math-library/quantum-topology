/-
Regular differentials on a stable curve with spheres attached.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverMaps
import Canon.Lemmas.GromovWitten.Functions.PairingLimits
import Canon.Lemmas.GromovWitten.Hodge.Dimension
import Canon.Lemmas.GromovWitten.Hodge.Restriction
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.TailRemoval

/-!
# Differentials on curves with attached spheres

A regular differential on a stable curve with spheres attached vanishes on the spheres, since it has
no residue at their only node.  So these differentials are those of the stable curve.

## Main definitions

* `StableMappingClass.Moduli.NodalCurve.IsTailed.forms`: the restriction to the stable curve.

## Main results

* `StableMappingClass.Moduli.NodalCurve.IsTailed.bijective_forms`
* `StableMappingClass.Moduli.NodalCurve.IsTailed.residueAt_forms`
-/

open Filter Set Topology Function Module RiemannSurface GromovWitten TopologicalRecursion
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.NodalCurve

/-- The branches of the nodes. -/
theorem branches_node {n : ℕ} (B : NodalCurve n) : branches B.node = B.branchSet := by
  ext x
  simp only [branchSet, branch, mem_range, Prod.exists, Bool.exists_bool, Bool.false_eq_true,
    if_false, if_true]
  exact exists_or.symm

/-- A regular differential is holomorphic off the nodes. -/
private theorem analyticAt_chart {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [Finite κ] {node : κ → X × X} (θ : regularOneForms node) {x : X}
    (hx : x ∉ branches node) :
    AnalyticAt ℂ (θ.1 ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x) := by
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  refine (θ.2.1 _ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩).1.analyticAt
    (((chartAt ℂ x).isOpen_inter_preimage_symm hfin.isClosed.isOpen_compl).mem_nhds
      ⟨mem_chart_target ℂ x, ?_⟩)
  rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

namespace IsTailed

variable {g n : ℕ} {B : NodalCurve n} {C : StableNodalCurve g n} {c : C.carrier → B.carrier}
  {T : Set (Fin n)} {b : Fin n → B.carrier} (h : B.IsTailed C c T b) (θ : regularOneForms B.node)

include h

omit θ in
/-- There is one more node for every attached sphere. -/
theorem nodes_eq : B.nodes = C.nodes + T.ncard := by
  have hb {k} (hk : k ∈ T) (y) : c y ≠ b k := fun e => h.apply_notMem hk y
    (e ▸ ((h.special_eq k hk).superset (mem_insert _ _)).2)
  have hinj : InjOn (fun k => s(c (C.mark k), b k)) T := fun k _ l hl e => by
    rcases Sym2.mem_iff.1 ((Sym2.ext_iff.1 e _).1 (Sym2.mem_mk_left _ _)) with e | e
    · exact C.injective_mark (h.isOpenEmbedding.injective e)
    · exact absurd e (hb hl _)
  have hfin : C.nodePairs.Finite := finite_range _
  rw [← B.ncard_nodePairs_eq, h.nodePairs_eq, ncard_union_eq ?_ (hfin.image _),
    ncard_image_of_injective _ (Sym2.map.injective h.isOpenEmbedding.injective),
    ncard_nodePairs, hinj.ncard_image]
  · rw [disjoint_right]
    rintro _ ⟨k, hk, rfl⟩ ⟨z, -, hz⟩
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (hz ▸ Sym2.mem_mk_right _ _ : b k ∈ Sym2.map c z)
    exact hb hk y hy

/-- There is no residue where a sphere is attached. -/
private theorem hasSimpleResidue_zero {k : Fin n} (hk : k ∈ T) :
    HasSimpleResidue (θ : atlas ℂ B.carrier → ℂ → ℂ) (b k) 0 := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ B.carrier
  choose r hr using exists_hasSimpleResidue θ.2
  obtain ⟨p, hp⟩ := h.mem_branchSet hk
  have h1 := sum_residue_eq_zero (b := B.branch) B.injective_branch
    (S := connectedComponent (B.mark k)) ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    (θ := θ) (r := fun p => r (B.branch p)) (fun e z hz hb =>
      differentiableAt_of_mem_regularOneForms θ.2 e hz (by rwa [branches_node]))
    (fun e e' z hz _ => (θ.2.1 e e').2.2 z hz) fun p => hr _
  have h2 : Finset.univ.filter (fun p => B.branch p ∈ connectedComponent (B.mark k)) = {p} := by
    ext q
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    refine ⟨fun hq => B.injective_branch
      ((h.eq_of_mem_branchSet hk (mem_range_self q) hq).trans hp.symm), ?_⟩
    rintro rfl
    rw [hp]
    exact ((h.special_eq k hk).superset (mem_insert _ _)).2
  rw [h2, Finset.sum_singleton, hp] at h1
  exact h1 ▸ hr _

/-- **Differentials vanish on the attached spheres.** -/
theorem coefficient_eq_zero {k : Fin n} (hk : k ∈ T) {x : B.carrier}
    (hx : x ∈ connectedComponent (B.mark k)) (hxb : x ∉ B.branchSet) :
    coefficient (chartAt ℂ x) x (θ : atlas ℂ B.carrier → ℂ → ℂ) = 0 := by
  have := ChartedSpace.locallyConnectedSpace ℂ B.carrier
  let U : TopologicalSpace.Opens B.carrier :=
    ⟨connectedComponent (B.mark k), isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → B.carrier) :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero
  have he : IsOpenEmbedding (Subtype.val : U → B.carrier) := U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨η, hη⟩ := exists_isPullbackAt (nodeY := (Empty.elim : Empty → U × U)) hi he θ.2
    (fun y _ => by
      by_cases hy : y.1 ∈ branches B.node
      · rw [h.eq_of_mem_branchSet hk (B.branches_node ▸ hy) y.2]
        exact h.hasSimpleResidue_zero θ hk
      · exact hasSimpleResidue_of_notMem θ.2 hy) fun k => k.elim
  obtain ⟨ζ, rfl⟩ : η ∈ LinearMap.range (toRegularOneForms (Empty.elim : Empty → U × U)) := by
    rw [range_toRegularOneForms]
    exact Subsingleton.elim _ _
  have : Subsingleton (holomorphicOneForms U) :=
    finrank_zero_iff.1 ((finrank_holomorphicOneForms U).trans (h.genus_eq_zero k hk))
  have h1 := hη ⟨x, hx⟩ (by rintro (⟨k, -⟩ | ⟨k, -⟩) <;> exact k.elim) (by rwa [branches_node])
  rw [Subsingleton.elim ζ 0, map_zero] at h1
  exact (h1.coefficient_eq_coefficient hi he isPullbackAt_zero).trans (map_zero _)

/-- Near the marked point of an attached sphere the differentials vanish. -/
theorem eventually_eq_zero {k : Fin n} (hk : k ∈ T) :
    ∀ᶠ w in 𝓝 (chartAt ℂ (B.mark k) (B.mark k)),
      θ.1 ⟨chartAt ℂ (B.mark k), chart_mem_atlas ℂ (B.mark k)⟩ w = 0 := by
  have := ChartedSpace.locallyConnectedSpace ℂ B.carrier
  set e : atlas ℂ B.carrier := ⟨chartAt ℂ (B.mark k), chart_mem_atlas ℂ (B.mark k)⟩
  have hm := mem_chart_target ℂ (B.mark k)
  have hs : e.1.symm (e.1 (B.mark k)) = B.mark k := e.1.left_inv (mem_chart_source ℂ (B.mark k))
  have hU : connectedComponent (B.mark k) ∩ (range B.branch)ᶜ ∈ 𝓝 (B.mark k) :=
    inter_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      ((finite_range B.branch).isClosed.isOpen_compl.mem_nhds fun ⟨p, hp⟩ =>
        B.mark_ne_branch k p hp.symm)
  rw [← hs] at hU
  filter_upwards [e.1.open_target.mem_nhds hm, (e.1.continuousAt_symm hm).eventually_mem hU]
    with w h1 h2
  have h3 := e.1.map_target h1
  rw [← e.1.right_inv h1, ← coefficient_chart θ.2 e h3, coefficient_eq_mul_deriv
    (IsManifold.subset_maximalAtlas e.2) (IsManifold.chart_mem_maximalAtlas _) h3
      (mem_chart_source ℂ _), h.coefficient_eq_zero θ hk (hs ▸ h2.1) h2.2, zero_mul]

omit θ in
private theorem apply_mem_branchSet {y : C.carrier} (hy : y ∈ branches C.node) :
    c y ∈ B.branchSet := by
  obtain ⟨z, hz, hyz⟩ := mem_branchSet_iff.1 hy
  exact B.mem_branchSet_iff_exists_pair.2 ⟨_, h.map_mem hz, Sym2.mem_map.2 ⟨y, hyz, rfl⟩⟩

/-- A differential has opposite residues at the nodes of the stable curve, and no others. -/
private theorem exists_isPullbackAt : ∃ η : regularOneForms C.node, ∀ y, c y ∉ B.branchSet →
    IsPullbackAt c (η : atlas ℂ C.carrier → ℂ → ℂ) (θ : atlas ℂ B.carrier → ℂ → ℂ) y := by
  have hr {x y} (hxy : s(x, y) ∈ B.nodePairs) : ∃ r,
      HasSimpleResidue (θ : atlas ℂ B.carrier → ℂ → ℂ) x r ∧
        HasSimpleResidue (θ : atlas ℂ B.carrier → ℂ → ℂ) y (-r) := by
    obtain ⟨k, hk⟩ := hxy
    obtain ⟨r, h1, h2⟩ := θ.2.2 k
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hk
    · exact ⟨r, h1, h2⟩
    · exact ⟨-r, h2, by rwa [neg_neg]⟩
  obtain ⟨η, hη⟩ := RiemannSurface.exists_isPullbackAt (nodeY := C.node) h.mdifferentiable
    h.isOpenEmbedding θ.2 (fun y hy => by
      by_cases hcy : c y ∈ branches B.node
      · obtain ⟨z, hz, hyz⟩ := B.mem_branchSet_iff_exists_pair.1 (B.branches_node ▸ hcy)
        obtain ⟨w, hw, rfl⟩ | ⟨k, hk, rfl⟩ := h.nodePairs_eq.subset hz
        · obtain ⟨y', hy', e⟩ := Sym2.mem_map.1 hyz
          exact absurd (mem_branchSet_iff.2 ⟨w, hw, h.isOpenEmbedding.injective e ▸ hy'⟩) hy
        · obtain ⟨r, h1, h2⟩ := hr (h.pair_mem hk)
          obtain rfl : r = 0 := neg_eq_zero.1 (h2.unique (h.hasSimpleResidue_zero θ hk))
          rcases Sym2.mem_iff.1 hyz with e | e
          · rwa [e]
          · rw [e]
            exact h.hasSimpleResidue_zero θ hk
      · exact hasSimpleResidue_of_notMem θ.2 hcy) fun k => hr (h.map_mem (mem_range_self k))
  exact ⟨η, fun y hy => hη y (fun h' => hy (h.apply_mem_branchSet h')) (by rwa [branches_node])⟩

omit θ

private theorem eq_of_isPullbackAt {θ : atlas ℂ B.carrier → ℂ → ℂ} {η η' : regularOneForms C.node}
    (hη : ∀ y, c y ∉ B.branchSet → IsPullbackAt c (η : atlas ℂ C.carrier → ℂ → ℂ) θ y)
    (hη' : ∀ y, c y ∉ B.branchSet → IsPullbackAt c (η' : atlas ℂ C.carrier → ℂ → ℂ) θ y) :
    η = η' :=
  regularOneForms_ext_of_finite ((finite_range _).preimage h.isOpenEmbedding.injective.injOn)
    fun y hy => (hη y hy).trans (hη' y hy).symm

/-- The **restriction of differentials** to the stable curve. -/
def forms : regularOneForms B.node →ₗ[ℂ] regularOneForms C.node where
  toFun θ := (h.exists_isPullbackAt θ).choose
  map_add' θ θ' := h.eq_of_isPullbackAt (h.exists_isPullbackAt (θ + θ')).choose_spec
    fun y hy => ((h.exists_isPullbackAt θ).choose_spec y hy).add
      ((h.exists_isPullbackAt θ').choose_spec y hy)
  map_smul' a θ := h.eq_of_isPullbackAt (h.exists_isPullbackAt (a • θ)).choose_spec
    fun y hy => ((h.exists_isPullbackAt θ).choose_spec y hy).smul a

theorem isPullbackAt_forms (θ : regularOneForms B.node) {y : C.carrier} (hy : c y ∉ B.branchSet) :
    IsPullbackAt c (h.forms θ : atlas ℂ C.carrier → ℂ → ℂ) (θ : atlas ℂ B.carrier → ℂ → ℂ) y :=
  (h.exists_isPullbackAt θ).choose_spec y hy

theorem injective_forms : Injective h.forms := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ =>
    regularOneForms_ext_of_finite (finite_range B.branch) fun x hx =>
      Eq.trans ?_ (map_zero _).symm
  by_cases hc : x ∈ range c
  · obtain ⟨y, rfl⟩ := hc
    have h1 := h.isPullbackAt_forms θ hx
    rw [hθ] at h1
    exact (h1.coefficient_eq_coefficient h.mdifferentiable h.isOpenEmbedding
      isPullbackAt_zero).trans (map_zero _)
  · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (h.compl_range_eq.subset hc)
    exact h.coefficient_eq_zero θ hk hxk hx

/-- **The regular differentials are those of the stable curve**, if the genus is the same. -/
theorem bijective_forms [ConnectedSpace B.Glued]
    (hg : (∑ᶠ K : ConnectedComponents B.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + B.nodes + 1 =
        g + Nat.card (ConnectedComponents B.carrier)) : Bijective h.forms := by
  have := C.compactSpace
  have h1 := finrank_regularOneForms_add B.injective_branch
  rw [finrank_holomorphicOneForms_eq_finsum_genus, Fintype.card_fin] at h1
  exact ⟨h.injective_forms, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_regularOneForms]; omega)).1 h.injective_forms⟩

/-- **Residues** of the products with a function. -/
theorem residueAt_forms (θ : regularOneForms B.node) {R : B.carrier → ℂ} {y : C.carrier}
    (hR : RiemannSurface.MeromorphicAt R (c y)) (hy : c y ∉ B.branchSet) :
    residueAt (fun e w => R (c (e.1.symm w)) * (h.forms θ).1 e w) y =
      residueAt (fun e w => R (e.1.symm w) * θ.1 e w) (c y) := by
  have hyC : y ∉ branches C.node := fun h' => hy (h.apply_mem_branchSet h')
  have hψ : chartAt ℂ (c y) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω B.carrier :=
    IsManifold.chart_mem_maximalAtlas _
  have hs := mem_chart_source ℂ (c y)
  obtain ⟨φ, hφ, hyφ, hφc⟩ := exists_coordinate_comp h.mdifferentiable h.isOpenEmbedding hψ hs
  have hφy : φ y = chartAt ℂ (c y) (c y) := congrFun hφc y
  have hcont := φ.continuousAt_symm (φ.map_source hyφ)
  rw [ContinuousAt, φ.left_inv hyφ] at hcont
  refine (residueAt_mul_eq_residue (R := R ∘ c) (fun e e' => ((h.forms θ).2.1 e e').2.2) hφ hyφ
    ((hR.comp_mdifferentiable h.mdifferentiable).mul
      (analyticAt_chart _ hyC).meromorphicAt)).trans (Eq.trans ?_
        (residueAt_mul_eq_residue (fun e e' => (θ.2.1 e e').2.2) hψ hs
          (hR.mul (analyticAt_chart θ (by rwa [branches_node])).meromorphicAt)).symm)
  rw [hφy] at hcont ⊢
  refine residue_congr (eventually_of_mem (mem_nhdsWithin_of_mem_nhds (inter_mem
    (hcont.eventually (h.mdifferentiable.continuous.continuousAt.preimage_mem_nhds (inter_mem
      ((chartAt ℂ (c y)).open_source.mem_nhds hs)
        ((finite_range B.branch).isClosed.isOpen_compl.mem_nhds hy))))
    (φ.open_target.mem_nhds (hφy ▸ φ.map_source hyφ)))) fun ζ ⟨⟨h1, h2⟩, h3⟩ => ?_)
  have h4 : (chartAt ℂ (c y)).symm ζ = c (φ.symm ζ) := by
    rw [← (chartAt ℂ (c y)).left_inv h1, ← comp_apply (f := chartAt ℂ (c y)), ← hφc, φ.right_inv h3]
  beta_reduce
  rw [h4, (h.isPullbackAt_forms θ h2).coefficient_eq h.mdifferentiable hφ hψ (φ.map_target h3) h1
    (by rw [hφc])]
  rfl

end IsTailed

end StableMappingClass.Moduli.NodalCurve
