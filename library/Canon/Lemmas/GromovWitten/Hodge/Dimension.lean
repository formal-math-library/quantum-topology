/-
The dimension of the regular differentials of a stable curve.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.GromovWitten.Hodge.Pairing
import Canon.Lemmas.GromovWitten.Hodge.ThirdKind
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# The dimension of the regular differentials

The regular differentials of a compact curve with nodes are sent to their residues at the nodes.
The kernel consists of the holomorphic differentials of the normalisation.  The image consists of
the vectors that add up to zero over each component, the residue of a node counting with opposite
signs at its two ends: these are the cycles of the graph whose vertices are the components and whose
edges are the nodes.  So on a stable curve of genus `g` the regular differentials form a space of
dimension `g`.

## Main definitions

* `RiemannSurface.toRegularOneForms`: the holomorphic differentials as regular differentials.
* `RiemannSurface.componentDifferences`: the coboundary of the graph.

## Main results

* `RiemannSurface.exists_regularOneForm_of_residue`: which residues occur.
* `RiemannSurface.finrank_regularOneForms_add`: the dimension for a connected curve.
* `RiemannSurface.finrank_regularOneForms`: the dimension for a stable curve.
-/

open Filter Set Topology Module StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace RiemannSurface

variable {X κ : Type*} {node : κ → X × X}

/-- The points over the nodes are the two points over each node. -/
theorem branches_eq_range : branches node =
    range fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1 := by
  ext x
  simp [branches, Prod.exists, Bool.exists_bool, ← exists_or]

variable [TopologicalSpace X]

variable (node) in
/-- The differences of the values on the components at the nodes. -/
def componentDifferences : (ConnectedComponents X → ℂ) →ₗ[ℂ] κ → ℂ :=
  LinearMap.pi fun k => (LinearMap.proj (ConnectedComponents.mk (node k).1) :
    (ConnectedComponents X → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj (ConnectedComponents.mk (node k).2)

variable [ChartedSpace ℂ X]

/-- On a connected curve only constants have no differences. -/
theorem finrank_ker_componentDifferences
    [ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y))] :
    finrank ℂ (LinearMap.ker (componentDifferences node)) = 1 := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨q⟩ : Nonempty (Quot fun x y => ∃ k, node k = (x, y)) := inferInstance
  obtain ⟨x₀, -⟩ := Quot.exists_rep q
  have h : LinearMap.ker (componentDifferences node) =
      ℂ ∙ (1 : ConnectedComponents X → ℂ) := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hc
      have hk : ∀ x y, (∃ k, node k = (x, y)) → c (ConnectedComponents.mk x) =
          c (ConnectedComponents.mk y) := by
        rintro x y ⟨k, hk⟩
        have := congrFun hc k
        simpa [componentDifferences, hk, sub_eq_zero] using this
      have hl : IsLocallyConstant (Quot.lift (fun x => c (ConnectedComponents.mk x)) hk) := fun s =>
        isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 fun x hx =>
          mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy => by
            have : ConnectedComponents.mk y = ConnectedComponents.mk x :=
              ConnectedComponents.coe_eq_coe'.2 hy
            simpa only [mem_preimage, this] using hx)
      refine ⟨c (ConnectedComponents.mk x₀), funext fun K => ?_⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact hl.apply_eq_of_preconnectedSpace (Quot.mk _ x₀) (Quot.mk _ x)
    · rintro ⟨a, rfl⟩
      funext k
      simp [componentDifferences]
  rw [h, finrank_span_singleton]
  exact fun h => one_ne_zero (congrFun h (ConnectedComponents.mk x₀))

/-- A holomorphic differential has no residues, also when some of its values are set to zero. -/
theorem hasSimpleResidue_indicator {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X)
    (S : Set X) (x : X) :
    HasSimpleResidue (fun e => (e.1.symm ⁻¹' S).indicator (θ e)) x 0 := by
  set e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have h1 := ((hθ e e).1.differentiableAt
    (e.1.open_target.mem_nhds (mem_chart_target ℂ x))).continuousAt.tendsto
  have h2 : Tendsto (fun z => ‖(z - chartAt ℂ x x) * θ e z‖) (𝓝 (chartAt ℂ x x)) (𝓝 0) := by
    simpa using (((continuous_sub_right (chartAt ℂ x x)).tendsto _).mul h1).norm
  refine squeeze_zero_norm (fun z => ?_) (h2.mono_left nhdsWithin_le_nhds)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (norm_nonneg _)

variable [RiemannSurface X]

variable (node) in
/-- The holomorphic differentials as regular differentials. -/
def toRegularOneForms : holomorphicOneForms X →ₗ[ℂ] regularOneForms node where
  toFun θ := ⟨fun e => (e.1.symm ⁻¹' (branches node)ᶜ).indicator (θ.1 e), fun e e' => by
      refine ⟨((θ.2 e e').1.mono inter_subset_left).congr fun z hz => indicator_of_mem hz.2 _,
        fun z hz => ?_, fun z hz => ?_⟩
      · by_cases h : e.1.symm z ∈ (branches node)ᶜ
        · exact (indicator_of_mem (show z ∈ e.1.symm ⁻¹' (branches node)ᶜ from h) _).trans
            ((θ.2 e e').2.1 fun hz' => hz ⟨hz', h⟩)
        · exact indicator_of_notMem (show z ∉ e.1.symm ⁻¹' (branches node)ᶜ from h) _
      · have h1 := symm_transition e e' hz
        beta_reduce
        by_cases h : e'.1.symm z ∈ (branches node)ᶜ
        · rw [indicator_of_mem (show z ∈ e'.1.symm ⁻¹' (branches node)ᶜ from h), indicator_of_mem
            (show _ ∈ e.1.symm ⁻¹' (branches node)ᶜ by rwa [mem_preimage, h1])]
          exact (θ.2 e e').2.2 z hz
        · rw [indicator_of_notMem (show z ∉ e'.1.symm ⁻¹' (branches node)ᶜ from h),
            indicator_of_notMem (show _ ∉ e.1.symm ⁻¹' (branches node)ᶜ by
              rwa [mem_preimage, h1]), zero_mul],
    fun k => ⟨0, hasSimpleResidue_indicator θ.2 _ _, by
      rw [neg_zero]
      exact hasSimpleResidue_indicator θ.2 _ _⟩⟩
  map_add' θ η := Subtype.ext (funext fun e => indicator_add _ _ _)
  map_smul' c θ := Subtype.ext (funext fun e => indicator_const_smul _ c _)

section Kernel

variable [Finite κ]

/-- The regular differentials without residues are the holomorphic ones. -/
theorem range_toRegularOneForms :
    LinearMap.range (toRegularOneForms node) = LinearMap.ker (nodeResidues node) := by
  refine le_antisymm ?_ fun ω hω => ?_
  · rintro _ ⟨θ, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun k => ?_)
    exact (hasSimpleResidue_nodeResidues _ k).1.unique (hasSimpleResidue_indicator θ.2 _ _)
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  have hres : ∀ x, HasSimpleResidue (ω : atlas ℂ X → ℂ → ℂ) x 0 := fun x => by
    by_cases hx : x ∈ branches node
    · have h := hasSimpleResidue_nodeResidues ω
      rw [LinearMap.mem_ker.1 hω] at h
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hx
      exacts [(h k).1, by simpa using (h k).2]
    · have h1 := (differentiableAt_of_mem_regularOneForms ω.2 (chartMem x) (mem_chart_target ℂ x)
        (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).continuousAt.tendsto
      have h2 := ((continuous_sub_right (chartAt ℂ x x)).tendsto _).mul h1
      rw [sub_self, zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have hloc : ∀ x : X, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ x x) ∧
      (ω : atlas ℂ X → ℂ → ℂ) (chartMem x) =ᶠ[𝓝[≠] (chartAt ℂ x x)] G := fun x => by
    set c := chartAt ℂ x x
    set f := (ω : atlas ℂ X → ℂ → ℂ) (chartMem x)
    have hc : c ∈ (chartMem x).1.target := mem_chart_target ℂ x
    have hcx : (chartMem x).1.symm c = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have hSx : (branches node \ {x})ᶜ ∈ 𝓝 ((chartMem x).1.symm c) := by
      rw [hcx]
      exact hfin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨U, hU, hUo, hcU⟩ := mem_nhds_iff.1 (inter_mem
      (((chartMem x).1.continuousAt_symm hc).preimage_mem_nhds hSx)
      ((chartMem x).1.open_target.mem_nhds hc))
    have hd : ∀ z ∈ U, (chartMem x).1.symm z ∉ branches node ∨ z = c := fun z hz => by
      refine or_iff_not_imp_left.2 fun h => ?_
      refine (chartMem x).1.symm.injOn (hU hz).2 hc (Eq.trans ?_ hcx.symm)
      by_contra h'
      exact (hU hz).1 ⟨not_not.1 h, h'⟩
    refine ⟨Function.update f c (limUnder (𝓝[≠] c) f),
      (Complex.differentiableOn_update_limUnder_of_isLittleO (hUo.mem_nhds hcU)
        (fun z hz => (differentiableAt_of_mem_regularOneForms ω.2 (chartMem x) (hU hz.1).2
          ((hd z hz.1).resolve_right hz.2)).differentiableWithinAt) ?_).analyticAt
            (hUo.mem_nhds hcU), ?_⟩
    · refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz h
        exact (sub_ne_zero.2 hz (inv_eq_zero.1 h)).elim
      · have h1 : Tendsto (fun z => (z - c) * f z - (z - c) * f c) (𝓝[≠] c) (𝓝 0) := by
          have h2 := (((continuous_sub_right c).tendsto c).mul_const (f c)).mono_left
            (nhdsWithin_le_nhds (s := {c}ᶜ))
          rw [sub_self, zero_mul] at h2
          simpa using (hres x).sub h2
        exact h1.congr fun z => by rw [div_inv_eq_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (Function.update_of_ne hz _ _).symm
  obtain ⟨θ, hθ, hθω⟩ := exists_isForm isOpen_univ (u := (ω : atlas ℂ X → ℂ → ℂ)) (fun e z hz => by
    set x := e.1.symm z
    set T := e.1.symm.trans (chartMem x).1
    have hzT : z ∈ T.source := ⟨hz.1, mem_chart_source ℂ x⟩
    obtain ⟨G, hG, hGω⟩ := hloc x
    have hT := (differentiableOn_transition (chartMem x) e).analyticAt (T.open_source.mem_nhds hzT)
    refine ⟨fun w => G (T w) * deriv T w, (hG.comp (g := G) (f := T) (x := z) hT).mul hT.deriv, ?_⟩
    have hTne : Tendsto T (𝓝[≠] z) (𝓝[≠] T z) := tendsto_nhdsWithin_iff.2
      ⟨(T.continuousAt hzT).tendsto.mono_left nhdsWithin_le_nhds, T.eventually_ne_nhdsWithin hzT⟩
    filter_upwards [hTne.eventually hGω, mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hzT)]
      with w h1 h2
    rw [(ω.2.1 (chartMem x) e).2.2 w h2, h1]) fun e e' z hz =>
      eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((e'.1.symm.trans e.1).open_source.mem_nhds hz))
        fun w hw => (ω.2.1 e e').2.2 w hw
  simp only [preimage_univ, inter_univ] at hθ hθω
  refine ⟨⟨θ, hθ⟩, Subtype.ext (funext fun e => funext fun z => ?_)⟩
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node)ᶜ
  · exact (indicator_of_mem hz.2 (θ e)).trans (hθω e z hz.1
      (differentiableAt_of_mem_regularOneForms ω.2 e hz.1 hz.2).continuousAt)
  · rw [(ω.2.1 e e).2.1 hz]
    exact ((toRegularOneForms node ⟨θ, hθ⟩).2.1 e e).2.1 hz

/-- A holomorphic differential is determined by its values off the branches. -/
theorem toRegularOneForms_injective : Function.Injective (toRegularOneForms node) := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ =>
    Subtype.ext (funext fun e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target
  · have hfin : (branches node \ {e.1.symm z}).Finite :=
      ((finite_range _).union (finite_range _)).sdiff
    refine tendsto_nhds_unique (((θ.2 e e).1.differentiableAt
      (e.1.open_target.mem_nhds hz)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).preimage_mem_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz), self_mem_nhdsWithin]
      with w h1 h2 h3
    have h4 := congrFun (congrFun (congrArg Subtype.val hθ) e) w
    exact h4.symm.trans (indicator_of_mem (show w ∈ e.1.symm ⁻¹' (branches node)ᶜ from
      fun h => h1 ⟨h, fun h' => h3 (e.1.symm.injOn h2 hz h')⟩) (θ.1 e))
  · exact (θ.2 e e).2.1 hz

end Kernel

variable [CompactSpace X] [Fintype κ]

open scoped Classical in
/-- **Regular differentials with given residues** at the nodes exist when the residues add up to
zero over each component: over the nodes with their first point and over those with their second
point on the component the sums agree. -/
theorem exists_regularOneForm_of_residue
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {r : κ → ℂ} (hr : ∀ K : ConnectedComponents X,
      ∑ k with ConnectedComponents.mk (node k).1 = K, r k =
        ∑ k with ConnectedComponents.mk (node k).2 = K, r k) :
    ∃ ω : regularOneForms node, nodeResidues node ω = r := by
  set b : κ × Bool → X := fun p => if p.2 then (node p.1).2 else (node p.1).1
  set s : κ × Bool → ℂ := fun p => if p.2 then -r p.1 else r p.1
  obtain ⟨ω, hω⟩ := exists_hasPoles (S := Finset.univ.image b) (a := Function.extend b s 0)
    fun K => by
      rw [Finset.filter_image, Finset.sum_image fun i _ j _ h => hinj h]
      simp only [hinj.extend_apply]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, b, s, if_true, Bool.false_eq_true, if_false]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hr,
        Finset.sum_neg_distrib, neg_add_cancel]
  have hS : ((Finset.univ.image b : Finset X) : Set X) = branches node := by
    rw [branches_eq_range, Finset.coe_image, Finset.coe_univ, image_univ]
  rw [hS] at hω
  have h1 : ∀ k, HasSimpleResidue ω (node k).1 (r k) := fun k => by
    have := hω.hasSimpleResidue (node k).1 (.inl ⟨k, rfl⟩)
    rwa [show (node k).1 = b (k, false) from rfl, hinj.extend_apply] at this
  have h2 : ∀ k, HasSimpleResidue ω (node k).2 (-r k) := fun k => by
    have := hω.hasSimpleResidue (node k).2 (.inr ⟨k, rfl⟩)
    rwa [show (node k).2 = b (k, true) from rfl, hinj.extend_apply] at this
  refine ⟨⟨ω, hω.isForm, fun k => ⟨r k, h1 k, h2 k⟩⟩, funext fun k => ?_⟩
  exact (hasSimpleResidue_nodeResidues _ k).1.unique (h1 k)

/-- The residues of the regular differentials are the vectors orthogonal to the differences. -/
theorem finrank_range_nodeResidues_add
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1) :
    finrank ℂ (LinearMap.range (nodeResidues node)) +
      finrank ℂ (LinearMap.range (componentDifferences node)) = Fintype.card κ := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  let T : (κ → ℂ) →ₗ[ℂ] Module.Dual ℂ (ConnectedComponents X → ℂ) :=
    (componentDifferences node).dualMap ∘ₗ (dotProductEquiv ℂ κ).toLinearMap
  have hT : ∀ r c, T r c = ∑ k, r k * (c (ConnectedComponents.mk (node k).1) -
    c (ConnectedComponents.mk (node k).2)) := fun r c => rfl
  have h : LinearMap.range (nodeResidues node) = LinearMap.ker T := by
    ext r
    rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.ext_iff]
    constructor
    · rintro ⟨θ, rfl⟩ c
      have := sum_residueMap_mul_regularValues_add (p := (Empty.elim : Empty → X)) (node := node)
        (by rintro (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j) h; exact congrArg Sum.inr (hinj h))
        (componentFunctions Empty.elim c) θ
      rw [Fintype.sum_empty, zero_add] at this
      rw [hT, LinearMap.zero_apply, ← this]
      simp [componentFunctions]
    · refine fun h => exists_regularOneForm_of_residue hinj fun K => ?_
      have := h (Pi.single K 1)
      rw [hT, LinearMap.zero_apply] at this
      simp only [Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        ← Finset.sum_filter] at this
      exact sub_eq_zero.1 this
  have h1 := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range, Module.finrank_pi, ← h] at h1
  omega

/-- The regular differentials of a compact curve form a space of finite dimension. -/
instance : FiniteDimensional ℂ (regularOneForms node) := by
  have h1 : Module.Finite ℂ (LinearMap.ker (nodeResidues node)) := by
    rw [← range_toRegularOneForms]
    infer_instance
  have h2 : Module.Finite ℂ (regularOneForms node ⧸ LinearMap.ker (nodeResidues node)) :=
    Module.Finite.equiv (nodeResidues node).quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker (nodeResidues node))

/-- **The dimension of the regular differentials** of a connected curve: the dimension of the
holomorphic differentials of the normalisation plus the number of independent cycles of the graph of
its components and nodes. -/
theorem finrank_regularOneForms_add [ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y))]
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1) :
    finrank ℂ (regularOneForms node) + Nat.card (ConnectedComponents X) =
      finrank ℂ (holomorphicOneForms X) + Fintype.card κ + 1 := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents X)
  have h1 := (nodeResidues node).finrank_range_add_finrank_ker
  have h2 := (componentDifferences node).finrank_range_add_finrank_ker
  have h3 := finrank_range_nodeResidues_add hinj
  rw [← range_toRegularOneForms,
    LinearMap.finrank_range_of_inj toRegularOneForms_injective] at h1
  rw [finrank_ker_componentDifferences, Module.finrank_pi, ← Nat.card_eq_fintype_card] at h2
  omega

/-- **The regular differentials of a stable curve of genus `g` form a space of dimension `g`.** -/
theorem finrank_regularOneForms {g n : ℕ} (C : StableNodalCurve g n) :
    finrank ℂ (regularOneForms C.node) = g := by
  have := C.compactSpace
  have := C.connected
  have h := finrank_regularOneForms_add C.injective_branch
  rw [finrank_holomorphicOneForms_eq_finsum_genus, Fintype.card_fin] at h
  have := C.genus_eq
  omega

end RiemannSurface
