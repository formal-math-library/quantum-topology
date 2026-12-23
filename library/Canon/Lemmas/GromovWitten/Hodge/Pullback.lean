/-
Differentials along holomorphic maps.
-/
import Canon.Lemmas.GromovWitten.Hodge.Map

/-!
# Differentials along holomorphic maps

A differential of one surface is the pull-back of one of another surface at a point when its
coefficient is that of the other times the derivative of the map.  In coordinates that correspond
along the map the coefficients agree.

## Main definition

* `RiemannSurface.IsPullbackAt`: a differential is at a point the pull-back of another one.

## Main results

* `RiemannSurface.isPullbackAt_iff`: pull-backs in coordinates that correspond.
* `RiemannSurface.hasSimpleResidue_iff_of_isPullbackAt`: residues of pull-backs.
* `RiemannSurface.regularOneForms_ext_of_finite`: a regular differential is determined by its
  coefficients off finitely many points.
* `RiemannSurface.isPullbackAt_regularMap`: the image of a regular differential under an isomorphism
  pulls back to the differential.
* `RiemannSurface.IsPullbackAt.map`: isomorphisms carry pull-backs to pull-backs.
-/

open Filter Set Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {κ : Type*} {node : κ → X × X}

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The differential `η` of `Y` is at the point `y` the **pull-back** of the differential `θ` of `X`
along the map `i`. -/
def IsPullbackAt (i : Y → X) (η : atlas ℂ Y → ℂ → ℂ) (θ : atlas ℂ X → ℂ → ℂ) (y : Y) : Prop :=
  coefficient (chartAt ℂ y) y η = coefficient (chartAt ℂ (i y)) (i y) θ *
    deriv (chartAt ℂ (i y) ∘ i ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)

variable {i : Y → X} {η : atlas ℂ Y → ℂ → ℂ} {θ : atlas ℂ X → ℂ → ℂ} {y : Y}
  {φ : OpenPartialHomeomorph Y ℂ} {ψ : OpenPartialHomeomorph X ℂ}

/-- **Pull-backs in coordinates** that correspond along the map. -/
theorem isPullbackAt_iff (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hy : y ∈ φ.source) (hiy : i y ∈ ψ.source) (he : ψ ∘ i =ᶠ[𝓝 y] φ) :
    IsPullbackAt i η θ y ↔ coefficient φ y η = coefficient ψ (i y) θ := by
  set χ := chartAt ℂ y
  set ξ := chartAt ℂ (i y)
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := IsManifold.chart_mem_maximalAtlas _
  have hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas _
  have hyχ : y ∈ χ.source := mem_chart_source ℂ y
  have hyξ : i y ∈ ξ.source := mem_chart_source ℂ (i y)
  have hT : DifferentiableAt ℂ (ξ ∘ i ∘ χ.symm) (χ y) := by
    refine mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (χ y) ?_ (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (χ y)
        (hi _) ?_))
    · simp only [comp_apply, χ.left_inv hyχ]
      exact (contMDiffAt_of_mem_maximalAtlas hξ hyξ).mdifferentiableAt (n := ω) (by simp)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).mdifferentiableOn (n := ω) (by simp) (χ y)
        (χ.map_source hyχ) |>.mdifferentiableAt (χ.open_target.mem_nhds (χ.map_source hyχ))
  have hy' : ψ (i y) = φ y := he.self_of_nhds
  have hc : deriv (ξ ∘ ψ.symm) (ψ (i y)) =
      deriv (ξ ∘ i ∘ χ.symm) (χ y) * deriv (χ ∘ φ.symm) (φ y) := by
    have h1 : (χ ∘ φ.symm) (φ y) = χ y := congrArg χ (φ.left_inv hy)
    have h2 := deriv_comp (φ y) (h1.symm ▸ hT) (differentiableAt_coordinate hφ hχ hy hyχ)
    rw [h1] at h2
    rw [← h2, hy']
    refine EventuallyEq.deriv_eq ?_
    have hcont := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, φ.left_inv hy] at hcont
    filter_upwards [hcont.eventually he, hcont.eventually (χ.open_source.mem_nhds hyχ),
      hcont.eventually (hi.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hiy)),
      φ.open_target.mem_nhds (φ.map_source hy)] with w h3 h4 h5 h6
    simp only [comp_apply] at h3 ⊢
    rw [χ.left_inv h4, ← ψ.left_inv h5, h3, φ.right_inv h6]
  rw [IsPullbackAt, coefficient_eq_mul_deriv hφ hχ hy hyχ,
    coefficient_eq_mul_deriv hψ hξ hiy hyξ, hc, ← mul_assoc,
    mul_left_inj' (deriv_coordinate_ne_zero hφ hχ hy hyχ)]

/-- Coefficients of a pull-back in coordinates that correspond along the map. -/
theorem IsPullbackAt.coefficient_eq (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (h : IsPullbackAt i η θ y)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hy : y ∈ φ.source) (hiy : i y ∈ ψ.source) (he : ψ ∘ i =ᶠ[𝓝 y] φ) :
    coefficient φ y η = coefficient ψ (i y) θ :=
  (isPullbackAt_iff hi hφ hψ hy hiy he).1 h

omit [RiemannSurface X] in
/-- A coordinate read through a holomorphic partial homeomorphism is holomorphic. -/
theorem trans_mem_maximalAtlas {E : OpenPartialHomeomorph Y X}
    (hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) :
    E.trans ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := by
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (E.trans ψ) (E.trans ψ).source :=
    ((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).comp
      (hE.mono fun _ hy => (E.trans_source ψ ▸ hy).1) fun _ hy => (E.trans_source ψ ▸ hy).2
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn (E.trans ψ).open_source hd)
    (contMDiffOn_omega_of_mdifferentiableOn (E.trans ψ).open_target
      (mdifferentiableOn_symm_of_holomorphic hd))

omit [RiemannSurface X] in
/-- **Coordinates along an open embedding**: a coordinate, read through the embedding. -/
theorem exists_coordinate_comp (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hy : i y ∈ ψ.source) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y, y ∈ φ.source ∧ ⇑φ = ψ ∘ i := by
  have : Nonempty Y := ⟨y⟩
  refine ⟨(he.toOpenPartialHomeomorph i).trans ψ, trans_mem_maximalAtlas hi.mdifferentiableOn hψ,
    ?_, rfl⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_univ y, hy⟩

omit [RiemannSurface X] [RiemannSurface Y] in
/-- Sums of pull-backs. -/
theorem IsPullbackAt.add {η' : atlas ℂ Y → ℂ → ℂ} {θ' : atlas ℂ X → ℂ → ℂ}
    (h : IsPullbackAt i η θ y) (h' : IsPullbackAt i η' θ' y) :
    IsPullbackAt i (η + η') (θ + θ') y := by
  rw [IsPullbackAt, map_add, map_add, add_mul, h, h']

omit [RiemannSurface X] [RiemannSurface Y] in
/-- Multiples of pull-backs. -/
theorem IsPullbackAt.smul (c : ℂ) (h : IsPullbackAt i η θ y) :
    IsPullbackAt i (c • η) (c • θ) y := by
  rw [IsPullbackAt, map_smul, map_smul, smul_mul_assoc, h]

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The zero differential pulls back to zero. -/
theorem isPullbackAt_zero : IsPullbackAt i (0 : atlas ℂ Y → ℂ → ℂ) (0 : atlas ℂ X → ℂ → ℂ) y := by
  rw [IsPullbackAt, map_zero, map_zero, zero_mul]

/-- A differential with given pull-back along an open embedding is determined. -/
theorem IsPullbackAt.coefficient_eq_coefficient {θ' : atlas ℂ X → ℂ → ℂ}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i) (h : IsPullbackAt i η θ y)
    (h' : IsPullbackAt i η θ' y) :
    coefficient (chartAt ℂ (i y)) (i y) θ = coefficient (chartAt ℂ (i y)) (i y) θ' := by
  have hψ : chartAt ℂ (i y) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
    IsManifold.chart_mem_maximalAtlas _
  obtain ⟨φ, hφ, hy, hφi⟩ := exists_coordinate_comp hi he hψ (mem_chart_source ℂ (i y))
  rw [← h.coefficient_eq hi hφ hψ hy (mem_chart_source ℂ _) (hφi ▸ .rfl),
    h'.coefficient_eq hi hφ hψ hy (mem_chart_source ℂ _) (hφi ▸ .rfl)]

/-- **Pull-backs along compositions** of open embeddings. -/
theorem IsPullbackAt.comp_iff {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
    {k : X → Z} {ζ : atlas ℂ Z → ℂ → ℂ} (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hke : IsOpenEmbedding k) (h : IsPullbackAt i η θ y) :
    IsPullbackAt (k ∘ i) η ζ y ↔ IsPullbackAt k θ ζ (i y) := by
  have hχ : chartAt ℂ (k (i y)) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Z :=
    IsManifold.chart_mem_maximalAtlas _
  have hs := mem_chart_source ℂ (k (i y))
  obtain ⟨ψ, hψ, hiy, hψk⟩ := exists_coordinate_comp hk hke hχ hs
  obtain ⟨φ, hφ, hy, hφi⟩ := exists_coordinate_comp hi he hψ hiy
  rw [isPullbackAt_iff (hk.comp hi) hφ hχ hy hs (by rw [hφi, hψk]; rfl),
    isPullbackAt_iff hk hψ hχ hiy hs (by rw [hψk]),
    h.coefficient_eq hi hφ hψ hy hiy (by rw [hφi])]
  rfl

omit [ChartedSpace ℂ X] [RiemannSurface X] [ChartedSpace ℂ Y] [RiemannSurface Y] in
/-- Next to a point an open embedding avoids a finite set. -/
theorem eventually_apply_notMem [T1Space Y] (he : IsOpenEmbedding i) {S : Set X} (hS : S.Finite)
    (y : Y) : ∀ᶠ y' in 𝓝[≠] y, i y' ∉ S := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((hS.preimage he.injective.injOn).sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl)] with y' h1 h2 h3
  exact h2 ⟨h3, h1⟩

/-- A regular differential has no residues off the points over the nodes. -/
theorem hasSimpleResidue_of_notMem [Finite κ] (hθ : θ ∈ regularOneForms node) {x : X}
    (hx : x ∉ branches node) : HasSimpleResidue θ x 0 := by
  have h1 := (differentiableAt_of_mem_regularOneForms hθ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
    (mem_chart_target ℂ x) (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).continuousAt
  have h2 := ((continuous_sub_right (chartAt ℂ x x)).tendsto _).mul h1.tendsto
  rw [sub_self, zero_mul] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- A regular differential has a residue everywhere. -/
theorem exists_hasSimpleResidue [Finite κ] (hθ : θ ∈ regularOneForms node) (x : X) :
    ∃ r, HasSimpleResidue θ x r := by
  by_cases hx : x ∈ branches node
  · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hx
    · exact (hθ.2 k).imp fun r h => h.1
    · exact ⟨_, (hθ.2 k).choose_spec.2⟩
  · exact ⟨0, hasSimpleResidue_of_notMem hθ hx⟩

/-- **Residues of pull-backs.** -/
theorem hasSimpleResidue_iff_of_isPullbackAt [Finite κ] {κ' : Type*} [Finite κ']
    {nodeY : κ' → Y × Y} (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i)
    (hη : η ∈ regularOneForms nodeY) (hθ : θ ∈ regularOneForms node)
    (h : ∀ᶠ y' in 𝓝[≠] y, IsPullbackAt i η θ y') {r : ℂ} :
    HasSimpleResidue η y r ↔ HasSimpleResidue θ (i y) r := by
  have hψ : chartAt ℂ (i y) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
    IsManifold.chart_mem_maximalAtlas _
  have hs := mem_chart_source ℂ (i y)
  obtain ⟨φ, hφ, hy, hφi⟩ := exists_coordinate_comp hi he hψ hs
  obtain ⟨a, ha⟩ := exists_hasSimpleResidue hη y
  obtain ⟨b, hb⟩ := exists_hasSimpleResidue hθ (i y)
  have hab : a = b := by
    refine tendsto_nhds_unique (ha.tendsto_coefficient hη hφ hy) ?_
    have h1 : φ y = chartAt ℂ (i y) (i y) := congrFun hφi y
    have h2 := hb.tendsto_coefficient hθ hψ hs
    rw [← h1] at h2
    have hcont := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, φ.left_inv hy] at hcont
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (φ.map_source hy)),
      mem_nhdsWithin_of_mem_nhds (hcont.eventually (eventually_nhdsWithin_iff.1 h)),
      mem_nhdsWithin_of_mem_nhds (hcont.eventually (hi.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ (i y)).open_source.mem_nhds hs)))] with v h3 h4 h5 h6
    have h7 : (chartAt ℂ (i y)).symm v = i (φ.symm v) := by
      rw [← (chartAt ℂ (i y)).left_inv h6, ← comp_apply (f := chartAt ℂ (i y)), ← hφi,
        φ.right_inv h4]
    rw [h7, (h5 fun h => h3 (by rw [← φ.right_inv h4, h]; rfl)).coefficient_eq hi hφ hψ
      (φ.map_target h4) h6 (by rw [hφi])]
  subst hab
  exact ⟨fun h => h.unique ha ▸ hb, fun h => h.unique hb ▸ ha⟩

/-- A regular differential is determined by its coefficients off finitely many points. -/
theorem regularOneForms_ext_of_finite [Finite κ] {θ θ' : regularOneForms node} {S : Set X}
    (hS : S.Finite) (h : ∀ x ∉ S, coefficient (chartAt ℂ x) x (θ : atlas ℂ X → ℂ → ℂ) =
      coefficient (chartAt ℂ x) x (θ' : atlas ℂ X → ℂ → ℂ)) : θ = θ' := by
  refine regularOneForms_ext fun x hx => ?_
  set φ := chartAt ℂ x
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas x
  have hs : x ∈ φ.source := mem_chart_source ℂ x
  have hcont : ∀ ζ : regularOneForms node, Tendsto (fun v => coefficient φ (φ.symm v)
      (ζ : atlas ℂ X → ℂ → ℂ)) (𝓝[≠] φ x)
      (𝓝 (coefficient φ x (ζ : atlas ℂ X → ℂ → ℂ))) := fun ζ => by
    have h1 := (differentiableAt_coefficient ζ.2 hφ (φ.map_source hs)
      (by rwa [φ.left_inv hs])).continuousAt.tendsto
    rw [φ.left_inv hs] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hcont θ) ((hcont θ').congr' ?_)
  filter_upwards [(tendsto_chartAt_symm_punctured x).eventually (mem_nhdsWithin_of_mem_nhds
      ((hS.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
    (tendsto_chartAt_symm_punctured x).eventually self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (φ.map_source hs))] with v h1 h2 h3
  have hv := φ.map_target h3
  have hv' := mem_chart_source ℂ (φ.symm v)
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (φ.symm v)
  rw [coefficient_eq_mul_deriv hφ hχ hv hv', coefficient_eq_mul_deriv hφ hχ hv hv',
    h _ fun h' => h1 ⟨h', h2⟩]

/-! ### Isomorphisms of stable curves -/

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- **The image of a regular differential** under an isomorphism pulls back to the differential. -/
theorem isPullbackAt_regularMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : regularOneForms C.node) {x : C.carrier} (hx : x ∉ C.branchSet) :
    IsPullbackAt e.toEquiv (θ : atlas ℂ C.carrier → ℂ → ℂ)
      (regularMap e he θ : atlas ℂ D.carrier → ℂ → ℂ) x := by
  have hψ : chartAt ℂ (e.toEquiv x) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier :=
    IsManifold.chart_mem_maximalAtlas _
  have hx' := mem_chart_source ℂ (e.toEquiv x)
  have h := coefficient_regularMap he θ hψ hx' fun h =>
    hx (e.toEquiv.symm_apply_apply x ▸ he.symm.mem_branches h)
  rw [e.toEquiv.symm_apply_apply] at h
  exact (isPullbackAt_iff e.mdifferentiable_toFun (comapCoordinate_mem e hψ) hψ hx' hx'
    EventuallyEq.rfl).2 h.symm

/-- **Isomorphisms carry pull-backs to pull-backs.** -/
theorem IsPullbackAt.map {g' n' : ℕ} {C' D' : StableNodalCurve g' n'}
    {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {H : Biholomorph C'.carrier D'.carrier} (hH : IsNodalIso C' D' H) {i : C.carrier → C'.carrier}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hie : IsOpenEmbedding i) {k : D.carrier → D'.carrier}
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hke : IsOpenEmbedding k)
    (hik : ∀ x, k (e.toEquiv x) = H.toEquiv (i x)) {η : regularOneForms C.node}
    {θ : regularOneForms C'.node} {x : C.carrier} (hx : x ∉ C.branchSet) (hix : i x ∉ C'.branchSet)
    (h : IsPullbackAt i (η : atlas ℂ C.carrier → ℂ → ℂ) (θ : atlas ℂ C'.carrier → ℂ → ℂ) x) :
    IsPullbackAt k (regularMap e he η : atlas ℂ D.carrier → ℂ → ℂ)
      (regularMap H hH θ : atlas ℂ D'.carrier → ℂ → ℂ) (e.toEquiv x) := by
  have h1 : k ∘ e.toEquiv = H.toEquiv ∘ i := funext hik
  have h2 := (h.comp_iff hi hie H.mdifferentiable_toFun (biholHomeomorph H).isOpenEmbedding).2
    (isPullbackAt_regularMap hH θ hix)
  exact ((isPullbackAt_regularMap he η hx).comp_iff e.mdifferentiable_toFun
    (biholHomeomorph e).isOpenEmbedding hk hke).1 (h1 ▸ h2)

end RiemannSurface
