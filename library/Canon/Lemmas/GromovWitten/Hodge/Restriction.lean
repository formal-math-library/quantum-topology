/-
Regular differentials along holomorphic open embeddings.
-/
import Canon.Lemmas.GromovWitten.Hodge.Pullback
import Canon.Lemmas.GromovWitten.Hodge.ThirdKind
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Regular differentials along holomorphic open embeddings

Regular differentials are restricted along open embeddings and glued from the parts of a partition.
Both need that the residues at the points over the nodes are opposite.

## Main results

* `RiemannSurface.exists_regularOneForm_of_coefficients`: a regular differential from coefficients
  in all coordinates.
* `RiemannSurface.exists_isPullbackAt`: restriction along an open embedding.
* `RiemannSurface.exists_forall_isPullbackAt`: gluing of the differentials of the parts.
-/

open Filter Set Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

/-- A function that is holomorphic next to a point and has no pole there continues to the point. -/
theorem exists_analyticAt_of_tendsto_mul {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (h : Tendsto (fun z => (z - c) * f z) (𝓝[≠] c) (𝓝 0)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ f =ᶠ[𝓝[≠] c] G := by
  obtain ⟨U, hU, hUo, hcU⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf)
  refine ⟨update f c (limUnder (𝓝[≠] c) f),
    (Complex.differentiableOn_update_limUnder_of_isLittleO (hUo.mem_nhds hcU)
      (fun z hz => (hU hz.1 hz.2).differentiableWithinAt) ?_).analyticAt (hUo.mem_nhds hcU), ?_⟩
  · refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact (sub_ne_zero.2 hz (inv_eq_zero.1 h)).elim
    · have h1 : Tendsto (fun z => (z - c) * f z - (z - c) * f c) (𝓝[≠] c) (𝓝 0) := by
        have h2 := (((continuous_sub_right c).tendsto c).mul_const (f c)).mono_left
          (nhdsWithin_le_nhds (s := {c}ᶜ))
        rw [sub_self, zero_mul] at h2
        simpa using h.sub h2
      exact h1.congr fun z => by rw [div_inv_eq_mul]; ring
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (update_of_ne hz _ _).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  {node : κ → X × X}

/-- **Regular differentials from coefficients.**  Coefficients in all coordinates that transform as
those of a differential, holomorphic off finitely many points, without poles off the points over the
nodes and with opposite residues at these, are those of a regular differential. -/
theorem exists_regularOneForm_of_coefficients [Finite κ] {c : OpenPartialHomeomorph X ℂ → X → ℂ}
    (hc : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X,
      ∀ x ∈ φ.source, x ∈ ψ.source → c φ x = c ψ x * deriv (ψ ∘ φ.symm) (φ x))
    (hd : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ x ∈ φ.source,
      ∀ᶠ v in 𝓝[≠] φ x, DifferentiableAt ℂ (fun v => c φ (φ.symm v)) v)
    {r : X → ℂ} (hr : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ x ∈ φ.source,
      Tendsto (fun v => (v - φ x) * c φ (φ.symm v)) (𝓝[≠] φ x) (𝓝 (r x)))
    (h0 : ∀ x ∉ branches node, r x = 0) (hn : ∀ k, r (node k).2 = -r (node k).1) :
    ∃ θ : regularOneForms node, ∀ x ∉ branches node,
      ContinuousAt (fun v => c (chartAt ℂ x) ((chartAt ℂ x).symm v)) (chartAt ℂ x x) →
        coefficient (chartAt ℂ x) x (θ : atlas ℂ X → ℂ → ℂ) = c (chartAt ℂ x) x := by
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  have hatlas : ∀ e : atlas ℂ X, e.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := fun e =>
    IsManifold.subset_maximalAtlas e.2
  obtain ⟨θ, hθ, hval⟩ := exists_isForm hfin.isClosed.isOpen_compl
    (u := fun e z => c e.1 (e.1.symm z)) (fun e z hz => by
      have hs : e.1.symm z ∈ e.1.source := e.1.map_target hz.1
      have h1 := hd e.1 (hatlas e) _ hs
      have h2 := hr e.1 (hatlas e) _ hs
      rw [e.1.right_inv hz.1] at h1 h2
      rw [h0 _ hz.2] at h2
      exact exists_analyticAt_of_tendsto_mul h1 h2) fun e e' z hz =>
    eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((e'.1.symm.trans e.1).open_source.mem_nhds hz))
      fun w hw => by
        have hw' := hw
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage] at hw'
        have h1 := hc e'.1 (hatlas e') e.1 (hatlas e) _ (e'.1.map_target hw'.1) hw'.2
        rw [e'.1.right_inv hw'.1] at h1
        simp only [symm_transition e e' hw]
        exact h1
  have hres : ∀ x, HasSimpleResidue θ x (r x) := fun x => by
    have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
    refine (hr _ (hatlas ⟨_, chart_mem_atlas ℂ x⟩) x hx).congr' ?_
    filter_upwards [hd _ (hatlas ⟨_, chart_mem_atlas ℂ x⟩) x hx,
      (tendsto_chartAt_symm_punctured x).eventually (mem_nhdsWithin_of_mem_nhds
        ((hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      (tendsto_chartAt_symm_punctured x).eventually self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
      with v h1 h2 h3 h4
    rw [hval ⟨_, chart_mem_atlas ℂ x⟩ v ⟨h4, fun h => h2 ⟨h, h3⟩⟩ h1.continuousAt]
  refine ⟨⟨θ, hθ, fun k => ⟨r (node k).1, hres _, hn k ▸ hres _⟩⟩, fun x hx hcont => ?_⟩
  have hs : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have h1 := hval ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x)
    ⟨(chartAt ℂ x).map_source hs, by rwa [mem_preimage, (chartAt ℂ x).left_inv hs]⟩ hcont
  simp only [(chartAt ℂ x).left_inv hs] at h1
  have hm := hatlas ⟨_, chart_mem_atlas ℂ x⟩
  have h2 := hc _ hm _ hm x hs hs
  exact (congrArg (· * deriv (chartAt ℂ x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) h1).trans h2.symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {i : Y → X}
  {θ : atlas ℂ X → ℂ → ℂ}  {κ' : Type*} {nodeY : κ' → Y × Y}

/-- **Restriction of regular differentials** along a holomorphic open embedding, when the residues
allow it. -/
theorem exists_isPullbackAt [Finite κ] [Finite κ'] (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (he : IsOpenEmbedding i) (hθ : θ ∈ regularOneForms node)
    (h0 : ∀ y ∉ branches nodeY, HasSimpleResidue θ (i y) 0)
    (hn : ∀ k, ∃ r, HasSimpleResidue θ (i (nodeY k).1) r ∧
      HasSimpleResidue θ (i (nodeY k).2) (-r)) :
    ∃ η : regularOneForms nodeY, ∀ y ∉ branches nodeY, i y ∉ branches node →
      IsPullbackAt i (η : atlas ℂ Y → ℂ → ℂ) θ y := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨0, fun y => isEmptyElim y⟩
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  set E := he.toOpenPartialHomeomorph i
  have hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source := hi.mdifferentiableOn
  have hEs : ∀ y, E.symm (i y) = y := fun y => he.toOpenPartialHomeomorph_left_inv
  have hmem : ∀ {φ : OpenPartialHomeomorph Y ℂ}, φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y →
      E.symm.trans φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := fun hφ =>
    trans_mem_maximalAtlas (mdifferentiableOn_symm_of_holomorphic hE) hφ
  have hsource : ∀ {φ : OpenPartialHomeomorph Y ℂ} {y : Y}, y ∈ φ.source →
      i y ∈ (E.symm.trans φ).source := fun {φ y} hy => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨E.map_source (mem_univ y), by rwa [mem_preimage, hEs]⟩
  have hdiff : ∀ {φ : OpenPartialHomeomorph Y ℂ}, φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y →
      ∀ v ∈ φ.target, i (φ.symm v) ∉ branches node →
        DifferentiableAt ℂ (fun v => coefficient (E.symm.trans φ) (i (φ.symm v)) θ) v :=
    fun hφ v hv hb => differentiableAt_coefficient hθ (hmem hφ) ⟨hv, mem_univ _⟩ hb
  choose r hr using fun y => exists_hasSimpleResidue hθ (i y)
  obtain ⟨η, hη⟩ := exists_regularOneForm_of_coefficients (node := nodeY) (r := r)
    (c := fun φ y => coefficient (E.symm.trans φ) (i y) θ) (fun φ hφ ψ hψ y hyφ hyψ => by
      refine (coefficient_eq_mul_deriv (hmem hφ) (hmem hψ) (hsource hyφ) (hsource hyψ) θ).trans ?_
      have h1 : (E.symm.trans φ) (i y) = φ y := congrArg φ (hEs y)
      have h2 : (E.symm.trans ψ) ∘ (E.symm.trans φ).symm = ψ ∘ φ.symm :=
        funext fun w => congrArg ψ (hEs _)
      rw [h1, h2]) (fun φ hφ y hy => by
      have hcont := φ.continuousAt_symm (φ.map_source hy)
      rw [ContinuousAt, φ.left_inv hy] at hcont
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (φ.map_source hy)), mem_nhdsWithin_of_mem_nhds
        ((he.continuous.continuousAt.tendsto.comp hcont).eventually
          ((hfin.sdiff (t := {i y})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))]
        with v h1 h2 h3
      refine hdiff hφ v h2 fun h => h3 ⟨h, fun h4 => h1 ?_⟩
      rw [← φ.right_inv h2, he.injective h4]
      rfl) (fun φ hφ y hy => by
      have h1 := (hr y).tendsto_coefficient hθ (hmem hφ) (hsource hy)
      rw [show (E.symm.trans φ) (i y) = φ y from congrArg φ (hEs y)] at h1
      exact h1) (fun y hy => (hr y).unique (h0 y hy)) fun k => by
      obtain ⟨s, h1, h2⟩ := hn k
      rw [(hr _).unique h1, (hr _).unique h2]
  refine ⟨η, fun y hy hiy => ?_⟩
  have hφ : chartAt ℂ y ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := IsManifold.chart_mem_maximalAtlas y
  have hs := mem_chart_source ℂ y
  refine (isPullbackAt_iff hi hφ (hmem hφ) hs (hsource hs)
    (Eventually.of_forall fun z => congrArg (chartAt ℂ y) (hEs z))).2 (hη y hy ?_)
  exact (hdiff hφ _ ((chartAt ℂ y).map_source hs) (by rwa [(chartAt ℂ y).left_inv hs])).continuousAt

/-- **Gluing of regular differentials** of the parts of a partition, when the residues allow it. -/
theorem exists_forall_isPullbackAt {ι : Type*} {Y : ι → Type*} [∀ v, TopologicalSpace (Y v)]
    [∀ v, ChartedSpace ℂ (Y v)] [∀ v, RiemannSurface (Y v)] {i : ∀ v, Y v → X} [Finite κ]
    {κ' : ι → Type*} [∀ v, Finite (κ' v)] {nodeY : ∀ v, κ' v → Y v × Y v}
    (hi : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v)) (he : ∀ v, IsOpenEmbedding (i v))
    (hb : Bijective fun p : Σ v, Y v => i p.1 p.2) (η : ∀ v, regularOneForms (nodeY v))
    (hbr : ∀ v, ∀ y ∈ branches (nodeY v), i v y ∈ branches node)
    (hn : ∀ k v y v' y', i v y = (node k).1 → i v' y' = (node k).2 →
      ∃ r, HasSimpleResidue (η v : atlas ℂ (Y v) → ℂ → ℂ) y r ∧
        HasSimpleResidue (η v' : atlas ℂ (Y v') → ℂ → ℂ) y' (-r)) :
    ∃ θ : regularOneForms node, ∀ v y, i v y ∉ branches node →
      IsPullbackAt (i v) (η v : atlas ℂ (Y v) → ℂ → ℂ) (θ : atlas ℂ X → ℂ → ℂ) y := by
  have hfin : ∀ v, (branches (nodeY v)).Finite := fun v => (finite_range _).union (finite_range _)
  set s := (Equiv.ofBijective _ hb).symm
  have hs : ∀ v y, s (i v y) = ⟨v, y⟩ := fun v y => (Equiv.ofBijective _ hb).symm_apply_apply ⟨v, y⟩
  have hne : ∀ p : Σ v, Y v, Nonempty (Y p.1) := fun p => ⟨p.2⟩
  let E : ∀ p : Σ v, Y v, OpenPartialHomeomorph (Y p.1) X := fun p =>
    haveI := hne p
    (he p.1).toOpenPartialHomeomorph (i p.1)
  have hE : ∀ p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (E p) (E p).source := fun p =>
    (hi p.1).mdifferentiableOn
  have hEs : ∀ p y, (E p).symm (i p.1 y) = y := fun p y => (E p).left_inv (mem_univ y)
  have hmem : ∀ p {φ : OpenPartialHomeomorph X ℂ}, φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X →
      (E p).trans φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y p.1) := fun p _ hφ =>
    trans_mem_maximalAtlas (hE p) hφ
  have hsource : ∀ p {φ : OpenPartialHomeomorph X ℂ}, i p.1 p.2 ∈ φ.source →
      p.2 ∈ ((E p).trans φ).source := fun p _ hp => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hp⟩
  let c : OpenPartialHomeomorph X ℂ → X → ℂ := fun φ x =>
    coefficient ((E (s x)).trans φ) (s x).2 (η (s x).1 : atlas ℂ (Y (s x).1) → ℂ → ℂ)
  have hc : ∀ φ (p : Σ v, Y v), c φ (i p.1 p.2) =
      coefficient ((E p).trans φ) p.2 (η p.1 : atlas ℂ (Y p.1) → ℂ → ℂ) := fun φ p => by
    have : s (i p.1 p.2) = p := hs p.1 p.2
    simp only [c]
    rw [this]
  have hnear : ∀ {φ : OpenPartialHomeomorph X ℂ} (p : Σ v, Y v), i p.1 p.2 ∈ φ.source →
      ∀ᶠ w in 𝓝 (φ (i p.1 p.2)), w ∈ φ.target ∧ φ.symm w ∈ range (i p.1) := fun {φ} p hp => by
    have hcont := φ.continuousAt_symm (φ.map_source hp)
    rw [ContinuousAt, φ.left_inv hp] at hcont
    exact (φ.open_target.eventually_mem (φ.map_source hp)).and
      (hcont.eventually ((he p.1).isOpen_range.mem_nhds (mem_range_self p.2)))
  have hloc : ∀ {φ : OpenPartialHomeomorph X ℂ} (p : Σ v, Y v) {w : ℂ}, φ.symm w ∈ range (i p.1) →
      c φ (φ.symm w) = coefficient ((E p).trans φ) (((E p).trans φ).symm w)
        (η p.1 : atlas ℂ (Y p.1) → ℂ → ℂ) := fun {φ} p {w} hw => by
    obtain ⟨y, hy⟩ := hw
    have h1 : ((E p).trans φ).symm w = y := by
      rw [OpenPartialHomeomorph.coe_trans_symm, comp_apply, ← hy, hEs]
    rw [← hy, h1]
    exact hc φ ⟨p.1, y⟩
  have htarget : ∀ p {φ : OpenPartialHomeomorph X ℂ} {w : ℂ},
      w ∈ φ.target ∧ φ.symm w ∈ range (i p.1) → w ∈ ((E p).trans φ).target := fun p φ w hw => by
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨hw.1, (image_univ (f := i p.1)).superset hw.2⟩
  have hdiff : ∀ p {φ : OpenPartialHomeomorph X ℂ}, φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X →
      ∀ {w : ℂ}, (∀ᶠ w' in 𝓝 w, w' ∈ φ.target ∧ φ.symm w' ∈ range (i p.1)) →
      ((E p).trans φ).symm w ∉ branches (nodeY p.1) →
        DifferentiableAt ℂ (fun w => c φ (φ.symm w)) w := fun p {φ} hφ w hw hb => by
    exact (differentiableAt_coefficient (η p.1).2 (hmem p hφ) (htarget p hw.self_of_nhds)
      hb).congr_of_eventuallyEq (hw.mono fun w' hw' => hloc p hw'.2)
  choose r hr using fun p : Σ v, Y v => exists_hasSimpleResidue (η p.1).2 p.2
  obtain ⟨θ, hθ⟩ := exists_regularOneForm_of_coefficients (node := node) (c := c)
    (r := fun x => r (s x)) (fun φ hφ ψ hψ x hxφ hxψ => by
      obtain ⟨p, rfl⟩ := hb.2 x
      rw [hc, hc, coefficient_eq_mul_deriv (hmem p hφ) (hmem p hψ) (hsource p hxφ) (hsource p hxψ)]
      refine congrArg _ (EventuallyEq.deriv_eq ?_)
      filter_upwards [hnear p hxφ] with w hw
      obtain ⟨y, hy⟩ := hw.2
      change ψ (i p.1 ((E p).symm (φ.symm w))) = ψ (φ.symm w)
      rw [← hy, hEs]) (fun φ hφ x hx => by
      obtain ⟨p, rfl⟩ := hb.2 x
      have hpe : ((E p).trans φ) p.2 = φ (i p.1 p.2) := rfl
      have hcont := ((E p).trans φ).continuousAt_symm (((E p).trans φ).map_source (hsource p hx))
      rw [ContinuousAt, ((E p).trans φ).left_inv (hsource p hx), hpe] at hcont
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hnear p hx).eventually_nhds, mem_nhdsWithin_of_mem_nhds
          (hcont.eventually (((hfin p.1).sdiff (t := {p.2})).isClosed.isOpen_compl.mem_nhds
            fun h => h.2 rfl))] with w h1 h2 h3
      refine hdiff p hφ h2 fun h => h3 ⟨h, fun h4 => h1 ?_⟩
      rw [← ((E p).trans φ).right_inv (htarget p h2.self_of_nhds), h4]
      rfl) (fun φ hφ x hx => by
      obtain ⟨p, rfl⟩ := hb.2 x
      rw [show s (i p.1 p.2) = p from hs p.1 p.2]
      refine ((hr p).tendsto_coefficient (η p.1).2 (hmem p hφ) (hsource p hx)).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear p hx)] with w hw
      rw [hloc p hw.2]
      rfl) (fun x hx => by
      obtain ⟨p, rfl⟩ := hb.2 x
      rw [show s (i p.1 p.2) = p from hs p.1 p.2]
      exact (hr p).unique (hasSimpleResidue_of_notMem (η p.1).2 fun h => hx (hbr _ _ h)))
      fun k => by
      obtain ⟨p, hp⟩ := hb.2 (node k).1
      obtain ⟨q, hq⟩ := hb.2 (node k).2
      obtain ⟨t, h1, h2⟩ := hn k p.1 p.2 q.1 q.2 hp hq
      rw [← hp, ← hq, show s (i p.1 p.2) = p from hs p.1 p.2,
        show s (i q.1 q.2) = q from hs q.1 q.2, (hr p).unique h1, (hr q).unique h2]
  refine ⟨θ, fun v y hy => ?_⟩
  have hφ : chartAt ℂ (i v y) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
    IsManifold.chart_mem_maximalAtlas _
  have hx := mem_chart_source ℂ (i v y)
  have hsy := hsource ⟨v, y⟩ hx
  refine (isPullbackAt_iff (hi v) (hmem ⟨v, y⟩ hφ) hφ hsy hx EventuallyEq.rfl).2 ?_
  rw [hθ _ hy (hdiff ⟨v, y⟩ hφ (hnear ⟨v, y⟩ hx).eventually_nhds.self_of_nhds
    fun h => hy ?_).continuousAt]
  · exact (hc _ ⟨v, y⟩).symm
  · exact hbr v y (((E ⟨v, y⟩).trans (chartAt ℂ (i v y))).left_inv hsy ▸ h :)

end RiemannSurface
