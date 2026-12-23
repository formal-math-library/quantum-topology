/-
Test points for regular differentials.
-/
import Canon.Lemmas.GromovWitten.Functions.Pairing
import Canon.Lemmas.GromovWitten.Hodge.Dimension
import Canon.Lemmas.GromovWitten.Hodge.Duality
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints

/-!
# Test points

The dimension of the functions with simple poles at given points of a connected glued surface and
the rank of the values of the regular differentials there add up to one more than the number of
points.  In every set in which only the zero differential vanishes there are points at which the
values are coordinates on the space of regular differentials.

## Main results

* `RiemannSurface.finrank_polarFunctions_add_finrank_regularValues`.
* `RiemannSurface.exists_regularValues_bijective`.
-/

open Filter Set Topology Metric StableMappingClass.Moduli Module
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {node : κ → X × X} {p : ι → X}

omit [Fintype κ] in
/-- On a connected glued surface the functions without residues are constant off the points. -/
theorem finrank_ker_residueMap
    (hconn : ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y)))
    (hpb : ∀ j, p j ∉ branches node) : finrank ℂ (LinearMap.ker (residueMap node p)) = 1 := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hval : ∀ (c : ConnectedComponents X → ℂ) x, x ∉ range p →
      (componentFunctions p c : X → ℂ) x = c x := fun c x hx =>
    indicator_of_mem (s := (range p)ᶜ) hx fun y : X => c y
  have hbr : ∀ k, (node k).1 ∉ range p ∧ (node k).2 ∉ range p := fun k =>
    ⟨fun ⟨j, hj⟩ => hpb j (hj ▸ Or.inl ⟨k, rfl⟩), fun ⟨j, hj⟩ => hpb j (hj ▸ Or.inr ⟨k, rfl⟩)⟩
  have hone : (componentFunctions p fun _ => 1 : X → ℂ) ∈ polarFunctions node p :=
    ⟨(componentFunctions p fun _ => 1).2.1, (componentFunctions p fun _ => 1).2.2.1,
      (componentFunctions p fun _ => 1).2.2.2.1, fun k => by
        rw [hval _ _ (hbr k).1, hval _ _ (hbr k).2]⟩
  have hker : (⟨_, hone⟩ : polarFunctions node p) ∈ LinearMap.ker (residueMap node p) :=
    (range_componentFunctions (p := p)).le (LinearMap.mem_range_self _ fun _ => 1)
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quot fun x y => ∃ k, node k = (x, y)))
  obtain ⟨x₀, -⟩ := Quot.exists_rep q
  obtain ⟨y₀, -, hy₀⟩ := exists_mem_connectedComponent_notMem (finite_range p) x₀
  refine finrank_eq_one (⟨⟨_, hone⟩, hker⟩ : LinearMap.ker (residueMap node p)) (fun h => ?_)
    fun F => ?_
  · have h1 := congrFun (congrArg (fun F : LinearMap.ker (residueMap node p) => (F.1 : X → ℂ)) h) y₀
    simp only [hval _ _ hy₀] at h1
    exact one_ne_zero h1
  -- a function without residues is given by values on the components, which agree at the pairs
  obtain ⟨c, hc⟩ := (range_componentFunctions (p := p)).ge
    (show (⟨F.1, polarFunctions_le_unglued F.1.2⟩ : polarFunctions (κ := Empty) Empty.elim p) ∈ _
      from F.2)
  have hF : (componentFunctions p c : X → ℂ) = F.1 := congrArg Subtype.val hc
  have hpair : ∀ k, c (node k).1 = c (node k).2 := fun k => by
    rw [← hval c _ (hbr k).1, ← hval c _ (hbr k).2, hF]
    exact F.1.2.2.2.2 k
  let f : (Quot fun x y => ∃ k, node k = (x, y)) → ℂ := Quot.lift (fun x => c x) (by
    rintro x y ⟨k, hk⟩
    simpa [hk] using hpair k)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_isOpen_fiber).2 fun z => ?_
    show IsOpen ((fun x : X => c x) ⁻¹' {z})
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
    rwa [mem_preimage, show (y : ConnectedComponents X) = x from
      ConnectedComponents.coe_eq_coe'.2 hy]
  refine ⟨c x₀, Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
  by_cases hx : x ∈ range p
  · obtain ⟨j, rfl⟩ := hx
    exact (((c x₀) • (⟨_, hone⟩ : polarFunctions node p)).2.2.1 j).trans (F.1.2.2.1 j).symm
  · rw [← hF, hval c x hx]
    show c x₀ * (componentFunctions p fun _ => 1 : X → ℂ) x = c x
    rw [hval _ x hx, mul_one]
    exact hf.apply_eq_of_isPreconnected isPreconnected_univ (x := Quot.mk _ x₀) (y := Quot.mk _ x)
      (mem_univ _) (mem_univ _)

/-- **The dimension of the functions with simple poles** at `N` points is `N + 1` less the rank of
the values of the regular differentials there. -/
theorem finrank_polarFunctions_add_finrank_regularValues
    (hconn : ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y)))
    (hinj : Function.Injective (Sum.elim p fun s : κ × Bool =>
      if s.2 then (node s.1).2 else (node s.1).1)) :
    finrank ℂ (polarFunctions node p) + finrank ℂ (LinearMap.range (regularValues node p)) =
      Fintype.card ι + 1 := by
  classical
  have hpb : ∀ j, p j ∉ branches node := by
    rintro j (⟨k, hk⟩ | ⟨k, hk⟩)
    · simpa using hinj (a₁ := .inl j) (a₂ := .inr (k, false)) (by simpa using hk.symm)
    · simpa using hinj (a₁ := .inl j) (a₂ := .inr (k, true)) (by simpa using hk.symm)
  let T : (ι → ℂ) →ₗ[ℂ] Dual ℂ (polarFunctions node p) :=
    (residueMap node p).dualMap ∘ₗ (dotProductEquiv ℂ ι).toLinearMap
  have hT : LinearMap.range (regularValues node p) = LinearMap.ker T := by
    ext v
    rw [LinearMap.mem_range, exists_regularValues_eq_iff hinj, LinearMap.mem_ker, LinearMap.ext_iff]
    refine forall_congr' fun F => ?_
    rw [show T v F = ∑ j, v j * residueMap node p F j from rfl]
    simp only [mul_comm, LinearMap.zero_apply]
  have h1 := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range, Module.finrank_pi, ← hT] at h1
  have h2 := (residueMap node p).finrank_range_add_finrank_ker
  rw [finrank_ker_residueMap hconn hpb] at h2
  omega

/-- In a set of functionals that separates the points of a finite-dimensional space there are
coordinates. -/
theorem exists_bijective_of_separating {V Y : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ev : Y → Dual ℂ V) {T : Set Y}
    (hT : ∀ v, (∀ x ∈ T, ev x v = 0) → v = 0) :
    ∃ y : Fin (finrank ℂ V) → Y, Function.Injective y ∧ (∀ i, y i ∈ T) ∧
      Function.Bijective fun v i => ev (y i) v := by
  have htop : Submodule.span ℂ (ev '' T) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (ev '' T)),
      show (Submodule.span ℂ (ev '' T)).dualCoannihilator = ⊥ from ?_,
      Submodule.dualAnnihilator_bot]
    exact (Submodule.eq_bot_iff _).2 fun f hf => hT f fun x hx =>
      (Submodule.mem_dualCoannihilator f).1 hf _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  obtain ⟨b, hbA, hspan, hli⟩ := exists_linearIndependent ℂ (ev '' T)
  have : Fintype b := @Fintype.ofFinite _ hli.finite
  choose y hy hyb using hbA
  have hb : Submodule.span ℂ (range ((↑) : b → Dual ℂ V)) = ⊤ := by
    rw [Subtype.range_coe, hspan, htop]
  let B := Basis.mk hli hb.ge
  have hcard : Fintype.card b = finrank ℂ V := by
    rw [← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis B]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => y (σ i).2, fun i j hij => σ.injective (Subtype.ext ?_), fun i => hy (σ i).2, ?_⟩
  · rw [← hyb (σ i).2, ← hyb (σ j).2]
    exact congrArg ev hij
  have hinj : Function.Injective fun v i => ev (y (σ i).2) v := fun f g hfg => by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ (f - g)).1 fun φ => ?_)
    rw [← B.sum_repr φ, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun ψ _ => ?_
    have h := congrFun hfg (σ.symm ψ)
    simp only [Equiv.apply_symm_apply, hyb ψ.2] at h
    rw [LinearMap.smul_apply, Basis.mk_apply, map_sub, h, sub_self, smul_zero]
  exact ⟨hinj, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := LinearMap.pi fun i => ev (y (σ i).2))
    (by rw [Module.finrank_pi, Fintype.card_fin])).1 hinj)⟩

omit [CompactSpace X] [Fintype κ] in
/-- A regular differential is meromorphic. -/
theorem isMeromorphicFamily_of_mem_regularOneForms [Finite κ] {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms node) : IsMeromorphicFamily θ := by
  refine ⟨fun x => ?_, fun e e' => (hθ.1 e e').2.2⟩
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  have hd : ∀ᶠ z in 𝓝[≠] (chartAt ℂ x x), DifferentiableAt ℂ (θ (chartMem x)) z := by
    filter_upwards [(tendsto_chartAt_symm_punctured x).eventually (mem_nhdsWithin_of_mem_nhds
        ((hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      (tendsto_chartAt_symm_punctured x).eventually self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
      with z hz hne hzt
    exact differentiableAt_of_mem_regularOneForms hθ (chartMem x) hzt fun hb => hz ⟨hb, hne⟩
  obtain ⟨r, hr⟩ : ∃ r, HasSimpleResidue θ x r := by
    by_cases hx : x ∈ branches node
    · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hx
      exacts [⟨_, (hθ.2 k).choose_spec.1⟩, ⟨_, (hθ.2 k).choose_spec.2⟩]
    · have hc := (differentiableAt_of_mem_regularOneForms hθ (chartMem x) (mem_chart_target ℂ x)
        (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).continuousAt
      exact ⟨_, (((continuousAt_id.sub continuousAt_const).mul hc).tendsto.mono_left
        nhdsWithin_le_nhds : Tendsto (fun z => (z - chartAt ℂ x x) * θ (chartMem x) z) _ _)⟩
  obtain ⟨G, hG, -, hθG⟩ := GromovWitten.exists_eq_div_of_tendsto hd hr
  exact (hG.meromorphicAt.div (by fun_prop)).congr hθG.symm

omit [CompactSpace X] [Fintype κ] in
/-- A regular differential which vanishes on an open set meeting every component is zero. -/
theorem eq_zero_of_mem_regularOneForms [Finite κ] {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms node) {U : Set X} (hU : IsOpen U)
    (hmeet : ∀ x, (U ∩ connectedComponent x).Nonempty)
    (h : ∀ x ∈ U \ branches node, θ (chartMem x) (chartAt ℂ x x) = 0) : θ = 0 := by
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  have hfam := isMeromorphicFamily_of_mem_regularOneForms hθ
  have hopen : IsOpen {y | formOrder θ y = ⊤} :=
    isOpen_iff_mem_nhds.2 fun y hy => (hfam.eventually_formOrder y).1 hy
  have hclosed : IsClosed {y | formOrder θ y = ⊤} :=
    ⟨isOpen_iff_mem_nhds.2 fun y hy => ((hfam.eventually_formOrder y).2 hy).mono fun z hz hzy => by
      rcases eq_or_ne z y with rfl | hne
      · exact hy hzy
      · simp [hz hne] at hzy⟩
  -- the coefficient in any chart vanishes where the value does
  have hchart : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      θ (chartMem (e.1.symm z)) (chartAt ℂ (e.1.symm z) (e.1.symm z)) = 0 → θ e z = 0 :=
    fun e z hz h0 => by
      rw [(hθ.1 (chartMem (e.1.symm z)) e).2.2 z (by simp [hz])]
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [h0, zero_mul]
  have htop : ∀ x, formOrder θ x = ⊤ := fun x => by
    obtain ⟨u, hu, hux⟩ := hmeet x
    refine (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (x := u) ?_)
      (by rw [← connectedComponent_eq hux]; exact mem_connectedComponent)
    refine meromorphicOrderAt_eq_top_iff.2 ?_
    filter_upwards [(tendsto_chartAt_symm_punctured u).eventually (mem_nhdsWithin_of_mem_nhds
        ((hfin.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      (tendsto_chartAt_symm_punctured u).eventually self_mem_nhdsWithin,
      (tendsto_chartAt_symm_punctured u).eventually (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu)),
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ u).open_target.mem_nhds (mem_chart_target ℂ u))]
      with z hz hne hzU hzt
    exact hchart (chartMem u) z hzt (h _ ⟨hzU, fun hb => hz ⟨hb, hne⟩⟩)
  funext e z
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node)ᶜ
  · refine hchart e z hz.1 ?_
    set x := e.1.symm z
    have hc := (differentiableAt_of_mem_regularOneForms hθ (chartMem x) (mem_chart_target ℂ x)
      (by rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]; exact hz.2)).continuousAt
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_const_nhds (x := (0 : ℂ))).congr' ((meromorphicOrderAt_eq_top_iff.1 (htop x)).mono
        fun w hw => hw.symm))
  · exact (hθ.1 e e).2.1 hz

/-- **Test points for regular differentials.**  Points at which the values are coordinates on the
space of regular differentials, in an open set meeting every component. -/
theorem exists_regularValues_bijective {U : Set X} (hU : IsOpen U)
    (hmeet : ∀ x, (U ∩ connectedComponent x).Nonempty) :
    ∃ y : Fin (finrank ℂ (regularOneForms node)) → X, Function.Injective y ∧
      (∀ i, y i ∈ U \ branches node) ∧ Function.Bijective (regularValues node y) :=
  exists_bijective_of_separating
    (fun x => (LinearMap.proj ()).comp (regularValues node fun _ : Unit => x)) fun θ h =>
      Subtype.ext (eq_zero_of_mem_regularOneForms θ.2 hU hmeet h)

end RiemannSurface
