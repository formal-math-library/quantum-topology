/-
Lifts of maps to the charts of orbifolds.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.IntegrationCycle
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Point

/-!
# Lifts to the charts of an orbifold

Two holomorphic lifts of a map to a chart of an orbifold differ by an element of the group of the
chart.  A homeomorphism that lifts to the charts is an automorphism of the orbifold.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.IsLift`: lifts to charts at their centres.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_forall_act_eq`: uniqueness of lifts.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.isCompatible`: charts that are compatible with an
  atlas are compatible.
* `StableMappingClass.Moduli.OrbifoldChart.IsChartOf.mapHomeomorph`: automorphisms carry charts to
  charts.
-/

open Set Filter Topology Metric Function

noncomputable section

namespace StableMappingClass.Moduli

/-- **The identity theorem** on convex sets: two holomorphic maps of a convex open set that agree on
an open part of it are equal. -/
theorem eqOn_of_convex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f g : E → F} {W : Set E}
    (hW : IsOpen W) (hc : Convex ℝ W) (hf : DifferentiableOn ℂ f W) (hg : DifferentiableOn ℂ g W)
    {p : E} (hp : p ∈ W) (h : f =ᶠ[𝓝 p] g) : EqOn f g W := by
  intro v hv
  let l : ℂ → E := fun t => p + t • (v - p)
  have hl : Differentiable ℂ l := (differentiable_id.smul_const _).const_add p
  have hT : IsPreconnected (l ⁻¹' W) := Convex.isPreconnected ((hc.translate_preimage_right p
    ).linear_preimage ((LinearMap.toSpanSingleton ℂ E (v - p)).restrictScalars ℝ))
  have ha {k : E → F} (hk : DifferentiableOn ℂ k W) : AnalyticOnNhd ℂ (k ∘ l) (l ⁻¹' W) :=
    (hk.comp hl.differentiableOn fun _ ht => ht).analyticOnNhd (hW.preimage hl.continuous)
  have key := (ha hf).eqOn_of_preconnected_of_eventuallyEq (ha hg) hT (z₀ := 0)
    (by simpa [l] using hp) ((hl.continuous.tendsto' 0 p (by simp [l])).eventually h)
  simpa [l] using key (x := 1) (by simpa [l] using hv)

universe u

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

namespace OrbifoldChart

/-- **Uniqueness of lifts.**  Two holomorphic lifts of a map to a chart differ by an element of its
group. -/
theorem exists_forall_act_eq (c : OrbifoldChart d X) {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    (hWc : Convex ℝ W) {φ ψ : (Fin d → ℂ) → Fin d → ℂ} (hφ : DifferentiableOn ℂ φ W)
    (hψ : DifferentiableOn ℂ ψ W) (hφs : MapsTo φ W c.source) (hψs : MapsTo ψ W c.source)
    (h : EqOn (c.toFun ∘ φ) (c.toFun ∘ ψ) W) : ∃ γ, ∀ v ∈ W, c.act γ (φ v) = ψ v := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, fun _ hv => hv.elim⟩
  have := hne.to_subtype
  have := hW.locallyCompactSpace
  obtain ⟨γ, ⟨p, hp⟩, hpγ⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun γ : c.G => {v : W | c.act γ (φ v) = ψ v})
    (fun γ => isClosed_eq ((c.act γ).continuous.comp (continuousOn_iff_continuous_domRestrict.1
      hφ.continuousOn)) (continuousOn_iff_continuous_domRestrict.1 hψ.continuousOn))
    (eq_univ_of_forall fun v => mem_iUnion.2 ((c.eq_iff _ (hφs v.2) _ (hψs v.2)).1 (h v.2)))
  refine ⟨γ, eqOn_of_convex hW hWc ((c.act γ).differentiable.comp_differentiableOn hφ) hψ hp ?_⟩
  have := hW.isOpenEmbedding_subtypeVal.image_mem_nhds.2 (mem_interior_iff_mem_nhds.1 hpγ)
  filter_upwards [this]
  rintro _ ⟨v, hv, rfl⟩
  exact hv

/-- **Compatibility through a third chart.**  If the chart `c` lifts, near some points of every open
set, to charts that are compatible with `c''`, then it is compatible with `c''` itself. -/
theorem isCompatible_of_exists_lift {c c'' : OrbifoldChart d X}
    (h : ∀ U ⊆ c.source, IsOpen U → U.Nonempty → ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
      ∃ (c' : OrbifoldChart d X) (φ : (Fin d → ℂ) → Fin d → ℂ), c'.IsCompatible c'' ∧
        DifferentiableOn ℂ φ W ∧ MapsTo φ W c'.source ∧ EqOn (c'.toFun ∘ φ) c.toFun W) :
    c.IsCompatible c'' := by
  intro U hU hUo hne hmap
  obtain ⟨U', hU', hU'o, hU'ne, hinj⟩ := c.exists_injOn hU hUo hne
  obtain ⟨W, hW, hWo, hWne, c', φ, hc', hφ, hφs, hφe⟩ := h U' (hU'.trans hU) hU'o hU'ne
  have hφi : InjOn φ W := fun v hv w hw hvw => hinj (hW hv) (hW hw)
    ((hφe hv).symm.trans ((congrArg c'.toFun hvw).trans (hφe hw)))
  obtain ⟨V, hV, hVo, ⟨_, hp⟩, ψ, hψ, hψi, hψs, hψe⟩ := hc' (φ '' W) (image_subset_iff.2 hφs)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hWo hφ.continuousOn hφi) (hWne.image φ) (by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_of_eq_of_mem (hφe hv) (hmap (hU' (hW hv))))
  obtain ⟨v, hv, rfl⟩ := hV hp
  exact ⟨W ∩ φ ⁻¹' V, inter_subset_left.trans (hW.trans hU'),
    hφ.continuousOn.isOpen_inter_preimage hWo hVo, ⟨v, hv, hp⟩, ψ ∘ φ,
    hψ.comp (hφ.mono inter_subset_left) fun _ h => h.2,
    fun v hv w hw h => hφi hv.1 hw.1 (hψi hv.2 hw.2 h), fun w hw => hψs hw.2,
    fun w hw => (hψe hw.2).trans (hφe hw.1)⟩

/-- The germ of `φ` at `0` is a **lift** of the map `F` from the chart `c` to the chart `c'`. -/
structure IsLift {d' : ℕ} {Y : Type*} [TopologicalSpace Y] (c : OrbifoldChart d X)
    (c' : OrbifoldChart d' Y) (F : X → Y) (φ : (Fin d → ℂ) → Fin d' → ℂ) : Prop where
  map_zero : φ 0 = 0
  differentiableAt : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ φ v
  apply_eq : ∀ᶠ v in 𝓝 0, c'.toFun (φ v) = F (c.toFun v)

/-- A lift is a holomorphic map of a ball. -/
theorem IsLift.exists_ball {d' : ℕ} {Y : Type*} [TopologicalSpace Y] {c : OrbifoldChart d X}
    {c' : OrbifoldChart d' Y} {F : X → Y} {φ : (Fin d → ℂ) → Fin d' → ℂ} (h : c.IsLift c' F φ) :
    ∃ r > 0, ball 0 r ⊆ c.source ∧ DifferentiableOn ℂ φ (ball 0 r) ∧
      MapsTo φ (ball 0 r) c'.source ∧ EqOn (c'.toFun ∘ φ) (F ∘ c.toFun) (ball 0 r) := by
  have hc := h.differentiableAt.self_of_nhds.continuousAt.tendsto
  rw [h.map_zero] at hc
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.isOpen_source.eventually_mem c.zero_mem).and (h.differentiableAt.and
      ((hc.eventually (c'.isOpen_source.eventually_mem c'.zero_mem)).and h.apply_eq)))
  exact ⟨r, hr, fun v hv => (hb v hv).1, fun v hv => (hb v hv).2.1.differentiableWithinAt,
    fun v hv => (hb v hv).2.2.1, fun v hv => (hb v hv).2.2.2⟩

end OrbifoldChart

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- Charts that are compatible with an atlas are compatible. -/
theorem IsOrbifoldAtlas.isCompatible (h : IsOrbifoldAtlas weight chart) {c c' : OrbifoldChart d X}
    (hc : ∀ x, c.IsCompatible (chart x)) (hc' : ∀ x, (chart x).IsCompatible c') :
    c.IsCompatible c' :=
  OrbifoldChart.isCompatible_of_exists_lift fun U hU hUo ⟨v, hv⟩ => by
    obtain ⟨W, hW, hWo, hWne, φ, hφ, -, hφs, hφe⟩ := hc (c.toFun v)
      (U ∩ c.toFun ⁻¹' (chart (c.toFun v)).target) (inter_subset_left.trans hU)
      ((c.continuousOn.mono hU).isOpen_inter_preimage hUo (chart _).isOpen_target)
      ⟨v, hv, 0, (chart _).zero_mem, h.apply_zero _⟩ fun _ hu => hu.2
    exact ⟨W, hW.trans inter_subset_left, hWo, hWne, _, φ, hc' _, hφ, hφs, hφe⟩

/-- The charts of an atlas are charts of it. -/
theorem IsOrbifoldAtlas.isChartOf (h : IsOrbifoldAtlas weight chart) (x : X) :
    (chart x).IsChartOf weight chart :=
  ⟨h.compatible x, fun y => h.compatible y x, h.weight_eq x⟩

/-- **Automorphisms of an orbifold.**  A homeomorphism that lifts to the charts carries the charts
to charts, if it respects the weights. -/
theorem OrbifoldChart.IsChartOf.mapHomeomorph (h : IsOrbifoldAtlas weight chart) (F : X ≃ₜ X)
    (hw : ∀ x, weight (F x) = weight x) (hF : ∀ x, ∃ φ, (chart x).IsLift (chart (F x)) F φ)
    (hF' : ∀ x, ∃ φ, (chart x).IsLift (chart (F.symm x)) F.symm φ) {c : OrbifoldChart d X}
    (hc : c.IsChartOf weight chart) : (c.mapHomeomorph F).IsChartOf weight chart := by
  have key {F : X ≃ₜ X} (hF : ∀ x, ∃ φ, (chart x).IsLift (chart (F x)) F φ) {c : OrbifoldChart d X}
      (hc : c.IsChartOf weight chart) (y : X) : (c.mapHomeomorph F).IsCompatible (chart y) := by
    refine isCompatible_of_exists_lift fun U hU hUo ⟨v, hv⟩ => ?_
    obtain ⟨φ, hφ⟩ := hF (c.toFun v)
    obtain ⟨r, hr, hrs, hφd, hφs, hφe⟩ := hφ.exists_ball
    obtain ⟨W, hW, hWo, ⟨w, hw⟩, ψ, hψ, -, hψs, hψe⟩ := hc.compatible (c.toFun v)
      (U ∩ c.toFun ⁻¹' ((chart (c.toFun v)).toFun '' ball 0 r)) (inter_subset_left.trans hU)
      ((c.continuousOn.mono hU).isOpen_inter_preimage hUo
        ((chart _).isOpen_image _ hrs isOpen_ball))
      ⟨v, hv, 0, mem_ball_self hr, h.apply_zero _⟩ fun _ hu => image_mono hrs hu.2
    obtain ⟨u, hu, huw⟩ := (hW hw).2
    obtain ⟨γ, rfl⟩ := ((chart _).eq_iff _ (hψs hw) u (hrs hu)).1 ((hψe hw).trans huw.symm)
    refine ⟨W ∩ (fun v => (chart _).act γ (ψ v)) ⁻¹' ball 0 r,
      inter_subset_left.trans (hW.trans inter_subset_left),
      (((chart _).act γ).continuous.comp_continuousOn hψ.continuousOn).isOpen_inter_preimage hWo
        isOpen_ball, ⟨w, hw, hu⟩, chart (F (c.toFun v)), fun v => φ ((chart _).act γ (ψ v)),
      h.compatible _ y, hφd.comp (((chart _).act γ).differentiable.comp_differentiableOn
        (hψ.mono inter_subset_left)) fun _ h => h.2, fun v hv => hφs hv.2, fun v hv => ?_⟩
    refine (hφe hv.2).trans (congrArg F (Eq.trans ?_ (hψe hv.1)))
    exact (((chart _).eq_iff _ (hψs hv.1) _ ((chart _).act_mem γ _ (hψs hv.1))).2 ⟨γ, rfl⟩).symm
  refine ⟨key hF hc, fun y U hU hUo hne hmap => ?_, fun v hv => (hw _).trans (hc.weight_eq v hv)⟩
  obtain ⟨W, hW, hWo, hWne, φ, hφ, hφi, hφs, hφe⟩ := h.isCompatible (key hF' (h.isChartOf y))
    hc.compatible' U hU hUo hne fun u hu => by
      obtain ⟨v, hv, hvu⟩ := hmap hu
      exact ⟨v, hv, F.eq_symm_apply.2 hvu⟩
  exact ⟨W, hW, hWo, hWne, φ, hφ, hφi, hφs, fun w hw => F.eq_symm_apply.1 (hφe hw)⟩

end StableMappingClass.Moduli
