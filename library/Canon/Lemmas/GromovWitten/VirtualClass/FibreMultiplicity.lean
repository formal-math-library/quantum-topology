/-
The multiplicities of a holomorphic map to the sphere in a fibre.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GenericExistence

/-!
# Multiplicities in a fibre

A holomorphic map `f` of a compact Riemann surface to the sphere, all but finitely many of whose
fibres have `d` points, takes the value `∞`, if only at finitely many points, exactly `d` times,
counted with multiplicity.  So it is unramified over `∞` when `d` points lie over `∞`.

## Main results

* `GromovWitten.FixedMaps.sum_order_coordinate`: the number of poles.
* `GromovWitten.FixedMaps.order_coordinate_eq_neg_one`: simple poles.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The components on which a map is not constant are open and closed. -/
theorem isClopen_setOf_not_const {Z : Type*} (f : Y → Z) :
    IsClopen {x | ¬ ∀ y ∈ connectedComponent x, f y = f x} := by
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  have h : {x | ¬ ∀ y ∈ connectedComponent x, f y = f x} = ConnectedComponents.mk ⁻¹'
      (ConnectedComponents.mk '' {x | ¬ ∀ y ∈ connectedComponent x, f y = f x}) := by
    refine (subset_preimage_image _ _).antisymm ?_
    rintro x ⟨y, hy, hxy⟩ h
    refine hy fun z hz => ?_
    rw [ConnectedComponents.coe_eq_coe] at hxy
    rw [hxy] at hz
    rw [h z hz, h y (by rw [← hxy]; exact mem_connectedComponent)]
  rw [h]
  exact (isClopen_discrete _).preimage ConnectedComponents.continuous_coe

variable [RiemannSurface Y] {f : Y → OnePoint ℂ}

/-- A holomorphic map to the sphere is locally constant where its coordinate is. -/
theorem eq_of_order_sub_eq_top (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {a : ℂ} {x : Y}
    (h : RiemannSurface.order (fun y => coordinate (f y) - a) x = ⊤) :
    ∀ y ∈ connectedComponent x, f y = f x := by
  have hm : RiemannSurface.MeromorphicOn (fun y => coordinate (f y) - a) univ := fun y _ =>
    (order_coordinate hf y).1.sub (MeromorphicAt.const _ _)
  have hT : MapsTo f (connectedComponent x) {(a : OnePoint ℂ), ∞} := fun y hy => by
    have hc := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
    rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hc
    refine (toFinite ({(a : OnePoint ℂ), ∞} : Set (OnePoint ℂ))).isClosed.mem_of_tendsto
      (((hf y).continuousAt.tendsto.comp hc).mono_left
        (nhdsWithin_le_nhds (s := {chartAt ℂ y y}ᶜ))) ?_
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 ((isClopen_setOf_order_eq_top
      hm).connectedComponent_subset h hy)] with w hw
    simp only [comp_apply, sub_eq_zero] at hw ⊢
    by_cases h : f ((chartAt ℂ y).symm w) = ∞
    · exact Or.inr h
    · exact Or.inl (by rw [← hw, coe_coordinate h])
  obtain ⟨q, -, hq⟩ := isPreconnected_connectedComponent.eqOn_const_of_mapsTo
    (toFinite _).isDiscrete hf.continuous.continuousOn hT ⟨∞, Or.inr rfl⟩
  exact fun y hy => (hq hy).trans (hq mem_connectedComponent).symm

variable [CompactSpace Y]

omit [RiemannSurface Y] in
/-- A component that meets a finite fibre is not contracted. -/
theorem not_const_of_finite {q : OnePoint ℂ} (h : (f ⁻¹' {q}).Finite) {x : Y} (hx : f x = q) :
    ¬ ∀ y ∈ connectedComponent x, f y = f x := fun hc => by
  obtain ⟨P, hP, hPc⟩ := exists_finset_ncard_component h.toFinset 1
  obtain ⟨y, hyP, hy⟩ := nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.1 (hPc x))
  exact Finset.disjoint_left.1 hP hyP (h.mem_toFinset.2 ((hc y hy).trans hx))

/-- The points over `∞`, if finitely many, are poles. -/
theorem order_coordinate_neg (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (h : (f ⁻¹' {∞}).Finite) {x : Y}
    (hx : f x = ∞) : RiemannSurface.order (fun y => coordinate (f y)) x < 0 :=
  (order_coordinate hf x).2 hx fun ht => not_const_of_finite h hx <|
    eq_of_order_sub_eq_top hf (a := 0) (by simpa using ht)

/-- On a closed part where a meromorphic function is nowhere locally zero, its zeros and poles are
finitely many. -/
theorem finite_order_ne_zero {G : Y → ℂ} (hG : RiemannSurface.MeromorphicOn G univ) {K : Set Y}
    (hK : IsClosed K) (hne : ∀ x ∈ K, RiemannSurface.order G x ≠ ⊤) :
    {x ∈ K | RiemannSurface.order G x ≠ 0}.Finite := by
  obtain ⟨t, -, ht⟩ := hK.isCompact.elim_nhds_subcover _
    fun x hx => eventually_order_eq_zero hG (hne x hx)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht hy.1)
  by_contra hyt
  exact hy.2 (hx fun h => hyt (h ▸ hxt))

/-- **The number of poles**: a map whose general fibres have `d` points has `d` poles, counted with
multiplicity, if they are finitely many. -/
theorem sum_order_coordinate (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {d : ℕ}
    (hd : {q | (f ⁻¹' {q}).ncard ≠ d}.Finite) (h : (f ⁻¹' {∞}).Finite) :
    ∑ x ∈ h.toFinset, (RiemannSurface.order (fun y => coordinate (f y)) x).untop₀ = -d := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  set K := {x | ¬ ∀ y ∈ connectedComponent x, f y = f x} with hKdef
  have hK : IsClopen K := isClopen_setOf_not_const f
  have hm (a : ℂ) : RiemannSurface.MeromorphicOn (fun y => coordinate (f y) - a) univ :=
    fun y _ => (order_coordinate hf y).1.sub (MeromorphicAt.const _ _)
  have hne (a : ℂ) : ∀ x ∈ K, RiemannSurface.order (fun y => coordinate (f y) - a) x ≠ ⊤ :=
    fun x hx h => hx (eq_of_order_sub_eq_top hf h)
  have hneg : ∀ p ∈ h.toFinset, RiemannSurface.order (fun y => coordinate (f y)) p < 0 :=
    fun p hp => order_coordinate_neg hf h (h.mem_toFinset.1 hp)
  have hhol : ∀ x ∉ h.toFinset, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => coordinate (f y)) x :=
    fun x hx => mdifferentiableAt_coordinate (hf x) fun h' => hx (h.mem_toFinset.2 h')
  -- the critical points, and the values of the components where the map is constant
  have hcrit : {x ∈ K | RiemannSurface.order
      (fun y => coordinate (f y) - coordinate (f x)) x ≠ 1}.Finite := by
    refine (finite_iUnion fun c : ConnectedComponents Y => ?_ :
      (⋃ c : ConnectedComponents Y, {x ∈ K | ConnectedComponents.mk x = c ∧
        RiemannSurface.order (fun y => coordinate (f y) - coordinate (f x)) x ≠ 1}).Finite).subset
      fun x hx => mem_iUnion.2 ⟨_, hx.1, rfl, hx.2⟩
    rcases eq_empty_or_nonempty {x ∈ K | ConnectedComponents.mk x = c ∧
      RiemannSurface.order (fun y => coordinate (f y) - coordinate (f x)) x ≠ 1} with he | ⟨x, hx⟩
    · rw [he]
      exact finite_empty
    · refine (finite_order_sub_ne_one hhol hneg (hne _ x hx.1)).subset fun y hy => ⟨?_, hy.2.2⟩
      rw [← ConnectedComponents.coe_eq_coe', hy.2.1, hx.2.1]
  have hconst : (f '' Kᶜ).Finite := by
    refine (finite_range fun c : ConnectedComponents Y => f (componentPoint c)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, not_not.1 hx _ ?_⟩
    rw [← ConnectedComponents.coe_eq_coe']
    exact surjInv_eq ConnectedComponents.surjective_coe _
  obtain ⟨a, ha⟩ := (((hd.preimage (f := ((↑) : ℂ → OnePoint ℂ)) coe_injective.injOn).union
    (hcrit.image fun x => coordinate (f x))).union
      (hconst.preimage (f := ((↑) : ℂ → OnePoint ℂ)) coe_injective.injOn)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, not_or] at ha
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
  have hzero : ∀ x ∈ f ⁻¹' {(a : OnePoint ℂ)}, x ∈ K ∧
      RiemannSurface.order (fun y => coordinate (f y) - a) x = 1 := fun x hx => by
    have hxK : x ∈ K := by_contra fun h' => ha3 ⟨x, h', hx⟩
    have h1 : coordinate (f x) = a := congrArg coordinate hx
    exact ⟨hxK, by_contra fun h2 => ha2 ⟨x, ⟨hxK, by rwa [h1]⟩, h1⟩⟩
  have hfin : (f ⁻¹' {(a : OnePoint ℂ)}).Finite := (finite_order_ne_zero (hm a) hK.1
    (hne a)).subset fun x hx => ⟨(hzero x hx).1, by rw [(hzero x hx).2]; exact one_ne_zero⟩
  have hpole : ∀ x ∈ h.toFinset, RiemannSurface.order (fun y => coordinate (f y) - a) x =
      RiemannSurface.order (fun y => coordinate (f y)) x := fun x hx => by
    change meromorphicOrderAt (((fun y => coordinate (f y)) ∘ (chartAt ℂ x).symm) +
      fun _ => -a) _ = _
    exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
      ((hneg x hx).trans_le analyticAt_const.meromorphicOrderAt_nonneg)
  have hsum := finsum_mem_order_eq_zero hK (hm a) (hne a)
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := h.toFinset ∪ hfin.toFinset) _ ?_,
    Finset.sum_union ?_, Finset.sum_congr rfl fun x hx => congrArg _ (hpole x hx),
    Finset.sum_congr rfl fun x hx => congrArg _ (hzero x (hfin.mem_toFinset.1 hx)).2] at hsum
  · simp only [WithTop.untop₀_one, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin,
      not_not.1 ha1] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, nsmul_one]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact infty_ne_coe a ((h.mem_toFinset.1 hx).symm.trans (hfin.mem_toFinset.1 hx'))
  · ext x
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, Finset.mem_union,
      Finite.mem_toFinset]
    refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨hx.1.elim (not_const_of_finite h) fun h' =>
      (hzero x h').1, hx.2⟩⟩
    by_contra! h'
    have ha : AnalyticAt ℂ ((fun y => coordinate (f y) - a) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      (analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem
        ((hf x).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h'.1)) fun y hy =>
          mdifferentiableAt_coordinate (hf y) hy)).sub analyticAt_const
    have h0 : coordinate (f x) - a ≠ 0 := sub_ne_zero.2 fun h0 => h'.2 <| by
      rw [← h0, mem_preimage, coe_coordinate h'.1, mem_singleton_iff]
    refine hx.2 ?_
    rw [RiemannSurface.order, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 (by
      rwa [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)])]
    rfl

/-- **Simple poles**: a map whose general fibres have `d` points is not ramified over `∞` when `d`
points lie over `∞`. -/
theorem order_coordinate_eq_neg_one (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {d : ℕ} (h0 : d ≠ 0)
    (hd : {q | (f ⁻¹' {q}).ncard ≠ d}.Finite) (h : (f ⁻¹' {∞}).ncard = d) {x : Y} (hx : f x = ∞) :
    RiemannSurface.order (fun y => coordinate (f y)) x = -1 := by
  have hfin : (f ⁻¹' {∞}).Finite := finite_of_ncard_ne_zero (h.trans_ne h0)
  have hneg : ∀ x ∈ hfin.toFinset, RiemannSurface.order (fun y => coordinate (f y)) x < 0 :=
    fun x hx => order_coordinate_neg hf hfin (hfin.mem_toFinset.1 hx)
  have hle : ∀ x ∈ hfin.toFinset,
      (RiemannSurface.order (fun y => coordinate (f y)) x).untop₀ ≤ -1 := fun x hx => by
    have h1 := hneg x hx
    rw [← WithTop.coe_untop₀_of_ne_top h1.ne_top, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h1
    omega
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).1 (by
    rw [sum_order_coordinate hf hd hfin, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, h]
    simp) x (hfin.mem_toFinset.2 hx)
  rw [← WithTop.coe_untop₀_of_ne_top (hneg x (hfin.mem_toFinset.2 hx)).ne_top, h1]
  rfl

end GromovWitten.FixedMaps
