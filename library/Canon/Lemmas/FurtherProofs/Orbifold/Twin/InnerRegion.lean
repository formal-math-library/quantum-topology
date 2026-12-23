/-
Irreducibility over a region and over a compact part of it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Map
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.NearlyFlat
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global
import Canon.Lemmas.Topology.ConnectedBetween

/-!
# Compact parts of a region

Let the flat connections on a set of bundles over a closed orbifold of dimension three, whose
singular points have codimension two, be irreducible over an open region.  Then they are irreducible
over a smaller region whose closure lies in the first one.

## Main result

* `FurtherProofs.Orbifold.exists_inner_region`
-/

open scoped Manifold Quaternion Topology
open Set Filter TopologicalSpace
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}

section Part

variable {F : QuaternionBundle T} {C : Opens X}

/-- The inclusion of a part identifies the bundles. -/
private theorem isIdentification_coe (x : C) : (F.onPart C).IsIdentification F.toMetricBundle
    (C.openPartialHomeomorphSubtypeCoe ⟨x⟩) :=
  F.toMetricBundle.isIdentification_onPart fun _ _ => rfl

/-- Covariant derivatives over a part. -/
private theorem covForm_onPart {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {f : X → ℍ[ℝ]} {x : C}
    (hf : F.IsDiffAt f x.1) :
    (F.onPart C).covForm (fun y => a y.1) (fun y => f y.1) x = F.covForm a f x.1 :=
  PiLp.ext fun i => congrArg (· + ⁅a x.1 i, f x.1⁆)
    ((isIdentification_coe x).deriv_comp (mem_univ x) hf i)

variable [MeasurableSpace X] [BorelSpace X]

/-- Flat connections. -/
private theorem isCritical_zero_iff {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (0 : SliceTerm F).IsCritical a ↔
      F.IsConnection a ∧ ∀ (i : Fin 3) (x : X), F.curvature a (i + 1) (i + 2) x = 0 := by
  refine and_congr_right fun _ => forall₂_congr fun i x => ?_
  rw [show (0 : SliceTerm F).toFun a = 0 from rfl, Pi.zero_apply, PiLp.zero_apply, add_zero]

/-- The curvature of flat connections. -/
private theorem curvatureForm_eq_zero {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (0 : SliceTerm F).IsCritical a) (x : X) : F.curvatureForm a x = 0 := by
  refine PiLp.ext fun i => PiLp.ext fun j => norm_le_zero_iff.1 ?_
  have h1 := (0 : SliceTerm F).norm_curvature_le ha.1 i j x
  rw [((0 : SliceTerm F).isCritical_iff.1 ha).2 x, norm_zero, zero_add] at h1
  exact h1.trans_eq (NNReal.coe_eq_zero.2 (add_zero _))

/-- Flat connections over a closed part extend if the bundle has flat connections. -/
private theorem isCritical_extend_iff (hC : IsClosed (C : Set X))
    {a₀ : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h₀ : (0 : SliceTerm F).IsCritical a₀)
    {b : C → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (0 : SliceTerm F).IsCritical (Function.extend Subtype.val b a₀) ↔
      (0 : SliceTerm (F.onPart C)).IsCritical b := by
  rw [isCritical_zero_iff] at h₀ ⊢
  rw [isCritical_zero_iff]
  set A := Function.extend Subtype.val b a₀
  have hA (x : C) : A x.1 = b x := Subtype.val_injective.extend_apply b a₀ x
  have hA' {x : X} (hx : x ∉ C) : A =ᶠ[𝓝 x] a₀ := by
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
    exact Function.extend_apply' b a₀ y fun ⟨z, hz⟩ => hy (hz ▸ z.2)
  have hj (x : C) : A ∘ C.openPartialHomeomorphSubtypeCoe ⟨x⟩ = b := funext hA
  have h1 (x : C) : (F.onPart C).forms.IsSmoothAt b x ↔ F.forms.IsSmoothAt A x.1 := by
    rw [← hj x]
    exact (isIdentification_coe x).forms.isSmoothAt_comp_iff (mem_univ x)
  have h2 (x : C) (h : F.forms.IsSmoothAt A x.1) (i j : Fin 3) :
      (F.onPart C).curvature b i j x = F.curvature A i j x.1 := by
    rw [← hj x]
    exact QuaternionBundle.curvature_comp (isIdentification_coe x) (mem_univ x) h.isDiffAt i j
  refine ⟨fun h => ⟨⟨MetricBundle.isSmooth_iff.2 fun x => (h1 x).2 (h.1.1.isSmoothAt _),
    fun x i => hA x ▸ h.1.2 x.1 i⟩, fun i x => (h2 x (h.1.1.isSmoothAt _) _ _).trans (h.2 i x.1)⟩,
      fun h => ⟨⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩, fun i x => ?_⟩⟩
  · by_cases hx : x ∈ C
    · exact (h1 ⟨x, hx⟩).1 (h.1.1.isSmoothAt _)
    · exact (h₀.1.1.isSmoothAt x).congr_of_eventuallyEq (hA' hx)
  · by_cases hx : x ∈ C
    · exact (hA ⟨x, hx⟩).symm ▸ h.1.2 ⟨x, hx⟩ i
    · exact (hA' hx).eq_of_nhds.symm ▸ h₀.1.2 x i
  · by_cases hx : x ∈ C
    · exact (h2 ⟨x, hx⟩ ((h1 ⟨x, hx⟩).1 (h.1.1.isSmoothAt _)) _ _).symm.trans (h.2 i ⟨x, hx⟩)
    · exact (QuaternionBundle.curvature_congr (hA' hx) _ _).trans (h₀.2 i x)

end Part

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {Ω : Set X}

/-- The points of a path which is constant near its ends. -/
private theorem isCompact_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x y : M} {c : ℝ → M} (hc : IsFlatPath x y c) :
    IsCompact (range c) := by
  have h : range c ⊆ c '' Icc 0 1 := by
    rintro _ ⟨t, rfl⟩
    rcases le_total t (1 / 3) with h | h
    · exact ⟨0, by simp, (hc.2.1 0 (by norm_num)).trans (hc.2.1 t h).symm⟩
    rcases le_total (2 / 3) t with h' | h'
    · exact ⟨1, by simp, (hc.2.2 1 (by norm_num)).trans (hc.2.2 t h').symm⟩
    · exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  rw [h.antisymm (image_subset_range c _)]
  exact isCompact_Icc.image hc.1.continuous

/-- **Smaller regions** over which flat connections are irreducible, in a connected orbifold. -/
private theorem exists_inner_region_of_connectedSpace [ConnectedSpace X]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) (hΩ : IsOpen Ω)
    (hΩ' : IsPreconnected Ω) (hΩ0 : Ω.Nonempty) {𝓕 : Set (QuaternionBundle T)}
    (h : ∀ F ∈ 𝓕, ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver Ω a) :
    ∃ R, IsOpen R ∧ closure R ⊆ Ω ∧ IsPreconnected R ∧ R.Nonempty ∧
      ∀ F ∈ 𝓕, ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver R a := by
  have := locallyConnectedSpace_quotient (𝓡 3) X
  obtain ⟨x₀, hx₀⟩ := hΩ0
  have hR (K : Compacts Ω) := hΩ'.exists_between hΩ
    ((K.isCompact.image continuous_subtype_val).insert x₀)
    (insert_subset hx₀ (Subtype.coe_image_subset Ω K))
  choose R hRo hRc hKR hRΩ using hR
  by_contra! hcon
  choose F hF a ha hia using fun K => hcon (R K) (hRo K) (hRΩ K) (hRc K)
    ⟨x₀, hKR K (mem_insert _ _)⟩
  let l : Ultrafilter (Compacts Ω) := .of atTop
  obtain ⟨K₀, hK₀⟩ := T.exists_eventually_isBundleMap l (fun K => (ha K).1) (C := 0) fun K x => by
    rw [curvatureForm_eq_zero (ha K), norm_zero]
  -- the connections on a fixed bundle
  have hA (K : Compacts Ω) : ∃ A, (0 : SliceTerm (F K₀)).IsCritical A ∧
      ((∃ Φ c, (F K).IsBundleMap (F K₀) (.refl X) Φ 1 c) →
        ¬(F K₀).IsIrreducibleOver (R K) A) := by
    by_cases h1 : ∃ Φ c, (F K).IsBundleMap (F K₀) (.refl X) Φ 1 c
    · obtain ⟨Φ, c, h1⟩ := h1
      obtain ⟨G, hG, -, hGc, -⟩ := h1.exists_carry (S := 0) (S' := 0) fun _ _ _ _ _ => rfl
      exact ⟨G (a K), (hGc _).2 (ha K), fun _ h2 =>
        hia K ((h1.isIrreducibleOver_iff ((hG _ _).1 rfl)).2 h2)⟩
    · exact ⟨a K₀, ha K₀, fun h2 => (h1 h2).elim⟩
  choose A hA hAi using hA
  obtain ⟨b, hb, hlim⟩ := (0 : SliceTerm (F K₀)).exists_isCritical (l := l) (fun K => (hA K).1)
    fun ε hε => .of_forall fun K x => by
      rw [((0 : SliceTerm (F K₀)).isCritical_iff.1 (hA K)).2 x, norm_zero]
      exact hε.le
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => F K₀
  obtain ⟨V⟩ := hV ()
  obtain ⟨_, hx, x, rfl⟩ := hU.dense.inter_open_nonempty Ω hΩ ⟨x₀, hx₀⟩
  obtain ⟨Λ, hΛ, hΛ', r, hr, h1⟩ := V.exists_finite_span_eq_top hb.1
    (V.span_loopTransports_eq_top hU hΩ hΩ' hb.1 (h _ (hF K₀) b hb) hx)
  -- the loops lie in a compact part of the region
  have hv : Continuous fun y : U => y.1.1 :=
    isOpenEmbedding_val.continuous.comp continuous_subtype_val
  have h2 : IsCompact ((fun y : U => y.1.1) '' insert x (⋃ c ∈ Λ, range c)) :=
    ((hΛ.isCompact_biUnion fun c hc => isCompact_range (hΛ' c hc).1).insert x).image hv
  have h3 : (fun y : U => y.1.1) '' insert x (⋃ c ∈ Λ, range c) ⊆ Ω :=
    image_subset_iff.2 (insert_subset hx (iUnion₂_subset fun c hc => (hΛ' c hc).2))
  let K₁ : Compacts Ω := ⟨_, (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
    (h3.trans_eq Subtype.range_coe.symm)).2 h2⟩
  obtain ⟨K, ⟨u, hu, hub⟩, hK, hKi⟩ := ((hlim r hr).and
    (((eventually_ge_atTop K₁).filter_mono (Ultrafilter.of_le _)).and hK₀)).exists
  have h4 : insert x (⋃ c ∈ Λ, range c) ⊆ {y : U | y.1.1 ∈ R K} := fun y hy => hKR K <|
    .inr ⟨⟨y.1.1, h3 (mem_image_of_mem _ hy)⟩, hK (mem_image_of_mem _ hy), rfl⟩
  have hB := (hA K).1.gaugeTransform hu
  refine hAi K hKi (.of_gaugeTransform hu (V.isIrreducibleOver_of_span hU (hRo K) (hRc K) hB
    (h4 (mem_insert x _)) (top_le_iff.1 ((h1 _ hB hub).ge.trans (Submodule.span_mono ?_)))))
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, (hΛ' c hc).1, fun y hy => h4 (.inr (mem_biUnion hc hy)), rfl⟩

/-- **Smaller regions** in a component. -/
private theorem exists_inner_region_component
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) (hΩ : IsOpen Ω)
    {𝓕 : Set (QuaternionBundle T)}
    (h : ∀ F ∈ 𝓕, ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver Ω a) {x : X}
    (hΩ' : IsPreconnected (Ω ∩ connectedComponent x)) (hΩ0 : (Ω ∩ connectedComponent x).Nonempty) :
    ∃ R ⊆ connectedComponent x, IsOpen R ∧ closure R ⊆ Ω ∧ IsPreconnected R ∧ R.Nonempty ∧
      ∀ F ∈ 𝓕, ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver R a := by
  have := locallyConnectedSpace_quotient (𝓡 3) X
  let C : Opens X := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hC : IsClosed (C : Set X) := isClosed_connectedComponent
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hv : IsPreconnected (Subtype.val ⁻¹' Ω : Set C) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact ((Subtype.image_preimage_coe _ Ω).trans (inter_comm _ _)).symm ▸ hΩ'
  have hv0 : (Subtype.val ⁻¹' Ω : Set C).Nonempty := hΩ0.elim fun y hy => ⟨⟨y, hy.2⟩, hy.1⟩
  have hi : ∀ G ∈ {G | ∃ F ∈ 𝓕, (∃ a, (0 : SliceTerm F).IsCritical a) ∧ F.onPart C = G}, ∀ b,
      (0 : SliceTerm G).IsCritical b → G.IsIrreducibleOver (Subtype.val ⁻¹' Ω) b := by
    rintro _ ⟨F, hF, ⟨a₀, ha₀⟩, rfl⟩ b hb f hf y hy
    set g : X → ℍ[ℝ] := Function.extend Subtype.val f 0
    have hg (x : C) : g x.1 = f x := Subtype.val_injective.extend_apply f 0 x
    rw [← hg]
    refine h F hF _ ((isCritical_extend_iff hC ha₀).2 hb) g (fun x hx => ?_) y.1 hy
    by_cases hxC : x ∈ C
    · obtain ⟨h1, h2, h3⟩ := hf ⟨x, hxC⟩ hx
      have h4 : F.IsSmoothAt g x := by
        rw [show f = g ∘ C.openPartialHomeomorphSubtypeCoe ⟨⟨x, hxC⟩⟩ from (funext hg).symm] at h1
        exact ((isIdentification_coe ⟨x, hxC⟩).isSmoothAt_comp_iff (mem_univ _)).1 h1
      refine ⟨h4, (hg ⟨x, hxC⟩).symm ▸ h2, (covForm_onPart (x := ⟨x, hxC⟩) h4.isDiffAt).symm.trans
        (Eq.trans ?_ h3)⟩
      congr 1
      · exact funext fun z => Subtype.val_injective.extend_apply b a₀ z
      · exact funext hg
    · have h1 : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
        exact Function.extend_apply' f (0 : X → ℍ[ℝ]) y fun ⟨z, hz⟩ => hy (hz ▸ z.2)
      refine ⟨(MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq h1,
        congrArg (fun q : ℍ[ℝ] => q.re) h1.eq_of_nhds, PiLp.ext fun i => ?_⟩
      have h2 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
        (MetricBundle.gradient_eq_zero_of_notMem_tsupport (F := F.toMetricBundle)
          (notMem_tsupport_iff_eventuallyEq.2 h1))
      have h3 : g x = 0 := h1.eq_of_nhds
      exact (congrArg₂ (· + ⁅_, ·⁆) h2 h3).trans (by simp [Ring.lie_def])
  obtain ⟨R, hR, hRΩ, hRc, hR0, h1⟩ := exists_inner_region_of_connectedSpace (T := T.onPart C)
    (hX.preimage_val (coverOver (𝓡 3) C)) (hΩ.preimage continuous_subtype_val) hv hv0 hi
  refine ⟨Subtype.val '' R, Subtype.coe_image_subset _ R, C.isOpen.isOpenMap_subtype_val R hR, ?_,
    hRc.image _ continuous_subtype_val.continuousOn, hR0.image _, fun F hF a ha f hf => ?_⟩
  · exact (hC.isClosedEmbedding_subtypeVal.closure_image_eq R).trans_subset
      (image_subset_iff.2 hRΩ)
  · rintro _ ⟨y, hy, rfl⟩
    have h2 : Function.extend Subtype.val (fun y : C => a y.1) a = a := funext fun x => by
      by_cases hx : x ∈ C
      · exact Subtype.val_injective.extend_apply (fun y : C => a y.1) a ⟨x, hx⟩
      · exact Function.extend_apply' _ a x fun ⟨z, hz⟩ => hx (hz ▸ z.2)
    refine h1 _ ⟨F, hF, ⟨a, ha⟩, rfl⟩ (fun y => a y.1) ((isCritical_extend_iff hC ha).1
      (h2.symm ▸ ha)) (fun y => f y.1) (fun z hz => ?_) y hy
    obtain ⟨h3, h4, h5⟩ := hf z.1 (mem_image_of_mem _ hz)
    exact ⟨((isIdentification_coe z).isSmoothAt_comp_iff (mem_univ z)).2 h3, h4,
      (covForm_onPart h3.isDiffAt).trans h5⟩

/-- **Smaller regions** over which flat connections are irreducible. -/
theorem exists_inner_region (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ)
    (hΩ : IsOpen Ω) (hΩ' : ∀ x, IsPreconnected (Ω ∩ connectedComponent x))
    (hΩ0 : ∀ x, (Ω ∩ connectedComponent x).Nonempty) {𝓕 : Set (QuaternionBundle T)}
    (h : ∀ F ∈ 𝓕, ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver Ω a) :
    ∃ R, IsOpen R ∧ closure R ⊆ Ω ∧ (∀ x, IsPreconnected (R ∩ connectedComponent x)) ∧
      (∀ x, (R ∩ connectedComponent x).Nonempty) ∧
        ∀ F ∈ 𝓕, ∀ a, (0 : SliceTerm F).IsCritical a → F.IsIrreducibleOver R a := by
  have := locallyConnectedSpace_quotient (𝓡 3) X
  choose R hRC hRo hRΩ hRc hR0 hR using fun x => exists_inner_region_component hX hΩ h (hΩ' x)
    (hΩ0 x)
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have := finite_of_compact_of_discrete (X := ConnectedComponents X)
  -- one region for each component
  have h1 (k : ConnectedComponents X) : (k.out : ConnectedComponents X) = k := Quotient.out_eq k
  have h2 (x : X) : (⋃ k : ConnectedComponents X, R k.out) ∩ connectedComponent x =
      R (x : ConnectedComponents X).out := by
    have h2 := ConnectedComponents.coe_eq_coe.1 (h1 x)
    refine Subset.antisymm ?_ fun y hy => ⟨mem_iUnion_of_mem _ hy, h2 ▸ hRC _ hy⟩
    rintro y ⟨hy, hyx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    have h3 := ConnectedComponents.coe_eq_coe'.2 (hRC _ hk)
    have h4 := ConnectedComponents.coe_eq_coe'.2 hyx
    rwa [← h4, h3, h1]
  refine ⟨⋃ k : ConnectedComponents X, R k.out, isOpen_iUnion fun k => hRo _, ?_, fun x => ?_,
    fun x => ?_, fun F hF a ha f hf y hy => ?_⟩
  · rw [closure_iUnion_of_finite]
    exact iUnion_subset fun k => hRΩ _
  · rw [h2]
    exact hRc _
  · rw [h2]
    exact hR0 _
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    exact hR _ F hF a ha f (fun z hz => hf z (mem_iUnion_of_mem k hz)) y hk

end FurtherProofs.Orbifold
