/-
One-forms of class `L²_1` over an orbifold for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyBounds
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap

/-!
# One-forms of class `L²_1` for the metrics of a family on an orbifold

Consider a smooth family of metrics on an orbifold which are equal off a compact set.  The change of
the components of one-forms acts on one-forms of class `L²_1`, with one constant for all metrics
near a given one.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_eventually_isJetField_forms`: families.
* `FurtherProofs.Orbifold.MetricBundle.exists_isJetField_forms`: one metric.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : InstantonKnot.MetricFrame I M n} (F : InstantonKnot.MetricBundle T V) {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The change of the components of one-forms in a gauge. -/
private theorem turn_componentMap (G : T.Stretch) (k : T.Index) (x : M)
    (p : PiLp 2 fun _ : Fin n => V) : (F.stretch G).forms.turn k x (G.componentMap V x p) =
      WithLp.toLp 2 fun i => ∑ j, G.turned k x i j • F.forms.turn k x p j := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine PiLp.ext fun i => ?_
  rw [G.componentMap_apply fun _ => p]
  exact F.read_components G k (fun _ => p) x i

/-- The way back in a gauge. -/
private theorem turn_componentMap_inv (G : T.Stretch) (k : T.Index) (x : M)
    (p : PiLp 2 fun _ : Fin n => V) : F.forms.turn k x (G.inv.componentMap V x p) =
      WithLp.toLp 2 fun i => ∑ j, (G.turned k x)⁻¹ i j • (F.stretch G).forms.turn k x p j := by
  have h0 : (G.turned k x).det ≠ 0 := by
    rw [G.det_turned]
    exact (G.det_pos x).ne'
  have h1 : G.componentMap V x (G.inv.componentMap V x p) = p := by
    rw [G.inv.componentMap_apply fun _ => p, G.componentMap_apply, G.components_components_inv]
  refine PiLp.ext fun i => ?_
  have h2 := turn_componentMap F G k x (G.inv.componentMap V x p)
  rw [h1] at h2
  rw [h2]
  have h3 := InstantonKnot.sum_smul_sum_smul (G.turned k x)⁻¹ (G.turned k x)
    (fun j => F.forms.turn k x (G.inv.componentMap V x p) j) i
  rw [Matrix.nonsing_inv_mul _ h0.isUnit] at h3
  refine Eq.trans ?_ h3.symm
  simp [Matrix.one_apply]

/-- The change of the components of one-forms on a compact set of a manifold. -/
private theorem exists_norm_gradient_components_le {G : P → T.Stretch}
    (hG : InstantonKnot.MetricFrame.IsSmoothFamily G) {L : Set M} (hL : IsCompact L) (s₀ : P) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ L,
      (‖(G s).componentMap V x‖ ≤ C ∧ ∀ a, F.forms.IsDiffAt a x →
        ‖(F.stretch (G s)).forms.gradient (fun y => (G s).componentMap V y (a y)) x‖ ≤
          C * (‖F.forms.gradient a x‖ + ‖a x‖)) ∧
      ‖(G s).inv.componentMap V x‖ ≤ C ∧ ∀ a, (F.stretch (G s)).forms.IsDiffAt a x →
        ‖F.forms.gradient (fun y => (G s).inv.componentMap V y (a y)) x‖ ≤
          C * (‖(F.stretch (G s)).forms.gradient a x‖ + ‖a x‖) := by
  have hsum {Z : Fin n → Fin n → P × M → ℝ} {k : T.Index} (p : PiLp 2 fun _ : Fin n => V)
      (hZ : ∀ i j, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Z i j) (univ ×ˢ T.source k)) :
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞
        (fun z => WithLp.toLp 2 fun i => ∑ j, Z i j z • p j) (univ ×ˢ T.source k) :=
    (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2 fun i =>
      contMDiffOn_finsetSum fun j _ => (hZ i j).smul contMDiffOn_const)
  have hB := (hG.isFamily_stretch F).forms hG
  obtain ⟨C, hC⟩ := hB.exists_norm_gradient_le hG F.forms (Y := fun s => (G s).componentMap V)
    (fun k p => (hsum p (hG k)).congr fun z _ => by
      rw [turn_componentMap, LinearIsometryEquiv.apply_symm_apply]) hL s₀
  obtain ⟨C', hC'⟩ := hB.exists_norm_gradient_le' hG F.forms
    (Y := fun s => (G s).inv.componentMap V)
    (fun k p => (hsum p (hG.contMDiffOn_inv_turned k)).congr fun z _ => by
      rw [turn_componentMap_inv, LinearIsometryEquiv.apply_symm_apply]) hL s₀
  have h1 : (C : ℝ) ≤ (max C C' : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_left _ _)
  have h2 : (C' : ℝ) ≤ (max C C' : ℝ≥0) := NNReal.coe_le_coe.2 (le_max_right _ _)
  exact ⟨max C C', (hC.and hC').mono fun s hs x hx => ⟨⟨(hs.1 x hx).1.trans h1, fun a ha =>
    ((hs.1 x hx).2 a ha).trans (mul_le_mul_of_nonneg_right h1 (by positivity))⟩,
      (hs.2 x hx).1.trans h2, fun a ha =>
        ((hs.2 x hx).2 a ha).trans (mul_le_mul_of_nonneg_right h2 (by positivity))⟩⟩

end Manifold

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

section Fibres

variable {T T' : MetricFrame I X n} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T' W} {Y : X → V →L[ℝ] W}
  {C : ℝ≥0} {y : Cover I X}

/-- The field `Y` takes smooth sections at `y` to such sections, with a bound for derivatives. -/
private def IsBoundedAt (F : MetricBundle T V) (F' : MetricBundle T' W) (Y : X → V →L[ℝ] W)
    (C : ℝ≥0) (y : Cover I X) : Prop :=
  ∀ u, F.cover.IsSmoothAt u y → F'.cover.IsSmoothAt (fun z => Y (proj z) (u z)) y ∧
    ‖F'.cover.gradient (fun z => Y (proj z) (u z)) y‖ ≤ C * (‖F.cover.gradient u y‖ + ‖u y‖)

private theorem IsBoundedAt.comp (h : IsBoundedAt F F' Y C y)
    {e : OpenPartialHomeomorph (Cover I X) (Cover I X)} (hF : F.cover.IsIdentification F.cover e)
    (hF' : F'.cover.IsIdentification F'.cover e) (he : ∀ z ∈ e.source, proj (e z) = proj z)
    (hy : y ∈ e.source) : IsBoundedAt F F' Y C (e y) := fun u hu => by
  obtain ⟨h1, h2⟩ := h (u ∘ e) ((hF.isSmoothAt_comp_iff hy).2 hu)
  have h3 : (fun z => Y (proj z) ((u ∘ e) z)) =ᶠ[𝓝 y] (fun z => Y (proj z) (u z)) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    rw [Function.comp_apply, Function.comp_apply, he z hz]
  have h4 := (hF'.isSmoothAt_comp_iff hy).1 (h1.congr_of_eventuallyEq h3.symm)
  refine ⟨h4, ?_⟩
  have h5 : F.cover.gradient (u ∘ e) y = F.cover.gradient u (e y) :=
    PiLp.ext (hF.deriv_comp hy hu.isDiffAt)
  have h6 : F'.cover.gradient (fun z => Y (proj z) ((u ∘ e) z)) y =
      F'.cover.gradient (fun z => Y (proj z) (u z)) (e y) := PiLp.ext fun i => by
    exact (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h3 i).trans
      (hF'.deriv_comp hy h4.isDiffAt i)
  rwa [h5, h6] at h2

/-- The bounds at the regular points of one fibre are the same. -/
private theorem IsBoundedAt.of_proj_eq (h : IsBoundedAt F F' Y C y) {z : Cover I X}
    (hz : z ∈ regular) (hyz : proj y = proj z) : IsBoundedAt F F' Y C z := by
  let i (z : Cover I X) := (move (base z)).restrOpen regular isOpen_regular
  have h1 : lift (proj z) ∈ (i z).source :=
    ⟨lift_mem_source z, (move_mem_regular_iff _ (lift_mem_source z)).1 (by rwa [move_base])⟩
  have h2 : lift (proj z) ∈ (i y).source := ⟨hyz ▸ lift_mem_source y, h1.2⟩
  have h3 : i y (lift (proj z)) = y := hyz ▸ move_base y
  have h4 : y ∈ (i y).target := by
    have := (i y).map_source h2
    rwa [h3] at this
  have h6 := h.comp (F.isIdentification_move (base y)).symm (F'.isIdentification_move (base y)).symm
    (fun w hw => ?_) h4
  · have h5 : (i y).symm y = lift (proj z) := by rw [← (i y).left_inv h2, h3]
    have h7 := (h5 ▸ h6 : IsBoundedAt F F' Y C (lift (proj z))).comp
      (F.isIdentification_move (base z)) (F'.isIdentification_move (base z))
      (fun w hw => proj_move _ hw.1) h1
    rwa [show ((move (base z)).restrOpen regular isOpen_regular) (lift (proj z)) = z from
      move_base z] at h7
  · refine (proj_move (base y) ((i y).map_target hw).1).symm.trans ?_
    exact congrArg proj ((i y).right_inv hw)

/-- **Bounds over a compact set** hold at each point whose fibre meets its interior. -/
private theorem norm_gradient_le_of_interior [I.Boundaryless] {L : Set (Cover I X)}
    (h : ∀ y ∈ L, IsBoundedAt F F' Y C y) {u : Cover I X → V} (hu : F.cover.IsSmooth u)
    (hY : F'.cover.IsSmooth fun z => Y (proj z) (u z)) (hy : proj y ∈ proj '' interior L) :
    ‖F'.cover.gradient (fun z => Y (proj z) (u z)) y‖ ≤ C * (‖F.cover.gradient u y‖ + ‖u y‖) := by
  have h1 : IsOpen (proj ⁻¹' (proj '' interior L) : Set (Cover I X)) :=
    (isOpenMap_proj _ isOpen_interior).preimage continuous_proj
  have h2 : IsClosed {y | ‖F'.cover.gradient (fun z => Y (proj z) (u z)) y‖ ≤
      C * (‖F.cover.gradient u y‖ + ‖u y‖)} :=
    isClosed_le (InstantonKnot.MetricBundle.isSmooth_gradient hY).continuous_norm
      (continuous_const.mul ((InstantonKnot.MetricBundle.isSmooth_gradient hu).continuous_norm.add
        hu.continuous_norm))
  refine h2.closure_subset_iff.2 (fun z hz => ?_) (dense_regular.open_subset_closure_inter h1 hy)
  obtain ⟨w, hw, hwz⟩ := hz.1
  exact ((h w (interior_subset hw)).of_proj_eq hz.2 hwz u (hu.isSmoothAt z)).2

end Fibres

variable {T : MetricFrame I X n} {K : Set X}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]

/-- A field of linear maps which is bounded over a compact set and does not change norms off it. -/
private theorem isJetField_of_forall {T T' : MetricFrame I X n} {F : MetricBundle T V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F' : MetricBundle T' W} {Y : X → V →L[ℝ] W} {C C' : ℝ≥0} (hC : 1 ≤ C)
    (hν : T'.volume ≤ (C : ℝ≥0∞) • T.volume) {L : Set (Cover I X)} (hKL : K ⊆ proj '' interior L)
    (hY : ∀ {u y}, F.cover.IsSmoothAt u y → F'.cover.IsSmoothAt (fun z => Y (proj z) (u z)) y)
    (hL : ∀ y ∈ L, ‖Y (proj y)‖ ≤ C' ∧ ∀ u, F.cover.IsDiffAt u y →
      ‖F'.cover.gradient (fun z => Y (proj z) (u z)) y‖ ≤ C' * (‖F.cover.gradient u y‖ + ‖u y‖))
    (hK : ∀ y : Cover I X, proj y ∉ K → ‖Y (proj y)‖ ≤ 1 ∧ ∀ u, F.cover.IsSmoothAt u y →
      ‖F'.cover.gradient (fun z => Y (proj z) (u z)) y‖ = ‖F.cover.gradient u y‖) :
    IsJetField F F' Y (C + C') := by
  have h1 : (1 : ℝ) ≤ (C + C' : ℝ≥0) := by exact_mod_cast hC.trans le_self_add
  have h2 : (C' : ℝ) ≤ (C + C' : ℝ≥0) := NNReal.coe_le_coe.2 le_add_self
  have h3 {u} (hu : F.cover.IsSmooth u) : F'.cover.IsSmooth fun z => Y (proj z) (u z) :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => hY (hu.isSmoothAt y)
  refine ⟨hν.trans ?_, hC.trans le_self_add, h3, fun x => ?_, fun {u} y hu => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _
  · by_cases hx : x ∈ K
    · obtain ⟨y, hy, rfl⟩ := hKL hx
      exact (hL y (interior_subset hy)).1.trans h2
    · have h4 := (hK (lift x) (by rwa [proj_lift])).1
      rw [proj_lift] at h4
      exact h4.trans h1
  · by_cases hy : proj y ∈ K
    · exact (norm_gradient_le_of_interior (fun z hz u hu => ⟨hY hu, (hL z hz).2 u hu.isDiffAt⟩) hu
        (h3 hu) (hKL hy)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · rw [(hK y hy).2 u (hu.isSmoothAt y)]
      exact (le_add_of_nonneg_right (norm_nonneg (u y))).trans
        (le_mul_of_one_le_left (by positivity) h1)

variable [T2Space X]

/-- **One-forms of class `L²_1` for the metrics of a smooth family.** -/
theorem exists_eventually_isJetField_forms {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (s₀ : P) (F : MetricBundle T V) : ∃ C, ∀ᶠ s in 𝓝 s₀,
      IsJetField F.forms (F.stretch (G s)).forms ((G s).componentMap V) C ∧
        IsJetField (F.stretch (G s)).forms F.forms ((G s).inv.componentMap V) C := by
  have hU : IsOpen (proj ⁻¹' Kᶜ : Set (Cover I X)) :=
    hK.isClosed.isOpen_compl.preimage continuous_proj
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨B, hB1, hB⟩ := hG.exists_volume_le hK s₀ h
  obtain ⟨C, hC⟩ := exists_norm_gradient_components_le F.cover (G := fun s => (G s).cover) hG hL s₀
  refine ⟨B + C, (hB.and hC).mono fun s hs => ?_⟩
  have hid {T : MetricFrame I X n} (G : T.Stretch) {x : X} (hx : G.toFun x = 1) :
      ‖G.componentMap V x‖ ≤ 1 := by
    refine (congrArg norm (ContinuousLinearMap.ext fun a => PiLp.ext fun i => ?_ :
      G.componentMap V x = .id ℝ _)).trans_le ContinuousLinearMap.norm_id_le
    rw [G.componentMap_apply (fun _ => a), G.components_apply, hx]
    simp [Matrix.one_apply]
  have h1 {a : Cover I X → PiLp 2 fun _ : Fin n => V} {y} (ha : F.cover.forms.IsSmoothAt a y) :
      (F.cover.stretch (G s).cover).forms.IsSmoothAt
        (fun z => (G s).cover.componentMap V z (a z)) y := by
    simp only [(G s).cover.componentMap_apply]
    exact (F.cover.isSmoothAt_components (G s).cover).2 ha
  have h2 {a : Cover I X → PiLp 2 fun _ : Fin n => V} {y}
      (ha : (F.cover.stretch (G s).cover).forms.IsSmoothAt a y) :
      F.cover.forms.IsSmoothAt (fun z => (G s).cover.inv.componentMap V z (a z)) y := by
    simp only [(G s).cover.inv.componentMap_apply]
    refine (F.cover.isSmoothAt_components (G s).cover).1 ?_
    rwa [(G s).cover.components_components_inv]
  refine ⟨isJetField_of_forall (K := K) hB1 hs.1.1 hKL h1 (fun y hy => (hs.2 y hy).1) fun y hy =>
      ⟨hid _ (h s _ hy), fun a ha => ?_⟩,
    isJetField_of_forall (K := K) hB1 hs.1.2 hKL h2 (fun y hy => (hs.2 y hy).2) fun y hy =>
      ⟨hid _ ?_, fun a ha => ?_⟩⟩
  · refine (congrArg (fun b => ‖(F.cover.stretch (G s).cover).forms.gradient b y‖)
      (funext fun z => (G s).cover.componentMap_apply a z)).trans ?_
    exact congrArg norm (F.cover.gradient_components hU (fun z hz => h s _ hz) ha hy)
  · show ((G s).toFun _)⁻¹ = 1
    rw [h s _ hy, inv_one]
  · refine (congrArg (fun b => ‖F.cover.forms.gradient b y‖)
      (funext fun z => (G s).cover.inv.componentMap_apply a z)).trans ?_
    have h3 := F.cover.gradient_components (G := (G s).cover) hU (fun z hz => h s _ hz)
      ((F.cover.isSmoothAt_components (G s).cover).1 (by
        rwa [(G s).cover.components_components_inv])) hy
    rw [(G s).cover.components_components_inv] at h3
    exact congrArg norm h3.symm

/-- **One-forms of class `L²_1` for two metrics** which are equal off a compact set. -/
theorem exists_isJetField_forms (F : MetricBundle T V) (hK : IsCompact K) {G : T.Stretch}
    (h : ∀ x ∉ K, G.toFun x = 1) :
    (∃ C, IsJetField F.forms (F.stretch G).forms (G.componentMap V) C) ∧
      ∃ C, IsJetField (F.stretch G).forms F.forms (G.inv.componentMap V) C := by
  obtain ⟨C, hC⟩ := exists_eventually_isJetField_forms (MetricFrame.isSmoothFamily_const (P := ℝ) G)
    hK (fun _ => h) 0 F
  exact ⟨⟨C, hC.self_of_nhds.1⟩, C, hC.self_of_nhds.2⟩

end FurtherProofs.Orbifold.MetricBundle
