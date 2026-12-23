/-
Sections of class `L²_1` for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyBounds

/-!
# The spaces of sections for the metrics of a family

Let the metrics of a smooth family be equal to the given one off a compact set.  For parameters near
a given one the volumes and the norms of sections and of one-forms of class `L²_1` are equivalent,
with one constant.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_volume_le`: the volumes.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.exists_isJetField`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.exists_isJetField'`: fields of linear maps to
  and from a smooth family of bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eventually_isJetField_stretch`: sections.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eventually_isJetField_forms`: one-forms.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
  (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (s₀ : P)
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

include hG hK h in
/-- **The volumes of the metrics of a smooth family** are bounded by each other. -/
theorem MetricFrame.IsSmoothFamily.exists_volume_le : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ᶠ s in 𝓝 s₀,
    (T.stretch (G s)).volume ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume ≤ (C : ℝ≥0∞) • (T.stretch (G s)).volume := by
  obtain ⟨C, hC⟩ := hK.exists_eventually_forall (s₀ := s₀)
    (p := fun C s x => ((G s).toFun x).det ≤ C ∧ ((G s).toFun x).det⁻¹ ≤ C)
    (fun h _ _ h' => ⟨h'.1.trans h, h'.2.trans h⟩) fun x₀ _ => by
      set k := T.index x₀
      have hk := ((isOpen_univ (X := P)).prod (T.isOpen_source k)).mem_nhds
        (⟨mem_univ s₀, T.mem_source_index x₀⟩ : (s₀, x₀) ∈ univ ×ˢ T.source k)
      have h0 : Continuous fun A : Fin n → Fin n → ℝ => (Matrix.of A).det :=
        continuous_id.matrix_det
      have h1 : ContinuousAt (fun (z : P × M) i j => (G z.1).turned k z.2 i j) (s₀, x₀) :=
        continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
          ((hG k i j).contMDiffAt hk).continuousAt
      have h2 : ContinuousAt (fun z : P × M => ((G z.1).toFun z.2).det) (s₀, x₀) :=
        (h0.continuousAt.comp h1).congr (.of_forall fun z => (G z.1).det_turned k z.2)
      obtain ⟨C, hC⟩ := exists_eventually_norm_le
        (h2.prodMk (h2.inv₀ ((G s₀).det_pos x₀).ne'))
      exact ⟨C, hC.mono fun z hz => ⟨(le_abs_self _).trans ((norm_fst_le _).trans hz),
        (le_abs_self _).trans ((norm_snd_le _).trans hz)⟩⟩
  refine ⟨max 1 C, le_max_left _ _, hC.mono fun s hs => Stretch.volume_le_smul fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact ⟨(hs x hx).1.trans (NNReal.coe_le_coe.2 (le_max_right _ _)),
      (hs x hx).2.trans (NNReal.coe_le_coe.2 (le_max_right _ _))⟩
  · rw [h s x hx, Matrix.det_one, inv_one]
    have h1 : (1 : ℝ) ≤ max 1 C := by exact_mod_cast le_max_left 1 C
    exact ⟨h1, h1⟩

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ W] in
/-- The image of a smooth section under a field of linear maps which is smooth in a gauge. -/
private theorem contMDiffOn_read {T T' : MetricFrame I M n} {F : MetricBundle T V}
    {F' : MetricBundle T' W} {Y : M → V →L[ℝ] W} {k : T.Index} {k' : T'.Index}
    (hY : ∀ p, ContMDiffOn I 𝓘(ℝ, W) ∞ (fun x => F'.turn k' x (Y x ((F.turn k x).symm p)))
      (T.source k)) {u : M → V} (hu : F.IsSmooth u) :
    ContMDiffOn I 𝓘(ℝ, W) ∞ (F'.read k' fun x => Y x (u x)) (T.source k) := fun x hx => by
  have hO := (T.isOpen_source k).mem_nhds hx
  have h1 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ (fun x =>
      (F'.turn k' x).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y x ∘L
        (F.turn k x).symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    contMDiffAt_clm_of_apply fun p => (hY p).contMDiffAt hO
  refine ((h1.clm_apply ((hu k).contMDiffAt hO)).congr_of_eventuallyEq
    (.of_forall fun y => ?_)).contMDiffWithinAt
  simp [read]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] in
/-- A field of linear maps which is bounded on a set and does not change norms off it. -/
private theorem isJetField_of_forall {T T' : MetricFrame I M n} {F : MetricBundle T V}
    {F' : MetricBundle T' W} {Y : M → V →L[ℝ] W} {C C' : ℝ≥0} (hC : 1 ≤ C)
    (hν : T'.volume ≤ (C : ℝ≥0∞) • T.volume)
    (hY : ∀ {u}, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x))
    (hK : ∀ x ∈ K, ‖Y x‖ ≤ C' ∧ ∀ u, F.IsDiffAt u x →
      ‖F'.gradient (fun y => Y y (u y)) x‖ ≤ C' * (‖F.gradient u x‖ + ‖u x‖))
    (hK' : ∀ x ∉ K, ‖Y x‖ ≤ 1 ∧ ∀ u, F.IsSmooth u →
      ‖F'.gradient (fun y => Y y (u y)) x‖ = ‖F.gradient u x‖) : IsJetField F F' Y (C + C') := by
  have h1 : (1 : ℝ) ≤ (C + C' : ℝ≥0) := by exact_mod_cast hC.trans le_self_add
  have h2 : (C' : ℝ) ≤ (C + C' : ℝ≥0) := NNReal.coe_le_coe.2 le_add_self
  refine ⟨hν.trans ?_, hC.trans le_self_add, hY, fun x => ?_, fun {u} x hu => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _
  · by_cases hx : x ∈ K
    · exact (hK x hx).1.trans h2
    · exact (hK' x hx).1.trans h1
  · by_cases hx : x ∈ K
    · exact ((hK x hx).2 u (hu.isDiffAt x)).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · rw [(hK' x hx).2 u hu]
      exact (le_add_of_nonneg_right (norm_nonneg (u x))).trans
        (le_mul_of_one_le_left (by positivity) h1)

variable {B : ∀ s, MetricBundle (T.stretch (G s)) W} (hB : IsFamily B) (F : MetricBundle T V)
include hB hG hK h

/-- **Fields of linear maps to the bundles of a smooth family** act on sections of class `L²_1` with
one constant. -/
theorem IsFamily.exists_isJetField {Y : P → M → V →L[ℝ] W}
    (hY : ∀ (k : T.Index) (p : V), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞ (fun z : P × M =>
      (B z.1).turn k z.2 (Y z.1 z.2 ((F.turn k z.2).symm p))) (univ ×ˢ T.source k))
    (hY' : ∀ s, ∀ x ∉ K, ‖Y s x‖ ≤ 1 ∧ ∀ u, F.IsSmooth u →
      ‖(B s).gradient (fun y => Y s y (u y)) x‖ = ‖F.gradient u x‖) :
    ∃ C, ∀ᶠ s in 𝓝 s₀, IsJetField F (B s) (Y s) C := by
  obtain ⟨C, hC, hν⟩ := hG.exists_volume_le hK h s₀
  obtain ⟨C', hC'⟩ := hB.exists_norm_gradient_le hG F hY hK s₀
  have h1 (s : P) {u : M → V} (hu : F.IsSmooth u) : (B s).IsSmooth fun x => Y s x (u x) :=
    fun (k : T.Index) => contMDiffOn_read (F := F) (F' := B s) (Y := Y s) (k := k) (k' := k)
      (fun p => ContMDiffOn.comp (hY k p) (f := fun x => (s, x)) (contMDiff_const.prodMk
        contMDiff_id).contMDiffOn fun x hx => ⟨mem_univ s, hx⟩) hu
  exact ⟨C + C', (hν.and hC').mono fun s hs => isJetField_of_forall hC hs.1.1 (h1 s) hs.2 (hY' s)⟩

/-- **Fields of linear maps from the bundles of a smooth family** act on sections of class `L²_1`
with one constant. -/
theorem IsFamily.exists_isJetField' {Y : P → M → W →L[ℝ] V}
    (hY : ∀ (k : T.Index) (p : W), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M =>
      F.turn k z.2 (Y z.1 z.2 (((B z.1).turn k z.2).symm p))) (univ ×ˢ T.source k))
    (hY' : ∀ s, ∀ x ∉ K, ‖Y s x‖ ≤ 1 ∧ ∀ u, (B s).IsSmooth u →
      ‖F.gradient (fun y => Y s y (u y)) x‖ = ‖(B s).gradient u x‖) :
    ∃ C, ∀ᶠ s in 𝓝 s₀, IsJetField (B s) F (Y s) C := by
  obtain ⟨C, hC, hν⟩ := hG.exists_volume_le hK h s₀
  obtain ⟨C', hC'⟩ := hB.exists_norm_gradient_le' hG F hY hK s₀
  have h1 (s : P) {u : M → W} (hu : (B s).IsSmooth u) : F.IsSmooth fun x => Y s x (u x) :=
    fun k => contMDiffOn_read (F := B s) (F' := F) (Y := Y s) (k := k) (k' := k)
      (fun p => ContMDiffOn.comp (hY k p) (f := fun x => (s, x)) (contMDiff_const.prodMk
        contMDiff_id).contMDiffOn fun x hx => ⟨mem_univ s, hx⟩) hu
  exact ⟨C + C', (hν.and hC').mono fun s hs => isJetField_of_forall hC hs.1.2 (h1 s) hs.2 (hY' s)⟩

omit hB

/-- **Sections of class `L²_1` for the metrics of a smooth family.** -/
theorem exists_eventually_isJetField_stretch : ∃ C, ∀ᶠ s in 𝓝 s₀,
    IsJetField F (F.stretch (G s)) (fun _ => ContinuousLinearMap.id ℝ V) C ∧
      IsJetField (F.stretch (G s)) F (fun _ => ContinuousLinearMap.id ℝ V) C := by
  have h1 (s) (x) (hx : x ∉ K) (u : M → V) :
      ‖(F.stretch (G s)).gradient u x‖ = ‖F.gradient u x‖ := by
    rw [F.gradient_stretch (G s)]
    refine congrArg norm (PiLp.ext fun i => ?_)
    rw [(G s).components_apply, h s x hx]
    simp [Matrix.one_apply]
  have hB := hG.isFamily_stretch F
  have h2 (k : T.Index) (x : M) (p : V) : F.turn k x ((F.turn k x).symm p) = p :=
    (F.turn k x).apply_symm_apply p
  obtain ⟨C, hC⟩ := hB.exists_isJetField hG hK h s₀ F (Y := fun _ _ => .id ℝ V)
    (fun k p => contMDiffOn_const.congr fun z _ => h2 k z.2 p)
    fun s x hx => ⟨ContinuousLinearMap.norm_id_le, fun u _ => h1 s x hx u⟩
  obtain ⟨C', hC'⟩ := hB.exists_isJetField' hG hK h s₀ F (Y := fun _ _ => .id ℝ V)
    (fun k p => contMDiffOn_const.congr fun z _ => h2 k z.2 p)
    fun s x hx => ⟨ContinuousLinearMap.norm_id_le, fun u _ => (h1 s x hx u).symm⟩
  exact ⟨max C C', (hC.and hC').mono fun s hs =>
    ⟨hs.1.mono (le_max_left _ _), hs.2.mono (le_max_right _ _)⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] hG hK h in
/-- The change of the components of one-forms in a gauge. -/
private theorem turn_componentMap [CompleteSpace E] (G : T.Stretch) (k : T.Index) (x : M)
    (p : PiLp 2 fun _ : Fin n => V) : (F.stretch G).forms.turn k x (G.componentMap V x p) =
      WithLp.toLp 2 fun i => ∑ j, G.turned k x i j • F.forms.turn k x p j := by
  refine PiLp.ext fun i => ?_
  rw [G.componentMap_apply fun _ => p]
  exact F.read_components G k (fun _ => p) x i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] hG hK h in
/-- The way back in a gauge. -/
private theorem turn_componentMap_inv [CompleteSpace E] (G : T.Stretch) (k : T.Index) (x : M)
    (p : PiLp 2 fun _ : Fin n => V) : F.forms.turn k x (G.inv.componentMap V x p) =
      WithLp.toLp 2 fun i => ∑ j, (G.turned k x)⁻¹ i j • (F.stretch G).forms.turn k x p j := by
  have h0 : (G.turned k x).det ≠ 0 := by
    rw [G.det_turned]
    exact (G.det_pos x).ne'
  have h1 : G.componentMap V x (G.inv.componentMap V x p) = p := by
    rw [G.inv.componentMap_apply fun _ => p, G.componentMap_apply, G.components_components_inv]
  refine PiLp.ext fun i => ?_
  have h2 := F.turn_componentMap G k x (G.inv.componentMap V x p)
  rw [h1] at h2
  rw [h2]
  have h3 := sum_smul_sum_smul (G.turned k x)⁻¹ (G.turned k x)
    (fun j => F.forms.turn k x (G.inv.componentMap V x p) j) i
  rw [Matrix.nonsing_inv_mul _ h0.isUnit] at h3
  refine Eq.trans ?_ h3.symm
  simp [Matrix.one_apply]

/-- **One-forms of class `L²_1` for the metrics of a smooth family.** -/
theorem exists_eventually_isJetField_forms [T2Space M] : ∃ C, ∀ᶠ s in 𝓝 s₀,
    IsJetField F.forms (F.stretch (G s)).forms ((G s).componentMap V) C ∧
      IsJetField (F.stretch (G s)).forms F.forms ((G s).inv.componentMap V) C := by
  have hB := (hG.isFamily_stretch F).forms hG
  have hid {T : MetricFrame I M n} (G : T.Stretch) {x : M} (hx : G.toFun x = 1) :
      ‖G.componentMap V x‖ ≤ 1 := by
    refine (congrArg norm (ContinuousLinearMap.ext fun a => PiLp.ext fun i => ?_ :
      G.componentMap V x = .id ℝ _)).trans_le ContinuousLinearMap.norm_id_le
    rw [G.componentMap_apply (fun _ => a), G.components_apply, hx]
    simp [Matrix.one_apply]
  have hsum {Z : Fin n → Fin n → P × M → ℝ} {k : T.Index} (p : PiLp 2 fun _ : Fin n => V)
      (hZ : ∀ i j, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Z i j) (univ ×ˢ T.source k)) :
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞
        (fun z => WithLp.toLp 2 fun i => ∑ j, Z i j z • p j) (univ ×ˢ T.source k) :=
    (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2 fun i =>
      contMDiffOn_finsetSum fun j _ => (hZ i j).smul contMDiffOn_const)
  have hU := hK.isClosed.isOpen_compl
  obtain ⟨C, hC⟩ := hB.exists_isJetField hG hK h s₀ F.forms (Y := fun s => (G s).componentMap V)
    (fun k p => (hsum p (hG k)).congr fun z _ => by
      rw [F.turn_componentMap, LinearIsometryEquiv.apply_symm_apply])
    fun s x hx => ⟨hid (G s) (h s x hx), fun a ha => by
      simp only [(G s).componentMap_apply]
      exact congrArg norm (F.gradient_components hU (h s) (isSmooth_iff.1 ha x) hx)⟩
  obtain ⟨C', hC'⟩ := hB.exists_isJetField' hG hK h s₀ F.forms
    (Y := fun s => (G s).inv.componentMap V)
    (fun k p => (hsum p (hG.contMDiffOn_inv_turned k)).congr fun z _ => by
      rw [F.turn_componentMap_inv, LinearIsometryEquiv.apply_symm_apply])
    fun s x hx => ⟨hid (G s).inv (by
      show ((G s).toFun x)⁻¹ = 1
      rw [h s x hx, inv_one]), fun a ha => by
      simp only [(G s).inv.componentMap_apply]
      have h1 : F.forms.IsSmooth ((G s).inv.components a) := by
        rw [← F.isSmooth_components (G s), (G s).components_components_inv]
        exact ha
      have h2 := F.gradient_components hU (h s) (isSmooth_iff.1 h1 x) hx
      rw [(G s).components_components_inv] at h2
      exact congrArg norm h2.symm⟩
  exact ⟨max C C', (hC.and hC').mono fun s hs =>
    ⟨hs.1.mono (le_max_left _ _), hs.2.mono (le_max_right _ _)⟩⟩

end MetricBundle

end FurtherProofs.InstantonKnot
