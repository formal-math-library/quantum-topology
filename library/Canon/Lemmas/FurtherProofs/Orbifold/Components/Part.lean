/-
Closed and open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExtendedField
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart

/-!
# Closed and open parts of orbifolds

Sections of a bundle over a closed and open part of an orbifold are extended by zero to sections
over the orbifold, with the same derivatives and norms.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart`: bundles over closed and open parts.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.isSmooth_extend`: extensions by zero.
* `FurtherProofs.Orbifold.MetricBundle.isClopenPart_onPart`: the restriction of a bundle.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

private theorem re_extend {X X' : Type*} {n : ℕ} {j : X' → X} (hj : Function.Injective j)
    {A : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : ∀ y i, (A y i).re = 0) (x : X) (i : Fin n) :
    (Function.extend j A 0 x i).re = 0 := by
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    rw [hj.extend_apply, hA]
  · rw [Function.extend_apply' _ _ _ hx]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {n : ℕ}

section Section

variable {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : MetricBundle T' V}

/-- The bundle `G` is the restriction of the bundle `F` to a closed and open part. -/
structure MetricBundle.IsClopenPart (F : MetricBundle T V) (G : MetricBundle T' V)
    (j : OpenPartialHomeomorph X' X) : Prop where
  isIdentification : G.IsIdentification F j
  source_eq : j.source = univ
  isClosed_target : IsClosed j.target

/-- **The restriction of a bundle** to a closed and open part. -/
theorem MetricBundle.isClopenPart_onPart [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {O : Opens X} (hO : IsClosed (O : Set X)) (h : Nonempty O) :
    F.IsClopenPart (F.onPart O) (O.openPartialHomeomorphSubtypeCoe h) where
  isIdentification := F.isIdentification_onPart fun _ _ => rfl
  source_eq := O.openPartialHomeomorphSubtypeCoe_source h
  isClosed_target := by rwa [O.openPartialHomeomorphSubtypeCoe_target h]

namespace MetricBundle.IsClopenPart

variable (h : F.IsClopenPart G j)
include h

theorem mem_source (y : X') : y ∈ j.source := h.source_eq ▸ mem_univ y

theorem isOpenEmbedding : Topology.IsOpenEmbedding j := j.isOpenEmbedding h.source_eq

theorem injective : Function.Injective j := h.isOpenEmbedding.injective

theorem range_eq : range j = j.target := by
  rw [← j.image_source_eq_target, h.source_eq, image_univ]

/-- Near the other points nothing is changed by the part. -/
theorem extend_eventuallyEq {W : Type*} (g : X' → W) (f : X → W) {x : X} (hx : x ∉ range j) :
    Function.extend j g f =ᶠ[𝓝 x] f := by
  have h1 : IsClosed (range j) := h.range_eq ▸ h.isClosed_target
  filter_upwards [h1.isOpen_compl.mem_nhds hx] with z hz using Function.extend_apply' _ _ _ hz

/-- The norm of an extension by zero. -/
theorem enorm_extend {W : Type*} [NormedAddCommGroup W] (a : X' → W) :
    (fun x => ‖Function.extend j a 0 x‖ₑ) = Function.extend j (fun y => ‖a y‖ₑ) 0 :=
  funext fun x => by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, enorm_zero]

/-- The cylinder over the part. -/
theorem cylinder : F.cylinder.IsClopenPart G.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) where
  isIdentification := MetricBundle.IsIdentification.cylinder h.isIdentification
  source_eq := by simp [h.source_eq]
  isClosed_target := isClosed_univ.prod h.isClosed_target

variable [FiniteDimensional ℝ V]

/-- The one-forms over the part. -/
theorem forms : F.forms.IsClopenPart G.forms j where
  isIdentification := MetricBundle.IsIdentification.forms h.isIdentification
  source_eq := h.source_eq
  isClosed_target := h.isClosed_target

section Boundaryless

variable [I.Boundaryless] [I'.Boundaryless] {f : X → V} {g : X' → V} {y : X'}

/-- Smooth sections restrict to the part. -/
theorem isSmooth_comp (hf : F.IsSmooth f) : G.IsSmooth (f ∘ j) :=
  isSmooth_iff.2 fun y => (MetricBundle.IsIdentification.isSmoothAt_comp_iff h.isIdentification
    (h.mem_source y)).2 (hf.isSmoothAt _)

/-- **Extensions by zero** of smooth sections are smooth. -/
theorem isSmooth_extend (hg : G.IsSmooth g) : F.IsSmooth (Function.extend j g 0) :=
  isSmooth_iff.2 fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      refine (MetricBundle.IsIdentification.isSmoothAt_comp_iff h.isIdentification
        (h.mem_source y)).1 ?_
      rw [Function.extend_comp h.injective]
      exact hg.isSmoothAt y
    · exact (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq (h.extend_eventuallyEq g 0 hx)

omit h in
/-- Sections are smooth if they are smooth over parts which cover the orbifold. -/
theorem isSmooth_iff_forall {κ : Type*} {Y : κ → Type*} [∀ k, TopologicalSpace (Y k)]
    [∀ k, OrbifoldSpace I' (Y k)] {T' : ∀ k, MetricFrame I' (Y k) n}
    {G : ∀ k, MetricBundle (T' k) V} {j : ∀ k, OpenPartialHomeomorph (Y k) X}
    (h : ∀ k, F.IsClopenPart (G k) (j k)) (hj : ∀ x, ∃ k y, j k y = x) :
    F.IsSmooth f ↔ ∀ k, (G k).IsSmooth (f ∘ j k) :=
  ⟨fun hf k => (h k).isSmooth_comp hf, fun hf => isSmooth_iff.2 fun x => by
    obtain ⟨k, y, rfl⟩ := hj x
    exact (MetricBundle.IsIdentification.isSmoothAt_comp_iff (h k).isIdentification
      ((h k).mem_source y)).1 ((hf k).isSmoothAt y)⟩

theorem deriv_comp (hf : F.IsDiffAt f (j y)) (i : Fin n) :
    G.deriv i (f ∘ j) y = F.deriv i f (j y) :=
  MetricBundle.IsIdentification.deriv_comp h.isIdentification (h.mem_source y) hf i

/-- The derivatives of extensions by zero. -/
theorem deriv_extend (hg : G.IsSmooth g) (i : Fin n) :
    F.deriv i (Function.extend j g 0) = Function.extend j (G.deriv i g) 0 := funext fun x => by
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    rw [← h.deriv_comp ((h.isSmooth_extend hg).isDiffAt _), Function.extend_comp h.injective,
      h.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hx]
    exact deriv_eq_zero_of_notMem_tsupport i
      (notMem_tsupport_iff_eventuallyEq.2 (h.extend_eventuallyEq g 0 hx))

theorem orderSize_comp (m : ℕ) (hf : F.IsSmooth f) :
    G.orderSize m (f ∘ j) = F.orderSize m f ∘ j := funext fun y =>
  MetricBundle.IsIdentification.orderSize_comp h.isIdentification m (h.mem_source y)
    (hf.isSmoothAt _)

/-- The sizes of extensions by zero. -/
theorem orderSize_extend (m : ℕ) (hg : G.IsSmooth g) :
    F.orderSize m (Function.extend j g 0) = Function.extend j (G.orderSize m g) 0 :=
  funext fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      have h1 := h.orderSize_comp m (h.isSmooth_extend hg)
      rw [Function.extend_comp h.injective] at h1
      rw [h.injective.extend_apply, h1, Function.comp_apply]
    · rw [Function.extend_apply' _ _ _ hx]
      exact orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 (h.extend_eventuallyEq g 0 hx))

end Boundaryless

section Volume

variable [I.Boundaryless] [I'.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']

omit [FiniteDimensional ℝ V] in
/-- **The volume** of the part. -/
theorem map_volume : T'.volume.map j = T.volume.restrict (range j) := by
  have h1 := h.isIdentification.toIsIdentification.map_restrict
  rwa [h.source_eq, Measure.restrict_univ, ← h.range_eq] at h1

omit [FiniteDimensional ℝ V] in
/-- The integral of a function extended by zero. -/
theorem integral_extend {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : X' → W) :
    ∫ x, Function.extend j f 0 x ∂T.volume = ∫ y, f y ∂T'.volume := by
  have h1 : ∀ x ∉ range j, Function.extend j f 0 x = 0 := fun x => Function.extend_apply' _ _ x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1, ← h.map_volume,
    h.isOpenEmbedding.measurableEmbedding.integral_map]
  exact integral_congr_ae (ae_of_all _ fun x => h.injective.extend_apply _ _ _)

omit [FiniteDimensional ℝ V] in
/-- The norm of the restriction of a function. -/
theorem eLpNorm_comp_le (f : X → ℝ≥0∞) (p : ℝ≥0∞) :
    eLpNorm (f ∘ j) p T'.volume ≤ eLpNorm f p T.volume := by
  rw [← h.isOpenEmbedding.measurableEmbedding.eLpNorm_map_measure, h.map_volume]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

omit [FiniteDimensional ℝ V] in
/-- The norm of a function extended by zero. -/
theorem eLpNorm_extend (f : X' → ℝ≥0∞) (p : ℝ≥0∞) :
    eLpNorm (Function.extend j f 0) p T.volume = eLpNorm f p T'.volume := by
  have hj := h.isOpenEmbedding.measurableEmbedding
  have h1 : (range j).indicator (Function.extend j f 0) = Function.extend j f 0 :=
    indicator_eq_self.2 fun x hx => by_contra fun h2 => hx (Function.extend_apply' _ _ x h2)
  rw [← h1, eLpNorm_indicator_eq_eLpNorm_restrict hj.measurableSet_range, ← h.map_volume,
    hj.eLpNorm_map_measure, Function.extend_comp h.injective]

end Volume

end MetricBundle.IsClopenPart

end Section

section Connection

variable [I.Boundaryless] [I'.Boundaryless] {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {F : QuaternionBundle T} {G : QuaternionBundle T'}
  (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j)

namespace MetricBundle.IsClopenPart

include h

/-- The restriction of a path of connections. -/
theorem isConnectionPath_comp {A : ℝ → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) : G.IsConnectionPath fun t => A t ∘ j where
  isSmooth := by
    have h1 : (fun p : ℝ × X => A p.1 p.2) ∘ (OpenPartialHomeomorph.refl ℝ).prod j =
      fun p => (A p.1 ∘ j) p.2 := rfl
    rw [← h1]
    exact h.forms.cylinder.isSmooth_comp hA.isSmooth
  re_eq_zero t y := hA.re_eq_zero t (j y)

/-- The restriction of a connection. -/
theorem isConnection_comp {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    G.IsConnection (A ∘ j) :=
  ⟨h.forms.isSmooth_comp hA.1, fun y => hA.2 (j y)⟩

/-- The extension of a path of connections. -/
theorem isConnectionPath_extend {A : ℝ → X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : G.IsConnectionPath A) : F.IsConnectionPath fun t => Function.extend j (A t) 0 := by
  refine ⟨?_, fun t => re_extend h.injective (hA.2 t)⟩
  have h1 := h.forms.cylinder.isSmooth_extend hA.1
  exact (congrArg F.forms.cylinder.IsSmooth (funext fun p =>
    MetricBundle.IsWindow.extend_prodMap h.injective (fun q : ℝ × X' => A q.1 q.2) p)).mp h1

/-- The extension of a connection. -/
theorem isConnection_extend {A : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : G.IsConnection A) :
    F.IsConnection (Function.extend j A 0) :=
  ⟨h.forms.isSmooth_extend hA.1, re_extend h.injective hA.2⟩

/-- The extension of a gauge transformation. -/
theorem extend_mem_gaugeGroup {u : X' → ℍ[ℝ]} (hu : u ∈ G.gaugeGroup) :
    Function.extend j u 1 ∈ F.gaugeGroup := by
  have h1 : Function.extend j u (1 : X → ℍ[ℝ]) =
      Function.extend j (fun y => u y - 1) 0 + fun _ => 1 := funext fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      simp [h.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hx]
  refine ⟨?_, fun x => ?_⟩
  · rw [h1]
    exact (h.isSmooth_extend (hu.1.sub (one_mem G.gaugeGroup).1)).add (one_mem F.gaugeGroup).1
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply, hu.2]
    · simp [Function.extend_apply' _ _ _ hx]

/-- The restriction of a gauge transformation. -/
theorem comp_mem_gaugeGroup {u : X → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) : u ∘ j ∈ G.gaugeGroup :=
  ⟨h.isSmooth_comp hu.1, fun y => hu.2 (j y)⟩

/-- The restriction of a transform. -/
theorem gaugeTransform_comp {u : X → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform u A ∘ j = G.gaugeTransform (u ∘ j) (A ∘ j) := funext fun y => PiLp.ext fun i =>
  congrArg (fun p => (u (j y))⁻¹ * A (j y) i * u (j y) + (u (j y))⁻¹ * p)
    (h.deriv_comp (hu.1.isDiffAt _) i).symm

/-- **The transforms of an extension.** -/
theorem gaugeTransform_extend {u : X' → ℍ[ℝ]} (hu : u ∈ G.gaugeGroup)
    (A : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform (Function.extend j u 1) (Function.extend j A 0) =
      Function.extend j (G.gaugeTransform u A) 0 := funext fun x => PiLp.ext fun i => by
  have hu' := h.extend_mem_gaugeGroup hu
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    have h1 := h.deriv_comp (hu'.1.isDiffAt (j y)) i
    rw [Function.extend_comp h.injective] at h1
    rw [h.injective.extend_apply, QuaternionBundle.gaugeTransform_apply,
      QuaternionBundle.gaugeTransform_apply, h.injective.extend_apply, h.injective.extend_apply, h1]
  · have h1 := (MetricBundle.deriv_congr_of_eventuallyEq (F := F.toMetricBundle)
      (h.extend_eventuallyEq u 1 hx) i).trans QuaternionBundle.deriv_one
    rw [QuaternionBundle.gaugeTransform_apply, h1]
    simp [Function.extend_apply' _ _ _ hx]

end MetricBundle.IsClopenPart

end Connection

end FurtherProofs.Orbifold
