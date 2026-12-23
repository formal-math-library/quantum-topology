/-
The sign of a symmetry of a closed four-manifold which is isotopic to an isometry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.MetricProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Motion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.SmoothFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OtherMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Images
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Isotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Signs of symmetries of closed manifolds

Let a closed four-manifold with a bundle have a metric and a connection for which the linearised
equation of anti-self-duality is injective and has a cokernel of dimension one.  Let a symmetry keep
both and reverse the cokernel.  Then all symmetries which are isotopic to it reverse orientations of
the linearised equations, for all metrics.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsReversing`: symmetries which
  reverse orientations.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.isReversing`: **the sign**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (FormSpace valueTurn stabilised)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem norm_single (p : ℍ[ℝ]) :
    ‖(WithLp.toLp 2 (Pi.single 0 p) : FormSpace)‖ = ‖p‖ := by
  simp

/-- Bounded functions which move continuously at each point. -/
private theorem continuous_of_norm_le {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] {f : ℝ → Lp V 2 μ} {g : ℝ → X → V}
    (hfg : ∀ l, f l =ᵐ[μ] g l) (hg : ∀ x, Continuous fun l => g l x) {C : ℝ}
    (hC : ∀ l x, ‖g l x‖ ≤ C) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun l₀ => (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have h3 (l : ℝ) : (fun x => g l x - g l₀ x) =ᵐ[μ] f l - f l₀ := (hfg l).symm.sub (hfg l₀).symm
  refine (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
    (memLp_const (C + C)) (.of_forall fun l =>
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).congr (h3 l).symm)
        (.of_forall fun l => ae_of_all _ fun x => (norm_sub_le _ _).trans
          (add_le_add (hC l x) (hC l₀ x))) (ae_of_all _ fun x => ?_)).congr fun l =>
            eLpNorm_congr_ae (h3 l)
  simpa using ((hg x).tendsto l₀).sub_const (g l₀ x)

namespace QuaternionBundle

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {C : Set M}
  {r : ℝ → Equiv.Perm M} {U : ℝ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Sections which are carried back depend continuously on the parameter. -/
private theorem IsSymmetry.continuous_symm_apply (h : F.IsSymmetry r U C) {φ : M → ℍ[ℝ]}
    (hφ : F.IsSmooth φ) (x : M) : Continuous fun l => (U l x).symm (φ (r l x)) := by
  refine continuous_iff_continuousAt.2 fun l₀ => ?_
  set k := T.index (r l₀ x)
  set m := T.index x
  have hk : r l₀ x ∈ T.source k := T.mem_source_index _
  have hr : ContinuousAt (fun l => r l x) l₀ :=
    (h.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  let L (l : ℝ) : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := ((F.turn m x).symm.trans ((U l x).trans
    (F.turn k (r l x)))).toContinuousLinearEquiv
  have h1 : ContinuousAt (fun l => (L l : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) l₀ :=
    (h.contMDiffAt_lift (q := (l₀, x)) hk (T.mem_source_index x)).continuousAt.comp
      (f := fun l => (l, x)) (continuous_id.prodMk continuous_const).continuousAt
  have h2 : ContinuousAt (fun l => (L l : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).inverse) l₀ :=
    (contDiffAt_map_inverse (n := 0) (L l₀)).continuousAt.tendsto.comp h1
  have h3 : ContinuousAt (fun l => F.read k φ (r l x)) l₀ :=
    ((MetricBundle.isSmoothAt_iff hk).1 (hφ.isSmoothAt _)).continuousAt.tendsto.comp hr
  have h4 := (F.turn m x).symm.continuous.continuousAt.comp (h2.clm_apply h3)
  refine h4.congr (.of_forall fun l => ?_)
  show (F.turn m x).symm ((L l : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).inverse (F.turn k (r l x) (φ (r l x)))) = _
  rw [ContinuousLinearMap.inverse_equiv]
  simp [L]

end Symmetry

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {r : ℝ → Equiv.Perm M} {U : ℝ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsSymmetry r U univ)
  {G₀ G : T.Stretch} (hG₀ : ∀ x, (G₀.toFun x).PosDef) (hG : ∀ x, (G.toFun x).PosDef)

/-- The time on the unit interval. -/
private def time (t : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- The metrics from `G₀` to `G`. -/
private def source (s : ℝ) : T.Stretch := .line G₀ G hG₀ hG (time s)

private theorem posDef_source (s : ℝ) (x : M) : ((source hG₀ hG s).toFun x).PosDef :=
  convex_posDef n (hG₀ x) (hG x) (sub_nonneg.2 (time s).2.2) (time s).2.1 (sub_add_cancel 1 _)

private theorem isSmoothFamily_source : MetricFrame.IsSmoothFamily (source hG₀ hG) :=
  (MetricFrame.isSmoothFamily_const G₀).line (MetricFrame.isSmoothFamily_const G) (fun _ => hG₀)
    (fun _ => hG) Real.smoothTransition.contDiff fun s => (time s).2

private theorem source_zero : source hG₀ hG 0 = G₀ := MetricFrame.Stretch.ext <| funext fun x => by
  simp [source, time]

private theorem source_one : source hG₀ hG 1 = G := MetricFrame.Stretch.ext <| funext fun x => by
  simp [source, time]

variable [FiniteDimensional ℝ E]

/-- The metrics which are carried back. -/
private def target (s l : ℝ) : T.Stretch :=
  (source hG₀ hG s).comap (h.contMDiff_apply l) (h.det_derivMatrix_pos l)

private theorem posDef_target (s l : ℝ) (x : M) : ((target h hG₀ hG s l).toFun x).PosDef :=
  (source hG₀ hG s).posDef_comap (h.contMDiff_apply l) (h.det_derivMatrix_pos l) x

/-- The metrics between them. -/
private def between (z : ℝ × ℝ × ℝ) : T.Stretch :=
  .line (source hG₀ hG z.1) (target h hG₀ hG z.1 z.2.1) (posDef_source hG₀ hG z.1)
    (posDef_target h hG₀ hG z.1 z.2.1) (time z.2.2)

private theorem posDef_between (z : ℝ × ℝ × ℝ) (x : M) :
    ((between h hG₀ hG z).toFun x).PosDef :=
  convex_posDef n (posDef_source hG₀ hG _ x) (posDef_target h hG₀ hG _ _ x)
    (sub_nonneg.2 (time _).2.2) (time _).2.1 (sub_add_cancel 1 _)

private theorem isSmoothFamily_between : MetricFrame.IsSmoothFamily (between h hG₀ hG) := by
  have h1 : MetricFrame.IsSmoothFamily fun z : ℝ × ℝ × ℝ => source hG₀ hG z.1 :=
    (isSmoothFamily_source hG₀ hG).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : MetricFrame.IsSmoothFamily fun z : ℝ × ℝ × ℝ => target h hG₀ hG z.1 z.2.1 :=
    h1.comap (h.comp h2).contMDiff _ _
  exact h1.line h3 (fun z => posDef_source hG₀ hG z.1) (fun z => posDef_target h hG₀ hG z.1 z.2.1)
    (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd)) fun z => (time _).2

private theorem between_zero (s l : ℝ) : between h hG₀ hG (s, l, 0) = source hG₀ hG s :=
  MetricFrame.Stretch.ext <| funext fun x => by simp [between, time]

private theorem between_one (s l : ℝ) : between h hG₀ hG (s, l, 1) = target h hG₀ hG s l :=
  MetricFrame.Stretch.ext <| funext fun x => by simp [between, time]

end Closed

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Symmetries which reverse orientations** of the linearised equations.  For each metric `G` the
equations vary along a path from `G` to the metric which is carried back, and the symmetry carries
the first one to the last one. -/
def IsEquivalence.IsReversing {j : OpenPartialHomeomorph M M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {K : Set M} (h : F.IsEquivalence F j U K) : Prop :=
  ∀ G : T.Stretch, (∀ x, (G.toFun x).PosDef) →
    let G' := G.comap h.contMDiff h.det_derivMatrix_pos
    ∃ (D : ℝ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
      (b : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) (o : Orientation D)
      (a : F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets)
      (β : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
      (O : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4),
      Continuous D ∧ (∀ t, IsFredholm (D t)) ∧ F.imaginaryForms.IsLowerTerm b ∧
      (∀ t, F.imaginaryForms.HasSymbol (fun x => metricSymbol ((1 - Real.smoothTransition t) •
        G.toFun x + Real.smoothTransition t • G'.toFun x)) b (D t)) ∧
      o.IsTurned o 0 1 a β (-1) ∧ F.imaginaryForms.IsMotion a β j (fun x => h.variation x) O ∧
      ∀ x v, toForm (O x v) = formMap (valueTurn (G'.turnAlong G j x)) (U x).symm (toForm v)

variable [I.Boundaryless] [CompactSpace M] {r : ℝ → Equiv.Perm M} {U : ℝ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsSymmetry r U univ)

/-- **The sign of an isotopy of a closed manifold.**  The first symmetry keeps the metric `G₀` and
the connection `A₀` and reverses the section `φ` which spans the cokernel. -/
theorem IsSymmetry.isReversing {G₀ : T.Stretch} (hG₀ : ∀ x, (G₀.toFun x).PosDef)
    (h0 : G₀.comap (h.contMDiff_apply 0) (h.det_derivMatrix_pos 0) = G₀) {A₀ : M → FormSpace}
    (hA₀ : F.IsConnection A₀) (h0' : (h.isEquivalence 0 isCompact_univ).carry A₀ = A₀)
    {D₀ : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD₀ : F.IsDeformation G₀ A₀ D₀) {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : (stabilised D₀ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).smulRight q) (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible) {φ : M → ℍ[ℝ]} (hφ : F.IsSmooth φ)
    (hqφ : ∀ᵐ x ∂T.volume, toForm (q x) = WithLp.toLp 2 (Pi.single 0 (φ x)))
    (hφ0 : ∀ x, (U 0 x).symm (φ (r 0 x)) = -φ x) :
    (h.isEquivalence 1 isCompact_univ).IsReversing := by
  intro G hG G'
  have hb {B : M → FormSpace} (hB : F.IsConnection B) : ∃ C, ∀ x, ‖B x‖ ≤ C :=
    (isCompact_range hB.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩
  let A (z : ℝ × ℝ × ℝ) (x : M) : FormSpace := A₀ x + Real.smoothTransition z.2.2 •
    ((h.isEquivalence z.2.1 isCompact_univ).carry A₀ x - A₀ x)
  have hA : F.forms.IsSmoothFamily univ A := by
    have h1 : F.forms.IsSmoothFamily univ fun (z : ℝ × ℝ × ℝ) x =>
        (h.isEquivalence z.2.1 isCompact_univ).carry A₀ x - A₀ x :=
      ((h.isSmoothFamily_carry isCompact_univ hA₀.1).comp_param (φ := fun z : ℝ × ℝ × ℝ => z.2.1)
        (contDiff_fst.comp contDiff_snd).contDiffOn fun _ _ => mem_univ _).sub
          hA₀.1.isSmoothFamily
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        fun q : (ℝ × ℝ × ℝ) × M => Real.smoothTransition q.1.2.2 :=
      (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd)).contMDiff.comp
        contMDiff_fst
    exact hA₀.1.isSmoothFamily.add fun k => (h2.contMDiffOn.smul (h1 k)).congr fun _ _ =>
      map_smul _ _ _
  have hA' (z : ℝ × ℝ × ℝ) : F.IsConnection (A z) := by
    have h1 := (h.isEquivalence z.2.1 isCompact_univ).isConnection_carry.2 hA₀
    refine ⟨hA.isSmooth (mem_univ z), fun x i => ?_⟩
    simp [A, hA₀.2 x i, h1.2 x i]
  have hA0 (s l : ℝ) : A (s, l, 0) = A₀ := funext fun x => by simp [A]
  have hA1 (s l : ℝ) : A (s, l, 1) = (h.isEquivalence l isCompact_univ).carry A₀ :=
    funext fun x => by simp [A]
  obtain ⟨hm, D, hD, hDs, hDd⟩ := F.exists_contDiff_deformation (isSmoothFamily_between h hG₀ hG)
    isCompact_univ (fun _ x hx => absurd (mem_univ x) hx) hA hA' hA₀ (hb hA₀)
      fun _ x hx => absurd (mem_univ x) hx
  have hDd' (z : ℝ × ℝ × ℝ) : F.IsDeformation (between h hG₀ hG z) (A z) (D z) := hDd z
  have hf (z : ℝ × ℝ × ℝ) : IsFredholm (D z) := by
    refine (F.isFredholm_index_eq_of_posDef isCompact_univ (fun x hx => absurd (mem_univ x) hx)
      (posDef_between h hG₀ hG z) (hA' z) (hb (hA' z)) (B := 0)
        (MetricBundle.isLowerTerm_of_isCompactOperator isCompactOperator_zero)
          (fun J w hJ => ?_) ?_).1
    · filter_upwards [hDd z J w hJ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx hx'
      rw [hx, zero_apply, hx', Pi.zero_apply, map_zero, add_zero]
    · rw [add_zero]
      exact (isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
        isDiracSymbol_imaginarySymbol _).1
  obtain ⟨o⟩ := Orientation.nonempty hD.continuous fun z => exists_corner_eq (hf z)
  have hc (x : M) : Continuous fun s => (source hG₀ hG s).toFun x :=
    continuous_matrix fun i j => ((isSmoothFamily_source hG₀ hG).contDiff x i j).continuous
  have hc' (l : ℝ) (x : M) : Continuous fun s => (target h hG₀ hG s l).toFun x :=
    continuous_matrix fun i j => (((isSmoothFamily_source hG₀ hG).comap (h.comp
      (contDiff_const (c := l))).contMDiff _ _).contDiff x i j).continuous
  have hP (l : ℝ) := (h.isEquivalence l isCompact_univ).isImage_comap (source hG₀ hG)
  let S (l : ℝ) := (hP l).transfer hc (hc' l)
  have hd0 (s l : ℝ) : F.IsDeformation (source hG₀ hG s) A₀ (D (s, l, 0)) := by
    have h1 := hDd' (s, l, 0)
    rwa [between_zero, hA0] at h1
  have hd1 (s l : ℝ) : F.IsDeformation (target h hG₀ hG s l)
      ((h.isEquivalence l isCompact_univ).carry A₀) (D (s, l, 1)) := by
    have h1 := hDd' (s, l, 1)
    rwa [between_one, hA1] at h1
  have hval (l : ℝ) : ∀ᵐ x ∂T.volume, toForm ((S l).values 0 q x) =
      WithLp.toLp 2 (Pi.single 0 ((U l x).symm (φ (r l x)))) := by
    filter_upwards [(hP l).coeFn_values hc (hc' l) 0 q,
      ((h.isEquivalence l isCompact_univ).ae_iff _).2 hqφ] with x h1 h2
    rw [h1, (hP l).toForm_value, h2]
    exact formMap_valueTurn_single _ _ _
  have h1 := o.isTurned_of_isotopy hD.continuous hf (a := fun l => (S l).jets)
    (β := fun s l => (S l).values s) (fun s l J => (hP l).deformation_jets hc (hc' l) hA₀ (hd0 s l)
      (hd1 s l) J) (D₀ := D₀) (fun l => ?_) (fun t => ?_) hq ?_ ?_ (l := 1)
        ((hP 1).continuous_values hc (hc' 1)) 1
  · refine ⟨fun t => D (1, 1, t), _, _, _, _, _, hD.continuous.comp (by fun_prop), fun t => hf _,
      MetricBundle.isLowerTerm_fieldMulL hm, fun t => ?_, h1, (hP 1).isMotion hc (hc' 1) 1,
        fun x v => ?_⟩
    · have h2 := hDs (1, 1, t)
      have h3 : (between h hG₀ hG (1, 1, t)).toFun = fun x =>
          (1 - Real.smoothTransition t) • G.toFun x + Real.smoothTransition t •
            (G.comap (h.contMDiff_apply 1) (h.det_derivMatrix_pos 1)).toFun x := by
        simp only [between, target, source_one]
        rfl
      simp only [h3] at h2
      exact h2
    · have h2 := (hP 1).toForm_value 1 x v
      simp only [metricProblem, source_one] at h2
      exact h2
  · have h2 := hd0 0 l
    rw [source_zero] at h2
    exact h2.eq hD₀
  · have h2 : A (0, 0, t) = A₀ := funext fun x => by simp [A, h0']
    have h3 : target h hG₀ hG 0 0 = G₀ := by
      rw [target, source_zero, h0]
    have h4 : between h hG₀ hG (0, 0, t) = G₀ := MetricFrame.Stretch.ext <| funext fun x => by
      simp only [between, source_zero, h3]
      simp [← add_smul]
    have h5 := hDd' (0, 0, t)
    rw [h4, h2] at h5
    exact h5.eq hD₀
  · refine Lp.ext ?_
    filter_upwards [hval 0, hqφ, Lp.coeFn_neg q] with x h2 h3 h4
    refine toForm.injective ?_
    rw [h2, h4, Pi.neg_apply, map_neg, h3, hφ0, Pi.single_neg]
    rfl
  · have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
    obtain ⟨C, hC⟩ := (isCompact_range hφ.continuous_norm).bddAbove
    refine continuous_of_norm_le (g := fun l x =>
      imaginaryPart (WithLp.toLp 2 (Pi.single 0 ((U l x).symm (φ (r l x)))))) (fun l => ?_)
        (fun x => ?_) (C := C) fun l x => ?_
    · filter_upwards [hval l] with x hx
      rw [← hx, imaginaryPart_toForm]
    · exact imaginaryPart.continuous.comp ((PiLp.continuous_toLp 2 _).comp
        ((continuous_single 0).comp (h.continuous_symm_apply hφ x)))
    · refine (norm_imaginaryPart_le _).trans ?_
      rw [norm_single, LinearIsometryEquiv.norm_map]
      exact hC ⟨_, rfl⟩

end Sign

end QuaternionBundle

end FurtherProofs.InstantonKnot
