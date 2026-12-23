/-
Numbers of trajectories over closed three-manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.UniversalSurjective
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.SliceParity
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Coherent

/-!
# Numbers of trajectories over manifolds and orbifolds

If a closed orbifold of dimension three with a bundle and a perturbation is a manifold with such
data, then the trajectories are the same, with the same signs and parities.

## Main results

* `FurtherProofs.Orbifold.isClock_plainSlice`: functions which tell the classes apart.
* `FurtherProofs.Orbifold.hasParity_plainSlice`: the parities of the linearised equations.
* `FurtherProofs.Orbifold.isCount_plainSigns`: **the numbers of trajectories.**
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (corner corner_carried isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- **Perturbations which detect one-forms** over the manifold do so over the orbifold. -/
theorem MetricBundle.IsPlain.detects_ofTerm {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [T2Space M] {T : MetricFrame I M 3} {S : InstantonKnot.MetricFrame I M 3}
    {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
    (h : F.toMetricBundle.IsPlain G.toMetricBundle) {𝓣 : Set (InstantonKnot.SliceTerm G)}
    (h𝓣 : InstantonKnot.SliceTerm.Detects 𝓣) : SliceTerm.Detects (h.ofTerm '' 𝓣) := by
  intro a ha hψ b hb hdiv hb'
  refine h𝓣 a b (h.isConnection_iff.1 ha) (h.isConnection_iff.1 hb) (fun ψ hψ' h0 => ?_)
    (fun y => ?_) fun P hP => ?_
  · refine hψ ψ ⟨h.isSmooth_iff.2 hψ'.isSmooth, hψ'.hasCompactSupport, hψ'.re_eq_zero⟩ ?_
    refine Eq.trans (funext fun x => PiLp.ext fun i => ?_) h0
    exact congrArg (· + ⁅a x i, ψ x⁆) (congrFun (h.deriv_eq (h.isSmooth_iff.2 hψ'.isSmooth) i) x)
  · rw [← h.divergence_eq hb.1]
    exact hdiv y
  · have h1 := hb' _ (mem_image_of_mem _ hP)
    rwa [h.ofTerm_toFun, h.volume_eq] at h1

attribute [local instance] plainSpace

variable {N : InstantonKnot.SliceDatum I}

theorem isClock_plainSlice {S : InstantonKnot.SliceTerm N.bundle} {s : N.CriticalClass}
    (hS : N.IsClock S s) :
    (plainSlice N).IsClock (isPlain_plainSlice.ofTerm S) (plainClass N s) := by
  obtain ⟨δ, hδ, h⟩ := hS
  refine ⟨δ, hδ, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := h A (isPlain_plainSlice.isConnection_iff.1 hA)
  refine ⟨fun h3 => h1 (isNear_plainSlice.1 h3), fun t ht h3 => ?_⟩
  obtain ⟨t, rfl⟩ := (plainClass N).surjective t
  exact h2 t (fun h4 => ht (congrArg _ h4)) (isNear_plainSlice.1 h3)

/-- **The parities of the linearised equations** are the same. -/
theorem hasParity_plainSlice {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0))) :
    (plainSlice N).cylinder.HasParity ((plainSlice N).family Unit)
      fun x => d ((plainClass N).symm (x (.inl 0))) + d ((plainClass N).symm (x (.inr 0))) := by
  intro x z hz p q S hS i
  have hW := SliceDatum.isPlain_cylinder N
  refine hd ((hW.withLimits_eq isPlain_cylinderBundle x).subset hz)
    (S := InstantonKnot.carried isPlain_cylinderBundle.formJets isPlain_cylinderBundle.formLp S)
      ?_ (isInvertible_carried i)
  exact InstantonKnot.Orientation.corner_carried_eq
    (D := fun _ : Unit => (((plainSlice N).family Unit).problem fun _ _ => ()).fieldOperator z)
    (D' := fun _ : Unit => ((N.family Unit).problem fun _ _ => ()).fieldOperator z)
    (z := ()) (z' := ()) (isPlain_sliceFamily.fieldOperator_apply isPlain_cylinderBundle) hS

private theorem hasNumber_plainSigns {o : N.Signs} {s t : N.CriticalClass}
    {f : (ℝ × N.Slice → FormSpace) → ℝ} {n : ℤ}
    (h : InstantonKnot.SliceDatum.HasNumber o s t f n) :
    SliceDatum.HasNumber (plainSigns o) (plainClass N s) (plainClass N t) f n := by
  have hW := SliceDatum.isPlain_cylinder N
  have h0 : (fun k => (hW.classes k).symm (SliceDatum.limits (plainClass N s) (plainClass N t) k)) =
      InstantonKnot.SliceDatum.limits s t :=
    funext (Sum.rec (fun _ => (plainClass N).symm_apply_apply s)
      fun _ => (plainClass N).symm_apply_apply t)
  have hK := hW.withLimits_eq isPlain_cylinderBundle
    (SliceDatum.limits (plainClass N s) (plainClass N t))
  have h1 (y) (hy : y = InstantonKnot.SliceDatum.limits s t) (K)
      (hK : K = N.cylinder.withLimits y) :
      ((N.family Unit).problem fun _ A => f A).IsRegularTo {z | z.2 ∈ K} 0 ∧
        ((N.family Unit).problem fun _ A => f A).number {z | z.2 ∈ K} (o y).sgn = n := by
    subst hy hK
    exact ⟨h.1, Int.cast_injective h.2⟩
  obtain ⟨h2, h3⟩ := h1 _ h0 _ hK
  exact ⟨isPlain_sliceFamily.isRegularTo isPlain_cylinderBundle h2,
    (isPlain_sliceFamily.number_signs isPlain_cylinderBundle isPlain_sliceFamily _
      subset_rfl).trans h3⟩

/-- **The numbers of trajectories** over the manifold are those over the orbifold. -/
theorem isCount_plainSigns {o : N.Signs} {n₀ : N.CriticalClass → N.CriticalClass → ℂ}
    (h : InstantonKnot.SliceDatum.IsCount o n₀)
    {n : (plainSlice N).CriticalClass → (plainSlice N).CriticalClass → ℤ}
    (hn : ∀ s t, (n (plainClass N s) (plainClass N t) : ℂ) = n₀ s t) :
    SliceDatum.IsCount (plainSigns o) n := by
  have h1 {S : SliceTerm (plainSlice N).bundle} {Z : Set (plainSlice N).CriticalClass}
      (hS : SliceDatum.IsIndicator S Z) : InstantonKnot.SliceDatum.IsIndicator
        (isPlain_plainSlice.toTerm S) (plainClass N ⁻¹' Z) := by
    obtain ⟨δ, hδ, h1⟩ := hS
    exact ⟨δ, hδ, fun A hA s hs => h1 A (isPlain_plainSlice.isConnection_iff.2 hA) (plainClass N s)
      (isNear_plainSlice.2 hs)⟩
  have h2 {s t : N.CriticalClass} (Z : Set (plainSlice N).CriticalClass) :
      ((plainClass N ⁻¹' Z).indicator 1 s - (plainClass N ⁻¹' Z).indicator 1 t) * n₀ s t =
        (((Z.indicator 1 (plainClass N s) - Z.indicator 1 (plainClass N t)) *
          n (plainClass N s) (plainClass N t) : ℤ) : ℂ) := by
    classical
    simp only [← hn, indicator_apply, mem_preimage, Pi.one_apply]
    push_cast
    rfl
  constructor
  · intro S Z hS
    filter_upwards [h.outgoing (h1 hS)] with ρ hρ c hc R hR s t
    obtain ⟨s, rfl⟩ := (plainClass N).surjective s
    obtain ⟨t, rfl⟩ := (plainClass N).surjective t
    have h3 := hρ c hc R hR s t
    rw [h2 Z] at h3
    exact hasNumber_plainSigns h3
  · intro S Z hS
    filter_upwards [h.incoming (h1 hS)] with ρ hρ c hc R hR s t
    obtain ⟨s, rfl⟩ := (plainClass N).surjective s
    obtain ⟨t, rfl⟩ := (plainClass N).surjective t
    have h3 := hρ c hc R hR s t
    rw [h2 Z] at h3
    exact hasNumber_plainSigns h3

end FurtherProofs.Orbifold
