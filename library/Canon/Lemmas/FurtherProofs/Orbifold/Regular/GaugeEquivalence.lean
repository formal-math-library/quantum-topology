/-
Gauge equivalence of connections over an orbifold and over its regular part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections

/-!
# Gauge equivalence over the regular part

On a closed orbifold of dimension three whose singular points are thin, connections which are gauge
equivalent over the regular part are gauge equivalent.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.isGaugeEquivalent_of_onRegular`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Gauge equivalence over the regular part.** -/
theorem QuaternionBundle.IsConnection.isGaugeEquivalent_of_onRegular (hA : F.IsConnection A)
    (hB : F.IsConnection B) (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ)
    {u : RegularPart I X → ℍ[ℝ]} (hu : F.onRegular.IsSmooth u) (h1 : ∀ x, ‖u x‖ = 1)
    (h : ∀ i x, F.onRegular.deriv i u x = u x * B x.val i - A x.val i * u x) :
    F.IsGaugeEquivalent A B := by
  set v : X → ℍ[ℝ] := extend val u 0
  have hv (x : RegularPart I X) : v x.val = u x := isOpenEmbedding_val.injective.extend_apply u 0 x
  have hvu : v ∘ val = u := funext hv
  have hF := F.isBelow_onRegular
  have h2 (x : RegularPart I X) : F.IsSmoothAt v x.val := by
    rw [← hF.isSmoothAt_comp_iff, hvu]
    exact hu.isSmoothAt x
  have h3 (x : RegularPart I X) (i : Fin 3) :
      F.deriv i v x.val = v x.val * B x.val i - A x.val i * v x.val := by
    rw [← hF.deriv_comp (h2 x).isDiffAt, hvu, hv]
    exact h i x
  -- the section extends over the manifold, and so over the orbifold
  obtain ⟨g, hg, hgv⟩ := ht.exists_isSmooth_of_deriv_eq (F := F.onCover) (b := A ∘ proj)
    (c := B ∘ proj) (g := v ∘ proj) hA.1 hB.1
    (fun y hy => MetricBundle.isSmoothAt_proj.1 (h2 (below y (notMem_compl_iff.1 hy))))
    (fun y hy => (congrArg norm (hv (below y (notMem_compl_iff.1 hy)))).trans (h1 _))
    fun i y hy => ((h2 (below y (notMem_compl_iff.1 hy))).isDiffAt.deriv_proj i).trans
      (h3 (below y (notMem_compl_iff.1 hy)) i)
  obtain ⟨f, hf, hfg⟩ := F.exists_isSmooth_of_dense dense_regular hg fun w hw z hz => by
    have hz' : z ∈ regular := by rwa [← lift_mem_regular_iff, ← hz, lift_mem_regular_iff]
    rw [hgv w (notMem_compl_iff.2 hw), hgv z (notMem_compl_iff.2 hz'), comp_apply, hz, comp_apply]
  have hfv {y : Cover I X} (hy : y ∈ regular) : f (proj y) = v (proj y) :=
    (congrFun hfg y).trans (hgv y (notMem_compl_iff.2 hy))
  -- the equations hold on a dense set
  have h4 : f ∈ F.gaugeGroup := by
    refine ⟨hf, (isOpenQuotientMap_proj I X).surjective.forall.2 fun y => ?_⟩
    have h5 : IsClosed {y : Cover I X | ‖f (proj y)‖ = 1} :=
      isClosed_eq hf.continuous_norm continuous_const
    exact h5.closure_subset_iff.2 (fun y hy => (congrArg norm ((hfv hy).trans
      (hv (below y hy)))).trans (h1 _)) (dense_regular y)
  refine ⟨f, h4, (isOpenQuotientMap_proj I X).surjective.injective_comp_right ?_⟩
  refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (hA.gaugeTransform h4).1 hB.1
    dense_regular fun y hy => PiLp.ext fun i => ?_
  have h5 : f =ᶠ[𝓝 (proj y)] v := by
    filter_upwards [isOpenMap_proj.image_mem_nhds (isOpen_regular.mem_nhds hy)]
    rintro _ ⟨z, hz, rfl⟩
    exact hfv hz
  have h6 : F.deriv i f (proj y) = f (proj y) * B (proj y) i - A (proj y) i * f (proj y) := by
    rw [MetricBundle.deriv_congr_of_eventuallyEq h5, hfv hy]
    exact h3 (below y hy) i
  show F.gaugeTransform f A (proj y) i = B (proj y) i
  rw [QuaternionBundle.gaugeTransform_apply, h6, mul_sub, ← mul_assoc, ← mul_assoc, add_sub_cancel,
    inv_mul_cancel₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup h4 _), one_mul]

end FurtherProofs.Orbifold
