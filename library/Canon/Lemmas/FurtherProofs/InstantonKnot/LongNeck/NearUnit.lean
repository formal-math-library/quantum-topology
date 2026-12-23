/-
Unit tangent vectors near the velocity on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.WindowSum

/-!
# Unit tangent vectors near the velocity

A solution on a four-manifold with a long neck has much energy in a window far from the cores.  Then
there is a unit tangent vector which is small far from this window.  In the other windows it is near
to multiples of the velocity, also where the velocity is large.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.HasNearVelocity.exists_windowNorm_le`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The times near which a continuous function is not constant. -/
private theorem isOpen_turningTimes {ψ : ℝ → ℝ} (hψ : Continuous ψ) (q : ℕ) :
    IsOpen (turningTimes ψ q) := isOpen_iff_mem_nhds.2 fun t ⟨t', ht, h⟩ => by
  have h1 := isOpen_ne_fun (hψ.comp (continuous_id.add_const (t' - t))) hψ
  filter_upwards [h1.mem_nhds (by simpa using h)] with s hs
  exact ⟨s + (t' - t), by simpa using ht, hs⟩

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] {T' : MetricFrame I₁ L 4} {s : L → ℝ}
  {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s' : R → ℝ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r} {P : Perturbation F}
  {A : M → FormSpace} {B : L → FormSpace}

/-- **Unit tangent vectors near the velocity.**  There is a unit tangent vector which is small far
from the window, and in the other windows it is near to multiples of the velocity. -/
theorem HasNearVelocity.exists_windowNorm_le [BoundarylessManifold I M] [BoundarylessManifold I₁ L]
    [SigmaCompactSpace L] {W' : F'.Ends N ε} {k : κ} {j d q : ℕ} {a η : ℝ}
    (h : X.HasNearVelocity W' P A B k j d q a η)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (hA : F.IsConnection A)
    (ha : 0 < a) (hη : η ≤ a / 2) {D n : ℕ} (hD : D ≤ q) {t : ℕ → ℝ} {Z : Finset ℕ}
    (hB : ∀ l ∈ Z, ∀ x ∈ W'.piece k (Icc (t l - D) (t l + D)),
      x ∈ X.left.source ∧ B =ᶠ[𝓝 x] A ∘ X.left)
    (hn : ∀ u, {l | l ∈ Z ∧ u ∈ Icc (t l - D) (t l + D)}.encard ≤ n) :
    ∃ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 ∧
      eLpNorm (fun x => toForm (w.2.1 x)) 2
        (T.volume.restrict (X.left '' W'.piece k (Icc (j - d) (j + 1 + d)))ᶜ) ≤
          ENNReal.ofReal (η / (a / 2)) ∧
      ∃ f : ℕ → ℝ, windowNorm T.volume (fun l => X.left '' W'.piece k (Icc (t l - D) (t l + D))) Z
        (fun l x => toForm (w.2.1 x) + f l • F.curvatureForm A x 0) ≤
          2 * n * ENNReal.ofReal (η / (a / 2)) := by
  obtain ⟨ψ, hψ, hE, u, hu, hu0, h⟩ := h
  obtain ⟨w, hw, hw1, hwU, c, hc, hwc⟩ := h.exists_unit ha hη
  refine ⟨w, hw, hw1, hwU _ fun y hy => ?_, fun l => -(c * ψ (t l)), ?_⟩
  · by_cases hy' : y ∈ X.left.target
    · rw [← X.left.right_inv hy', hu _ (X.left.map_target hy')]
      exact QuaternionBundle.Ends.cutVelocity_eq_zero hψ fun h => hy ⟨_, h, X.left.right_inv hy'⟩
    · exact hu0 y hy'
  set v : M → FormSpace := fun x => F.curvatureForm A x 0
  set U : ℕ → Set M := fun l => X.left '' W'.piece k (Icc (t l - D) (t l + D))
  have hU : ∀ l ∈ Z, MeasurableSet (U l) := fun l hl => by
    have h1 : MeasurableSet (W'.piece k (Icc (t l - D) (t l + D))) :=
      (W'.endAt k).map.open_target.measurableSet.inter
        (W'.isEndSystem.contMDiff.continuous.measurable measurableSet_Icc)
    have h2 := X.left.isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image.2
      (measurable_subtype_coe h1)
    rwa [image_domRestrict, inter_eq_left.2 fun x hx => (hB l hl x hx).1] at h2
  have hn' (x : M) : {l | l ∈ Z ∧ x ∈ U l}.encard ≤ n := by
    refine (encard_le_encard ?_).trans (hn (W'.time (X.left.symm x)))
    rintro l ⟨hl, y, hy, rfl⟩
    exact ⟨hl, by rw [X.left.left_inv (hB l hl y hy).1]; exact hy.2⟩
  have hvB {x : L} (hx : x ∈ X.left.source) (hBA : B =ᶠ[𝓝 x] A ∘ X.left) :
      F'.curvatureForm B x 0 = v (X.left x) := PiLp.ext fun i =>
    (QuaternionBundle.curvature_congr hBA 0 i).trans
      (QuaternionBundle.curvature_comp hX hx (hA.1.isDiffAt _) 0 i)
  -- the velocity near the times where it is cut off
  set S : Set L := W'.piece k (turningTimes ψ q) ∩
    {x | x ∈ X.left.source ∧ B =ᶠ[𝓝 x] A ∘ X.left}
  have hSX : S ⊆ X.left.source := fun x hx => hx.2.1
  have hS : IsOpen S := (W'.isOpen_piece k (isOpen_turningTimes hψ.contDiff.continuous q)).inter
    (X.left.open_source.inter isOpen_setOfPred_eventually_nhds)
  set z : M → FormSpace := (X.left '' S).indicator fun x => c • v x
  have hz : eLpNorm z 2 T.volume ≤ ENNReal.ofReal (η / (a / 2)) := by
    have h1 : eLpNorm (v ∘ X.left) 2 (T'.volume.restrict S) ≤ ENNReal.ofReal η := by
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq]
      refine ((setLIntegral_congr_fun hS.measurableSet fun x hx => ?_).trans_le
        (lintegral_mono_set inter_subset_left)).trans hE
      have h2 := W'.enorm_cutVelocity_sq k 1 B x
      rw [indicator_of_mem hx.1.1, QuaternionBundle.Ends.cutVelocity,
        indicator_of_mem hx.1.1] at h2
      simpa [hvB hx.2.1 hx.2.2] using h2
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (X.left.isOpen_image_of_subset_source hS hSX).measurableSet]
    refine (eLpNorm_const_smul c v 2 _).trans_le ?_
    rw [hX.toIsIdentification.eLpNorm_image hSX, mul_comm, ENNReal.ofReal_div_of_pos (half_pos ha),
      div_eq_mul_inv]
    exact mul_le_mul' h1 hc
  have hvm : StronglyMeasurable v := (PiLp.continuous_apply 2 _ (0 : Fin 4)).comp_stronglyMeasurable
    (QuaternionBundle.isSmooth_curvatureForm hA.1).stronglyMeasurable
  have hum := h.isConnection.1.stronglyMeasurable
  set f : M → FormSpace := fun x => toForm (w.2.1 x)
  have hfm : StronglyMeasurable f := (QuaternionBundle.isConnection_toForm
    (MetricBundle.isJet_smoothJet w.2).isSmooth).1.stronglyMeasurable
  have key (g : M → FormSpace) (hg : eLpNorm g 2 T.volume ≤ ENNReal.ofReal (η / (a / 2))) :
      windowNorm T.volume U Z (fun _ => g) ≤ n * ENNReal.ofReal (η / (a / 2)) := by
    refine (windowNorm_const_le hU hn' g (W := univ) fun l _ => subset_univ _).trans ?_
    rw [Measure.restrict_univ]
    gcongr
  -- the two parts of the tangent vector
  have h1 : windowNorm T.volume U Z (fun _ => f - c • u) ≤ n * ENNReal.ofReal (η / (a / 2)) :=
    key _ hwc
  have h2 : windowNorm T.volume U Z (fun l => c • u - (c * ψ (t l)) • v) ≤
      n * ENNReal.ofReal (η / (a / 2)) := by
    refine (windowNorm_mono (b := fun _ => z) subset_rfl hU fun l hl x hx => ?_).trans (key z hz)
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hyX, hyB⟩ := hB l hl y hy
    have h2 : (c • u - (c * ψ (t l)) • v) (X.left y) =
        (ψ (W'.time y) - ψ (t l)) • c • v (X.left y) := by
      rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hu y hyX, QuaternionBundle.Ends.cutVelocity,
        indicator_of_mem hy.1, hvB hyX hyB]
      module
    rw [h2]
    by_cases h3 : ψ (W'.time y) = ψ (t l)
    · rw [h3, sub_self, zero_smul, norm_zero]
      exact norm_nonneg _
    have h4 : y ∈ S := ⟨⟨hy.1, t l, ?_, Ne.symm h3⟩, hyX, hyB⟩
    · have h5 : ‖ψ (W'.time y) - ψ (t l)‖ ≤ 1 := by
        have h6 := hψ.mem_Icc (W'.time y)
        have h7 := hψ.mem_Icc (t l)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
      rw [show z (X.left y) = c • v (X.left y) from indicator_of_mem (mem_image_of_mem _ h4) _,
        norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) h5
    · have h5 := hy.2
      rw [abs_le]
      constructor <;> linarith [h5.1, h5.2, (Nat.cast_le (α := ℝ)).2 hD]
  have h3 := windowNorm_add_le (μ := T.volume) (U := U) (Z := Z) (a := fun _ => f - c • u)
    (b := fun l => c • u - (c * ψ (t l)) • v)
    (fun l => (hfm.sub (hum.const_smul c)).aestronglyMeasurable)
    fun l => ((hum.const_smul c).sub (hvm.const_smul _)).aestronglyMeasurable
  have h4 : ((fun _ => f - c • u) + fun l => c • u - (c * ψ (t l)) • v) =
      fun l x => f x + -(c * ψ (t l)) • v x := by
    funext l x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    module
  rw [h4] at h3
  refine h3.trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← two_mul, mul_assoc]

end LongNeck

end FurtherProofs.InstantonKnot
