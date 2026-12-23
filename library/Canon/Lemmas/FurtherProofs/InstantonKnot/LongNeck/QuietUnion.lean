/-
Connections which are close to each other on both sides of a quiet place.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Join
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Unions at quiet places

Let two connections be close to each other, up to gauge transformations, on both sides of a time on
an end, and let one of them be nearly constant there.  Then they are close to each other on the
union.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_norm_sub_le_or`: two gauge
  transformations at a quiet place agree up to one sign.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isQuiet_of_halves`: unions, where the gauge
  transformations are close to each other at the time.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isQuiet_union`: unions at times at
  which one of the connections is nearly constant.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] in
/-- **Two gauge transformations at a quiet place.**  If both carry `A` near to `B`, which is nearly
constant on a piece of a cylinder, then they are close to each other there up to one sign. -/
theorem exists_forall_norm_sub_le_or {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
    {T' : MetricFrame J N 3} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {c : ℝ≥0} (hc : F'.HasGap X c)
    (hX : F'.IsConnection X) :
    ∃ C : ℝ≥0, ∀ (O : Set ℝ) (A B : M → FormSpace) (u v : M → ℍ[ℝ]) (w : ℝ × N → ℍ[ℝ]) (η : ℝ),
      IsPreconnected O → (∀ p : ℝ × N, p.1 ∈ O → p ∈ j.source) → C * η < 1 →
      (∀ f ∈ ({u, v} : Set (M → ℍ[ℝ])), ∀ p : ℝ × N, p.1 ∈ O →
        F.IsSmoothAt f (j p) ∧ ‖f (j p)‖ = 1 ∧ ‖F.gaugeTransform f A (j p) - B (j p)‖ ≤ η) →
      (∀ p : ℝ × N, p.1 ∈ O → F'.cylinder.IsSmoothAt w p ∧ ‖w p‖ = 1 ∧
        ‖F'.cylinder.gaugeTransform w (B ∘ j) p - liftForm (X p.2)‖ ≤ η) →
      (∀ p : ℝ × N, p.1 ∈ O → ‖u (j p) - v (j p)‖ ≤ C * η) ∨
        ∀ p : ℝ × N, p.1 ∈ O → ‖u (j p) + v (j p)‖ ≤ C * η := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_norm_sub_le_or_slice hX
  lift C to ℝ≥0 using hC0
  refine ⟨2 * C, fun O A B u v w η hO hOj hη hu hw => ?_⟩
  have hC2 : ((2 * C : ℝ≥0) : ℝ) * η = C * (2 * η) := by
    push_cast
    ring
  rw [hC2] at hη ⊢
  -- the transforms by the products with `w`
  have key (f : M → ℍ[ℝ]) (hf : f ∈ ({u, v} : Set (M → ℍ[ℝ]))) (p : ℝ × N) (hp : p.1 ∈ O) :
      F'.cylinder.IsSmoothAt (f ∘ j * w) p ∧ ‖(f ∘ j * w) p‖ = 1 ∧
        ‖F'.cylinder.gaugeTransform (f ∘ j * w) (A ∘ j) p - liftForm (X p.2)‖ ≤ 2 * η := by
    obtain ⟨h1, h2, h3⟩ := hu f hf p hp
    obtain ⟨h4, h5, h6⟩ := hw p hp
    have h7 := (h.isSmoothAt_comp_iff (hOj p hp)).2 h1
    refine ⟨isSmoothAt_mul h7 h4, (norm_mul _ _).trans (by rw [h5, mul_one]; exact h2), ?_⟩
    have h8 : F'.cylinder.gaugeTransform (f ∘ j) (A ∘ j) p = F.gaugeTransform f A (j p) :=
      PiLp.ext fun i => congrArg (fun d => (f (j p))⁻¹ * A (j p) i * f (j p) + (f (j p))⁻¹ * d)
        (h.deriv_comp (hOj p hp) h1.isDiffAt i)
    rw [gaugeTransform_mul_apply h7.isDiffAt h4.isDiffAt (norm_ne_zero_iff.1 (by
      rw [Function.comp_apply, h2]; exact one_ne_zero))]
    have h9 := norm_gaugeTransform_sub_gaugeTransform (F := F'.cylinder) h5
      (F'.cylinder.gaugeTransform (f ∘ j) (A ∘ j)) (B ∘ j)
    rw [h8] at h9
    have h10 := norm_sub_le_norm_sub_add_norm_sub
      (F'.cylinder.gaugeTransform w (F'.cylinder.gaugeTransform (f ∘ j) (A ∘ j)) p)
      (F'.cylinder.gaugeTransform w (B ∘ j) p) (liftForm (X p.2))
    rw [h9] at h10
    exact h10.trans ((add_le_add h3 h6).trans_eq (two_mul η).symm)
  have hS : IsPreconnected {p : ℝ × N | p.1 ∈ O} := by
    have h1 : {p : ℝ × N | p.1 ∈ O} = O ×ˢ univ := by
      ext p
      simp
    exact h1 ▸ hO.prod isPreconnected_univ
  have hw1 (p : ℝ × N) (hp : p.1 ∈ O) (a : ℍ[ℝ]) : ‖a * w p‖ = ‖a‖ := by
    rw [norm_mul, (hw p hp).2.1, mul_one]
  have hsub (p : ℝ × N) (hp : p.1 ∈ O) : ‖(u ∘ j * w) p - (v ∘ j * w) p‖ = ‖u (j p) - v (j p)‖ :=
    (congrArg norm (sub_mul _ _ _).symm).trans (hw1 p hp _)
  have hadd (p : ℝ × N) (hp : p.1 ∈ O) : ‖(u ∘ j * w) p + (v ∘ j * w) p‖ = ‖u (j p) + v (j p)‖ :=
    (congrArg norm (add_mul _ _ _).symm).trans (hw1 p hp _)
  refine (forall_norm_sub_le_or (F := F'.cylinder) (u := u ∘ j * w) (v := v ∘ j * w) hS
    (fun p hp => ⟨(key u (by simp) p hp).1, (key u (by simp) p hp).2.1⟩)
    (fun p hp => (key v (by simp) p hp).1) hη fun p hp => ?_).imp
      (fun h p hp => (hsub p hp).symm.trans_le (h p hp))
      fun h p hp => (hadd p hp).symm.trans_le (h p hp)
  refine hC (A ∘ j) (u ∘ j * w) (v ∘ j * w) p.1 (2 * η) (fun g hg y => ?_) p.2
  obtain ⟨f, hf, rfl⟩ : ∃ f ∈ ({u, v} : Set (M → ℍ[ℝ])), f ∘ j * w = g := by
    rcases hg with rfl | rfl
    · exact ⟨u, by simp, rfl⟩
    · exact ⟨v, by simp, rfl⟩
  obtain ⟨h1, h2, h3⟩ := key f hf (p.1, y) hp
  exact ⟨h1, h2, (norm_tailForm_le (F'.cylinder.gaugeTransform (f ∘ j * w) (A ∘ j) (p.1, y) -
    liftForm (X y))).trans h3⟩

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- **Unions.**  If `A` is near to `B` before and after a time, up to gauge transformations which
are near to each other in between, then it is near to `B`. -/
theorem isQuiet_of_halves {σ : M → ℝ} (hσ : T.IsNeckTime σ) {S : Set M} (hS : IsOpen S)
    {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B) {u v : M → ℍ[ℝ]}
    {η δ V : ℝ≥0} (hδ : δ ≤ 1 / 2)
    (hu : ∀ x ∈ S ∩ {x | σ x < 3}, F.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧
      ‖F.gaugeTransform u A x - B x‖ ≤ η)
    (hu' : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (fun x => F.gaugeTransform u A x - B x) p
      (T.volume.restrict (S ∩ {x | σ x < 3})) ≤ η)
    (hv : ∀ x ∈ S ∩ {x | -1 < σ x}, F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧
      ‖F.gaugeTransform v A x - B x‖ ≤ η)
    (hv' : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (fun x => F.gaugeTransform v A x - B x) p
      (T.volume.restrict (S ∩ {x | -1 < σ x})) ≤ η)
    (huv : ∀ x ∈ S, |σ x - 1| < 1 → ‖u x - v x‖ ≤ δ) (hV : T.volume {x | |σ x - 1| < 1} ≤ V) :
    F.IsQuiet {B} A S (4 * η + 8 * (δ * (1 + V))) := by
  have hσc := hσ.contMDiff.continuous
  set S₁ := S ∩ {x | σ x < 1 + 1}
  set S₂ := S ∩ {x | 1 - 1 < σ x}
  have hS₁ : IsOpen S₁ := hS.inter (isOpen_lt hσc continuous_const)
  have hS₂ : IsOpen S₂ := hS.inter (isOpen_lt continuous_const hσc)
  have h₁ : S₁ ⊆ S ∩ {x | σ x < 3} := fun x hx =>
    ⟨hx.1, show σ x < 3 by linarith [show σ x < 1 + 1 from hx.2]⟩
  have h₂ : S₂ ⊆ S ∩ {x | -1 < σ x} := fun x hx =>
    ⟨hx.1, show -1 < σ x by linarith [show 1 - 1 < σ x from hx.2]⟩
  obtain ⟨g, hg⟩ := exists_section_of_halves (S := S) (u := u) (v := v) (c := 1) hσ hA.2 hB.2
    (fun x hx hx' => ⟨(hu x (h₁ ⟨hx, hx'⟩)).1, (hu x (h₁ ⟨hx, hx'⟩)).2.1⟩)
    (fun x hx hx' => ⟨(hv x (h₂ ⟨hx, hx'⟩)).1, (hv x (h₂ ⟨hx, hx'⟩)).2.1⟩) δ.coe_nonneg hδ huv
  have hind {S' : Set M} {f : M → ℝ} {x : M} (hx : x ∈ S) :
      S'.indicator f x = (S ∩ S').indicator f x := by
    by_cases hx' : x ∈ S'
    · rw [indicator_of_mem hx', indicator_of_mem (show x ∈ S ∩ S' from ⟨hx, hx'⟩)]
    · rw [indicator_of_notMem hx', indicator_of_notMem fun h => hx' h.2]
  have hη {S' : Set M} {w : M → ℍ[ℝ]} (hw : ∀ x ∈ S', ‖F.gaugeTransform w A x - B x‖ ≤ η) (x : M) :
      S'.indicator (fun y => ‖F.gaugeTransform w A y - B y‖) x ≤ η := by
    by_cases hx : x ∈ S'
    · rw [indicator_of_mem hx]
      exact hw x hx
    · rw [indicator_of_notMem hx]
      exact η.coe_nonneg
  refine ⟨B, rfl, g, fun x hx => ⟨(hg x hx).1.1, (hg x hx).1.2, (hg x hx).2.trans ?_⟩,
    fun p hp => ?_⟩
  · rw [hind (S' := {x | σ x < 1 + 1}) hx, hind (S' := {x | 1 - 1 < σ x}) hx]
    have h3 := hη (fun x hx => (hu x (h₁ hx)).2.2) x
    have h4 := hη (fun x hx => (hv x (h₂ hx)).2.2) x
    have h5 : {y | |σ y - 1| < 1}.indicator (fun _ => 8 * (δ : ℝ)) x ≤ 8 * δ :=
      indicator_le_self' (fun _ _ => by positivity) x
    have h6 : (0 : ℝ) ≤ δ * V := by positivity
    push_cast
    linarith
  · have h3 {S' S'' : Set M} {w : M → ℍ[ℝ]} (hS' : IsOpen S') (h : S' ⊆ S'')
        (hw : eLpNorm (fun x => F.gaugeTransform w A x - B x) p (T.volume.restrict S'') ≤ η) :
        eLpNorm (S'.indicator fun y => ‖F.gaugeTransform w A y - B y‖) p T.volume ≤ η := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hS'.measurableSet, eLpNorm_norm]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)).trans hw
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet]
    push_cast
    refine eLpNorm_le_of_halves (S := {y | |σ y - 1| < 1}) hp
      (aestronglyMeasurable_indicator_norm_sub hA hB hS₁ fun x hx =>
        ⟨(hu x (h₁ hx)).1, (hu x (h₁ hx)).2.1⟩)
      (aestronglyMeasurable_indicator_norm_sub hA hB hS₂ fun x hx =>
        ⟨(hv x (h₂ hx)).1, (hv x (h₂ hx)).2.1⟩)
      (isOpen_lt (hσc.sub continuous_const).abs continuous_const).measurableSet (fun x => ?_)
      (h3 hS₁ h₁ (hu' p hp)) (h3 hS₂ h₂ (hv' p hp)) hV
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, ← hind (S' := {x | σ x < 1 + 1}) hx,
        ← hind (S' := {x | 1 - 1 < σ x}) hx]
      exact (hg x hx).2
    · rw [indicator_of_notMem hx, norm_zero]
      have h4 {S' : Set M} {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ S'.indicator f x :=
        indicator_nonneg (fun x _ => hf x) x
      have h5 := h4 (S' := S₁) (f := fun y => ‖F.gaugeTransform u A y - B y‖) fun _ => norm_nonneg _
      have h6 := h4 (S' := S₂) (f := fun y => ‖F.gaugeTransform v A y - B y‖) fun _ => norm_nonneg _
      have h7 := h4 (S' := {y | |σ y - 1| < 1}) (f := fun _ => 8 * (δ : ℝ)) fun _ => by positivity
      linarith

omit [BoundarylessManifold I M] [T2Space M] in
/-- The volume of the middle of a slab. -/
private theorem IsSlab.volume_le {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    {T' : MetricFrame J N 3} {F' : QuaternionBundle T'} {σ : M → ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) M} (h : F.IsSlab F' σ j) :
    T.volume {x | |σ x - 1| < 1} ≤ 2 * T'.volume univ := by
  have : SecondCountableTopology H' := J.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have hmem {x : M} (hx : |σ x - 1| < 1) : σ x ∈ Ioo (-1) 3 :=
    ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
  have h1 : {x | |σ x - 1| < 1} ⊆ j.target := fun x hx => by
    obtain ⟨p, hp, -, rfl⟩ := h.exists_eq (hmem hx)
    exact j.map_source hp
  have h2 : MeasurableSet {x | |σ x - 1| < 1} :=
    (isOpen_lt (h.isNeckTime.contMDiff.continuous.sub continuous_const).abs
      continuous_const).measurableSet
  have h3 : T'.cylinder.IsIdentification T j := h.isIdentification.toIsIdentification
  have h4 := Measure.map_apply_of_aemeasurable h3.aemeasurable h2
  rw [h3.map_restrict, Measure.restrict_eq_self _ h1,
    Measure.restrict_apply' j.open_source.measurableSet] at h4
  rw [h4]
  refine (measure_mono (t := Ioo 0 2 ×ˢ univ) fun p hp => ⟨?_, trivial⟩).trans_eq ?_
  · obtain ⟨q, hq, hq1, hq2⟩ := h.exists_eq (hmem hp.1)
    obtain rfl := j.injOn hq hp.2 hq2
    have h5 := abs_lt.1 (show |σ (j q) - 1| < 1 from hp.1)
    rw [← hq1] at h5
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  · rw [T'.volume_cylinder, Measure.prod_prod, Real.volume_Ioo]
    norm_num

/-- **Unions at quiet places.**  Connections which are close to each other on both sides of a time
at which one of them is nearly constant are close to each other. -/
theorem Ends.exists_isQuiet_union {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
    (k : κ) [ConnectedSpace (N k).Slice] {X : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {c : ℝ≥0}
    (hc : (N k).bundle.HasGap X c) (hX : (N k).bundle.IsConnection X) :
    ∃ C η₀ : ℝ≥0, 0 < η₀ ∧ ∀ (t : ℝ) (S : Set M) (A B : M → FormSpace) (η : ℝ≥0), 6 ≤ t → η ≤ η₀ →
      IsOpen S → W.piece k (Ioo (t - 2) (t + 2)) ⊆ S → F.IsConnection A → F.IsConnection B →
      (N k).bundle.cylinder.IsQuiet {fun p => liftForm (X p.2)} (B ∘ (W.endAt k).map)
        {p | ε k * p.1 ∈ Ioo (t - 2) (t + 2)} η →
      F.IsQuiet {B} A (S \ W.piece k (Ici (t + 2))) η →
      F.IsQuiet {B} A (S ∩ W.piece k (Ioi (t - 2))) η → F.IsQuiet {B} A S (C * η) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sub_le_or (W.endAt k).isIdentification hc hX
  set V : ℝ≥0 := (2 * (N k).frame.volume univ).toNNReal
  have hV : (V : ℝ≥0∞) = 2 * (N k).frame.volume univ :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) isCompact_univ.measure_ne_top)
  refine ⟨4 + 8 * (C * (1 + V)), (2 * (C + 1))⁻¹, by positivity,
    fun t S A B η ht hη hS hO hA hB hBX h₁ h₂ => ?_⟩
  simp only [IsQuiet, mem_singleton_iff, exists_eq_left] at h₁ h₂ hBX
  obtain ⟨w, hw, -⟩ := hBX
  obtain ⟨u, hu, hu'⟩ := h₁
  obtain ⟨v, hv, hv'⟩ := h₂
  have hδ : C * η ≤ 1 / 2 := by
    refine (mul_le_mul' (le_add_of_nonneg_right zero_le_one) hη).trans_eq ?_
    field_simp
  have h0 : Ioo (t - 2) (t + 2) ⊆ Ioi 0 := fun r hr => (show 0 < r by linarith [hr.1])
  have hslab {x : M} (hx : x ∈ W.piece k (Ioo (t - 2) (t + 2))) :
      x ∈ S \ W.piece k (Ici (t + 2)) ∧ x ∈ S ∩ W.piece k (Ioi (t - 2)) :=
    ⟨⟨hO hx, fun h => (show W.time x < t + 2 from hx.2.2).not_ge h.2⟩, hO hx, hx.1, hx.2.1⟩
  have hmap {p : ℝ × (N k).Slice} (hp : ε k * p.1 ∈ Ioo (t - 2) (t + 2)) :=
    hslab ((mem_piece_iff h0).2 ⟨p, hp, rfl⟩)
  have hI : IsPreconnected {s | ε k * s ∈ Ioo (t - 2) (t + 2)} := by
    have h3 : {s | ε k * s ∈ Ioo (t - 2) (t + 2)} = (fun s => ε k * s) '' Ioo (t - 2) (t + 2) := by
      have h4 (s : ℝ) : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact ext fun s => ⟨fun hs => ⟨_, hs, h4 s⟩, by
        rintro ⟨r, hr, rfl⟩
        rwa [mem_ofPred_eq, h4]⟩
    exact h3 ▸ isPreconnected_Ioo.image _ (by fun_prop)
  -- the signs
  obtain ⟨v, hv, hv', huv⟩ : ∃ v : M → ℍ[ℝ],
      (∀ x ∈ S ∩ W.piece k (Ioi (t - 2)), F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧
        ‖F.gaugeTransform v A x - B x‖ ≤ η) ∧
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (fun x => F.gaugeTransform v A x - B x) p
        (T.volume.restrict (S ∩ W.piece k (Ioi (t - 2)))) ≤ η) ∧
      ∀ x ∈ W.piece k (Ioo (t - 2) (t + 2)), ‖u x - v x‖ ≤ C * η := by
    rcases hC {s | ε k * s ∈ Ioo (t - 2) (t + 2)} A B u v w η hI
      (fun p hp => ((W.endAt k).mem_source_map p).2 (h0 hp)) (by
        have h3 : (C : ℝ) * η ≤ 1 / 2 := hδ
        linarith) (fun f hf p hp => by
          rcases hf with rfl | rfl
          exacts [hu _ (hmap hp).1, hv _ (hmap hp).2]) hw with h3 | h3
    · refine ⟨v, hv, hv', fun x hx => ?_⟩
      obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 hx
      exact h3 p hp
    · have h4 (x : M) (hx : x ∈ S ∩ W.piece k (Ioi (t - 2))) :
          F.gaugeTransform (-v) A x = F.gaugeTransform v A x :=
        gaugeTransform_neg (hv x hx).1.isDiffAt A
      refine ⟨-v, fun x hx => ⟨?_, (norm_neg _).trans (hv x hx).2.1, ?_⟩, fun p hp => ?_,
        fun x hx => ?_⟩
      · have h5 := (hv x hx).1.smul (contMDiffAt_const (c := -1))
        simp only [neg_smul, one_smul] at h5
        exact h5
      · rw [h4 x hx]
        exact (hv x hx).2.2
      · refine (eLpNorm_congr_ae ?_).trans_le (hv' p hp)
        exact (ae_restrict_iff' (hS.inter (W.isOpen_piece k isOpen_Ioi)).measurableSet).2
          (.of_forall fun x hx => congrArg (· - B x) (h4 x hx))
      · obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 hx
        rw [Pi.neg_apply, sub_neg_eq_add]
        exact h3 p hp
  have hVt := (W.isSlab ht).volume_le.trans_eq hV.symm
  have huv' (x : M) (hx : |W.slabTime k t x - 1| < 1) : ‖u x - v x‖ ≤ (C * η : ℝ≥0) :=
    huv x ((slabTime_mem_iff ht).1 ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩)
  rw [show (4 + 8 * (C * (1 + V))) * η = 4 * η + 8 * (C * η * (1 + V)) by ring]
  rcases setOf_slabTime (W := W) (k := k) ht with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [Set.sdiff_eq, ← h3] at hu hu' <;> rw [← h4] at hv hv'
  · exact isQuiet_of_halves (W.isSlab ht).isNeckTime hS hA hB hδ hu hu' hv hv'
      (fun x _ => huv' x) hVt
  · exact isQuiet_of_halves (W.isSlab ht).isNeckTime hS hA hB hδ hv hv' hu hu'
      (fun x _ hx => (norm_sub_rev _ _).trans_le (huv' x hx)) hVt

end FurtherProofs.InstantonKnot.QuaternionBundle
