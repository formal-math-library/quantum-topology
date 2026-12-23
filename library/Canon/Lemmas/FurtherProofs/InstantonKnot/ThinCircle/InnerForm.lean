/-
Forms on a sum along a circle which are tangent to the orbit on one side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrbitTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides

/-!
# Tangents of orbits on a sum along a circle

Let `a` be a variation of a connection on a sum along a circle which solves the equation to second
order.  If `a` is the covariant derivative of a section on the side of the cylinder, then it is one
on the whole sum: on the closed side it is continued into the tube as a covariant derivative, and
there the connection is rigid.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_covForm_inner_eq`: the form near the tube
  on the closed side.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_covForm_eq`: the form on the sum.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : M → ℍ[ℝ]} {x : M}

private theorem components_congr (G : T.Stretch) (h : A x = B x) :
    G.components A x = G.components B x := by
  simp only [MetricFrame.Stretch.components, h]

/-- The covariant derivative at a point depends on the section near the point. -/
private theorem covForm_congr (h : f =ᶠ[𝓝 x] g) (hAB : A x = B x) :
    F.covForm A f x = F.covForm B g x := PiLp.ext fun i => by
  rw [QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
    MetricBundle.deriv_congr_of_eventuallyEq h, h.eq_of_nhds, hAB]

private theorem covForm_sub (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.covForm A (f - g) x = F.covForm A f x - F.covForm A g x := PiLp.ext fun i => by
  have h : F.deriv i (f - g) x = F.deriv i f x - F.deriv i g x := MetricBundle.deriv_sub hf hg
  rw [PiLp.sub_apply, QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
    QuaternionBundle.covForm_apply, h, Pi.sub_apply, Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

private theorem isSmoothAt_sub (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x) :
    F.IsSmoothAt (f - g) x :=
  (ContMDiffAt.sub hf hg).congr_of_eventuallyEq (.of_forall fun _ => map_sub _ _ _)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {T' : MetricFrame I' L n} {F' : QuaternionBundle T'}
  {B' : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {j : OpenPartialHomeomorph L M} {p : L}

/-- Covariant derivatives are carried along identifications. -/
private theorem covForm_comp (hj : F'.IsIdentification F.toMetricBundle j) (hp : p ∈ j.source)
    (hf : F.IsDiffAt f (j p)) (h : B' p = A (j p)) :
    F'.covForm B' (f ∘ j) p = F.covForm A f (j p) := PiLp.ext fun i => by
  rw [QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply, hj.deriv_comp hp hf, h]
  rfl

end Rules

/-- On a compact space square integrals are bounded by those of fourth powers. -/
private theorem integral_sq_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : 0 < a) :
    ∫ x, f x ^ 2 ∂μ ≤ a * μ.real univ + a⁻¹ * ∫ x, f x ^ 4 ∂μ := by
  have h (n : ℕ) : Integrable (fun x => f x ^ n) μ :=
    (hf.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ x, f x ^ 2 ∂μ ≤ ∫ x, (a + a⁻¹ * f x ^ 4) ∂μ := by
        refine integral_mono (h 2) ((integrable_const a).add ((h 4).const_mul _)) fun x => ?_
        have h1 : a + a⁻¹ * f x ^ 4 - f x ^ 2 =
            a⁻¹ * ((a - f x ^ 2 / 2) ^ 2 + 3 * f x ^ 4 / 4) := by
          field_simp
          ring
        exact sub_nonneg.1 (h1 ▸ by positivity)
    _ = _ := by
      rw [integral_add (integrable_const a) ((h 4).const_mul _), integral_const_mul, integral_const,
        smul_eq_mul, mul_comm]

namespace CircleSum

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {ℓ c ρ r₀ r r' κ C : ℝ} {U : FlatTube T' ℓ c (-1) ρ}
  {S : CircleSum N.Slice L M U.map ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A a : M → FormSpace} {B' : L → FormSpace}
  {f : M → ℍ[ℝ]}

/-- A section of the sum in the coordinates of the closed side. -/
private theorem IsSplit.covForm_inner (h : S.IsSplit W G Q F' Q') {p : L} (hp : p ∈ S.inner.source)
    (hAB : G.components A (S.inner p) = B' p) (hf : F.IsDiffAt f (S.inner p)) :
    F'.covForm B' (f ∘ S.inner) p = G.components (F.covForm A f) (S.inner p) :=
  (covForm_comp (F := F.stretch G) (F' := F') h.isIdentification_inner hp hf hAB.symm).trans
    (congrFun (QuaternionBundle.covForm_components G f) _)

/-- A smooth section of the sum is square integrable if it is so far out on the cylinder. -/
private theorem IsSplit.memLp [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] (h : S.IsSplit W G Q F' Q') (hf : F.IsSmooth f)
    {η : ℝ × N.Slice → ℍ[ℝ]} (hfη : ∀ q ∉ tubeBox S.tube (S.size 2), f (S.outer q) = η q)
    (hη : MemLp ({q | S.size 1 < |q.1|}.indicator η) 2 N.frame.cylinder.volume) :
    MemLp f 2 T.volume := by
  obtain ⟨s, hs, h1, h2⟩ := h.exists_endAt_eq
  have hs1 : S.size 1 < S.size 2 := S.strictMono_size (by decide)
  have hs0 : 0 < S.size 2 := S.size_pos.trans (S.strictMono_size (by decide))
  have hK : IsCompact {x | W.time x ≤ 0} := W.isEndSystem.isCompact_le 0
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m}, fun m =>
    W.isEndSystem.isCompact_le m, eq_univ_of_forall fun x =>
      mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  have h3 := (h.isIdentification_outer.symm.toIsIdentification.memLp_indicator_comp hη).indicator
    hK.measurableSet.compl
  rw [← indicator_self_add_compl {x | W.time x ≤ 0} f]
  refine MemLp.add ((memLp_indicator_iff_restrict hK.measurableSet).2 (hf.memLp_restrict 2 hK)) ?_
  refine (congrArg (fun g => MemLp g 2 T.volume) (indicator_congr fun x hx => ?_)).mpr h3
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ × N.Slice, S.size 2 < |q.1| ∧ S.outer q = x := by
    obtain ⟨k | k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (not_le.1 hx) <;>
      obtain rfl := Subsingleton.elim k 0
    · have ht : t < 0 := by simpa using ((W.endAt (.inl 0)).mem_source_map _).1 hp
      exact ⟨(t - s, y), lt_abs.2 (.inr (by dsimp only; linarith)), (h1 t ht y).symm⟩
    · have ht : 0 < t := by simpa using ((W.endAt (.inr 0)).mem_source_map _).1 hp
      exact ⟨(t + s, y), lt_abs.2 (.inl (by dsimp only; linarith)), (h2 t ht y).symm⟩
  have hq' : q ∉ tubeBox S.tube (S.size 2) := fun h4 => hq.not_ge h4.1
  have hqs : q ∈ S.outer.source := S.compl_tubeBox_subset hq'
  rw [hfη q hq', indicator_of_mem (s := S.outer.symm.source) (S.outer.map_source hqs),
    Function.comp_apply, S.outer.left_inv hqs]
  exact (indicator_of_mem (s := {q : ℝ × N.Slice | S.size 1 < |q.1|}) (hs1.trans hq) η).symm

variable [CompactSpace L] [T2Space L]

/-- A form which is the covariant derivative of a section in the tube is one of a section of the
closed side. -/
private theorem IsSplit.exists_section (h : S.IsSplit W G Q F' Q') (hℓ : 0 < ℓ) (hc : c ≠ 0)
    (hr : S.radius 0 ≤ r) (hrr' : r < r') {s : ℝ} (hs : s < S.radius 1) (hρ : S.radius 1 < ρ)
    (hAB : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p)
    (hf : ∀ v ∈ tubeDomain r (S.radius 1), F.IsSmoothAt f (S.inner (U.map v)) ∧
      (f (S.inner (U.map v))).re = 0 ∧ F.covForm A f (S.inner (U.map v)) = a (S.inner (U.map v))) :
    ∃ ζ : L → ℍ[ℝ], F'.IsSmooth ζ ∧ (∀ p, (ζ p).re = 0) ∧ ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
      r' ≤ ‖v.2‖ → ‖v.2‖ ≤ s → F'.covForm B' ζ (U.map v) = G.components a (S.inner (U.map v)) := by
  have h0 : (-1 : ℝ) < 0 := neg_one_lt_zero
  have hO : IsOpen (U.map '' tubeDomain r (S.radius 1)) :=
    U.isOpen_image hc (isOpen_tubeDomain _ _) fun v hv =>
      ⟨h0.trans_le (norm_nonneg _), hv.2.trans hρ⟩
  have hsc : IsClosed (U.core s) := (U.isCompact_core hℓ h0 (hs.trans hρ)).isClosed
  have hro : IsOpen (U.map '' {v | v.2 ∈ Metric.ball 0 (min r' ρ)}) :=
    U.isOpen_image_ball hc (min_le_right _ _)
  have hDO : U.core s \ U.map '' {v | v.2 ∈ Metric.ball 0 (min r' ρ)} ⊆
      U.map '' tubeDomain r (S.radius 1) := by
    rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
    have hv : ‖v.2‖ < S.radius 1 := lt_of_le_of_lt hv hs
    refine ⟨v, ⟨not_le.1 fun h1 => hv' ⟨v, mem_ball_zero_iff.2 (lt_min ?_ ?_), rfl⟩, hv⟩, rfl⟩
    · exact h1.trans_lt hrr'
    · exact hv.trans hρ
  have hOi {p : L} (hp : p ∈ U.map '' tubeDomain r (S.radius 1)) :
      p ∈ S.inner.source ∧ p ∉ U.core r := by
    obtain ⟨v, hv, rfl⟩ := hp
    exact ⟨map_mem_source_inner (hr.trans_lt hv.1) (hv.2.trans hρ), fun h1 => hv.1.not_ge
      ((U.map_mem_core_iff h0 ((hv.1.trans hv.2).trans hρ)
        ⟨h0.trans_le (norm_nonneg _), hv.2.trans hρ⟩).1 h1)⟩
  obtain ⟨ζ₁, hζ₁, hζ₁D⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F'.toMetricBundle)
    (w := f ∘ S.inner) (hsc.sdiff hro) hO hDO (by
      rintro _ ⟨v, hv, rfl⟩
      exact (h.isIdentification_inner.isSmoothAt_comp_iff (hOi ⟨v, hv, rfl⟩).1).2 (hf v hv).1)
  refine ⟨fun p => (ζ₁ p).im, F'.isParallel_im.isSmooth hζ₁, fun _ => rfl, fun v hv hv' => ?_⟩
  have hv1 : v ∈ tubeDomain r (S.radius 1) := ⟨hrr'.trans_le hv, hv'.trans_lt hs⟩
  have hvD : U.map v ∈ U.core s \ U.map '' {v | v.2 ∈ Metric.ball 0 (min r' ρ)} := by
    refine ⟨⟨v, hv', rfl⟩, ?_⟩
    rintro ⟨w, hw, hwv⟩
    have hw : ‖w.2‖ < min r' ρ := mem_ball_zero_iff.1 hw
    have h1 := (U.map_eq_iff ⟨h0.trans_le (norm_nonneg _), hw.trans_le (min_le_right _ _)⟩
      ⟨h0.trans_le (norm_nonneg _), hv1.2.trans hρ⟩).1 hwv
    rw [h1.1] at hw
    exact hv.not_gt (hw.trans_le (min_le_left _ _))
  have h1 : (fun p => (ζ₁ p).im) =ᶠ[𝓝 (U.map v)] f ∘ S.inner := by
    filter_upwards [hζ₁D _ hvD, hO.mem_nhds ⟨v, hv1, rfl⟩] with y hy hy'
    obtain ⟨v, hv, rfl⟩ := hy'
    refine (congrArg (fun q : ℍ[ℝ] => q.im) hy).trans ?_
    have h2 := (hf v hv).2.1
    ext <;> simp [h2]
  have h2 := hOi ⟨v, hv1, rfl⟩
  rw [covForm_congr h1 rfl, h.covForm_inner h2.1 (hAB _ h2.2) (hf v hv1).1.isDiffAt]
  exact components_congr G (hf v hv1).2.2

/-- **The form on the closed side.**  Off a tube it is the form on the sum, in the tube it is the
covariant derivative of a section. -/
private theorem IsSplit.exists_form (h : S.IsSplit W G Q F' Q') (hℓ : 0 < ℓ) (hc : c ≠ 0)
    (hr : S.radius 0 ≤ r) (hrr' : r < r') (hr' : r' < S.radius 1) (hρ : S.radius 1 < ρ)
    (hB' : F'.IsConnection B') (hAB : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p)
    (ha : F.IsConnection a) (hf : ∀ v ∈ tubeDomain r (S.radius 1),
      F.IsSmoothAt f (S.inner (U.map v)) ∧ (f (S.inner (U.map v))).re = 0 ∧
        F.covForm A f (S.inner (U.map v)) = a (S.inner (U.map v))) :
    ∃ (b : L → FormSpace) (ζ : L → ℍ[ℝ]), F'.IsConnection b ∧ F'.IsSmooth ζ ∧
      (∀ p ∈ U.core r', b =ᶠ[𝓝 p] F'.covForm B' ζ) ∧
        ∀ p ∉ U.core r', b =ᶠ[𝓝 p] G.components a ∘ S.inner := by
  classical
  have h0 : (-1 : ℝ) < 0 := neg_one_lt_zero
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between hrr'
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  have hrc : IsClosed (U.core r₁) :=
    (U.isCompact_core hℓ h0 ((hr₁'.trans hr').trans hρ)).isClosed
  have hso : IsOpen (U.map '' {v | v.2 ∈ Metric.ball 0 s}) :=
    U.isOpen_image_ball hc (hs'.trans hρ).le
  obtain ⟨ζ, hζ, hζ0, hζD⟩ := h.exists_section hℓ hc hr hr₁ hs' hρ hAB hf
  -- the form off the tube
  obtain ⟨b₀, hb₀, hb₀a⟩ := h.exists_inner rfl hc (hr.trans_lt hr₁)
    ((hr₁'.trans hr').trans hρ).le ha
  set b : L → FormSpace := fun p => if p ∈ U.core r' then F'.covForm B' ζ p else b₀ p
  have h1 (p : L) (hp : p ∈ U.core r') : b =ᶠ[𝓝 p] F'.covForm B' ζ := by
    have h2 : p ∈ U.map '' {v | v.2 ∈ Metric.ball 0 s} := by
      obtain ⟨v, hv, rfl⟩ := hp
      exact ⟨v, mem_ball_zero_iff.2 (lt_of_le_of_lt hv hs), rfl⟩
    filter_upwards [hso.mem_nhds h2] with y hy
    by_cases hy' : y ∈ U.core r'
    · exact if_pos hy'
    · obtain ⟨v, hv, rfl⟩ := hy
      have h3 : r' ≤ ‖v.2‖ := (not_le.1 fun h3 => hy' ⟨v, h3, rfl⟩).le
      refine (if_neg hy').trans ?_
      rw [(hb₀a _ fun h3 => hy' (U.core_mono hr₁'.le h3)).eq_of_nhds,
        hζD v (hr₁'.le.trans h3) (mem_ball_zero_iff.1 hv).le]
      rfl
  have h2 (p : L) (hp : p ∉ U.core r₁) : b =ᶠ[𝓝 p] G.components a ∘ S.inner := by
    filter_upwards [hrc.isOpen_compl.mem_nhds hp] with y hy
    by_cases hy' : y ∈ U.core r'
    · refine (if_pos hy').trans ?_
      obtain ⟨v, hv, rfl⟩ := hy'
      exact hζD v (not_le.1 fun h3 => hy ⟨v, h3, rfl⟩).le (le_trans hv hs.le)
    · exact (if_neg hy').trans (hb₀a y hy).eq_of_nhds
  have h3 := hB'.covForm hζ hζ0
  have h4 {p : L} (hp : p ∉ U.core r') : p ∉ U.core r₁ := fun h4 => hp (U.core_mono hr₁'.le h4)
  refine ⟨b, ζ, ⟨MetricBundle.isSmooth_iff.2 fun p => ?_, fun p i => ?_⟩, hζ, h1,
    fun p hp => h2 p (h4 hp)⟩
  · by_cases hp : p ∈ U.core r'
    · exact (h3.1.isSmoothAt p).congr_of_eventuallyEq (h1 p hp)
    · exact (hb₀.1.isSmoothAt p).congr_of_eventuallyEq
        ((h2 p (h4 hp)).trans (hb₀a p (h4 hp)).symm)
  · by_cases hp : p ∈ U.core r'
    · rw [(h1 p hp).eq_of_nhds]
      exact h3.2 p i
    · rw [((h2 p (h4 hp)).trans (hb₀a p (h4 hp)).symm).eq_of_nhds]
      exact hb₀.2 p i

/-- **The connections `B' + t b` solve the equation to second order.** -/
private theorem IsSplit.exists_integral_le [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace L] [BorelSpace L]
    (h : S.IsSplit W G Q F' Q') (hℓ : 0 < ℓ) (hr : S.radius 0 ≤ r) (hrr' : r < r')
    (hr' : r' < S.radius 1) (hr₀ : S.radius 2 ≤ r₀) (hρ : r₀ < ρ) (hB' : U.IsRigid F' Q' B' r₀ κ C)
    (hA : F.IsConnection A) (hAB : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p)
    (ha : F.IsConnection a) {b : L → FormSpace} {ζ : L → ℍ[ℝ]} (hb : F'.IsConnection b)
    (hζ : F'.IsSmooth ζ) (hbζ : ∀ p ∈ U.core r', b =ᶠ[𝓝 p] F'.covForm B' ζ)
    (hba : ∀ p ∉ U.core r', b =ᶠ[𝓝 p] G.components a ∘ S.inner) {K : ℝ}
    (hK : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun x => ∑ i : Fin 3,
        ‖(F.stretch G).selfDualCurvature (G.components (A + t • a)) i x +
          Q (A + t • a) x i.succ‖ ^ 2) (T.stretch G).volume ∧
      ∫ x, ∑ i : Fin 3, ‖(F.stretch G).selfDualCurvature (G.components (A + t • a)) i x +
        Q (A + t • a) x i.succ‖ ^ 2 ∂(T.stretch G).volume ≤ K * t ^ 4) :
    ∃ K', ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ p, ∑ i : Fin 3, ‖F'.selfDualCurvature (B' + t • b) i p +
      Q' (B' + t • b) p i.succ‖ ^ 2 ∂T'.volume ≤ K' * t ^ 4 := by
  have h1 : S.radius 1 < S.radius 2 := S.strictMono_radius (by decide)
  have hρ' : r' < ρ := by linarith
  have hcr : IsClosed (U.core r) := (U.isCompact_core hℓ neg_one_lt_zero (hrr'.trans hρ')).isClosed
  have hcr' : IsClosed (U.core r') := (U.isCompact_core hℓ neg_one_lt_zero hρ').isClosed
  have hin : (U.core r')ᶜ ⊆ S.inner.source := by
    rw [S.source_inner, compl_subset_compl]
    exact U.core_mono (hr.trans hrr'.le)
  have : IsFiniteMeasure T'.volume := CompactSpace.isFiniteMeasure
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hb.1.continuous_norm.continuousOn
  refine ⟨K + 48 * R ^ 4 * T'.volume.real (U.core r'), ?_⟩
  filter_upwards [hK, self_mem_nhdsWithin] with t ht ht0
  have hB : F'.IsConnection (B' + t • b) := hB'.isConnection.add (hb.const_smul t)
  have hAa : F.IsConnection (A + t • a) := hA.add (ha.const_smul t)
  set e : L → ℝ := fun p => ∑ i : Fin 3, ‖F'.selfDualCurvature (B' + t • b) i p +
    Q' (B' + t • b) p i.succ‖ ^ 2
  set d : M → ℝ := fun x => ∑ i : Fin 3,
    ‖(F.stretch G).selfDualCurvature (G.components (A + t • a)) i x + Q (A + t • a) x i.succ‖ ^ 2
  -- in the tube
  have h2 (p : L) (hp : p ∈ U.core r') : ‖e p‖ ≤ 48 * R ^ 4 * t ^ 4 := by
    have h3 (i j : Fin 4) : ‖F'.curvature (B' + t • b) i j p‖ ≤ 2 * (t * R) ^ 2 := by
      have h4 : B' + t • b =ᶠ[𝓝 p] fun y => B' y + F'.covForm B' (t • ζ) y := by
        filter_upwards [hbζ p hp] with y hy
        rw [QuaternionBundle.covForm_smul B' hζ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hy]
      have h5 (i : Fin 4) : ‖F'.covForm B' (t • ζ) p i‖ ≤ t * R := by
        rw [QuaternionBundle.covForm_smul B' hζ, Pi.smul_apply, ← (hbζ p hp).eq_of_nhds]
        refine (PiLp.norm_apply_le _ i).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
        exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hR p (mem_univ p)))
          (le_of_lt ht0)
      have h6 : F'.IsSmooth (t • ζ) := hζ.const_smul t
      rw [QuaternionBundle.curvature_congr h4, QuaternionBundle.curvature_add
        (hB'.isConnection.1.isDiffAt p) (QuaternionBundle.isDiffAt_covForm
          (hB'.isConnection.1.isDiffAt p) (h6.isSmoothAt p)), QuaternionBundle.covExtDeriv_covForm
          (hB'.isConnection.1.isDiffAt p) (h6.isSmoothAt p),
        hB'.curvature_eq_zero (U.core_mono (by linarith) hp), Ring.lie_def, zero_mul, mul_zero,
        sub_zero, add_zero, zero_add, Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul (h5 i) (h5 j) (norm_nonneg _) ((norm_nonneg _).trans (h5 i))]
    have h4 (i : Fin 3) : ‖F'.selfDualCurvature (B' + t • b) i p +
        Q' (B' + t • b) p i.succ‖ ^ 2 ≤ (4 * (t * R) ^ 2) ^ 2 := by
      rw [hB'.term_eq_zero hB (U.core_mono (by linarith) hp), PiLp.zero_apply, add_zero]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
      linarith [h3 0 i.succ, h3 (i + 1).succ (i + 2).succ]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    simp
    ring
  -- off the tube
  have h3 (p : L) (hp : p ∉ U.core r') : e p = d (S.inner p) := by
    have h4 : B' + t • b =ᶠ[𝓝 p] G.components (A + t • a) ∘ S.inner := by
      filter_upwards [hba p hp, hcr.isOpen_compl.mem_nhds fun h5 => hp (U.core_mono hrr'.le h5)]
        with y hy hy'
      rw [G.components_add, G.components_smul, Pi.add_apply, Pi.smul_apply, hy, ← hAB y hy']
      rfl
    have h5 : Q (A + t • a) (S.inner p) = Q' (B' + t • b) p :=
      h.term_inner hAa hB (fun q hq => ?_) (hin hp)
    · simp only [e, d, h5, QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h4,
        QuaternionBundle.curvature_comp (F := F.stretch G) (F' := F') h.isIdentification_inner
          (hin hp) (((F.isConnection_components G).2 hAa).1.isDiffAt _)]
    · have h6 : q ∉ U.core r' := fun h6 => hq (U.core_mono (by linarith) h6)
      have h7 := (hba q h6).eq_of_nhds
      rw [G.components_add, G.components_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, h7, ← hAB q fun h8 => h6 (U.core_mono hrr'.le h8)]
      rfl
  have hd (x : M) : 0 ≤ d x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : 0 ≤ K * t ^ 4 := (integral_nonneg hd).trans ht.2
  by_cases hi : Integrable e T'.volume
  · rw [← integral_add_compl hcr'.measurableSet hi]
    have h5 := (Real.le_norm_self _).trans
      (norm_setIntegral_le_of_norm_le_const (measure_lt_top T'.volume _) h2)
    have h6 : ∫ p in (U.core r')ᶜ, e p ∂T'.volume ≤ K * t ^ 4 := by
      rw [setIntegral_congr_fun hcr'.measurableSet.compl h3,
        ← h.isIdentification_inner.toIsIdentification.setIntegral_image hin]
      exact (setIntegral_le_integral ht.1 (.of_forall hd)).trans ht.2
    linarith
  · rw [integral_undef hi]
    have : 0 ≤ 48 * R ^ 4 * T'.volume.real (U.core r') * t ^ 4 := by positivity
    linarith

omit [CompactSpace L] [T2Space L] in
/-- A section on the side of the cylinder as a section of the sum. -/
private theorem IsSplit.covForm_outer (h : S.IsSplit W G Q F' Q') {η : ℝ × N.Slice → ℍ[ℝ]}
    (hη : ∀ q ∉ tubeBox S.tube (S.size 1), N.bundle.cylinder.IsSmoothAt η q ∧ (η q).re = 0 ∧
      N.bundle.cylinder.covForm (A ∘ S.outer) η q = a (S.outer q))
    {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 1)) :
    F.IsSmoothAt (η ∘ S.outer.symm) (S.outer q) ∧ ((η ∘ S.outer.symm) (S.outer q)).re = 0 ∧
      F.covForm A (η ∘ S.outer.symm) (S.outer q) = a (S.outer q) := by
  have hqs : q ∈ S.outer.source := mem_source_outer fun h1 =>
    hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le 1)) h1)
  obtain ⟨h1, h2, h3⟩ := hη q hq
  have h4 := S.outer.map_source hqs
  have h5 := S.outer.left_inv hqs
  refine ⟨(h.isIdentification_outer.symm.isSmoothAt_comp_iff h4).2 (h5.symm ▸ h1),
    (congrArg (fun q => (η q).re) h5).trans h2, ?_⟩
  refine (covForm_comp (F := N.bundle.cylinder) (F' := F) (A := A ∘ S.outer)
    h.isIdentification_outer.symm h4 (h5.symm ▸ h1.isDiffAt) ?_).trans ?_
  · rw [Function.comp_apply, h5]
  · rw [h5, h3]

/-- **Variations which are tangent to the orbit on the side of the cylinder** are so near the tube
on the closed side. -/
theorem IsSplit.exists_covForm_inner_eq {u : ℝ × EuclideanSpace ℝ (Fin 3) → L}
    {S : CircleSum N.Slice L M u ℓ} (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hc : c ≠ 0) (hr : S.radius 0 ≤ r) (hrr' : r < r') {s : ℝ} (hs : s < S.radius 1)
    (hρ : S.radius 1 < ρ) (hAB : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p)
    {η : ℝ × N.Slice → ℍ[ℝ]} (hη : ∀ q ∉ tubeBox S.tube (S.size 1),
      N.bundle.cylinder.IsSmoothAt η q ∧ (η q).re = 0 ∧
        N.bundle.cylinder.covForm (A ∘ S.outer) η q = a (S.outer q)) :
    ∃ ζ : L → ℍ[ℝ], F'.IsSmooth ζ ∧ (∀ p, (ζ p).re = 0) ∧ ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
      r' ≤ ‖v.2‖ → ‖v.2‖ ≤ s → F'.covForm B' ζ (U.map v) = G.components a (S.inner (U.map v)) := by
  subst hu
  refine h.exists_section hℓ hc hr hrr' hs hρ hAB (f := η ∘ S.outer.symm) fun v hv => ?_
  obtain ⟨q, hq, h1⟩ := exists_outer_eq hρ (hr.trans_lt hv.1) hv.2.le
  exact h1 ▸ h.covForm_outer hη hq

/-- **Variations which are tangent to the orbit on the side of the cylinder** are tangent to it on
the whole sum, if they solve the equation to second order and the gauge transformations of the tube
which keep the connection on the closed side extend. -/
theorem IsSplit.exists_covForm_eq [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [MeasurableSpace L] [BorelSpace L]
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {S : CircleSum N.Slice L M u ℓ}
    (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hB' : U.IsRigid F' Q' B' r₀ κ C) (hκ : 0 < κ) (hr : S.radius 0 ≤ r)
    (hrr' : r < r') (hr' : r' < S.radius 1) (hr₀ : S.radius 2 ≤ r₀) (hρ : r₀ < ρ)
    (hw : ∀ w : L → ℍ[ℝ], (∀ v ∈ tubeDomain r' (S.radius 1), F'.IsSmoothAt w (U.map v) ∧
      ‖w (U.map v)‖ = 1 ∧ F'.gaugeTransform w B' (U.map v) = B' (U.map v)) →
        ∃ g ∈ F'.gaugeGroup, F'.gaugeTransform g B' = B' ∧
          ∀ v ∈ tubeDomain r' (S.radius 1), g (U.map v) = w (U.map v))
    (hA : F.IsConnection A) (hAB : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p)
    (ha : F.IsConnection a) {η : ℝ × N.Slice → ℍ[ℝ]}
    (hη : ∀ q ∉ tubeBox S.tube (S.size 1), N.bundle.cylinder.IsSmoothAt η q ∧ (η q).re = 0 ∧
      N.bundle.cylinder.covForm (A ∘ S.outer) η q = a (S.outer q))
    (hη' : MemLp ({q | S.size 1 < |q.1|}.indicator η) 2 N.frame.cylinder.volume) {K : ℝ}
    (hK : ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (fun x => ∑ i : Fin 3,
        ‖(F.stretch G).selfDualCurvature (G.components (A + h • a)) i x +
          Q (A + h • a) x i.succ‖ ^ 2) (T.stretch G).volume ∧
      ∫ x, ∑ i : Fin 3, ‖(F.stretch G).selfDualCurvature (G.components (A + h • a)) i x +
        Q (A + h • a) x i.succ‖ ^ 2 ∂(T.stretch G).volume ≤ K * h ^ 4) :
    ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧ F.covForm A f = a ∧ MemLp f 2 T.volume := by
  classical
  subst hu
  have h0 : (-1 : ℝ) < 0 := neg_one_lt_zero
  have h12 : S.radius 1 < S.radius 2 := S.strictMono_radius (by decide)
  have hρ1 : S.radius 1 < ρ := by linarith
  have hρ' : r' < ρ := hr'.trans hρ1
  -- the side of the cylinder
  set f₀ : M → ℍ[ℝ] := η ∘ S.outer.symm
  have hout {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 1)) :
      F.IsSmoothAt f₀ (S.outer q) ∧ (f₀ (S.outer q)).re = 0 ∧
        F.covForm A f₀ (S.outer q) = a (S.outer q) := h.covForm_outer hη hq
  have hshell (v) (hv : v ∈ tubeDomain r (S.radius 1)) : F.IsSmoothAt f₀ (S.inner (U.map v)) ∧
      (f₀ (S.inner (U.map v))).re = 0 ∧
        F.covForm A f₀ (S.inner (U.map v)) = a (S.inner (U.map v)) := by
    obtain ⟨q, hq, h1⟩ := exists_outer_eq hρ1 (hr.trans_lt hv.1) hv.2.le
    exact h1 ▸ hout hq
  -- the closed side
  obtain ⟨b, ζ, hb, hζ, hbζ, hba⟩ :=
    h.exists_form hℓ hc.ne' hr hrr' hr' hρ1 hB'.isConnection hAB ha hshell
  obtain ⟨K', hK'⟩ := h.exists_integral_le hℓ hr hrr' hr' hr₀ hρ hB' hA hAB ha hb hζ hbζ hba hK
  obtain ⟨θ, hθ, hθ0, hθb⟩ := QuaternionBundle.exists_covForm_eq_of_near hB'.isConnection hb
    fun ε hε => by
      have h1 : Tendsto (fun t : ℝ => K' * t ^ 4) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (((continuous_pow 4).const_mul K').tendsto' 0 0 (by simp))
      have h2 : Tendsto (fun t : ℝ => (T'.volume.real univ + C * K' ^ 2) * t ^ 2) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (((continuous_pow 2).const_mul _).tendsto' 0 0 (by simp))
      obtain ⟨t, ht, h3, h4, h5⟩ := (Eventually.and (Ioo_mem_nhdsGT hε)
        (hK'.and ((h1.eventually_le_const hκ).and (h2.eventually_le_const hε)))).exists
      have ht4 : 0 < t ^ 4 := pow_pos ht.1 4
      obtain ⟨u, hu, -, h6⟩ :=
        hB'.exists_gaugeTransform (hB'.isConnection.add (hb.const_smul t)) h4 h3
      refine ⟨t, ht, u, hu, (integral_sq_le (((hB'.isConnection.add
        (hb.const_smul t)).gaugeTransform hu).sub hB'.isConnection).1.continuous_norm ht4).trans ?_⟩
      calc t ^ 4 * T'.volume.real univ + (t ^ 4)⁻¹ *
            ∫ x, ‖F'.gaugeTransform u (B' + t • b) x - B' x‖ ^ 4 ∂T'.volume
          ≤ t ^ 4 * T'.volume.real univ + (t ^ 4)⁻¹ * (C * (K' * t ^ 4) ^ 2) := by gcongr
        _ = (T'.volume.real univ + C * K' ^ 2) * t ^ 2 * t ^ 2 := by
          field_simp
        _ ≤ ε * t ^ 2 := by gcongr
  -- the shell
  have hsrc {p : L} (hp : p ∉ U.core r') : p ∈ S.inner.source := by
    rw [S.source_inner]
    exact fun h1 => hp (U.core_mono (hr.trans hrr'.le) h1)
  have hO : IsOpen (U.map '' tubeDomain r' (S.radius 1)) :=
    U.isOpen_image hc.ne' (isOpen_tubeDomain _ _) fun v hv =>
      ⟨h0.trans_le (norm_nonneg _), hv.2.trans hρ1⟩
  have hOc : IsPreconnected (U.map '' tubeDomain r' (S.radius 1)) :=
    (isPreconnected_tubeDomain (S.radius_pos.le.trans (hr.trans hrr'.le))).image _
      (U.contMDiffOn_map.continuousOn.mono fun v hv =>
        ⟨h0.trans_le (norm_nonneg _), hv.2.trans hρ1⟩)
  have hr'v {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain r' (S.radius 1)) :
      U.map v ∉ U.core r' := fun h1 => hv.1.not_ge
    ((U.map_mem_core_iff h0 hρ' ⟨h0.trans_le (norm_nonneg _), hv.2.trans hρ1⟩).1 h1)
  have hcore {p : L} (hp : p ∉ U.core r') : p ∉ U.core r := fun h1 => hp (U.core_mono hrr'.le h1)
  obtain ⟨k, hk, hk0, hkB, hkO⟩ := QuaternionBundle.exists_parallel_eq hB'.isConnection hO hOc
    (fun w hw' => by
      obtain ⟨g, hg, hgB, hgw⟩ := hw w fun v hv => hw' _ (mem_image_of_mem _ hv)
      exact ⟨g, hg, hgB, by rintro _ ⟨v, hv, rfl⟩; exact hgw v hv⟩)
    (ζ := θ - f₀ ∘ S.inner) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hshell v ⟨hrr'.trans hv.1, hv.2⟩
      have h4 := hr'v hv
      have h5 := (h.isIdentification_inner.isSmoothAt_comp_iff (hsrc h4)).2 h1
      refine ⟨isSmoothAt_sub (hθ.isSmoothAt _) h5, ?_, ?_⟩
      · rw [Pi.sub_apply, Quaternion.re_sub, hθ0, Function.comp_apply, h2, sub_zero]
      · rw [covForm_sub (hθ.isDiffAt _) h5.isDiffAt, hθb, (hba _ h4).eq_of_nhds,
          h.covForm_inner (hsrc h4) (hAB _ (hcore h4)) h1.isDiffAt, Function.comp_apply,
          components_congr G h3, sub_self])
  -- the section on the closed side
  set K₁ : L → ℍ[ℝ] := θ - k
  have hK₁ : F'.IsSmooth K₁ := hθ.sub hk
  have hin {p : L} (hp : p ∉ U.core r') : F.IsSmoothAt (K₁ ∘ S.inner.symm) (S.inner p) ∧
      ((K₁ ∘ S.inner.symm) (S.inner p)).re = 0 ∧
        F.covForm A (K₁ ∘ S.inner.symm) (S.inner p) = a (S.inner p) := by
    have hps := hsrc hp
    have h1 : F.IsSmoothAt (K₁ ∘ S.inner.symm) (S.inner p) :=
      (h.isIdentification_inner.symm.isSmoothAt_comp_iff (S.inner.map_source hps)).2
        (hK₁.isSmoothAt _)
    refine ⟨h1, ?_, ?_⟩
    · show (θ _ - k _).re = 0
      rw [Quaternion.re_sub, hθ0, hk0, sub_zero]
    · have h2 : (K₁ ∘ S.inner.symm) ∘ S.inner =ᶠ[𝓝 p] K₁ := by
        filter_upwards [S.inner.open_source.mem_nhds hps] with y hy
        exact congrArg K₁ (S.inner.left_inv hy)
      have h3 : G.components (F.covForm A (K₁ ∘ S.inner.symm)) (S.inner p) =
          G.components a (S.inner p) := by
        rw [← h.covForm_inner hps (hAB _ (hcore hp)) h1.isDiffAt, covForm_congr h2 rfl,
          covForm_sub (hθ.isDiffAt p) (hk.isDiffAt p), hθb, hkB, (hba p hp).eq_of_nhds]
        exact sub_zero _
      have h4 := components_congr G.inv h3
      rwa [G.components_inv, G.components_inv] at h4
  -- the section on the sum
  set D : Set L := U.map '' {v | v.2 ∈ Metric.ball 0 (S.radius 1)}
  have hDr {p : L} (hp : p ∉ D) : p ∉ U.core r' := by
    rintro ⟨v, hv, rfl⟩
    exact hp ⟨v, mem_ball_zero_iff.2 (lt_of_le_of_lt hv hr'), rfl⟩
  have hV : IsOpen (S.inner '' Dᶜ)ᶜ :=
    ((U.isOpen_image_ball hc.ne' hρ1.le).isClosed_compl.isCompact.image_of_continuousOn
      (S.inner.continuousOn.mono fun p hp => hsrc (hDr hp))).isClosed.isOpen_compl
  set f : M → ℍ[ℝ] := fun x => if x ∈ S.inner '' Dᶜ then K₁ (S.inner.symm x) else f₀ x
  have hf1 {x : M} (hx : x ∉ S.inner '' Dᶜ) : f =ᶠ[𝓝 x] f₀ := by
    filter_upwards [hV.mem_nhds hx] with y hy using if_neg hy
  have hf2 {p : L} (hp : p ∉ D) : f =ᶠ[𝓝 (S.inner p)] K₁ ∘ S.inner.symm := by
    have hO : IsOpen (S.inner '' (U.core r')ᶜ) := S.inner.isOpen_image_of_subset_source
      (U.isCompact_core hℓ h0 hρ').isClosed.isOpen_compl fun p hp => hsrc hp
    filter_upwards [hO.mem_nhds ⟨p, hDr hp, rfl⟩]
    rintro _ ⟨y, hy, rfl⟩
    by_cases h1 : S.inner y ∈ S.inner '' Dᶜ
    · exact if_pos h1
    · obtain ⟨v, hv, rfl⟩ : y ∈ D := not_not.1 fun h2 => h1 ⟨y, h2, rfl⟩
      have h3 : v ∈ tubeDomain r' (S.radius 1) :=
        ⟨not_le.1 fun h3 => hy ⟨v, h3, rfl⟩, mem_ball_zero_iff.1 hv⟩
      refine (if_neg h1).trans ?_
      rw [Function.comp_apply, S.inner.left_inv (hsrc hy)]
      show _ = θ _ - k _
      rw [hkO (mem_image_of_mem _ h3)]
      exact (sub_sub_cancel _ _).symm
  have key (x : M) : F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x := by
    by_cases hx : x ∈ S.inner '' Dᶜ
    · obtain ⟨p, hp, rfl⟩ := hx
      have h1 := hf2 hp
      obtain ⟨h2, h3, h4⟩ := hin (hDr hp)
      exact ⟨h2.congr_of_eventuallyEq h1, h1.eq_of_nhds ▸ h3, (covForm_congr h1 rfl).trans h4⟩
    · have h1 := hf1 hx
      obtain ⟨q, hq, rfl⟩ : ∃ q ∉ tubeBox S.tube (S.size 1), S.outer q = x := by
        refine (S.exists_eq x).resolve_right ?_
        rintro ⟨p, hp, rfl⟩
        refine hx ⟨p, fun h2 => hp ?_, rfl⟩
        obtain ⟨v, hv, rfl⟩ := h2
        exact ⟨v, (mem_ball_zero_iff.1 hv).le, rfl⟩
      obtain ⟨h2, h3, h4⟩ := hout hq
      exact ⟨h2.congr_of_eventuallyEq h1, h1.eq_of_nhds ▸ h3, (covForm_congr h1 rfl).trans h4⟩
  have hf : F.IsSmooth f := MetricBundle.isSmooth_iff.2 fun x => (key x).1
  refine ⟨f, hf, fun x => (key x).2.1, funext fun x => (key x).2.2, h.memLp hf (fun q hq => ?_) hη'⟩
  have h1 : S.outer q ∉ S.inner '' Dᶜ := by
    rintro ⟨p, hp, h1⟩
    exact S.outer_notMem hq (h1 ▸ S.inner.map_source (hsrc (hDr hp)))
  exact (if_neg h1).trans (congrArg η (S.outer.left_inv (S.compl_tubeBox_subset hq)))

end CircleSum

end FurtherProofs.InstantonKnot
