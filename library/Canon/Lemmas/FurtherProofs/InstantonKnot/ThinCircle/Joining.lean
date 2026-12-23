/-
Solutions on a sum along a circle which are joined from solutions on both sides.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExtendCompl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge

/-!
# Joining connections on the two sides of a sum

Let a constant critical connection on the side of the cylinder and a connection on the other side of
a sum along a circle be gauge equivalent in the tube.  Then they are joined to a connection on the
sum.  If both solve the equations of their sides, then this connection solves the equation.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_gauge`: the gauge transformation on the
  side of the cylinder.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_glued`: the connection.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.selfDualCurvature_add_eq_zero`: the equation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Identification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {u : M → ℍ[ℝ]} {x : L}

/-- Identifications carry transforms to transforms. -/
private theorem gaugeTransform_comp (hj : F'.IsIdentification F.toMetricBundle j)
    (hx : x ∈ j.source) (hu : F.IsDiffAt u (j x)) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F'.gaugeTransform (u ∘ j) (A ∘ j) x = F.gaugeTransform u A (j x) := by
  ext i : 1
  rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
    hj.deriv_comp hx hu, Function.comp_apply, Function.comp_apply]

end Identification

section Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {G : T.Stretch} {a b : M → FormSpace} {x : M}

private theorem components_congr (h : a x = b x) : G.components a x = G.components b x := by
  simp only [MetricFrame.Stretch.components, h]

private theorem re_components (h : ∀ i, (a x i).re = 0) (i : Fin 4) :
    (G.components a x i).re = 0 := by
  simp [MetricFrame.Stretch.components_apply, Fin.sum_univ_four, h]

end Stretch

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {ℓ c ρ r s : ℝ} {U : FlatTube T' ℓ c (-1) ρ} {S : CircleSum N.Slice L M U.map ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace} {B' : L → FormSpace}
  {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace CircleSum

theorem outerPart_eq : S.outerPart = S.outside (S.radius 1) := by
  ext q
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h p _ hpq => ?_⟩
  · rintro ⟨p, hp, hpq⟩
    exact hp (h p (compl_subset_source_inner (S.strictMono_radius (by decide)) hp) hpq)
  · exact not_not.1 fun hp => h ⟨p, hp, hpq⟩

/-- The points off the other side. -/
theorem exists_mem_outerPart (hs : s < S.radius 1) {x : M} (hx : x ∉ S.inner '' (U.core s)ᶜ) :
    ∃ q ∈ S.outerPart, q ∉ tubeBox S.tube (S.size 1) ∧ S.outer q = x := by
  rcases S.exists_eq x with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · refine ⟨q, ⟨mem_source_outer fun h1 => hq (tubeBox_mono (S.strictMono_size.monotone
      (Fin.zero_le _)) h1), fun p _ hpq => ?_⟩, hq, rfl⟩
    obtain ⟨v, hv, rfl⟩ : p ∈ U.core s := not_not.1 fun h1 => hx ⟨p, h1, hpq⟩
    exact ⟨v, lt_of_le_of_lt hv hs, rfl⟩
  · exact (hx ⟨p, fun h => hp (U.core_mono hs.le h), rfl⟩).elim

section Outer

variable {w : ℝ × N.Slice → ℍ[ℝ]} {q : ℝ × N.Slice} (h : S.IsSplit W G Q F' Q')
  (hO : IsOpen S.outerPart) (hA : F.IsConnection A) (hB : N.bundle.IsConnection B)
  (hw : ∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1)
  (hwA : ∀ q ∈ S.outerPart, A (S.outer q) =
    N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q)
include h hO hA hB hw hwA

/-- The term of the equation off the tube. -/
theorem IsSplit.term_outer_eq (hq : q ∉ tubeBox S.tube (S.size 2)) (i : Fin 3) :
    Q A (S.outer q) i.succ = (w q)⁻¹ * N.term.toFun B q.2 i * w q := by
  have h02 : S.size 0 < S.size 2 := S.strictMono_size (by decide)
  have hout : closure (tubeBox S.tube (S.size 2))ᶜ ⊆ S.outerPart := by
    rw [outerPart_eq]
    exact closure_compl_tubeBox_subset (S.strictMono_radius (by decide))
  obtain ⟨A', hA', hAA'⟩ := QuaternionBundle.exists_isConnection_comp (F' := N.bundle.cylinder)
    h.isIdentification_outer hA isClosed_closure fun q hq => (hout hq).1
  have hA'w (q) (hq : q ∉ tubeBox S.tube (S.size 2)) :
      A' q = N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q :=
    (hAA' q (subset_closure hq)).self_of_nhds.trans (hwA q (hout (subset_closure hq)))
  rw [h.term_outer hA hA' (fun q hq => (hAA' q (subset_closure hq)).self_of_nhds.symm) hq]
  show N.term.toFun (timeSlice A' q.1) q.2 i = _
  -- the gauge transformation on the slice, extended over the tube
  obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := N.bundle.toMetricBundle)
    (C := (fun y => (q.1, y)) ⁻¹' closure (tubeBox S.tube (S.size 2))ᶜ)
    (O := (fun y => (q.1, y)) ⁻¹' S.outerPart) (w := fun y => w (q.1, y))
    (isClosed_closure.preimage (by fun_prop)) (hO.preimage (by fun_prop)) (preimage_mono hout)
    fun y hy => (hw _ hy).1.slice
  have hqo : q ∈ closure (tubeBox S.tube (S.size 2))ᶜ := subset_closure hq
  have hfq : f q.2 = w q := (hfw q.2 hqo).self_of_nhds
  have h0 : w q ≠ 0 := norm_ne_zero_iff.1 ((hw q (hout hqo)).2.trans_ne one_ne_zero)
  have h1 := N.term.enorm_mul_sub_le q.2 hB (hA'.isConnectionPath_timeSlice.isConnection q.1) hf
  have h2 : N.term.majorant.toFun (fun _ => 0) q.2 = 0 := by
    simpa using congrFun (N.term.majorant.smul 0 (f := fun _ => 0) measurable_const) q.2
  rw [h.majorant_congr (g := fun _ => 0) fun y hy => ?_, h2, nonpos_iff_eq_zero,
    enorm_eq_zero] at h1
  · have h2 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1
    have h3 : f q.2 * N.term.toFun (timeSlice A' q.1) q.2 i - N.term.toFun B q.2 i * f q.2 = 0 := h2
    rw [hfq, sub_eq_zero] at h3
    rw [mul_assoc, ← h3, inv_mul_cancel_left₀ h0]
  · have hy' : (q.1, y) ∉ tubeBox S.tube (S.size 2) := fun h1 => by
      obtain ⟨p, hp, h2⟩ := h1.2
      exact hy p hp h2
    have hyo : (q.1, y) ∈ closure (tubeBox S.tube (S.size 2))ᶜ := subset_closure hy'
    have hwy := hw _ (hout hyo)
    have hy0 : w (q.1, y) ≠ 0 := norm_ne_zero_iff.1 (hwy.2.trans_ne one_ne_zero)
    rw [enorm_eq_zero]
    ext i : 1
    show N.bundle.deriv i f y + B y i * f y - f y * A' (q.1, y) i.succ = 0
    rw [hA'w _ hy', QuaternionBundle.gaugeTransform_apply,
      MetricBundle.deriv_congr_of_eventuallyEq (hfw y hyo), (hfw y hyo).self_of_nhds]
    have h2 : N.bundle.cylinder.deriv i.succ w (q.1, y) =
        N.bundle.deriv i (fun y => w (q.1, y)) y :=
      MetricBundle.cylinder_deriv_succ (F := N.bundle.toMetricBundle) hwy.1.isDiffAt i
    have h3 : pathForm (fun _ => B) (q.1, y) i.succ = B y i := rfl
    rw [h2, h3, mul_add, mul_assoc, mul_inv_cancel_left₀ hy0, mul_inv_cancel_left₀ hy0, add_comm,
      sub_self]

/-- The curvature of the joined connection on the side of the cylinder. -/
theorem IsSplit.curvature_outer [I.Boundaryless] (hq : q ∈ S.outerPart) (i j : Fin 4) :
    F.curvature A i j (S.outer q) =
      (w q)⁻¹ * N.bundle.cylinder.curvature (pathForm fun _ => B) i j q * w q := by
  have h1 : A ∘ S.outer =ᶠ[𝓝 q] N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) := by
    filter_upwards [hO.mem_nhds hq] with q' hq' using hwA q' hq'
  rw [← QuaternionBundle.curvature_comp (F' := N.bundle.cylinder) h.isIdentification_outer hq.1
    (hA.1.isDiffAt _),
    QuaternionBundle.curvature_congr h1, QuaternionBundle.curvature_gaugeTransform
      (hB.path.isConnection_pathForm.1.isDiffAt _) (hw q hq).1
      (norm_ne_zero_iff.1 ((hw q hq).2.trans_ne one_ne_zero))]

/-- There is no charge on the side of the cylinder. -/
theorem IsSplit.chargeDensity_outer [I.Boundaryless] (hq : q ∈ S.outerPart) :
    F.chargeDensity A (S.outer q) = 0 := by
  have h1 (i : Fin 3) : N.bundle.cylinder.curvature (pathForm fun _ => B) 0 i.succ q = 0 := by
    rw [hB.path.curvature_pathForm_zero]
    simp [pathVelocity]
  simp [QuaternionBundle.chargeDensity, h.curvature_outer hO hA hB hw hwA hq, h1]

end Outer

variable [T2Space M] [CompactSpace L]

theorem isOpen_outerPart (hc : c ≠ 0) (hρ : S.radius 1 < ρ) : IsOpen S.outerPart := by
  rw [outerPart_eq]
  exact isOpen_outside (S := S) hc (S.strictMono_radius (by decide)) hρ.le

variable [T2Space L]

/-- The constant connection on the side of the cylinder has a gauge transformation which carries it
to `B'` in a shell. -/
theorem IsSplit.exists_gauge [ConnectedSpace N.Slice] (h : S.IsSplit W G Q F' Q') (hℓ : 0 < ℓ)
    (hc : c ≠ 0) (hρ : S.radius 1 < ρ) (hr : S.radius 0 ≤ r) (hrs : r < s) (hs : s < S.radius 1)
    (hB : F'.IsGaugeEquivalentOn (U.map '' tubeDomain r (S.radius 1))
      (G.components (S.constant B) ∘ S.inner) B') :
    ∃ w : ℝ × N.Slice → ℍ[ℝ], (∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1) ∧
      (∀ v ∈ tubeDomain s (S.radius 1), G.components (fun x => N.bundle.cylinder.gaugeTransform w
        (pathForm fun _ => B) (S.outer.symm x)) (S.inner (U.map v)) = B' (U.map v)) ∧
      ∃ R, ∃ g ∈ N.bundle.gaugeGroup, ∀ t y, (R ≤ t → w (t, y) = g y) ∧
        (t ≤ -R → w (t, y) = 1) := by
  obtain ⟨w₀, hw₀, hwB⟩ := hB
  have h0 : S.radius 0 < s := hr.trans_lt hrs
  have hO := isOpen_outside (S := S) hc h0 (hs.trans hρ).le
  have hi {v} (hv : v ∈ tubeDomain r (S.radius 1)) : U.map v ∈ S.inner.source :=
    map_mem_source_inner (hr.trans_lt hv.1) (hv.2.trans hρ)
  -- the section on the shell
  have hw₁ {v} (hv : v ∈ tubeDomain r (S.radius 1)) :
      F.IsSmoothAt (w₀ ∘ S.inner.symm) (S.inner (U.map v)) := by
    refine (h.isIdentification_inner.symm.isSmoothAt_comp_iff (S.inner.map_source (hi hv))).2 ?_
    rw [S.inner.left_inv (hi hv)]
    exact (hw₀ _ (mem_image_of_mem _ hv)).1
  obtain ⟨w, hw, hw1, hwR⟩ := QuaternionBundle.exists_extend_compl (F := N.bundle)
    (C := (S.outside s)ᶜ) (O := S.shell r (S.radius 1)) (w := (w₀ ∘ S.inner.symm) ∘ S.outer)
    ((S.isTube.isCompact_tubeBox _).of_isClosed_subset hO.isClosed_compl (compl_outside_subset h0))
    ((compl_compl (S.outside s)).symm ▸ isPreconnected_outside hℓ hc hρ hr hrs hs)
    (isOpen_shell hc hr hρ.le) (frontier_compl_outside_subset hℓ hc hρ hr hrs hs) (by
      rintro q ⟨hq, _, ⟨v, hv, rfl⟩, h1⟩
      refine ⟨(h.isIdentification_outer.isSmoothAt_comp_iff hq).2 (h1 ▸ hw₁ hv), ?_⟩
      show ‖w₀ (S.inner.symm (S.outer q))‖ = 1
      rw [← h1, S.inner.left_inv (hi hv)]
      exact (hw₀ _ (mem_image_of_mem _ hv)).2)
  refine ⟨w, fun q hq => hw1 q ?_, fun v hv => ?_, hwR⟩
  · rw [outerPart_eq] at hq
    by_cases hqs : q ∈ S.outside s
    · exact .inr (not_not.2 hqs)
    · exact .inl (mem_shell_of_mem_outside hrs hq hqs)
  · have hv' : v ∈ tubeDomain r (S.radius 1) := ⟨hrs.trans hv.1, hv.2⟩
    have ht := inner_map_mem_target hρ (h0.trans hv.1) hv.2.le
    set x := S.inner (U.map v) with hx
    set q := S.outer.symm x with hq
    have hqx : S.outer q = x := S.outer.right_inv ht
    have hqs : q ∈ S.outer.source := S.outer.map_target ht
    have hwe : w =ᶠ[𝓝 q] (w₀ ∘ S.inner.symm) ∘ S.outer := by
      filter_upwards [(isOpen_shell hc h0.le hρ.le).mem_nhds
        ⟨hqs, _, mem_image_of_mem _ hv, hqx.symm⟩] with q' hq'
        using hw q' (shell_subset_compl_outside hρ.le hq')
    have h1 : N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q =
        F.gaugeTransform (w₀ ∘ S.inner.symm) (S.constant B) x := by
      have h2 : (pathForm fun _ => B) q = (S.constant B ∘ S.outer) q := by
        show liftForm (B q.2) = liftForm (B (S.outer.symm (S.outer q)).2)
        rw [hqx]
      rw [QuaternionBundle.gaugeTransform_congr hwe,
        QuaternionBundle.gaugeTransform_apply_congr _ h2,
        gaugeTransform_comp h.isIdentification_outer hqs (hqx ▸ (hw₁ hv').isDiffAt), hqx]
    have h3 : (w₀ ∘ S.inner.symm) ∘ S.inner =ᶠ[𝓝 (U.map v)] w₀ := by
      filter_upwards [S.inner.open_source.mem_nhds (hi hv')] with p hp
      exact congrArg w₀ (S.inner.left_inv hp)
    rw [components_congr (b := F.gaugeTransform (w₀ ∘ S.inner.symm) (S.constant B)) h1,
      ← F.gaugeTransform_components, ← hwB _ (mem_image_of_mem _ hv'),
      ← QuaternionBundle.gaugeTransform_congr h3]
    exact (gaugeTransform_comp h.isIdentification_inner (hi hv') (hw₁ hv').isDiffAt _).symm

/-- The two connections are joined. -/
theorem IsSplit.exists_glued (h : S.IsSplit W G Q F' Q') (hℓ : 0 < ℓ) (hc : c ≠ 0)
    (hρ : S.radius 1 < ρ) (h0 : S.radius 0 ≤ s) (hs : s < S.radius 1) (hB : N.bundle.IsConnection B)
    (hB' : F'.IsConnection B') {w : ℝ × N.Slice → ℍ[ℝ]}
    (hw : ∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1)
    (hwB : ∀ v ∈ tubeDomain s (S.radius 1), G.components (fun x =>
      N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) (S.outer.symm x))
        (S.inner (U.map v)) = B' (U.map v)) :
    ∃ A, F.IsConnection A ∧ (∀ p ∉ U.core s, G.components A (S.inner p) = B' p) ∧
      ∀ q ∈ S.outerPart, A (S.outer q) =
        N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q := by
  classical
  set P := N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B)
  set a : M → FormSpace := fun x => P (S.outer.symm x)
  set b : M → FormSpace := G.inv.components (B' ∘ S.inner.symm) with hb
  have hcore : IsOpen (U.core s)ᶜ :=
    (U.isCompact_core hℓ neg_one_lt_zero (hs.trans hρ)).isClosed.isOpen_compl
  have hsource : (U.core s)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner]
    exact compl_subset_compl.2 (U.core_mono h0)
  set D : Set M := S.inner '' (U.core s)ᶜ with hD
  have hDo : IsOpen D := S.inner.isOpen_image_of_subset_source hcore hsource
  set A : M → FormSpace := fun x => if x ∈ D then b x else a x with hA
  have hGb : G.components b = B' ∘ S.inner.symm := G.components_components_inv _
  have hout (q) (hq : q ∈ S.outerPart) : A (S.outer q) = P q := by
    have hqa : a (S.outer q) = P q := congrArg P (S.outer.left_inv hq.1)
    rw [← hqa]
    by_cases hqD : S.outer q ∈ D
    · refine (if_pos hqD).trans ?_
      obtain ⟨p, hp, hpq⟩ := hqD
      obtain ⟨v, hv, rfl⟩ := hq.2 p (hsource hp) hpq
      have h1 := hwB v ⟨not_le.1 fun h1 => hp ⟨v, h1, rfl⟩, hv⟩
      have h2 : G.components b (S.inner (U.map v)) = B' (U.map v) :=
        (congrFun hGb _).trans (congrArg B' (S.inner.left_inv (hsource hp)))
      have h3 := components_congr (G := G.inv) (h2.trans h1.symm)
      rwa [G.components_inv, G.components_inv, hpq] at h3
    · exact if_neg hqD
  have hP := hB.path.isConnection_pathForm
  have hO := isOpen_outerPart (S := S) hc hρ
  have hsm (x : M) : F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0 := by
    by_cases hx : x ∈ D
    · have hxt : x ∈ S.inner.target := by
        obtain ⟨p, hp, rfl⟩ := hx
        exact S.inner.map_source (hsource hp)
      have h2 : (F.stretch G).forms.IsSmoothAt (B' ∘ S.inner.symm) x :=
        (h.isIdentification_inner.symm.forms.isSmoothAt_comp_iff hxt).2 (hB'.1.isSmoothAt _)
      have h1 : F.forms.IsSmoothAt b x := by
        rw [← hGb] at h2
        exact (F.toMetricBundle.isSmoothAt_components G).1 h2
      refine ⟨h1.congr_of_eventuallyEq ?_, fun i => ?_⟩
      · filter_upwards [hDo.mem_nhds hx] with y hy using if_pos hy
      · rw [show A x = b x from if_pos hx]
        exact re_components (G := G.inv) (a := B' ∘ S.inner.symm) (hB'.2 _) i
    · obtain ⟨q, hq, -, rfl⟩ := exists_mem_outerPart hs hx
      have h1 := hP.isSmoothAt_gaugeTransform (x := q) (u := w)
        (eventually_of_mem (hO.mem_nhds hq) hw)
      have h2 : N.bundle.cylinder.forms.IsSmoothAt (A ∘ S.outer) q := by
        refine h1.1.congr_of_eventuallyEq ?_
        filter_upwards [hO.mem_nhds hq] with q' hq' using hout q' hq'
      exact ⟨(h.isIdentification_outer.forms.isSmoothAt_comp_iff hq.1).1 h2,
        fun i => hout q hq ▸ h1.2 i⟩
  refine ⟨A, ⟨MetricBundle.isSmooth_iff.2 fun x => (hsm x).1, fun x => (hsm x).2⟩, fun p hp => ?_,
    hout⟩
  rw [components_congr (b := b) (if_pos (mem_image_of_mem _ hp)), hGb]
  exact congrArg B' (S.inner.left_inv (hsource hp))

/-- **The joined connection is a solution**, if both connections are. -/
theorem IsSplit.selfDualCurvature_add_eq_zero [I.Boundaryless] (h : S.IsSplit W G Q F' Q')
    (hA : F.IsConnection A) (hB : N.term.IsCritical B) {w : ℝ × N.Slice → ℍ[ℝ]}
    (hw : ∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1)
    (hwA : ∀ q ∈ S.outerPart, A (S.outer q) =
      N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q) (hB' : F'.IsConnection B')
    (hℓ : 0 < ℓ) (hc : c ≠ 0) (hρ : S.radius 1 < ρ) (h0 : S.radius 0 ≤ s) (hs : s < S.radius 1)
    (hsA : ∀ p ∉ U.core s, G.components A (S.inner p) = B' p)
    (hsol : ∀ p (i : Fin 3), F'.selfDualCurvature B' i p + Q' B' p i.succ = 0)
    (hQ' : ∀ p ∈ U.core s, Q' B' p = 0) (x : M) (i : Fin 3) :
    (F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ = 0 := by
  have hO := isOpen_outerPart (S := S) hc hρ
  have hterm {p : L} (hp : p ∈ S.inner.source) : Q A (S.inner p) = Q' B' p :=
    h.term_inner hA hB' (fun p hp => hsA p fun h1 => hp (U.core_mono
      (hs.le.trans (S.strictMono_radius.monotone (by decide))) h1)) hp
  by_cases hx : x ∈ S.inner '' (U.core s)ᶜ
  · obtain ⟨p, hp, rfl⟩ := hx
    have hps : p ∈ S.inner.source := by
      rw [S.source_inner]
      exact fun h1 => hp (U.core_mono h0 h1)
    have h1 : G.components A ∘ S.inner =ᶠ[𝓝 p] B' := by
      filter_upwards [(U.isCompact_core hℓ neg_one_lt_zero
        (hs.trans hρ)).isClosed.isOpen_compl.mem_nhds hp] with p' hp' using hsA p' hp'
    have hGA : (F.stretch G).IsConnection (G.components A) := (F.isConnection_components G).2 hA
    rw [hterm hps, ← hsol p i, ← QuaternionBundle.selfDualCurvature_comp (F' := F')
      h.isIdentification_inner hps (hGA.1.isDiffAt _)]
    simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h1]
  · obtain ⟨q, hq, -, rfl⟩ := exists_mem_outerPart hs hx
    have h1 (i j : Fin 4) := F.curvature_stretch G (hA.1.isSmoothAt (S.outer q)) i j
    have h2 (i j : Fin 4) := h.curvature_outer hO hA hB.1 hw hwA hq i j
    have h3 (i : Fin 3) : N.bundle.cylinder.curvature (pathForm fun _ => B) 0 i.succ q = 0 := by
      rw [hB.1.path.curvature_pathForm_zero]
      simp [pathVelocity]
    have h4 (i : Fin 3) : N.bundle.cylinder.curvature (pathForm fun _ => B) (i + 1).succ
        (i + 2).succ q = -N.term.toFun B q.2 i :=
      (N.bundle.curvature_cylinder_succ (hB.1.path.isConnection_pathForm.1.isDiffAt q) _ _).trans
        (eq_neg_of_add_eq_zero_left (hB.2 i q.2))
    by_cases hq2 : q ∈ tubeBox S.tube (S.size 2)
    · have h5 (i : Fin 3) : N.term.toFun B q.2 i = 0 := by
        obtain ⟨p, hp, hpq⟩ := hq2.2
        rw [← hpq, h.sliceTerm_eq_zero hB.1 hp, PiLp.zero_apply]
      have h6 (i j : Fin 4) : (F.stretch G).curvature (G.components A) i j (S.outer q) = 0 := by
        rw [h1, PropertyP.rotated_eq_sum_minor _ fun i j => F.curvature_swap A i j _]
        simp [h2, h3, h4, h5]
      have h7 : Q A (S.outer q) = 0 := by
        by_cases hxt : S.outer q ∈ S.inner.target
        · obtain ⟨p, hp, hpq⟩ : ∃ p ∈ S.inner.source, S.inner p = S.outer q :=
            ⟨_, S.inner.map_target hxt, S.inner.right_inv hxt⟩
          rw [← hpq, hterm hp]
          exact hQ' p (not_not.1 fun h8 => hx ⟨p, h8, hpq⟩)
        · refine h.term_eq_zero hA (fun q' hq' h8 => hq' ?_) hxt
          rwa [S.outer.injOn (mem_source_outer fun h9 => hq' (tubeBox_mono
            (S.strictMono_size.monotone (Fin.zero_le _)) h9)) hq.1 h8]
      simp [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h6, h7]
    · rw [h.term_outer_eq hO hA hB.1 hw hwA hq2]
      simp only [QuaternionBundle.selfDualCurvature, h1, h.metric_eq_one hq2, PropertyP.rotated_one]
      simp only [PropertyP.selfDual, h2, h3, h4]
      simp

end CircleSum

end FurtherProofs.InstantonKnot
