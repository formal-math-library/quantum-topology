/-
Forms on the ends of a four-dimensional orbifold as paths of forms on the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.AdjointEquation

/-!
# Forms on an end without component in the direction of the time

A connection over a four-orbifold with cylindrical ends has a gauge transform without component in
the direction of the time on the ends.  So on each end it is a path of connections on the slices.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt W k B b`: on the end `k` the form `B` is
  the path `b` of forms on the slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_gaugeTransform_zero_of_mem`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_gaugeTransform_zero`: the gauge.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt.velocity_eq`: solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (pathForm pathVelocity timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]

/-- A function of the time which is one from the time `1 / 4` on. -/
private def lateCut (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 1)

private theorem lateCut_of_le {t : ℝ} (ht : t ≤ 1 / 8) : lateCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem lateCut_of_ge {t : ℝ} (ht : 1 / 4 ≤ t) : lateCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

section Pull

variable {n : ℕ} {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : MetricBundle T V} {u : M → V}

omit [MeasurableSpace E'] [BorelSpace E'] in
/-- **Sections at late times of an end** are sections over the cylinder. -/
private theorem IsEndSystem.isSmooth_pull (h : IsEndSystem τ Φ) (k : κ)
    {G' : MetricBundle (Φ k).frame.cylinder V} (hG : G'.IsIdentification G (Φ k).map)
    (hu : G.IsSmooth u) : G'.IsSmooth ((Φ k).pull fun x => lateCut (τ x) • u x) := by
  refine MetricFrame.End.isSmooth_pull hG (hu.smul (Real.smoothTransition.contDiff.contMDiff.comp
    ((contMDiff_const.mul h.contMDiff).sub contMDiff_const))) (δ := 1 / 8) (by norm_num)
    fun p hp hp' => ?_
  rw [h.apply_map k p hp, lateCut_of_le hp', zero_smul]

end Pull

namespace QuaternionBundle.Ends

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {A B : M → FormSpace} {k : κ}

/-- A form at late times of an end as a form over the cylinder. -/
private def latePull (W : F.Ends N ε) (k : κ) (B : M → FormSpace) : ℝ × (N k).Slice → FormSpace :=
  (W.toEnd k).toEnd.pull fun x => lateCut (W.time x) • B x

omit [I.Boundaryless] [J.Boundaryless] in
private theorem latePull_apply {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    latePull W k B p = lateCut (ε k * p.1) • B ((W.endAt k).map p) := by
  have h := ((W.endAt k).mem_source_map p).2 hp
  refine (MetricFrame.End.pull_apply (e := (W.toEnd k).toEnd) _ h).trans ?_
  exact congrArg (lateCut · • _) (W.isEndSystem.apply_map k p h)

omit [I.Boundaryless] [J.Boundaryless] in
private theorem latePull_eq_zero {p : ℝ × (N k).Slice} (hp : ε k * p.1 ≤ 1 / 8) :
    latePull W k B p = 0 := by
  rcases lt_or_ge 0 (ε k * p.1) with h0 | h0
  · rw [latePull_apply h0, lateCut_of_le hp, zero_smul]
  · exact indicator_of_notMem (fun h => h0.not_gt (((W.endAt k).mem_source_map p).1 h)) _

private theorem isConnection_latePull {G : MetricBundle T FormSpace}
    (hG : (N k).bundle.cylinder.forms.IsIdentification G (W.endAt k).map) (hB : G.IsSmooth B)
    (hre : ∀ x i, (B x i).re = 0) : (N k).bundle.cylinder.IsConnection (latePull W k B) := by
  refine ⟨W.isEndSystem.isSmooth_pull k hG hB, fun p i => ?_⟩
  rcases lt_or_ge 0 (ε k * p.1) with h0 | h0
  · rw [latePull_apply h0, PiLp.smul_apply, Quaternion.re_smul, hre, smul_zero]
  · rw [latePull_eq_zero (h0.trans (by norm_num))]
    rfl

/-- A gauge of the cylinder without component in the direction of the time is one at early times. -/
private theorem exists_gaugeTransform_latePull (W : F.Ends N ε) (hA : F.IsConnection A) (k : κ) :
    ∃ u ∈ (N k).bundle.cylinder.gaugeGroup, (∀ p, ε k * p.1 ≤ 1 / 8 → u p = 1) ∧
      ∀ p, (N k).bundle.cylinder.gaugeTransform u (latePull W k A) p 0 = 0 := by
  obtain ⟨u, hu, hu1, hu0⟩ := (N k).bundle.exists_temporalGauge
    (isConnection_latePull (W := W) (W.endAt k).isIdentification.forms hA.1 hA.2)
  refine ⟨u, hu, fun p hp => ?_, hu0⟩
  have h2 (t : ℝ) (ht : t ∈ {t | ε k * t ≤ 1 / 8}) : HasDerivAt (fun s => u (s, p.2)) 0 t := by
    have h3 := hu0 (t, p.2)
    rw [gaugeTransform_apply, latePull_eq_zero (p := (t, p.2)) ht] at h3
    have h4 := hu.2 (t, p.2)
    have h5 : u (t, p.2) ≠ 0 := fun h => by simp [h] at h4
    have h6 : (N k).bundle.cylinder.deriv 0 u (t, p.2) = 0 := by simpa [h5] using h3
    exact (MetricBundle.hasDerivAt_cylinder (hu.1.isDiffAt (t, p.2))).congr_deriv h6
  have h3 : Convex ℝ {t | ε k * t ≤ 1 / 8} := by
    have h4 := (convex_Iic (1 / 8 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ (ε k))
    exact h4
  have h4 := h3.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => (h2 t ht).hasDerivWithinAt) (fun t _ => by simp)
    (show (0 : ℝ) ∈ {t | ε k * t ≤ 1 / 8} by simp) hp
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h4
  exact h4.trans (hu1 p.2)

/-- **A gauge without component in the direction of the time** on some of the ends.  It is one off
these ends. -/
theorem exists_gaugeTransform_zero_of_mem (W : F.Ends N ε) (hA : F.IsConnection A) (s : Set κ) :
    ∃ g ∈ F.gaugeGroup, (∀ x, (∀ k ∈ s, x ∉ (W.endAt k).map.target) → g x = 1) ∧
      ∀ k ∈ s, ∀ t y, 1 / 4 ≤ ε k * t →
        F.gaugeTransform g A ((W.endAt k).map (t, y)) 0 = 0 := by
  have hmem {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : p ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map p).2 hp
  have h0 (k : κ) : ∃ u ∈ (N k).bundle.cylinder.gaugeGroup, (∀ p, ε k * p.1 ≤ 1 / 8 → u p = 1) ∧
      (k ∉ s → u = 1) ∧
        (k ∈ s → ∀ p, (N k).bundle.cylinder.gaugeTransform u (latePull W k A) p 0 = 0) := by
    by_cases hk : k ∈ s
    · obtain ⟨u, hu, h1, h2⟩ := exists_gaugeTransform_latePull W hA k
      exact ⟨u, hu, h1, fun h => (h hk).elim, fun _ => h2⟩
    · exact ⟨1, one_mem _, fun _ _ => rfl, fun _ => rfl, fun h => (hk h).elim⟩
  choose u hu h1 hu1 hu0 using h0
  -- it extends by one
  obtain ⟨f, hf⟩ := W.isEndSystem.exists_map_eq_apply u
  set g : M → ℍ[ℝ] := fun x => if W.time x < 1 / 8 then 1 else f x with hg
  have hgu {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      g ((W.endAt k).map p) = u k p := by
    have h2 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p (hmem hp)
    rcases lt_or_ge (ε k * p.1) (1 / 8) with h3 | h3
    · exact (if_pos (h2.trans_lt h3)).trans (h1 k p h3.le).symm
    · exact (if_neg (h2 ▸ h3).not_gt).trans (hf k p (hmem hp))
  have hgu' {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      g ∘ (W.endAt k).map =ᶠ[𝓝 p] u k := by
    filter_upwards [(W.endAt k).map.open_source.mem_nhds (hmem hp)] with q hq using
      hgu (((W.endAt k).mem_source_map q).1 hq)
  have hgs : F.IsSmooth g := MetricBundle.isSmooth_iff.2 fun x => by
    rcases lt_or_ge (W.time x) (1 / 8) with hx | hx
    · refine (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).mem_nhds hx]
        with y hy using if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := x) (by linarith)
      exact ((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).1
        (((hu k).1.isSmoothAt p).congr_of_eventuallyEq (hgu' (((W.endAt k).mem_source_map p).1 hp)))
  refine ⟨g, ⟨hgs, fun x => ?_⟩, fun x hx => ?_, fun k hk t y ht => ?_⟩
  · rcases lt_or_ge (W.time x) (1 / 8) with hx | hx
    · exact (congrArg _ (if_pos hx)).trans norm_one
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := x) (by linarith)
      exact (congrArg _ (hgu (((W.endAt k).mem_source_map p).1 hp))).trans ((hu k).2 p)
  · rcases lt_or_ge (W.time x) (1 / 8) with hx' | hx'
    · exact if_pos hx'
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := x) (by linarith)
      exact (hgu (((W.endAt k).mem_source_map p).1 hp)).trans
        (congrFun (hu1 k fun hk => hx k hk ((W.endAt k).map.map_source hp)) p)
  · have h0 : 0 < ε k * (t, y).1 := lt_of_lt_of_le (by norm_num) ht
    have h2 := (MetricBundle.deriv_congr_of_eventuallyEq (hgu' h0) 0).symm.trans
      ((W.endAt k).isIdentification.deriv_comp (hmem h0) (hgs.isDiffAt _) 0)
    have h3 := hu0 k hk (t, y)
    rw [gaugeTransform_apply, latePull_apply h0, lateCut_of_ge ht, one_smul] at h3
    rw [gaugeTransform_apply, hgu h0, ← h3]
    exact congrArg (fun v => _ + (u k (t, y))⁻¹ * v) h2.symm

/-- **A gauge without component in the direction of the time** on the ends. -/
theorem exists_gaugeTransform_zero (W : F.Ends N ε) (hA : F.IsConnection A) :
    ∃ g ∈ F.gaugeGroup, ∀ k t y, 1 / 4 ≤ ε k * t →
      F.gaugeTransform g A ((W.endAt k).map (t, y)) 0 = 0 := by
  obtain ⟨g, hg, -, h⟩ := W.exists_gaugeTransform_zero_of_mem hA univ
  exact ⟨g, hg, fun k => h k (mem_univ k)⟩

/-- From the time `1 / 4` on the form `B` is the path `b` of forms on the slices of the end `k`. -/
structure IsPathAt (W : F.Ends N ε) (k : κ) (B : M → FormSpace)
    (b : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  isConnectionPath : (N k).bundle.IsConnectionPath b
  apply_map (t : ℝ) (y : (N k).Slice) :
    1 / 4 ≤ ε k * t → B ((W.endAt k).map (t, y)) = liftForm (b t y)

/-- Forms without component in the direction of the time are paths. -/
private theorem exists_isPathAt {G : MetricBundle T FormSpace}
    (hG : (N k).bundle.cylinder.forms.IsIdentification G (W.endAt k).map) (hB : G.IsSmooth B)
    (hre : ∀ x i, (B x i).re = 0)
    (h0 : ∀ t y, 1 / 4 ≤ ε k * t → B ((W.endAt k).map (t, y)) 0 = 0) :
    ∃ b, W.IsPathAt k B b := by
  refine ⟨_, (isConnection_latePull hG hB hre).isConnectionPath_timeSlice, fun t y ht => ?_⟩
  have h1 : latePull W k B (t, y) = B ((W.endAt k).map (t, y)) := by
    rw [latePull_apply (lt_of_lt_of_le (by norm_num) ht), lateCut_of_ge ht, one_smul]
  refine PiLp.ext (Fin.cases (h0 t y ht) fun i => ?_)
  exact (congrArg (fun a : FormSpace => a i.succ) h1).symm

/-- **Connections without component in the direction of the time** are paths on the ends. -/
theorem exists_isPathAt_of_isConnection (hA : F.IsConnection A)
    (h0 : ∀ t y, 1 / 4 ≤ ε k * t → A ((W.endAt k).map (t, y)) 0 = 0) : ∃ a, W.IsPathAt k A a :=
  exists_isPathAt (W.endAt k).isIdentification.forms hA.1 hA.2 h0

/-- **Values of the equation without component in the direction of the gauge group** are paths of
one-forms on the ends. -/
theorem exists_isPathAt_of_values (hB : F.values.IsSmooth B) (hre : ∀ x i, (B x i).re = 0)
    (h0 : ∀ t y, 1 / 4 ≤ ε k * t → B ((W.endAt k).map (t, y)) 0 = 0) : ∃ b, W.IsPathAt k B b :=
  exists_isPathAt ((N k).bundle.toMetricBundle.cylinder_values ▸
    (W.endAt k).isIdentification.values) hB hre h0

namespace IsPathAt

variable {a : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : W.IsPathAt k A a) {t : ℝ}
include ha

omit [J.Boundaryless] [I.Boundaryless] in
/-- The form near a point of the end. -/
theorem comp_map_eventuallyEq (ht : 1 / 4 < ε k * t) (y : (N k).Slice) :
    A ∘ (W.endAt k).map =ᶠ[𝓝 (t, y)] pathForm a := by
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
    (show 1 / 4 < ε k * (t, y).1 from ht)] with q hq using ha.apply_map q.1 q.2 (le_of_lt hq)

omit [J.Boundaryless] [I.Boundaryless] in
/-- The restriction to a slice. -/
theorem slice_eq (ht : 1 / 4 ≤ ε k * t) : (W.toEnd k).slice A t = a t := funext fun y =>
  PiLp.ext fun i => congrArg (fun a : FormSpace => a i.succ) (ha.apply_map t y ht)

/-- **The velocity of a solution** is the gradient on the slices. -/
theorem velocity_eq {Q : (M → FormSpace) → M → FormSpace} (hA : F.IsSolution Q A)
    {S : SliceTerm (N k).bundle} {φ : ℝ → ℝ} {O : Set ℝ}
    (hQ : (W.toEnd k).IsWeightedTerm S φ O Q) (htO : t ∈ O) (ht : 1 / 4 < ε k * t)
    (y : (N k).Slice) : pathVelocity a t y = -(φ t • S).gradient (a t) y := by
  have h0 : 0 < ε k * t := lt_trans (by norm_num) ht
  refine PiLp.ext fun i => ?_
  have h1 := selfDualCurvature_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
    (((W.endAt k).mem_source_map (t, y)).2 h0) (hA.isConnection.1.isDiffAt _) i
  have h2 : (N k).bundle.cylinder.selfDualCurvature (A ∘ (W.endAt k).map) i (t, y) =
      (N k).bundle.cylinder.selfDualCurvature (pathForm a) i (t, y) := by
    simp only [selfDualCurvature, curvature_congr (ha.comp_map_eventuallyEq ht y)]
  have h3 := hA.selfDualCurvature_add i ((W.endAt k).map (t, y))
  rw [← h1, h2, ha.isConnectionPath.selfDualCurvature_pathForm] at h3
  have h4 : Q A ((W.endAt k).map (t, y)) i.succ = φ t • S.toFun (a t) y i := by
    refine (congrArg (fun a : FormSpace => a i.succ) (hQ A hA.isConnection t htO y)).trans ?_
    rw [ha.slice_eq ht.le]
    rfl
  rw [h4, add_assoc] at h3
  exact eq_neg_of_add_eq_zero_left h3

end IsPathAt

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
