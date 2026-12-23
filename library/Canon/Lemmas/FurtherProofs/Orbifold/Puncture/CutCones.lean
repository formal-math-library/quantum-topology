/-
Cones in a four-orbifold which are cut off near their vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Conformal
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Cone

/-!
# Cones which are cut off

Near some of its points a four-orbifold may be a cone.  Without these points the cones, from some
distance on, are the images of half cylinders.  A smooth function is the time on them, and a
conformal change of the metric makes them isometric to the half cylinders.

## Main definitions

* `FurtherProofs.Orbifold.CutCones I q c r O K`: the cones from some distance on.
* `FurtherProofs.Orbifold.CutCones.factor`: the factor between the lengths.

## Main results

* `FurtherProofs.Orbifold.exists_cutCones`: existence.
* `FurtherProofs.Orbifold.CutCones.exists_isBundleMap`: the maps of the bundles.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter Function TopologicalSpace
open FurtherProofs.InstantonKnot (formMap translate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The times after `a` on a cylinder which tends to a point are compact with this point. -/
theorem isCompact_insert_image_of_tendsto {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace M] {c : ℝ × S → M} {q : M} {a : ℝ} (hc : ContinuousOn c {p | a ≤ p.1})
    (h : Tendsto c (comap Prod.fst atTop) (𝓝 q)) : IsCompact (insert q (c '' {p | a ≤ p.1})) := by
  have hC : IsClosed {p : ℝ × S | a ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h1 : Tendsto (fun x : {p : ℝ × S | a ≤ p.1} => c x) (cocompact _) (𝓝 q) := by
    refine h.comp (tendsto_comap_iff.2 (tendsto_atTop.2 fun R => mem_cocompact.2
      ⟨_, hC.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((isCompact_Icc (a := a) (b := R)).prod isCompact_univ), fun x hx => ?_⟩))
    exact of_not_not fun h2 => hx ⟨⟨x.2, (not_le.1 h2).le⟩, trivial⟩
  have h2 := h1.isCompact_insert_range_of_cocompact hc.domRestrict
  rwa [show range (fun x : {p : ℝ × S | a ≤ p.1} => c x) = c '' {p | a ≤ p.1} from
    (range_comp c _).trans (by rw [Subtype.range_coe])] at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : Type*} {N : ι → SliceDatum J}

/-- The cones `c i` from some distance to their vertices `q i` on, within `K`, as ends of the part
`O` of the orbifold.  At the time `t` this distance is the exponential of `-(start + t)`. -/
structure CutCones (q : ι → M) (c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M) (r : ι → ℝ)
    (O : Opens M) (K : Set M) where
  /-- Minus the logarithm of the distance to the vertices at the time zero. -/
  start : ℝ
  /-- The ends. -/
  map (i : ι) : OpenPartialHomeomorph (ℝ × (N i).Slice) O
  /-- The time. -/
  time : O → ℝ
  one_le (i : ι) : 1 ≤ start + Real.log (r i)
  source_eq (i : ι) : (map i).source = {p | -1 < p.1}
  apply_eq (i : ι) (p : ℝ × (N i).Slice) : -1 < p.1 →
    (map i p : M) = c i (p.1 + (start + Real.log (r i)), p.2)
  mem (i : ι) (p : ℝ × (N i).Slice) : -1 < p.1 → (map i p : M) ∈ K
  disjoint : Pairwise (onFun Disjoint fun i => (map i).target)
  isSmoothFunction_time : IsSmoothFunction I time
  time_map (i : ι) (p : ℝ × (N i).Slice) : 0 ≤ p.1 → time (map i p) = p.1
  exists_map_eq (x : O) : 0 ≤ time x → ∃ i p, 0 ≤ p.1 ∧ map i p = x

variable {I} {q : ι → M} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} {r : ι → ℝ}
  {O : Opens M} {K : Set M} {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Cones may be cut off** near their vertices. -/
theorem exists_cutCones [J.Boundaryless] [T2Space M] [Finite ι]
    (h : ∀ i, F.IsConeAt (N i) (q i) (c i) (r i)) (hq : q.Injective)
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (hK : ∀ i, K ∈ 𝓝 (q i)) {j : OpenPartialHomeomorph O M}
    (hj : ∀ y, j y = y) (hjt : j.target = O) : Nonempty (CutCones I q c r O K) := by
  obtain ⟨V, hV, hVd⟩ := (finite_range q).t2_separation
  have hVq (i : ι) : V (q i) ∩ K ∈ 𝓝 (q i) := inter_mem ((hV _).2.mem_nhds (hV _).1) (hK i)
  have h1 (i : ι) : ∀ᶠ s in atTop, 1 ≤ s + Real.log (r i) ∧ ∀ p : ℝ × (N i).Slice, -1 < p.1 →
      c i (p.1 + (s + Real.log (r i)), p.2) ∈ V (q i) ∩ K := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 ((h i).tendsto.eventually (hVq i)))
    filter_upwards [eventually_ge_atTop (1 - Real.log (r i)),
      eventually_ge_atTop (R + 1 - Real.log (r i))] with s hs hs'
    exact ⟨by linarith, fun p hp => hR (p.1 + (s + Real.log (r i))) (by linarith) _ rfl⟩
  obtain ⟨s, hs⟩ := (eventually_all.2 h1).exists
  have hU (i : ι) : IsOpen {p : ℝ × (N i).Slice | -1 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  let m (i : ι) : OpenPartialHomeomorph (ℝ × (N i).Slice) M :=
    ((translate (N i).Slice (s + Real.log (r i))).trans (c i)).restrOpen _ (hU i)
  have hlt {i : ι} {p : ℝ × (N i).Slice} (hp : -1 < p.1) : 0 < p.1 + (s + Real.log (r i)) := by
    linarith [(hs i).1]
  have hm (i : ι) (p : ℝ × (N i).Slice) : p ∈ (m i).source ↔ -1 < p.1 := by
    refine ⟨fun hp => hp.2, fun hp => ⟨⟨mem_univ _, ?_⟩, hp⟩⟩
    rw [mem_preimage, (h i).source_eq]
    exact hlt hp
  have hmV (i : ι) {p : ℝ × (N i).Slice} (hp : -1 < p.1) : m i p ∈ V (q i) ∩ K := (hs i).2 p hp
  have hmO (i : ι) {p : ℝ × (N i).Slice} (hp : -1 < p.1) : m i p ∈ O := by
    refine (hO _).2 fun l hl => ?_
    by_cases hil : l = i
    · subst hil
      exact (h l).notMem (hl ▸ (c l).map_source ((h l).source_eq.ge (hlt hp)))
    · exact disjoint_left.1 (hVd (mem_range_self l) (mem_range_self i) (hq.ne hil)) (hV _).1
        (hl ▸ (hmV i hp).1)
  let e (i : ι) : OpenPartialHomeomorph (ℝ × (N i).Slice) O := (m i).trans j.symm
  have he (i : ι) (p : ℝ × (N i).Slice) : p ∈ (e i).source ↔ -1 < p.1 := by
    refine ⟨fun hp => (hm i p).1 hp.1, fun hp => ⟨(hm i p).2 hp, ?_⟩⟩
    rw [mem_preimage, j.symm_source, hjt]
    exact hmO i hp
  have hej (i : ι) {p : ℝ × (N i).Slice} (hp : -1 < p.1) : (e i p : M) = m i p := by
    rw [← hj]
    exact j.right_inv (hjt ▸ hmO i hp)
  have hd : Pairwise (onFun Disjoint fun i => (e i).target) := fun i l hil =>
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ := (e i).image_source_eq_target.ge hx
      obtain ⟨p', hp', hpp⟩ := (e l).image_source_eq_target.ge hx'
      rw [he] at hp hp'
      have h2 := hmV l hp'
      rw [← hej l hp', hpp, hej i hp] at h2
      exact disjoint_left.1 (hVd (mem_range_self i) (mem_range_self l) (hq.ne hil)) (hmV i hp).1
        h2.1
  have hC (i : ι) : IsClosed (e i '' {p | -(1 / 2) ≤ 1 * p.1}) := by
    have h2 : IsCompact (insert (q i) (m i '' {p | -(1 / 2) ≤ p.1})) := by
      refine isCompact_insert_image_of_tendsto ((m i).continuousOn.mono fun p hp => (hm i p).2 ?_)
        ((h i).tendsto.comp (tendsto_comap_iff.2
          (tendsto_atTop_add_const_right _ (s + Real.log (r i)) tendsto_comap)))
      exact lt_of_lt_of_le (by norm_num) (show -(1 / 2) ≤ p.1 from hp)
    convert h2.isClosed.preimage (continuous_subtype_val : Continuous ((↑) : O → M)) using 1
    ext x
    simp only [one_mul, mem_preimage, mem_insert_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact .inr ⟨p, hp, (hej i (by linarith)).symm⟩
    · rintro (hx | ⟨p, hp, hx⟩)
      · exact absurd hx ((hO x).1 x.2 i)
      · exact ⟨p, hp, Subtype.ext ((hej i (by linarith)).trans hx)⟩
  have hpos (i : ι) : (N i).frame.cylinder.IsPositive (T.onPart O) (e i) := by
    have h2 := (N i).bundle.toMetricBundle.isIdentification_translate (s + Real.log (r i))
    exact ((h2.toIsIdentification.isPositive.trans (h i).isPositive).restrOpen (hU i)).trans
      (F.toMetricBundle.isIdentification_onPart fun y _ =>
        hj y).toIsIdentification.symm.isPositive
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds (ε := fun _ : ι => (1 : ℝ)) (δ := 1 / 2)
    (by positivity) (fun i x hx => ((hpos i) x hx).imp fun _ => And.left) hd
    (fun i p hp => (he i p).2 (by linarith)) hC
  exact ⟨s, e, τ, fun i => (hs i).1, fun i => ext (he i), fun i p hp => hej i hp,
    fun i p hp => hej i hp ▸ (hmV i hp).2, hd, hτ,
    fun i p hp => (hτ1 i p (by rwa [one_mul])).trans (one_mul _), fun x hx => by
      obtain ⟨i, p, hp, hpx⟩ := hτ2 x hx
      exact ⟨i, p, by rwa [one_mul] at hp, hpx⟩⟩

namespace CutCones

variable (d : CutCones I q c r O K) {i : ι}

/-- The function which is zero on the orbifold and one on the ends. -/
def cutoff (y : O) : ℝ := Real.smoothTransition (3 * d.time y - 1)

/-- Off the ends the cut-off function is zero. -/
theorem cutoff_eq_zero {y : O} (hy : d.time y ≤ 1 / 3) : d.cutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- On the ends the cut-off function is one. -/
theorem cutoff_eq_one {y : O} (hy : 2 / 3 ≤ d.time y) : d.cutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off function is smooth. -/
theorem isSmoothFunction_cutoff : IsSmoothFunction I d.cutoff :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp d.isSmoothFunction_time

/-- The factor between the lengths. -/
def factor (y : O) : ℝ :=
  1 - d.cutoff y + d.cutoff y * Real.exp (-(d.start + d.time y))

/-- The factor is positive. -/
theorem factor_pos (y : O) : 0 < d.factor y := by
  have h1 : 0 ≤ d.cutoff y := Real.smoothTransition.nonneg _
  have h2 : d.cutoff y ≤ 1 := Real.smoothTransition.le_one _
  have h3 := Real.exp_pos (-(d.start + d.time y))
  rcases h1.eq_or_lt with h1 | h1
  · rw [factor, ← h1]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h2) (mul_pos h1 h3)

/-- The factor is smooth. -/
theorem isSmoothFunction_factor : IsSmoothFunction I d.factor := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-(d.start + t)) :=
    Real.contDiff_exp.comp (contDiff_const.add contDiff_id).neg
  exact (contMDiff_const.sub d.isSmoothFunction_cutoff).add
    (d.isSmoothFunction_cutoff.mul (h1.contMDiff.comp d.isSmoothFunction_time))

/-- Off the ends the lengths do not change. -/
theorem factor_eq_one {y : O} (hy : d.time y ≤ 1 / 3) : d.factor y = 1 := by
  rw [factor, d.cutoff_eq_zero hy, sub_zero, zero_mul, add_zero]

/-- On the ends the factor is the distance to the vertex. -/
theorem factor_eq_exp {y : O} (hy : 2 / 3 ≤ d.time y) :
    d.factor y = Real.exp (-(d.start + d.time y)) := by
  rw [factor, d.cutoff_eq_one hy, sub_self, one_mul, zero_add]

/-- **The ends are conformal to cylinders.** -/
theorem exists_isBundleMap [I.Boundaryless] [J.Boundaryless]
    (h : F.IsConeAt (N i) (q i) (c i) (r i)) {j : OpenPartialHomeomorph O M}
    (hj : ∀ y, j y = y) (hjs : j.source = univ) :
    ∃ (U : ℝ × (N i).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B : ℝ × (N i).Slice → Matrix (Fin 4) (Fin 4) ℝ) (b : ℝ × (N i).Slice → FormSpace),
      (N i).bundle.cylinder.IsBundleMap (F.onPart O) (d.map i) U B b ∧
        (N i).frame.cylinder.IsPositive (T.onPart O) (d.map i) ∧
        (∀ p, -1 < p.1 → B p * (B p)ᵀ = Real.exp (-(d.start + p.1)) ^ 2 • 1) ∧
          ∃ (A : M → FormSpace) (β : (N i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
            F.IsConnection A ∧ ∀ p, -1 < p.1 →
              formMap (B p) (U p).symm (A (d.map i p)) + b p = liftForm (β p.2) := by
  obtain ⟨U, B, b, hb, hB, A, β, hA, hβ⟩ := h.exists_static
  set R := d.start + Real.log (r i)
  have hlt {p : ℝ × (N i).Slice} (hp : -1 < p.1) : 0 < p.1 + R := by linarith [d.one_le i]
  have hi := (N i).bundle.toMetricBundle.isIdentification_translate R
  have hjF := (F.toMetricBundle.isIdentification_onPart (j := j) fun y _ => hj y).symm
  have h1 := (hb.comp_isIdentification (F'' := (N i).bundle.cylinder) hi).trans_isIdentification
    (F'' := F.onPart O) hjF
  have h2 : (N i).frame.cylinder.IsPositive (T.onPart O)
      (((translate (N i).Slice R).trans (c i)).trans j.symm) :=
    ((MetricFrame.IsIdentification.isPositive hi.toIsIdentification).trans h.isPositive).trans
      hjF.toIsIdentification.isPositive
  have hU : IsOpen {p : ℝ × (N i).Slice | -1 < p.1} := isOpen_lt continuous_const continuous_fst
  have h3 : d.map i ≈ (((translate (N i).Slice R).trans (c i)).trans j.symm).restrOpen _ hU := by
    refine ⟨ext fun p => ?_, fun p hp => ?_⟩
    · rw [d.source_eq]
      refine ⟨fun hp => ⟨⟨⟨mem_univ _, ?_⟩, ?_⟩, hp⟩, fun hp => hp.2⟩
      · rw [mem_preimage, h.source_eq]
        exact hlt hp
      · show c i (p.1 + R, p.2) ∈ j.target
        rw [← d.apply_eq i p hp, ← hj]
        exact j.map_source (hjs ▸ mem_univ _)
    · show d.map i p = j.symm (c i (p.1 + R, p.2))
      rw [← d.apply_eq i p ((d.source_eq i).le hp), ← hj, j.left_inv (hjs ▸ mem_univ _)]
  refine ⟨_, _, _, (h1.restrOpen hU).of_eqOnSource h3, (h2.restrOpen hU).of_eqOnSource h3,
    fun p hp => ?_, A, β, hA, fun p hp => ?_⟩
  · refine (hB (p.1 + R, p.2) (hlt hp)).trans ?_
    rw [show r i * Real.exp (-(p.1 + R)) = Real.exp (-(d.start + p.1)) from ?_]
    conv_lhs => rw [← Real.exp_log h.radius_pos, ← Real.exp_add]
    congr 1
    simp only [R]
    ring
  · rw [d.apply_eq i p hp]
    exact hβ (p.1 + R, p.2) (hlt hp)

end CutCones

end FurtherProofs.Orbifold
