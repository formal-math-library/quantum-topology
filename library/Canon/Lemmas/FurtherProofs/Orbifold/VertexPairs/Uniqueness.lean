/-
Solutions without energy on four-orbifolds with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticTransforms

/-!
# Uniqueness of solutions without energy

On a four-orbifold with a static part a solution without energy does not depend on the time there,
and it is flat elsewhere.  If flat connections are rigid off the static part, it is given by its
limit at one end.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isTransformOver`: connections without
  curvature in the direction of the time with the same limit at an end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.curvature_eq_zero`: solutions
  without energy.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.isGaugeEquivalent`: **uniqueness**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set MeasureTheory Filter Manifold
open FurtherProofs.InstantonKnot (timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- Gauge transformations of the slice carry connections which do not depend on the time. -/
private theorem isTransformOver_static {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3}
    {F : QuaternionBundle T}
    {v : N → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup) (X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (S : Set (ℝ × N)) : F.cylinder.IsTransformOver S (fun p => v p.2) (fun p => liftForm (X p.2))
      fun p => liftForm (F.gaugeTransform v X p.2) := by
  have h1 : (fun p => liftForm (F.gaugeTransform v X p.2)) =
      F.cylinder.gaugeTransform (fun p : ℝ × N => v p.2) fun p => liftForm (X p.2) :=
    funext fun p => (gaugeTransform_static hv (A := fun p => liftForm (X p.2)) (fun _ => rfl) p.1
      p.2).symm
  rw [h1]
  exact isTransformOver_of_mem_gaugeGroup (static_mem_gaugeGroup hv)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {A B : M → FormSpace}

namespace Ends

variable {W : F.Ends N ε}

/-- A connection without curvature in the direction of the time is its limit at an end, after a
gauge transformation. -/
private theorem exists_isTransformOver_liftForm (hA : F.IsConnection A) {k : κ}
    (hA0 : ∀ x ∈ (W.endAt k).map.target, ∀ i : Fin 3, F.curvature A 0 i.succ x = 0)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) {r : ℝ} (hr : 0 < r) :
    ∃ X : {X // (N k).term.IsCritical X}, (⟦X⟧ : (N k).CriticalClass) = x k ∧
      ∃ w, (N k).bundle.cylinder.IsTransformOver {p | r < ε k * p.1} w (A ∘ (W.endAt k).map)
        fun p => liftForm (X.1 p.2) := by
  have hC : IsClosed {p : ℝ × (N k).Slice | r ≤ ε k * p.1} :=
    isClosed_le continuous_const (continuous_const.mul continuous_fst)
  have hCs : {p : ℝ × (N k).Slice | r ≤ ε k * p.1} ⊆ (W.endAt k).map.source := fun p hp =>
    ((W.endAt k).mem_source_map p).2 (hr.trans_le hp)
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_comp (F' := (N k).bundle.cylinder)
    (W.endAt k).isIdentification hA hC hCs
  have hO : IsOpen {t | r < ε k * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hO' : IsPreconnected {t | r < ε k * t} :=
    ((convex_Ioi r).linear_preimage (LinearMap.mul ℝ ℝ (ε k))).isPreconnected
  have hO₀ : r < ε k * (ε k * (r + 1)) := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact lt_add_one r
  obtain ⟨w, hw, hw0, hwD⟩ := exists_timeSlice_eq (U := univ) hD hO hO' fun t ht y _ i => by
    have hp : (t, y) ∈ {p : ℝ × (N k).Slice | r ≤ ε k * p.1} := (le_of_lt ht : r ≤ ε k * t)
    rw [curvature_congr (hDA _ hp)]
    exact (curvature_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification (hCs hp)
      (hA.1.isDiffAt _) 0 i.succ).trans (hA0 _ ((W.endAt k).map.map_source (hCs hp)) i)
  have hDw := (hD.gaugeTransform hw).isConnectionPath_timeSlice
  set b := timeSlice ((N k).bundle.cylinder.gaugeTransform w D) (ε k * (r + 1)) with hb
  have hDb (t : ℝ) (ht : r < ε k * t) :
      timeSlice ((N k).bundle.cylinder.gaugeTransform w D) t = b :=
    funext fun y => hwD t ht _ hO₀ y (mem_univ y)
  obtain ⟨A₀, R, -, hn, hxR⟩ := hx
  obtain ⟨X, hX, v, hv, hvX⟩ := (hxR k).exists_isGaugeEquivalent hn
    (hDw.isConnection (ε k * (r + 1))).1 (R' := r) fun s hs => by
      have h3 : (W.toEnd k).slice A s = timeSlice D s := funext fun y => PiLp.ext fun i =>
        (congrArg (fun v : FormSpace => v i.succ)
          (hDA (s, y) (le_of_lt hs : r ≤ ε k * s)).self_of_nhds).symm
      rw [h3, ← hb, ← hDb s hs, timeSlice_gaugeTransform hw.1]
      exact IsGaugeEquivalent.symm ⟨_, slice_mem_gaugeGroup hw s, rfl⟩
  have h1 : (N k).bundle.cylinder.IsTransformOver {p | r < ε k * p.1} w (A ∘ (W.endAt k).map)
      fun p => liftForm (b p.2) := by
    refine (isTransformOver_of_mem_gaugeGroup hw).congr_connection
      (fun p (hp : r < ε k * p.1) => (hDA p hp.le).self_of_nhds.symm) fun p hp => ?_
    exact PiLp.ext (Fin.cases (hw0 p).symm fun i => congrArg
      (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (congrFun (hDb p.1 hp) p.2).symm)
  have h2 := isTransformOver_static hv b {p | r < ε k * p.1}
  rw [hvX] at h2
  exact ⟨X, hX, _, h1.mul h2⟩

/-- **Connections without curvature in the direction of the time** at an end, where they have the
same limit, are gauge equivalent there. -/
theorem exists_isTransformOver (hA : F.IsConnection A) (hB : F.IsConnection B) {k : κ}
    (hA0 : ∀ x ∈ (W.endAt k).map.target, ∀ i : Fin 3, F.curvature A 0 i.succ x = 0)
    (hB0 : ∀ x ∈ (W.endAt k).map.target, ∀ i : Fin 3, F.curvature B 0 i.succ x = 0)
    {x x' : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) (hx' : B ∈ W.withLimits x')
    (h : x k = x' k) {r : ℝ} (hr : 0 < r) :
    ∃ u, F.IsTransformOver ((W.endAt k).map '' {p | r < ε k * p.1}) u A B := by
  obtain ⟨X, hX, w, hw⟩ := exists_isTransformOver_liftForm hA hA0 hx hr
  obtain ⟨X', hX', w', hw'⟩ := exists_isTransformOver_liftForm hB hB0 hx' hr
  obtain ⟨v, hv, hvX⟩ := Quotient.exact (hX.trans (h.trans hX'.symm))
  have hs : {p : ℝ × (N k).Slice | r < ε k * p.1} ⊆ (W.endAt k).map.source := fun p hp =>
    ((W.endAt k).mem_source_map p).2 (hr.trans hp)
  have h1 := isTransformOver_static hv X.1 {p | r < ε k * p.1}
  rw [hvX] at h1
  refine ⟨(w * (fun p => v p.2) * w'⁻¹) ∘ (W.endAt k).map.symm,
    (isTransformOver_comp_iff (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification hs).1
      (((hw.mul h1).mul hw'.inv).congr fun p hp => ?_)⟩
  filter_upwards [(W.endAt k).map.open_source.mem_nhds (hs hp)] with q hq
  exact congrArg (w * (fun p => v p.2) * w'⁻¹) ((W.endAt k).map.left_inv hq)

namespace HasStaticPart

variable {τ : (M → FormSpace) → M → FormSpace} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} (h : W.HasStaticPart τ Y j O K e i)
include h

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] in
/-- The spatial curvature of a solution off the static part. -/
theorem curvature_succ_eq (hA : F.IsSolution τ A) {x : M} (hx : x ∉ j '' (univ ×ˢ K))
    (l : Fin 3) : F.curvature A (l + 1).succ (l + 2).succ x = -F.curvature A 0 l.succ x := by
  have h1 : F.curvature A 0 l.succ x + F.curvature A (l + 1).succ (l + 2).succ x +
    τ A x l.succ = 0 := hA.selfDualCurvature_add l x
  rw [h.term_eq_zero hA.isConnection hx, PiLp.zero_apply, add_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The size of the curvature of a solution in the direction of the time. -/
private theorem continuous_sum_sq (hA : F.IsSolution τ A) :
    Continuous fun x => ∑ l : Fin 3, ‖F.curvature A 0 l.succ x‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ j '' (univ ×ˢ K)
  · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hx
    obtain ⟨D, hD, hDA⟩ := h.exists_isConnection hA.isConnection
    have hs := h.mem_source (p := (t, y)) (h.subset hy)
    rw [j.continuousAt_iff_continuousAt_comp_right (j.map_source hs), j.left_inv hs]
    refine hD.continuous_sum_sq_curvature_zero.continuousAt.congr ?_
    filter_upwards [(hDA t y hy).eventually_nhds, j.open_source.mem_nhds hs] with q hq hqs
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [curvature_congr hq, curvature_comp (F' := Y.bundle.cylinder) h.isIdentification hqs
      (hA.isConnection.1.isDiffAt _)]
  · refine (continuous_chargeDensity hA.isConnection).continuousAt.congr ?_
    filter_upwards [h.isClosed_image.isOpen_compl.mem_nhds hx] with z hz
    rw [chargeDensity, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.curvature_succ_eq hA hz, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]

/-- **Solutions without energy** have no curvature in the direction of the time. -/
theorem curvature_eq_zero [T2Space M] [Fintype κ] [∀ k, ConnectedSpace (N k).Slice]
    (hN : ∀ k, (N k).term.IsRegular) (hτ : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter τ R)
    (hA : F.IsSolution τ A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (he : W.limitEnergy x (F.charge A) ≤ 0) (z : M) (l : Fin 3) :
    F.curvature A 0 l.succ z = 0 := by
  have h1 := (W.eventually_energy_le_iff hN hA.isConnection hx fun k =>
    (hτ k).imp fun R hR => hR.isSolutionAfter hA).2 he
  obtain ⟨R, hR, hR'⟩ := (h1.and (eventually_gt_atTop (max (W.time z) 0))).exists
  rw [max_lt_iff] at hR'
  rw [h.energy_eq hA.isConnection hR'.2 fun x _ l => hA.selfDualCurvature_add l x] at hR
  have hc := h.continuous_sum_sq hA
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => Finset.sum_nonneg fun l _ => sq_nonneg _)
    (hc.continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le R))).1
      (hR.antisymm (integral_nonneg fun x => Finset.sum_nonneg fun l _ => sq_nonneg _))
  have h3 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
    (fun x (hx : W.time x < R) => hx.le) h2)
      (isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const) hc.continuousOn
        continuousOn_const hR'.1
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    sq_nonneg _).1 h3 l (Finset.mem_univ l)))

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] in
/-- Solutions without curvature in the direction of the time are flat off the static part. -/
theorem isFlatOver (hA : F.IsSolution τ A) (hA0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0)
    {S : Set M} (hS : S ⊆ (j '' (univ ×ˢ K))ᶜ) : F.IsFlatOver S A := by
  refine ⟨hA.isConnection, fun l m x hx => norm_le_zero_iff.1
    ((F.norm_curvature_le_sqrt A l m x).trans_eq ?_)⟩
  rw [energyDensity, Finset.sum_eq_zero fun l _ => ?_, Real.sqrt_zero]
  rw [h.curvature_succ_eq hA (hS hx), hA0]
  simp

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] in
/-- The static part at late times. -/
private theorem mem_image_of_mem_end {x : M}
    (hx : x ∈ j.target ∩ (W.endAt (e true)).map '' {p | 1 < ε (e true) * p.1}) :
    x ∈ j '' (Ioi 2 ×ˢ O) := by
  obtain ⟨hx, p, hp, hpx⟩ := hx
  obtain ⟨⟨t, y⟩, hty, rfl⟩ := j.image_source_eq_target ▸ hx
  have hy : y ∈ O := (h.source_eq ▸ hty : (t, y) ∈ univ ×ˢ O).2
  refine ⟨(t, y), ⟨?_, hy⟩, rfl⟩
  have hp' : 1 < ε (e true) * p.1 := hp
  have h1 : W.time (j (t, y)) = ε (e true) * p.1 := by
    rw [← hpx]
    exact W.isEndSystem.apply_map (e true) p
      (((W.endAt (e true)).mem_source_map _).2 (one_pos.trans hp'))
  by_contra h2
  have h2' : t ≤ 2 := not_lt.1 h2
  rcases le_or_gt |t| 1 with h3 | h3
  · exact (hp'.trans_eq h1.symm).not_ge ((h.time_le hy h3).trans zero_le_one)
  rcases lt_abs.1 h3 with h4 | h4
  · rw [h.time_apply hy h3, abs_of_pos (one_pos.trans h4)] at h1
    linarith
  -- the static part runs along another end at early times
  have h5 : ε (e false) = -1 := h.sign_eq false
  have h6 : 0 < ε (e false) * (t + 1) := by
    rw [h5]
    linarith
  have h7 := (h.endAt_map false hy h6).trans (congrArg (fun s => j (s, y))
    (by rw [h5, add_neg_cancel_right] : t + 1 + ε (e false) = t))
  have h8 : e false ≠ e true := fun h8 => by
    have h9 := (h5.symm.trans (congrArg ε h8)).trans (h.sign_eq true)
    norm_num at h9
  exact (W.isEndSystem.disjoint h8).le_bot ⟨h7 ▸ (W.endAt (e false)).map.map_source
    (((W.endAt (e false)).mem_source_map _).2 h6), hpx ▸ (W.endAt (e true)).map.map_source
      (((W.endAt (e true)).mem_source_map _).2 (one_pos.trans hp'))⟩

variable {μ : Type*} {Z : μ → Set M} (hZ : W.HasRigidParts j K (e true) Z)
include hZ

/-- **Uniqueness**: solutions without energy which have the same limit at the outgoing end of the
static part are gauge equivalent. -/
theorem isGaugeEquivalent [T2Space M] (hA : F.IsSolution τ A) (hB : F.IsSolution τ B)
    (hA0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0)
    (hB0 : ∀ x, ∀ l : Fin 3, F.curvature B 0 l.succ x = 0) {x x' : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) (hx' : B ∈ W.withLimits x') (hxx' : x (e true) = x' (e true)) :
    F.IsGaugeEquivalent A B := by
  have hε : ε (e true) = 1 := h.sign_eq true
  have hO : IsOpen O := by
    have h1 : O = (fun y => ((0 : ℝ), y)) ⁻¹' j.source := by
      ext y
      simp [h.source_eq]
    exact h1 ▸ j.open_source.preimage (by fun_prop)
  have hOj : univ ×ˢ O ⊆ j.source := h.source_eq.ge
  have ht : j '' (univ ×ˢ O) = j.target := by rw [← h.source_eq, j.image_source_eq_target]
  -- the late part of the outgoing end
  obtain ⟨u, hu⟩ := exists_isTransformOver hA.isConnection hB.isConnection (k := e true)
    (fun x _ => hA0 x) (fun x _ => hB0 x) hx hx' hxx' one_pos
  -- the static part
  obtain ⟨v, hv, hvu⟩ := exists_isTransformOver_line (F := Y.bundle) h.isIdentification hO hOj
    (isOpen_Ioi (a := (2 : ℝ))) isPreconnected_Ioi nonempty_Ioi hA.isConnection hB.isConnection
    (fun x _ => hA0 x) (fun x _ => hB0 x) (u := u) (hu.mono (by
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have ht' : 2 < t := ht
      refine ⟨(t - 1, i true y), ?_, ?_⟩
      · show 1 < ε (e true) * (t - 1)
        rw [hε]
        linarith
      · rw [h.endAt_map true hy (by rw [hε]; linarith), hε, sub_add_cancel]))
  rw [ht] at hv
  -- the rigid parts
  have key (m : μ) : ∃ f, F.IsTransformOver (Z m) f A B ∧ ∀ x ∈ Z m ∩ j.target, f x = v x := by
    have hZK : Z m ⊆ (j '' (univ ×ˢ K))ᶜ := hZ.iUnion_eq ▸ subset_iUnion Z m
    obtain ⟨Q, hQ, hQZ, hP⟩ := hZ.exists_isRigidOver m
    obtain ⟨f, hf, hfu⟩ : ∃ f, F.IsTransformOver (Z m) f A B ∧ ∀ x ∈ Q, f x = u x := by
      obtain ⟨f, hf⟩ := (hZ.isRigidOver m).exists_isTransformOver (h.isFlatOver hA hA0 hZK)
        (h.isFlatOver hB hB0 hZK)
      obtain h1 | h1 := (hf.mono (hQZ.trans inter_subset_left)).eq_or_eq_neg hQ
        (h.isFlatOver hA hA0 ((hQZ.trans inter_subset_left).trans hZK))
        (hu.mono (hQZ.trans inter_subset_right))
      · exact ⟨f, hf, h1⟩
      · exact ⟨_, hf.neg, fun x hx => by rw [h1 x hx, neg_neg]⟩
    refine ⟨f, hf, fun x hx => ?_⟩
    obtain ⟨P, hP, hxP, hPZ, y, hyP, hyQ⟩ := hP x hx
    obtain h1 | h1 := (hf.mono (hPZ.trans inter_subset_left)).eq_or_eq_neg hP
      (h.isFlatOver hA hA0 ((hPZ.trans inter_subset_left).trans hZK))
      (hv.mono (hPZ.trans inter_subset_right))
    · exact h1 x hxP
    · have h2 := hvu (h.mem_image_of_mem_end ⟨(hPZ hyP).2, (hQZ hyQ).2⟩)
      have h3 := h1 y hyP
      rw [hfu y hyQ, h2, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero,
        or_iff_right two_ne_zero] at h3
      have h4 := (hu y (hQZ hyQ).2).2.1
      rw [h3, norm_zero] at h4
      exact absurd h4 zero_ne_one
  choose f hf hfv using key
  classical
  set g : M → ℍ[ℝ] := fun x => if x ∈ j.target then v x else
    if hx : ∃ m, x ∈ Z m then f hx.choose x else 1 with hg
  have hgv : EqOn g v j.target := fun x hx => if_pos hx
  have hgf (m : μ) : EqOn g (f m) (Z m) := fun x hx => by
    by_cases hxj : x ∈ j.target
    · exact (hgv hxj).trans (hfv m x ⟨hx, hxj⟩).symm
    · have h1 : ∃ m, x ∈ Z m := ⟨m, hx⟩
      have h2 : h1.choose = m := by
        by_contra h2
        exact (hZ.pairwise_disjoint h2).le_bot ⟨h1.choose_spec, hx⟩
      rw [hg]
      simp only [hxj, if_false, h1, dif_pos, h2]
  have hgA (x : M) : F.IsSmoothAt g x ∧ ‖g x‖ = 1 ∧ F.gaugeTransform g A x = B x := by
    by_cases hx : x ∈ j.target
    · exact hv.congr (fun y hy => hgv.eventuallyEq_of_mem (j.open_target.mem_nhds hy)) x hx
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (hZ.iUnion_eq ▸ fun h1 => hx
        (ht ▸ image_mono (prod_mono_right h.subset) h1) : x ∈ ⋃ m, Z m)
      exact (hf m).congr (fun y hy => (hgf m).eventuallyEq_of_mem
        ((hZ.isRigidOver m).isOpen.mem_nhds hy)) x hm
  exact ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun x => (hgA x).1, fun x => (hgA x).2.1⟩,
    funext fun x => (hgA x).2.2⟩

end HasStaticPart

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
