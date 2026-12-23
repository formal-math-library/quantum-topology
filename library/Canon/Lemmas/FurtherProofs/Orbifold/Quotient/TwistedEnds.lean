/-
Twisted sections without zeros over an orbifold with ends.
-/
import Canon.InstantonFloer.ArcLink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DefectMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TemporalGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.TwistedSections

/-!
# Twisted sections over an orbifold with ends

Let the orbifold with ends be the quotient of the manifold over it by one involution.  On an end a
twisted section of a slice is carried along the line, since the gauge transformation has a square
root along the line.  So there are twisted sections without zeros far out, and they extend.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.exists_isTwisted`: twisted sections
  without zeros.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs

/-- **The square root of a gauge transformation** of a cylinder along the line.  If the gauge
transformation has inverse values at two points, then the square root carries its values there at
the time zero to those at other times. -/
private theorem InstantonKnot.QuaternionBundle.exists_mul_eq_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] {n : ℕ} {T : MetricFrame I N n}
    (F : QuaternionBundle T) {v : ℝ × N → ℍ[ℝ]} (hv : v ∈ F.cylinder.gaugeGroup) :
    ∃ w ∈ F.cylinder.gaugeGroup, ∀ p q, (∀ t, v (t, p) * v (t, q) = 1) →
      ∀ t, v (t, p) * w (t, p) = w (t, q) * v (0, p) := by
  obtain ⟨w, hw, hw1, hwA⟩ := F.exists_temporalGauge
    ((isConnection_zero.gaugeTransform hv).const_smul 2⁻¹)
  refine ⟨w, hw, fun p q hpq t => ?_⟩
  have hv0 := ne_zero_of_mem_gaugeGroup hv
  have hw0 := ne_zero_of_mem_gaugeGroup hw
  set v' := F.cylinder.deriv 0 v
  have hvd (y t) : HasDerivAt (fun t => v (t, y)) (v' (t, y)) t :=
    MetricBundle.hasDerivAt_cylinder (p := (t, y)) (hv.1.isDiffAt _)
  have hwd (y t) : HasDerivAt (fun t => w (t, y))
      (-((2⁻¹ : ℝ) • ((v (t, y))⁻¹ * v' (t, y)) * w (t, y))) t := by
    refine (MetricBundle.hasDerivAt_cylinder (p := (t, y)) (hw.1.isDiffAt _)).congr_deriv ?_
    have h1 : F.cylinder.gaugeTransform v 0 (t, y) 0 = (v (t, y))⁻¹ * v' (t, y) := by
      rw [gaugeTransform_apply, Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add]
    have h2 := hwA (t, y)
    rw [gaugeTransform_apply, mul_assoc, ← mul_add, mul_eq_zero_iff_left (inv_ne_zero (hw0 _)),
      add_comm, Pi.smul_apply, PiLp.smul_apply, h1] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h1 (t : ℝ) : HasDerivAt (fun t => (w (t, q))⁻¹ * (v (t, p) * w (t, p))) 0 t := by
    refine (((hasFDerivAt_inv' (𝕜 := ℝ) (hw0 (t, q))).comp_hasDerivAt t (hwd q t)).mul
      ((hvd p t).mul (hwd p t))).congr_deriv ?_
    have h2 : v' (t, p) * v (t, q) + v (t, p) * v' (t, q) = 0 := ((hvd p t).mul (hvd q t)).unique
      ((hasDerivAt_const t 1).congr_of_eventuallyEq (.of_forall hpq))
    have h3 := eq_inv_of_mul_eq_one_left (hpq t)
    have h4 (x : ℍ[ℝ]) : v (t, p) * (v' (t, q) * (v (t, p) * x)) = -(v' (t, p) * x) := by
      rw [← mul_assoc, eq_neg_of_add_eq_zero_right h2, neg_mul, mul_assoc, ← mul_assoc (v (t, q)),
        h3, mul_inv_cancel₀ (hv0 _), one_mul]
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← h3, neg_mul, mul_neg, neg_neg,
      smul_mul_assoc, mul_smul_comm, mul_assoc, Pi.mul_apply, mul_inv_cancel_left₀ (hw0 _),
      mul_inv_cancel_left₀ (hv0 _), h4, smul_neg, mul_add]
    module
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [hw1, inv_one, one_mul, mul_one] at h2
  exact (inv_mul_eq_iff_eq_mul₀ (hw0 _)).1 h2

namespace Orbifold.QuaternionBundle

open InstantonKnot.MetricBundle (isSmooth_iff isSmooth_slice_of_isSmoothAt)
open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {s : Finset (Move I M)}
  {m : Move I M}

section Involution

variable [I.Boundaryless] [J.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N]
  {T' : MetricFrame J N 3} {F' : QuaternionBundle T'} {i : OpenPartialHomeomorph (ℝ × N) M}
  {j : OpenPartialHomeomorph (ℝ × Cover J N) (Cover I M)}
  (hj : ∀ p ∈ j.source, (p.1, proj p.2) ∈ i.source ∧ proj (j p) = i (p.1, proj p.2))
  {s' : Finset (Move J N)} {m' : Move J N} {t : ℝ} (ht : ∀ y, (t, y) ∈ j.source)
include hj ht

omit [I.Boundaryless] [J.Boundaryless] in
/-- The regular points of an end. -/
private theorem mem_regular_iff {y : Cover J N}
    (hi : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle i) :
    j (t, y) ∈ (regular : Set (Cover I M)) ↔ y ∈ regular := by
  obtain ⟨h1, h2⟩ := hj _ (ht y)
  obtain ⟨e, he⟩ := hi _ h1
  rw [← lift_mem_regular_iff, h2, ← he.apply_lift, he.mem_regular_iff he.lift_mem_source,
    ← lift_mem_regular_iff (y := y)]
  exact ⟨And.right, And.intro (mem_univ _)⟩

variable (hs : IsInvolution s m) (hs' : IsInvolution s' m')
include hs hs'

omit [I.Boundaryless] [J.Boundaryless] in
/-- **The involution on an end** is that of the slice. -/
private theorem move_eq {y : Cover J N} (hy : y ∈ regular) :
    move m (j (t, y)) = j (t, move m' y) := by
  refine ((hs.eq_or_eq_move ?_).resolve_left fun h => ?_).symm
  · rw [(hj _ (ht _)).2, (hj _ (ht _)).2, hs'.proj_move]
  · exact hs'.move_ne hy (congrArg Prod.snd (j.injOn (ht _) (ht _) h))

/-- The involution of a slice moves the fibres if the given one does so. -/
private theorem isMoving (hi : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle i)
    (hj' : F'.onCover.cylinder.IsIdentification F.onCover.toMetricBundle j) (hF : F.IsMoving m) :
    F'.IsMoving m' := fun y => by
  have h1 {c : Cover I M → ℍ[ℝ]} (hc : F.onCover.IsSmooth c) :
      F'.onCover.IsSmooth fun y => c (j (t, y)) :=
    isSmooth_slice_of_isSmoothAt fun y => (hj'.isSmoothAt_comp_iff (ht y)).2 (hc.isSmoothAt _)
  obtain ⟨c, hc, hcy⟩ := hF (j (t, y))
  refine ⟨_, h1 hc, fun h2 => hcy ?_⟩
  have h3 := h1 (isSmooth_iff.2 fun y =>
    F.isSmoothAt_along (hc.isSmoothAt _) (hs.source_eq ▸ mem_univ y))
  have h4 := isSmooth_iff.2 fun y =>
    F'.isSmoothAt_along ((h1 hc).isSmoothAt _) (hs'.source_eq ▸ mem_univ y)
  have h5 := eq_of_eventually_regular (u := y) ((h4.sub h3).isSmoothAt y).continuousAt_norm
    (continuousAt_const (y := 0)) (.of_forall fun z hz => by
      rw [norm_eq_zero, F'.along_eq ⟨hs'.source_eq ▸ mem_univ z, .inl hz⟩, F.along_eq
        ⟨hs.source_eq ▸ mem_univ _, .inl ((mem_regular_iff hj ht hi).2 hz)⟩,
        move_eq hj ht hs hs' hz, sub_self])
  rw [norm_eq_zero, h2, sub_eq_zero] at h5
  exact h5.symm

end Involution

variable [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless] [T2Space M]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} [∀ k, CompactSpace (Cover J (N k).Slice)]
  {ε : κ → ℝ} {W : F.Ends N ε} {W' : F.onCover.Ends (fun k => (N k).onCover) ε}

/-- **Twisted sections without zeros** over an orbifold with ends. -/
theorem Ends.IsBelow.exists_isTwisted (h : W.IsBelow W') (hs : IsInvolution s m)
    (hF : F.IsMoving m) {s' : ∀ k, Finset (Move J (N k).Slice)} {m' : ∀ k, Move J (N k).Slice}
    (hs' : ∀ k, IsInvolution (s' k) (m' k))
    (hS : ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 0 < W.time y) ∧
      ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M)
    {u : Cover I M → ℍ[ℝ]} (hu : u ∈ F.onCover.gaugeGroup)
    (hu' : ∀ y ∈ regular, u y * u (move m y) = 1) :
    ∃ G, F.IsTwisted m u univ G ∧ ∀ y, ‖G y‖ = 1 := by
  have hsq (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  let j (k : κ) : OpenPartialHomeomorph (ℝ × Cover J (N k).Slice) (Cover I M) := (W'.endAt k).map
  have hj (k : κ) : (N k).bundle.onCover.cylinder.IsIdentification F.onCover.toMetricBundle (j k) :=
    (W'.endAt k).isIdentification
  have hjs (k : κ) {t : ℝ} (ht : 0 < ε k * t) (y : Cover J (N k).Slice) : (t, y) ∈ (j k).source :=
    ((W'.endAt k).mem_source_map (t, y)).2 ht
  have hij (k : κ) (p) (hp : p ∈ (j k).source) : (p.1, proj p.2) ∈ (W.endAt k).map.source ∧
      proj (j k p) = (W.endAt k).map (p.1, proj p.2) :=
    have hp' := ((W'.endAt k).mem_source_map p).1 hp
    ⟨((W.endAt k).mem_source_map _).2 hp', h.proj_map k hp'⟩
  -- the gauge transformation on the ends
  let θ (t : ℝ) : ℝ := 1 + (t - 1) * Real.smoothTransition (t - 1)
  have hθ : ContDiff ℝ ∞ θ := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => t - 1 := contDiff_id.sub contDiff_const
    exact contDiff_const.add (h1.mul (Real.smoothTransition.contDiff.comp h1))
  have hθ0 (k : κ) (t : ℝ) : 0 < ε k * (ε k * θ t) := by
    refine (hsq k (θ t)).symm ▸ add_pos_of_pos_of_nonneg one_pos ?_
    rcases le_total (t - 1) 0 with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero]
    · exact mul_nonneg ht (Real.smoothTransition.nonneg _)
  have hθ2 {t : ℝ} (ht : 2 < t) : θ t = t := by
    show 1 + (t - 1) * _ = t
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]
  let v (k : κ) (p : ℝ × Cover J (N k).Slice) : ℍ[ℝ] := u (j k (ε k * θ p.1, p.2))
  have hv (k : κ) : v k ∈ (N k).bundle.onCover.cylinder.gaugeGroup :=
    ⟨isSmooth_iff.2 fun p => InstantonKnot.MetricBundle.IsSmoothAt.comp_time
      (F := (N k).bundle.cover) (f := u ∘ j k) (ρ := fun t => ε k * θ t)
        (((hj k).isSmoothAt_comp_iff (hjs k (hθ0 k _) _)).2 (hu.1.isSmoothAt _))
          (contDiff_const.mul hθ), fun p => hu.2 _⟩
  have hvm {k : κ} {y : Cover J (N k).Slice} (hy : y ∈ regular) (t : ℝ) :
      v k (t, y) * v k (t, move (m' k) y) = 1 := by
    have h1 := hjs k (hθ0 k t)
    have h2 := hu' _ ((mem_regular_iff (hij k) h1 (W.endAt k).isIdentification).2 hy)
    rwa [move_eq (hij k) h1 hs (hs' k) hy] at h2
  choose w hw hwv using fun k => (N k).bundle.onCover.exists_mul_eq_mul
    (InstantonKnot.QuaternionBundle.inv_mem_gaugeGroup (hv k))
  -- twisted sections of the slices, carried along the lines
  choose G hG hG1 using fun k => QuaternionBundle.exists_isTwisted (hs' k)
    (isMoving (hij k) (hjs k (one_pos.trans_eq (W.sign_mul_self k).symm)) hs (hs' k)
      (W.endAt k).isIdentification (hj k) hF) (u := fun y => v k (0, y))
    ⟨isSmooth_slice_of_isSmoothAt fun y => (hv k).1.isSmoothAt _, fun y => (hv k).2 _⟩
    fun y hy => hvm hy 0
  obtain ⟨G₀, hG₀⟩ := W'.isEndSystem.exists_map_eq_apply fun k p => w k (ε k * p.1, p.2) * G k p.2
  have hfar {y : Cover I M} (hy : 2 < W.time (proj y)) :
      ∃ k t z, 2 < ε k * t ∧ j k (t, z) = y := by
    rw [h.time_proj] at hy
    obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (two_pos.trans hy)
    exact ⟨k, p.1, p.2, hy.trans_eq (W'.isEndSystem.apply_map k p hp), rfl⟩
  have hG₀' {k : κ} {t : ℝ} (ht : 2 < ε k * t) (y : Cover J (N k).Slice) :
      G₀ (j k (t, y)) = w k (ε k * t, y) * G k y := hG₀ k (t, y) (hjs k (two_pos.trans ht) y)
  refine (W.exists_isTwisted hs hF hS hu hu' (R := 2) (G₀ := G₀)
    ⟨fun {y} hy => ?_, fun {y} hy hyr => ?_⟩ fun y hy => ?_).imp fun _ h => ⟨h.1, h.2.1⟩
  · obtain ⟨k, t, y, ht, rfl⟩ := hfar hy
    have hp := hjs k (two_pos.trans ht) y
    refine ((hj k).isSmoothAt_comp_iff hp).1 ((InstantonKnot.QuaternionBundle.isSmoothAt_mul
      (InstantonKnot.MetricBundle.IsSmoothAt.comp_time (F := (N k).bundle.cover)
        (ρ := fun t => ε k * t) ((hw k).1.isSmoothAt _) (contDiff_const.mul contDiff_id))
      (InstantonKnot.QuaternionBundle.isSmoothAt_comp_snd
        ((hG k).isSmoothAt (mem_univ _)))).congr_of_eventuallyEq ?_)
    filter_upwards [(j k).open_source.mem_nhds hp] with q hq using hG₀ k q hq
  · obtain ⟨k, t, y, ht, rfl⟩ := hfar hy
    have hp := hjs k (two_pos.trans ht)
    have h1 := (mem_regular_iff (hij k) hp (W.endAt k).isIdentification).1 hyr
    have h2 (t : ℝ) : v k (t, y) = (v k (t, move (m' k) y))⁻¹ :=
      eq_inv_of_mul_eq_one_left (hvm h1 t)
    have h3 : v k (ε k * t, y) = u (j k (t, y)) := by
      show u (j k (ε k * θ (ε k * t), y)) = _
      rw [hθ2 ht, hsq]
    have h4 := hwv k (move (m' k) y) y (fun t => by rw [← mul_inv_rev, hvm h1, inv_one]) (ε k * t)
    rw [← h2, ← h2, h3] at h4
    rw [move_eq (hij k) hp hs (hs' k) h1, hG₀' ht, hG₀' ht, (hG k).eq_mul (mem_univ _) h1,
      ← mul_assoc, ← h4, mul_assoc]
  · obtain ⟨k, t, y, ht, rfl⟩ := hfar hy
    rw [hG₀' ht, norm_mul, (hw k).2, hG1, one_mul]

end Orbifold.QuaternionBundle

end FurtherProofs
