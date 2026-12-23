/-
Gauge transformations between connections on a part of a four-orbifold which is a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidRing
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Gauge transformations along the line

A part of a four-orbifold is the product of the line and an open part of a three-orbifold.  Let two
connections have no curvature there in the direction of the line.  If a gauge transformation carries
one of them to the other at some times, one does so at all times.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTransformOver.mul`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsTransformOver.inv`: products and inverses.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_timeSlice_eq`: the connections do not depend on
  the time after a gauge transformation.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isTransformOver_line`: **all times**.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

section Transforms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B C : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : X → ℍ[ℝ]} {S : Set X}

/-- Gauge transformations are transforms over each part. -/
theorem isTransformOver_of_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) :
    F.IsTransformOver S u A (F.gaugeTransform u A) := fun x _ => ⟨hu.1.isSmoothAt x, hu.2 x, rfl⟩

/-- The connections only matter over the part. -/
theorem IsTransformOver.congr_connection {A' B' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hu : F.IsTransformOver S u A B) (hA : EqOn A' A S) (hB : EqOn B' B S) :
    F.IsTransformOver S u A' B' := fun x hx =>
  ⟨(hu x hx).1, (hu x hx).2.1, (gaugeTransform_apply_congr u (hA hx)).trans
    ((hu x hx).2.2.trans (hB hx).symm)⟩

/-- The transform only matters near the part. -/
theorem IsTransformOver.congr (hu : F.IsTransformOver S u A B) (h : ∀ x ∈ S, v =ᶠ[𝓝 x] u) :
    F.IsTransformOver S v A B := fun x hx =>
  ⟨(hu x hx).1.congr_of_eventuallyEq (h x hx), (h x hx).self_of_nhds ▸ (hu x hx).2.1,
    (gaugeTransform_congr (h x hx)).trans (hu x hx).2.2⟩

/-- Products of transforms. -/
theorem IsTransformOver.mul (hu : F.IsTransformOver S u A B) (hv : F.IsTransformOver S v B C) :
    F.IsTransformOver S (u * v) A C := fun x hx => by
  obtain ⟨hu, hu1, huB⟩ := hu x hx
  obtain ⟨hv, hv1, hvC⟩ := hv x hx
  refine ⟨isSmoothAt_mul hu hv, by simp [hu1, hv1], ?_⟩
  rw [gaugeTransform_mul_apply hu.isDiffAt hv.isDiffAt (norm_ne_zero_iff.1 (by simp [hu1])),
    gaugeTransform_apply_congr v huB, hvC]

/-- The inverse of a transform. -/
theorem IsTransformOver.inv (hu : F.IsTransformOver S u A B) :
    F.IsTransformOver S u⁻¹ B A := by
  have h1 : F.IsTransformOver S 1 A A := by
    simpa [gaugeTransform_one] using
      isTransformOver_of_mem_gaugeGroup (F := F) (A := A) (S := S) (one_mem _)
  refine (hu.inv_mul h1).congr fun x _ => .of_forall fun y => ?_
  simp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X}

/-- **Transforms are carried along identifications.** -/
theorem isTransformOver_comp_iff [I.Boundaryless] [I'.Boundaryless]
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {S : Set X'} (hS : S ⊆ j.source) :
    F'.IsTransformOver S (u ∘ j) (A ∘ j) (B ∘ j) ↔ F.IsTransformOver (j '' S) u A B := by
  refine (forall₂_congr fun x hx => ?_).trans forall_mem_image.symm
  rw [hj.isSmoothAt_comp_iff (hS hx)]
  refine and_congr_right fun h => and_congr_right' ?_
  rw [gaugeTransform_comp_apply hj (hS hx) h.isDiffAt]
  rfl

end Transforms

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : ℝ × N → FormSpace} {O : Set ℝ} {U : Set N}

/-- **A connection without curvature in the direction of the time** does not depend on the time
after a gauge transformation. -/
theorem exists_timeSlice_eq (hA : F.cylinder.IsConnection A) (hO : IsOpen O)
    (hO' : IsPreconnected O) (hA0 : ∀ t ∈ O, ∀ y ∈ U, ∀ i : Fin 3,
      F.cylinder.curvature A 0 i.succ (t, y) = 0) :
    ∃ w ∈ F.cylinder.gaugeGroup, (∀ p, F.cylinder.gaugeTransform w A p 0 = 0) ∧
      ∀ s ∈ O, ∀ t ∈ O, ∀ y ∈ U, timeSlice (F.cylinder.gaugeTransform w A) s y =
        timeSlice (F.cylinder.gaugeTransform w A) t y := by
  obtain ⟨w, hw, -, hw0⟩ := F.exists_temporalGauge hA
  refine ⟨w, hw, hw0, fun s hs t ht y hy => ?_⟩
  have hD := hA.gaugeTransform hw
  set D := F.cylinder.gaugeTransform w A with hDdef
  have hDp := hD.isConnectionPath_timeSlice
  have hD1 : pathForm (timeSlice D) = D :=
    funext fun p => PiLp.ext (Fin.cases (hw0 p).symm fun _ => rfl)
  have hD0 (t : ℝ) (ht : t ∈ O) : HasDerivAt (fun s => timeSlice D s y) 0 t := by
    have h3 := MetricBundle.hasDerivAt_cylinder (p := (t, y)) (hDp.isSmooth.isDiffAt (t, y))
    refine h3.congr_deriv (h3.deriv.symm.trans (PiLp.ext fun i => ?_))
    refine (hDp.curvature_pathForm_zero (t, y) i).symm.trans ?_
    rw [hD1, hDdef, curvature_gaugeTransform (hA.1.isDiffAt _) (hw.1.isSmoothAt _)
      (ne_zero_of_mem_gaugeGroup hw _), hA0 t ht y hy, mul_zero, zero_mul]
    rfl
  exact hO.is_const_of_deriv_eq_zero hO'
    (fun t ht => (hD0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hD0 t ht).deriv) hs ht

omit [I.Boundaryless] in
/-- Transforms between connections without component in the direction of the time do not depend on
the time. -/
private theorem IsTransformOver.eq_of_apply_zero {z : ℝ × N → ℍ[ℝ]}
    (hz : F.cylinder.IsTransformOver (O ×ˢ U) z A B) (hO : IsOpen O) (hO' : IsPreconnected O)
    (hA : ∀ p, A p 0 = 0) (hB : ∀ p, B p 0 = 0) {s t : ℝ} (hs : s ∈ O) (ht : t ∈ O) {y : N}
    (hy : y ∈ U) : z (s, y) = z (t, y) := by
  have h1 (t : ℝ) (ht : t ∈ O) : HasDerivAt (fun t => z (t, y)) 0 t := by
    obtain ⟨h3, h4, h5⟩ := hz (t, y) ⟨ht, hy⟩
    have h6 := congrArg (fun v : FormSpace => v 0) h5
    beta_reduce at h6
    rw [gaugeTransform_apply, hA, hB, mul_zero, zero_mul, zero_add, mul_eq_zero, inv_eq_zero,
      or_iff_right (norm_ne_zero_iff.1 (by simp [h4]))] at h6
    exact (MetricBundle.hasDerivAt_cylinder h3.isDiffAt).congr_deriv h6
  exact hO.is_const_of_deriv_eq_zero hO'
    (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h1 t ht).deriv)
      hs ht

/-- Transforms over a line are given by their value at one time. -/
private theorem IsTransformOver.eq_of_line {u v : ℝ × N → ℍ[ℝ]} {y : N}
    (hu : F.cylinder.IsTransformOver (univ ×ˢ {y}) u A B)
    (hv : F.cylinder.IsTransformOver (univ ×ˢ {y}) v A B) (hA : F.cylinder.IsConnection A)
    {t₀ : ℝ} (h : u (t₀, y) = v (t₀, y)) (t : ℝ) : u (t, y) = v (t, y) := by
  obtain ⟨w, hw, -, hw0⟩ := F.exists_temporalGauge hA
  have h1 := isTransformOver_of_mem_gaugeGroup (A := A) (S := univ ×ˢ {y}) hw
  have h2 := ((h1.inv.mul (hu.mul hv.inv)).mul h1).eq_of_apply_zero isOpen_univ isPreconnected_univ
    hw0 hw0 (mem_univ t) (mem_univ t₀) rfl
  have h3 (s : ℝ) : w (s, y) ≠ 0 := ne_zero_of_mem_gaugeGroup hw _
  have h4 (s : ℝ) : v (s, y) ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv (s, y) ⟨mem_univ s, rfl⟩).2.1])
  simp only [Pi.mul_apply, Pi.inv_apply, h, mul_inv_cancel₀ (h4 t₀), mul_one,
    inv_mul_cancel₀ (h3 t₀)] at h2
  rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ (h3 t), mul_one, mul_eq_right₀ (h3 t),
    mul_inv_eq_one₀ (h4 t)] at h2
  exact h2

/-- Transforms extend along the line. -/
private theorem IsTransformOver.exists_line {u : ℝ × N → ℍ[ℝ]}
    (hu : F.cylinder.IsTransformOver (O ×ˢ U) u A B) (hO : IsOpen O) (hO' : IsPreconnected O)
    (hO₀ : O.Nonempty) (hA : F.cylinder.IsConnection A) (hB : F.cylinder.IsConnection B)
    (hA0 : ∀ t, ∀ y ∈ U, ∀ i : Fin 3, F.cylinder.curvature A 0 i.succ (t, y) = 0)
    (hB0 : ∀ t, ∀ y ∈ U, ∀ i : Fin 3, F.cylinder.curvature B 0 i.succ (t, y) = 0) :
    ∃ v, F.cylinder.IsTransformOver (univ ×ˢ U) v A B ∧ EqOn v u (O ×ˢ U) := by
  obtain ⟨w, hw, hw0, ha⟩ := exists_timeSlice_eq hA isOpen_univ isPreconnected_univ fun t _ => hA0 t
  obtain ⟨w', hw', hw0', hb⟩ :=
    exists_timeSlice_eq hB isOpen_univ isPreconnected_univ fun t _ => hB0 t
  obtain ⟨t₀, ht₀⟩ := hO₀
  have h1 (S : Set (ℝ × N)) := isTransformOver_of_mem_gaugeGroup (A := A) (S := S) hw
  have h2 (S : Set (ℝ × N)) := isTransformOver_of_mem_gaugeGroup (A := B) (S := S) hw'
  have hz := ((h1 (O ×ˢ U)).inv.mul hu).mul (h2 _)
  have hz1 (t : ℝ) (ht : t ∈ O) (y : N) (hy : y ∈ U) :=
    hz.eq_of_apply_zero hO hO' hw0 hw0' ht ht₀ hy
  set z := w⁻¹ * u * w' with hzdef
  have hz2 : F.cylinder.IsTransformOver (univ ×ˢ U) (fun p => z (t₀, p.2))
      (F.cylinder.gaugeTransform w A) (F.cylinder.gaugeTransform w' B) := by
    rintro ⟨t, y⟩ ⟨-, hy⟩
    obtain ⟨h3, h4, h5⟩ := hz (t₀, y) ⟨ht₀, hy⟩
    have h6 : F.cylinder.IsSmoothAt (fun p : ℝ × N => z (t₀, p.2)) (t, y) :=
      MetricBundle.IsSmoothAt.comp_snd (p := (t, y)) h3.slice
    refine ⟨h6, h4, PiLp.ext (Fin.cases ?_ fun i => ?_)⟩
    · have h7 : F.cylinder.deriv 0 (fun p : ℝ × N => z (t₀, p.2)) (t, y) = 0 :=
        (MetricBundle.cylinder_deriv_zero h6.isDiffAt).trans (deriv_const t (z (t₀, y)))
      rw [gaugeTransform_apply, hw0, hw0', h7]
      simp
    · have h7 := congrArg (fun v : FormSpace => v i.succ) h5
      have h8 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
        (ha t (mem_univ t) t₀ (mem_univ t₀) y hy)
      have h9 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
        (hb t (mem_univ t) t₀ (mem_univ t₀) y hy)
      refine Eq.trans ?_ (h7.trans h9.symm)
      have h10 := MetricBundle.cylinder_deriv_succ h6.isDiffAt i
      have h11 := MetricBundle.cylinder_deriv_succ h3.isDiffAt i
      exact (congrArg₂ (fun a b => (z (t₀, y))⁻¹ * a * z (t₀, y) + (z (t₀, y))⁻¹ * b) h8
        h10).trans (congrArg (fun b => _ + _ * b) h11.symm)
  refine ⟨_, ((h1 _).mul hz2).mul (h2 _).inv, fun p hp => ?_⟩
  have h3 := hz1 p.1 hp.1 p.2 hp.2
  have h4 := ne_zero_of_mem_gaugeGroup hw p
  have h5 := ne_zero_of_mem_gaugeGroup hw' p
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [← h3]
  simp [hzdef, mul_assoc, h4, h5]

/-- **Transforms extend along the line** on a part of an orbifold which is a cylinder, where two
connections have no curvature in the direction of the line. -/
theorem exists_isTransformOver_line [T2Space N] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I' M] {T' : MetricFrame I' M 4} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph (ℝ × N) M}
    (hj : F.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle j) (hU : IsOpen U)
    (hUj : univ ×ˢ U ⊆ j.source) (hO : IsOpen O) (hO' : IsPreconnected O) (hO₀ : O.Nonempty)
    {A B : M → FormSpace} (hA : F'.IsConnection A) (hB : F'.IsConnection B)
    (hA0 : ∀ x ∈ j '' (univ ×ˢ U), ∀ i : Fin 3, F'.curvature A 0 i.succ x = 0)
    (hB0 : ∀ x ∈ j '' (univ ×ˢ U), ∀ i : Fin 3, F'.curvature B 0 i.succ x = 0) {u : M → ℍ[ℝ]}
    (hu : F'.IsTransformOver (j '' (O ×ˢ U)) u A B) :
    ∃ v, F'.IsTransformOver (j '' (univ ×ˢ U)) v A B ∧ EqOn v u (j '' (O ×ˢ U)) := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I N
  have hOU : O ×ˢ U ⊆ j.source := (prod_mono_left (subset_univ O)).trans hUj
  -- near each point of the slice
  have key (y : U) : ∃ W, IsOpen W ∧ y.1 ∈ W ∧ W ⊆ U ∧ ∃ D D', F.cylinder.IsConnection D ∧
      EqOn D (A ∘ j) (univ ×ˢ W) ∧ EqOn D' (B ∘ j) (univ ×ˢ W) ∧ ∃ v,
        F.cylinder.IsTransformOver (univ ×ˢ W) v D D' ∧ EqOn v (u ∘ j) (O ×ˢ W) := by
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds y.2)
    have hKj : univ ×ˢ K ⊆ j.source := (prod_mono_right hKU).trans hUj
    have h1 : (univ ×ˢ interior K : Set (ℝ × N)) ⊆ univ ×ˢ K := prod_mono_right interior_subset
    have h0 {A : M → FormSpace} (hA : F'.IsConnection A)
        (hA0 : ∀ x ∈ j '' (univ ×ˢ U), ∀ i : Fin 3, F'.curvature A 0 i.succ x = 0) :
        ∃ D, F.cylinder.IsConnection D ∧ EqOn D (A ∘ j) (univ ×ˢ K) ∧
          ∀ t, ∀ y ∈ interior K, ∀ i : Fin 3, F.cylinder.curvature D 0 i.succ (t, y) = 0 := by
      obtain ⟨D, hD, hDA⟩ := exists_isConnection_comp (F' := F.cylinder) hj hA
        (isClosed_univ.prod hKc) hKj
      refine ⟨D, hD, fun p hp => (hDA p hp).self_of_nhds, fun t y hy i => ?_⟩
      have hp : (t, y) ∈ univ ×ˢ K := ⟨mem_univ t, interior_subset hy⟩
      rw [curvature_congr (hDA _ hp)]
      exact (curvature_comp (F' := F.cylinder) hj (hKj hp) (hA.1.isDiffAt _) 0 i.succ).trans
        (hA0 _ ⟨_, prod_mono_right hKU hp, rfl⟩ i)
    obtain ⟨D, hD, hDA, hD0⟩ := h0 hA hA0
    obtain ⟨D', hD', hDB, hD0'⟩ := h0 hB hB0
    have h2 : F.cylinder.IsTransformOver (O ×ˢ interior K) (u ∘ j) D D' :=
      (((isTransformOver_comp_iff hj hOU).2 hu).mono
        (prod_mono_right (interior_subset.trans hKU))).congr_connection
          (hDA.mono (prod_mono (subset_univ O) interior_subset))
          (hDB.mono (prod_mono (subset_univ O) interior_subset))
    exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hK, interior_subset.trans hKU,
      D, D', hD, hDA.mono h1, hDB.mono h1, h2.exists_line hO hO' hO₀ hD hD' hD0 hD0'⟩
  choose W hW hyW hWU D D' hD hDA hDB v hv hvu using key
  obtain ⟨t₀, ht₀⟩ := hO₀
  classical
  set f : ℝ × N → ℍ[ℝ] := fun p => if h : p.2 ∈ U then v ⟨p.2, h⟩ p else 1 with hf
  have h1 (y : U) : EqOn f (v y) (univ ×ˢ W y) := by
    rintro ⟨t, z⟩ ⟨-, hz⟩
    have hzU := hWU y hz
    have h2 : (univ ×ˢ {z} : Set (ℝ × N)) ⊆ univ ×ˢ W y :=
      prod_mono_right (singleton_subset_iff.2 hz)
    have h3 : (univ ×ˢ {z} : Set (ℝ × N)) ⊆ univ ×ˢ W ⟨z, hzU⟩ :=
      prod_mono_right (singleton_subset_iff.2 (hyW ⟨z, hzU⟩))
    refine (dif_pos hzU).trans (IsTransformOver.eq_of_line (((hv ⟨z, hzU⟩).mono h3).congr_connection
      (((hDA y).mono h2).trans ((hDA ⟨z, hzU⟩).mono h3).symm)
      (((hDB y).mono h2).trans ((hDB ⟨z, hzU⟩).mono h3).symm)) ((hv y).mono h2) (hD y) (t₀ := t₀)
        ?_ t)
    have h4 : v ⟨z, hzU⟩ (t₀, z) = (u ∘ j) (t₀, z) := hvu ⟨z, hzU⟩ ⟨ht₀, hyW ⟨z, hzU⟩⟩
    have h5 : v y (t₀, z) = (u ∘ j) (t₀, z) := hvu y ⟨ht₀, hz⟩
    exact h4.trans h5.symm
  refine ⟨f ∘ j.symm, (isTransformOver_comp_iff (F' := F.cylinder) hj hUj).1 fun p hp => ?_, ?_⟩
  · have h2 : univ ×ˢ W ⟨p.2, hp.2⟩ ∈ 𝓝 p :=
      (isOpen_univ.prod (hW _)).mem_nhds ⟨mem_univ _, hyW ⟨p.2, hp.2⟩⟩
    refine ((hv ⟨p.2, hp.2⟩).congr_connection (hDA _).symm (hDB _).symm).congr (fun q hq => ?_) p
      (mem_of_mem_nhds h2)
    filter_upwards [(isOpen_univ.prod (hW _)).mem_nhds hq, j.open_source.mem_nhds
      (hUj (prod_mono_right (hWU _) hq))] with r hr hrj
    exact (congrArg f (j.left_inv hrj)).trans (h1 _ hr)
  · rintro _ ⟨p, hp, rfl⟩
    refine (congrArg f (j.left_inv (hOU hp))).trans ((h1 ⟨p.2, hp.2⟩ ⟨mem_univ _, hyW _⟩).trans ?_)
    exact hvu ⟨p.2, hp.2⟩ ⟨hp.1, hyW _⟩

end Line

end FurtherProofs.Orbifold.QuaternionBundle
