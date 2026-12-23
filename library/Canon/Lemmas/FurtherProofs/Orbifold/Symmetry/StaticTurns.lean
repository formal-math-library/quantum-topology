/-
Automorphisms which do not depend on the time far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Basic

/-!
# Automorphisms which do not depend on the time far out

On the ends of a four-manifold an automorphism of the bundle which does not depend on the time moves
the reference connection by a bounded one-form.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isTurn`: such automorphisms are turns.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum J} {ε : ℝ} {e : F.EndAt N ε}

/-- Covariant derivatives of sections which do not depend on the time. -/
private theorem deriv_map {f : M → ℍ[ℝ]} {φ : N.Slice → ℍ[ℝ]} {t : ℝ} {y : N.Slice}
    (ht : 0 < ε * t) (hf : F.IsDiffAt f (e.map (t, y)))
    (h : f ∘ e.map =ᶠ[𝓝 (t, y)] fun p => φ p.2) (i : Fin 4) :
    F.deriv i f (e.map (t, y)) =
      (Fin.cons 0 fun j => N.bundle.deriv j φ y : Fin 4 → ℍ[ℝ]) i := by
  have hp : (t, y) ∈ e.map.source := (e.mem_source_map _).2 ht
  have h1 : N.bundle.toMetricBundle.cylinder.IsDiffAt (fun p => φ p.2) (t, y) :=
    ((e.isIdentification.isDiffAt_comp_iff hp).2 hf).congr_of_eventuallyEq h.symm
  rw [← e.isIdentification.deriv_comp hp hf, MetricBundle.deriv_congr_of_eventuallyEq h]
  exact Fin.cases ((MetricBundle.cylinder_deriv_zero h1).trans (deriv_const t (φ y)))
    (MetricBundle.cylinder_deriv_succ h1) i

/-- Where an automorphism does not depend on the time, the reference connection is moved by a
one-form which does not depend on it. -/
private theorem shift_map_eq {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PropertyP.FormSpace}
    (h : F.IsBundleMap F (.refl M) V 1 b) {R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ y, ∃ v, ∀ t, R < ε * t → V (e.map (t, y)) = v) {s t : ℝ} (hs : R < ε * s)
    (ht : R < ε * t) {y : N.Slice} (hy : lift y ∈ (regular : Set (Cover J N.Slice))) :
    b (e.map (s, y)) = b (e.map (t, y)) := by
  choose v hv using hV
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun w => ?_)
  · rw [Quaternion.re_sub, h.re_eq_zero, h.re_eq_zero, sub_zero]
  -- a section which does not depend on the time
  obtain ⟨φ, hφ, h1⟩ := N.bundle.exists_read_eventuallyEq hy (N.frame.cover.mem_source_index _)
    (N.bundle.cover.turn (N.frame.cover.index (lift y)) (lift y) (v y w))
  have h2 : φ y = v y w := by
    have h3 := (N.bundle.cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h3
  have key {r : ℝ} (hr : R < ε * r) : ⁅b (e.map (r, y)) i, w⁆ =
      (v y).symm ((Fin.cons 0 fun j => N.bundle.deriv j φ y : Fin 4 → ℍ[ℝ]) i) -
        (Fin.cons 0 fun j => N.bundle.deriv j (fun z => (v z).symm (φ z)) y : Fin 4 → ℍ[ℝ]) i := by
    have hp : (r, y) ∈ e.map.source := (e.mem_source_map _).2 (hR.trans_lt hr)
    let f : M → ℍ[ℝ] := fun z => φ (e.map.symm z).2
    have h3 : f ∘ e.map =ᶠ[𝓝 (r, y)] fun p => φ p.2 := by
      filter_upwards [e.map.open_source.mem_nhds hp] with q hq
      exact congrArg (fun p => φ p.2) (e.map.left_inv hq)
    have h4 : F.IsSmoothAt f (e.map (r, y)) := (e.isIdentification.isSmoothAt_comp_iff hp).1
      ((hφ.comp_snd.isSmoothAt _).congr_of_eventuallyEq h3)
    have h5 : (fun z => (V z).symm (f z)) ∘ e.map =ᶠ[𝓝 (r, y)] fun p => (v p.2).symm (φ p.2) := by
      filter_upwards [h3, (isOpen_lt continuous_const
        (continuous_const.mul continuous_fst)).mem_nhds hr] with q hq hq'
      exact congrArg₂ (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => U.symm) (hv q.2 q.1 hq') hq
    have h6 : F.IsSmoothAt (fun z => (V z).symm (f z)) (e.map (r, y)) :=
      h.isSmoothAt_comp (x := e.map (r, y)) trivial h4
    have h7 : f (e.map (r, y)) = v y w := h3.self_of_nhds.trans h2
    have h8 : F.deriv i (fun z => (V z).symm (f z)) (e.map (r, y)) =
        (v y).symm (F.deriv i f (e.map (r, y))) - ⁅b (e.map (r, y)) i, w⁆ :=
      (h.deriv_comp (x := e.map (r, y)) i trivial h4.isDiffAt).trans
        (by simp [Matrix.one_apply, h7, hv y r hr])
    rw [← deriv_map (hR.trans_lt hr) h4.isDiffAt h3,
      ← deriv_map (φ := fun z => (v z).symm (φ z)) (hR.trans_lt hr) h6.isDiffAt h5, h8,
      sub_sub_cancel]
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, ← Ring.lie_def, ← Ring.lie_def, key hs,
    key ht, sub_self]

/-- **Automorphisms which do not depend on the time far out** move the reference connection by a
bounded one-form. -/
theorem QuaternionBundle.Ends.isTurn {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PropertyP.FormSpace}
    (h : F.IsBundleMap F (.refl M) V 1 b) {R : ℝ}
    (hV : ∀ k y, ∃ v, ∀ t, R < ε k * t → V ((W.endAt k).map (t, y)) = v) : F.IsTurn F V b := by
  have hb : F.forms.IsSmooth b :=
    MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_shift (mem_univ x)
  obtain ⟨C, hC⟩ := (W.isEndSystem.isCompact_le (max R 0 + 1)).exists_bound_of_continuousOn
    hb.continuous_norm.continuousOn
  refine ⟨h, C, fun x => ?_⟩
  by_cases hx : W.time x ≤ max R 0 + 1
  · exact (norm_norm (b x)).symm.trans_le (hC x hx)
  have h0 : (0 : ℝ) < max R 0 + 1 := by positivity
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (h0.trans (not_le.1 hx))
  obtain ⟨t, y⟩ : ℝ × (N k).Slice := p
  have ht : max R 0 + 1 < ε k * t := (not_le.1 hx).trans_eq (W.isEndSystem.apply_map k _ hp)
  have hk := W.sign_mul_self k
  have hs : ε k * (ε k * (max R 0 + 1)) = max R 0 + 1 := by rw [← mul_assoc, hk, one_mul]
  have h1 {s : ℝ} (hs : 0 < ε k * s) (z : (N k).Slice) : (s, z) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 hs
  have h2 : closure regular ⊆
      {z : Cover J (N k).Slice | ‖b ((W.endAt k).map (t, proj z))‖ ≤ C} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le (hb.continuous_norm.comp
      ((W.endAt k).map.continuousOn.comp_continuous (continuous_const.prodMk continuous_proj)
        fun z => h1 (h0.trans ht) _)) continuous_const)
    show ‖b ((W.endAt k).map (t, proj z))‖ ≤ C
    rw [← shift_map_eq h (le_max_right R 0) (fun y => (hV k y).imp fun v hv s hs =>
      hv s ((le_max_left R 0).trans_lt hs)) (s := ε k * (max R 0 + 1)) (by linarith) (by linarith)
        (lift_mem_regular_iff.2 hz)]
    refine (norm_norm (b _)).symm.trans_le (hC _ ?_)
    exact (W.isEndSystem.apply_map k _ (h1 (hs.symm ▸ h0) _)).trans_le hs.le
  have h3 : ‖b ((W.endAt k).map (t, proj (lift y : Cover J (N k).Slice)))‖ ≤ C :=
    h2 (dense_regular _)
  rwa [proj_lift] at h3

end FurtherProofs.Orbifold
