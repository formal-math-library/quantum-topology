/-
Self-dual two-forms which do not depend on the time of the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughTwoForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms

/-!
# Self-dual two-forms which are given at the ends

Far out on the ends of a four-orbifold let a self-dual two-form not depend on the time.  If it has a
bounded derivative near each point, then it has one on the whole orbifold.  So a smooth two-form of
length one which is given at the ends has complex structures of the forms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isRoughTwoForm`: bounded derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isAtEnds`: **smooth two-forms** which are
  given at the ends.
-/

open scoped Manifold NNReal Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (fieldForm translate)
open OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {w : M → PiLp 2 fun _ : Fin 3 => ℝ}

/-- If a two-form does not depend on the time far out on an end, then neither does its
derivative. -/
private theorem gradient_map_eq {N : SliceDatum J} {ε R : ℝ} (e : F.EndAt N ε) (hR : 0 ≤ R)
    (hw : ∀ y s t, R < ε * s → R < ε * t → w (e.map (s, y)) = w (e.map (t, y))) {y : N.Slice}
    {s t : ℝ} (hs : R < ε * s) (ht : R < ε * t) (hd : (MetricBundle.trivial T ℝ).values.IsDiffAt
      (fun x => fieldForm (w x)) (e.map (t, y))) :
    (MetricBundle.trivial T ℝ).values.gradient (fun x => fieldForm (w x)) (e.map (s, y)) =
      (MetricBundle.trivial T ℝ).values.gradient (fun x => fieldForm (w x)) (e.map (t, y)) := by
  have h1 := e.isIdentification.toIsIdentification.trivial (V := ℝ)
  have h2 := (h1.symm.trans (((N.frame.isIdentification_translate (t - s)).trivial (V := ℝ)).trans
    h1)).values
  have hs' : (s, y) ∈ e.map.source := (e.mem_source_map _).2 (hR.trans_lt hs)
  have h3 : translate N.Slice (t - s) (e.map.symm (e.map (s, y))) = (t, y) := by
    rw [e.map.left_inv hs']
    exact Prod.ext (add_sub_cancel _ _) rfl
  have h4 : e.map (s, y) ∈
      (e.map.symm.trans ((translate N.Slice (t - s)).trans e.map)).source :=
    ⟨e.map.map_source hs', trivial, (congrArg (· ∈ e.map.source) h3).mpr
      ((e.mem_source_map _).2 (hR.trans_lt ht))⟩
  have h5 := h2.gradient_comp h4 (f := fun x => fieldForm (w x)) (by rwa [← h3] at hd)
  refine (PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq ?_ i).trans
    (h5.trans (congrArg (fun z => (MetricBundle.trivial T ℝ).values.gradient
      (fun x => fieldForm (w x)) (e.map z)) h3))
  have h6 := (e.map.symm.continuousAt (e.map.map_source hs')).fst
  have h7 : (e.map.symm (e.map (s, y))).1 = s := congrArg Prod.fst (e.map.left_inv hs')
  filter_upwards [e.map.open_target.mem_nhds (e.map.map_source hs'),
    (h6.const_mul ε).eventually (lt_mem_nhds (a := R) (by simpa only [h7])),
    ((h6.add_const (t - s)).const_mul ε).eventually
      (lt_mem_nhds (a := R) (by simpa only [h7, add_sub_cancel]))] with z hz h8 h9
  exact congrArg fieldForm ((congrArg w (e.map.right_inv hz).symm).trans (hw _ _ _ h8 h9))

namespace Ends

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- Two-forms which do not depend on the time far out on the ends have a bounded derivative if they
have one near each point. -/
theorem exists_isRoughTwoForm {S : Set M} {R : ℝ}
    (hw : ∀ k y s t, R < ε k * s → R < ε k * t →
      w ((W.endAt k).map (s, y)) = w ((W.endAt k).map (t, y)))
    (hS : ∀ k y s t, R < ε k * s → R < ε k * t → (W.endAt k).map (s, y) ∈ S →
      (W.endAt k).map (t, y) ∈ S)
    (h : ∀ x, ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 x, z ∉ S →
      (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun z => fieldForm (w z)) z ∧
        ‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm (w z)) z‖ ≤ C) :
    ∃ C, T.IsRoughTwoForm S C w := by
  wlog hR : 0 ≤ R generalizing R
  · exact this (R := 0) (fun k y s t hs ht => hw k y s t ((not_le.1 hR).trans hs)
      ((not_le.1 hR).trans ht)) (fun k y s t hs ht => hS k y s t ((not_le.1 hR).trans hs)
        ((not_le.1 hR).trans ht)) le_rfl
  have hs {x} (hx : x ∉ S) :
      (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun z => fieldForm (w z)) x :=
    ((h x).choose_spec.self_of_nhds hx).1
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ x ∈ {x | W.time x ≤ R + 1}, x ∉ S →
      ‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm (w z)) x‖ ≤ C := by
    refine (W.isEndSystem.isCompact_le (R + 1)).induction_on ⟨0, fun x hx => hx.elim⟩
      (fun K K' hK ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hK hx)⟩)
      (fun K K' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx hxS => ?_⟩) fun x _ => ?_
    · exact hx.elim (fun hx => (hC x hx hxS).trans (le_max_left _ _))
        fun hx => (hC' x hx hxS).trans (le_max_right _ _)
    · obtain ⟨C, hC⟩ := h x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun z hz hzS => (hz hzS).2⟩
  refine ⟨C, hs, fun {x} hx => ?_⟩
  rcases le_or_gt (W.time x) (R + 1) with h1 | h1
  · exact hC x h1 hx
  obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((by positivity : 0 < R + 1).trans h1)
  have h2 : R < ε k * s :=
    (lt_add_one R).trans (h1.trans_eq (W.isEndSystem.apply_map k (s, y) hp))
  have h3 : ε k * (ε k * (R + 1)) = R + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h3' : R < ε k * (ε k * (R + 1)) := (lt_add_one R).trans_eq h3.symm
  have h4 : (W.endAt k).map (ε k * (R + 1), y) ∉ S := fun h => hx (hS k y _ _ h3' h2 h)
  refine (congrArg norm (gradient_map_eq (W.endAt k) hR (hw k) h2 h3' (hs h4).isDiffAt)).trans_le
    (hC _ ?_ h4)
  exact ((W.isEndSystem.apply_map k (ε k * (R + 1), y) (((W.endAt k).mem_source_map _).2
    (hR.trans_lt h3'))).trans h3).le

variable [J.Boundaryless]

/-- Smooth two-forms which are given at the ends have a bounded derivative. -/
theorem exists_isRoughTwoForm_of_isSmooth {v : ∀ k, (N k).UnitForm} {R : ℝ}
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w x))
    (h : ∀ k (p : ℝ × (N k).Slice), R < ε k * p.1 → w ((W.endAt k).map p) = (v k).toFun p.2) :
    ∃ C, T.IsRoughTwoForm ∅ C w := by
  refine W.exists_isRoughTwoForm (R := R)
    (fun k y s t hs ht => (h k (s, y) hs).trans (h k (t, y) ht).symm)
    (fun _ _ _ _ _ _ hx => hx.elim) fun x => ?_
  have h1 := (MetricBundle.isSmooth_gradient hw).continuous_norm
  refine ⟨(‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm (w z)) x‖ + 1).toNNReal,
    (h1.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono fun z hz _ =>
      ⟨hw.isSmoothAt z, hz.le.trans (Real.le_coe_toNNReal _)⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **Smooth two-forms** of length one which are given at the ends have complex structures. -/
theorem exists_isAtEnds {v : ∀ k, (N k).UnitForm}
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w x))
    (h1 : ∀ x, ‖w x‖ = 1)
    (h : ∃ R, ∀ k (p : ℝ × (N k).Slice),
      R < ε k * p.1 → w ((W.endAt k).map p) = (v k).toFun p.2) :
    ∃ w' : F.TwoForm, w'.toFun = w ∧ W.IsAtEnds v w' := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨C, hC⟩ := W.exists_isRoughTwoForm_of_isSmooth hw hR
  obtain ⟨w', rfl⟩ := exists_twoForm (F := F) (S := ∅) (fun K _ => by simpa using isThin_empty _)
    hC h1
  exact ⟨w', rfl, R, hR⟩

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
