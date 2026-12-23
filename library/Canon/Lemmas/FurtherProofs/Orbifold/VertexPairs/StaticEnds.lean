/-
Solutions on a four-orbifold with ends which have no curvature in the direction of the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticPart

/-!
# Solutions without curvature in the direction of the time

A connection which is critical at all times on the static part of a four-orbifold with ends, and
flat off it, is such a solution.  After a gauge transformation these solutions do not depend on the
time on the ends.  So they have limits there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.isSolution`: static solutions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isCritical_mem_withLimits`: their limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (pathForm pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace}

/-- A solution which is a path on the end `k` does not depend on the time there if it has no
curvature in the direction of the time. -/
private theorem IsPathAt.exists_isCritical {τ : (M → FormSpace) → M → FormSpace} {k : κ} {R : ℝ}
    (hτ : (W.toEnd k).IsSliceTermAfter τ R) (hA : F.IsSolution τ A)
    (h0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0)
    {b : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : W.IsPathAt k A b) :
    ∃ B, (N k).term.IsCritical B ∧
      ∀ t y, 1 / 4 < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (B y) := by
  have hs {t : ℝ} {y : (N k).Slice} (ht : 1 / 4 < ε k * t) : (t, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map (t, y)).2 (lt_trans (by norm_num) ht)
  have hv {t : ℝ} (ht : 1 / 4 < ε k * t) (y : (N k).Slice) : pathVelocity b t y = 0 :=
    PiLp.ext fun l => by
      rw [← hb.isConnectionPath.curvature_pathForm_zero (t, y) l,
        ← curvature_congr (hb.comp_map_eventuallyEq ht y),
        curvature_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification (hs ht)
          (hA.isConnection.1.isDiffAt _), h0]
      rfl
  set O : Set ℝ := {t | 1 / 4 < ε k * t}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hO' : IsPreconnected O :=
    ((convex_Ioi (1 / 4 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ (ε k))).isPreconnected
  have hd {t : ℝ} (ht : t ∈ O) (y : (N k).Slice) : HasDerivAt (fun s => b s y) 0 t :=
    (MetricBundle.hasDerivAt_cylinder (p := (t, y))
      (hb.isConnectionPath.isSmooth.isDiffAt (t, y))).differentiableAt.hasDerivAt.congr_deriv
        (hv ht y)
  obtain ⟨s, hs₀, hsR⟩ : ∃ s ∈ O, R < ε k * s := by
    refine ⟨ε k * (max (1 / 4) R + 1), ?_, ?_⟩
    · show 1 / 4 < ε k * (ε k * _)
      rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact (le_max_left _ R).trans_lt (lt_add_one _)
    · rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact (le_max_right (1 / 4) _).trans_lt (lt_add_one _)
  refine ⟨b s, ⟨hb.isConnectionPath.isConnection s, fun l y => ?_⟩, fun t y ht => ?_⟩
  · have h1 := hA.selfDualCurvature_add l ((W.endAt k).map (s, y))
    have h2 : F.selfDualCurvature A l ((W.endAt k).map (s, y)) =
        (N k).bundle.cylinder.selfDualCurvature (pathForm b) l (s, y) := by
      rw [← selfDualCurvature_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
        (hs hs₀) (hA.isConnection.1.isDiffAt _) l]
      simp only [selfDualCurvature, curvature_congr (hb.comp_map_eventuallyEq hs₀ y)]
    rw [h2, hb.isConnectionPath.selfDualCurvature_pathForm, hv hs₀] at h1
    have h3 : τ A ((W.endAt k).map (s, y)) l.succ = (N k).term.toFun (b s) y l := by
      refine (congrArg (fun a : FormSpace => a l.succ) (hτ A hA.isConnection s y hsR)).trans ?_
      rw [hb.slice_eq (le_of_lt hs₀)]
      rfl
    rw [h3] at h1
    simpa using h1
  · rw [hb.apply_map t y ht.le, hO.is_const_of_deriv_eq_zero hO'
      (fun r hr => (hd hr y).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd hr y).deriv) ht hs₀]

variable {τ : (M → FormSpace) → M → FormSpace} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} {a : Y.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Static solutions**: a connection which is critical at all times on the static part and flat
off it. -/
theorem HasStaticPart.isSolution (h : W.HasStaticPart τ Y j O K e i) (hA : F.IsConnection A)
    (ha : Y.term.IsCritical a) (hj : ∀ t, ∀ y ∈ O, A (j (t, y)) = liftForm (a y))
    (h0 : ∀ x ∉ j.target, ∀ l m, F.curvature A l m x = 0) :
    F.IsSolution τ A ∧ ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0 := by
  have hp := ha.1.path
  have hO : j.source = univ ×ˢ O := h.source_eq
  have h1 (q) (hq : q ∈ j.source) (l m : Fin 4) : F.curvature A l m (j q) =
      Y.bundle.cylinder.curvature (pathForm fun _ => a) l m q := by
    rw [← curvature_comp (F' := Y.bundle.cylinder) h.isIdentification hq (hA.1.isDiffAt _)]
    refine curvature_congr ?_ l m
    filter_upwards [j.open_source.mem_nhds hq] with q' hq'
    exact hj q'.1 q'.2 (hO.le hq').2
  have h2 (t : ℝ) (y : Y.Slice) : pathVelocity (fun _ => a) t y = 0 := deriv_const t (a y)
  have h3 (x) (hx : x ∉ j.target) : τ A x = 0 := h.term_eq_zero hA fun ⟨q, hq, hqx⟩ =>
    hx (hqx ▸ j.map_source (h.mem_source (h.subset hq.2)))
  refine ⟨⟨hA, fun l x => ?_⟩, fun x l => ?_⟩ <;> by_cases hx : x ∈ j.target
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ j.source, j q = x := ⟨_, j.map_target hx, j.right_inv hx⟩
    have h4 : F.selfDualCurvature A l (j q) = Y.bundle.curvature a (l + 1) (l + 2) q.2 := by
      have h5 := hp.selfDualCurvature_pathForm q.1 q.2 l
      rw [h2, PiLp.zero_apply, zero_add] at h5
      rw [← h5]
      simp only [selfDualCurvature, h1 q hq]
    have h5 := h.term_apply hA hp.isConnection_pathForm (fun t y hy => (hj t y (h.subset hy)).symm)
      q.1 q.2 (hO.le hq).2
    rw [h4, h5]
    exact ha.2 l q.2
  · rw [h3 x hx]
    simp [selfDualCurvature, PropertyP.selfDual, h0 x hx]
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ j.source, j q = x := ⟨_, j.map_target hx, j.right_inv hx⟩
    rw [h1 q hq, hp.curvature_pathForm_zero, h2, PiLp.zero_apply]
  · exact h0 x hx _ _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Solutions without curvature in the direction of the time** which have no component in this
direction on the ends do not depend on the time there. -/
theorem exists_isCritical_mem_withLimits [Finite κ] {P : Perturbation F}
    (hP : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R) (hA : F.IsSolution P.toFun A)
    (h0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0)
    (ht : ∀ k t y, 1 / 4 ≤ ε k * t → A ((W.endAt k).map (t, y)) 0 = 0) :
    F.theory.IsField A ∧ ∃ B : ∀ k, {B // (N k).term.IsCritical B},
      (∀ k t y, 1 / 4 < ε k * t → A ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)) ∧
        A ∈ W.withLimits fun k => ⟦B k⟧ := by
  have h1 (k : κ) : ∃ B : {B // (N k).term.IsCritical B}, ∀ t y, 1 / 4 < ε k * t →
      A ((W.endAt k).map (t, y)) = liftForm (B.1 y) := by
    obtain ⟨R, hR⟩ := hP k
    obtain ⟨b, hb⟩ := exists_isPathAt_of_isConnection (W := W) (k := k) hA.isConnection (ht k)
    obtain ⟨B, hB, h2⟩ := hb.exists_isCritical hR hA h0
    exact ⟨⟨B, hB⟩, h2⟩
  choose B hB using h1
  exact ⟨isField_of_mem_constant (B := B) ⟨hA.isConnection, 1 / 4, hB⟩, B, hB, _, 1 / 4,
    hA.isConnection, InClass.of_isNear (.refl T _), fun k => ⟨B k, rfl, hB k⟩⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
