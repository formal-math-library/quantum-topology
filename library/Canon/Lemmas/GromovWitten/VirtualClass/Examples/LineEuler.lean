/-
The Euler classes near the fixed maps of genus one and degree one.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.Hodge.Elliptic
import Canon.Lemmas.GromovWitten.VirtualClass.ChartEuler
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.LineGraphs
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm
import Canon.Lemmas.GromovWitten.VirtualClass.GraphEuler

/-!
# Euler classes in genus one and degree one

A fixed map of genus one and degree one has an elliptic curve `E` at `0` or at `∞`.  The smoothing
of its node and the residue cancel, since the tangent line of `E` at the node is the dual of the
line of the regular differentials.  So the Euler class of the maps near the fixed maps is a multiple
of the parameter.

## Main results

* `GromovWitten.FixedMaps.eval_graphEuler_lineGraph`
-/

open GromovWitten.TorusKnotBrane FurtherNotions Polynomial StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

theorem coverFactor_one (w : ℂ) : coverFactor w 1 = 1 := by
  simp [coverFactor]

section Chart

variable {g : ℕ} {p : Fin (g + 1)} {v : Fin 1 ⊕ Fin 1}

theorem placeDegree_lineGraph (i : ℕ) : placeDegree (lineGraph p) v i = 1 := by
  rw [placeDegree]
  split <;> rfl

theorem length_slots_lineGraph : (slots (lineGraph p) ![] v).length = 1 := by
  rcases v with v | v <;> rw [Subsingleton.elim v 0] <;> rfl

variable {m : ℕ} (hm : 0 < m) (hΓ : ∀ k, ((lineGraph p).degree k : ℕ) ∣ m)
  {z : ∀ C : StableNodalCurve ((lineGraph p).genus v) (numPoints (lineGraph p) ![] v),
    Fin _ → C.carrier → ℂ} (hz : IsMarkCoordinates (m + 1) z)
  (hg : 2 < 2 * ((lineGraph p).genus v : ℕ) + numPoints (lineGraph p) ![] v)

/-- The chart at an end of the sphere without a curve. -/
theorem eval_evenEuler_of_isPoint (h : IsPoint (lineGraph p) ![] v) {w : ℂ} (hw : w ≠ 0) :
    let X := vertexChart one_pos hm hΓ hz
    (X.bundle.evenEuler X.weight_pos hg).eval (algebraMap ℂ _ (w / m)) = 1 := by
  obtain ⟨hg0, hn, hr, he⟩ :=
    vertexChart_of_length_eq_one one_pos hm hΓ hz h length_slots_lineGraph
  have key := VertexChart.eval_evenEuler_ofCover hg hg0 hn hm
    (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) hr w
  have h1 : w / (placeDegree (lineGraph p) v 0 : ℂ) = w := by
    rw [placeDegree_lineGraph, Nat.cast_one, div_one]
  have h2 : w * coverFactor w (placeDegree (lineGraph p) v 0) = w := by
    rw [placeDegree_lineGraph, coverFactor_one, mul_one]
  rw [h1, h2] at key
  rw [he]
  exact ((IsUnit.mk0 w hw).map _).mul_right_cancel (key.trans (one_mul _).symm)

/-- The chart at an end of the sphere with a curve. -/
theorem eval_evenEuler_of_not_isPoint (h : ¬ IsPoint (lineGraph p) ![] v) (w : ℂ)
    (i : Fin (numPoints (lineGraph p) ![] v)) :
    let X := vertexChart one_pos hm hΓ hz
    (X.bundle.evenEuler X.weight_pos hg).eval (algebraMap ℂ _ (w / m)) =
      algebraMap ℂ _ w * (algebraMap ℂ _ w - cotangentClass i) := by
  obtain ⟨hg0, hN, hr, he⟩ := vertexChart_of_not_isPoint one_pos hm hΓ hz h
  have : Subsingleton (Fin (numPoints (lineGraph p) ![] v)) := by
    rw [numPoints, if_neg h, length_slots_lineGraph]
    infer_instance
  rw [he]
  refine (eval_evenEuler_stableVertex hg hz hN (fun i => placeDegree_pos i) hm
    (fun i => Nat.div_mul_cancel (placeDegree_dvd hΓ i)) hr w).trans (congrArg (_ * ·) ?_)
  simp only [placeDegree_lineGraph, coverFactor_one, map_one, one_mul, Nat.cast_one, div_one]
  exact Fintype.prod_subsingleton _ i

end Chart

/-- The Euler class of the chart at either end of the sphere, in genus one: that of the dual of the
Hodge bundle and, if there is a curve, the weight on the tangent line of the sphere. -/
theorem eval_evenEuler_lineGraph {m : ℕ} {p : Fin 2} {v : Fin 1 ⊕ Fin 1} (hm : 0 < m)
    (hΓ : ∀ k, ((lineGraph (g := 1) p).degree k : ℕ) ∣ m)
    {z : ∀ C : StableNodalCurve ((lineGraph (g := 1) p).genus v) (numPoints (lineGraph p) ![] v),
      Fin _ → C.carrier → ℂ} (hz : IsMarkCoordinates (m + 1) z)
    (hg : 2 < 2 * ((lineGraph (g := 1) p).genus v : ℕ) + numPoints (lineGraph p) ![] v) {w : ℂ}
    (hw : w ≠ 0) :
    let X := vertexChart one_pos hm hΓ hz
    (X.bundle.evenEuler X.weight_pos hg).eval (algebraMap ℂ _ (w / m)) =
      algebraMap ℂ _ (w ^ ((lineGraph (g := 1) p).genus v : ℕ)) * dualHodgeClass _ _ w := by
  intro X
  have hl := length_slots_lineGraph (p := p) (v := v)
  by_cases h : IsPoint (lineGraph (g := 1) p) ![] v
  · have h0 : ((lineGraph (g := 1) p).genus v : ℕ) = 0 := by
      rw [IsPoint, hl] at h
      omega
    have hn : numPoints (lineGraph p) ![] v = 3 := if_pos h
    have h1 : ∀ g n : ℕ, g = 0 → n = 3 → dualHodgeClass g n w = 1 := by
      rintro _ _ rfl rfl
      exact FixedLocus.dualHodgeClass_zero (by norm_num) w
    rw [h1 _ _ h0 hn, show w ^ ((lineGraph (g := 1) p).genus v : ℕ) = 1 by rw [h0, pow_zero],
      map_one, one_mul]
    exact eval_evenEuler_of_isPoint hm hΓ hz hg h hw
  · have h0 : ((lineGraph (g := 1) p).genus v : ℕ) = 1 := by
      rw [IsPoint, hl] at h
      have := ((lineGraph (g := 1) p).genus v).2
      omega
    have hn : numPoints (lineGraph p) ![] v = 1 := (if_neg h).trans hl
    have h1 : ∀ (g n : ℕ) (i : Fin n), g = 1 → n = 1 →
        dualHodgeClass g n w = algebraMap ℂ _ w - cotangentClass i := by
      rintro _ _ i rfl rfl
      rw [dualHodgeClass_one_one, Subsingleton.elim i 0]
    rw [h1 _ _ ⟨0, by omega⟩ h0 hn,
      show w ^ ((lineGraph (g := 1) p).genus v : ℕ) = w by rw [h0, pow_one]]
    exact eval_evenEuler_of_not_isPoint hm hΓ hz hg h w _

/-- **The Euler class of the maps near the fixed maps** with an elliptic curve at `∞`, and at `0`:
the two branch points at the curve have the weights `w` and `2 w`, and the sphere can be moved there
with the weight `w`. -/
theorem eval_graphEuler_lineGraph (p : Fin 2) {t : ℂ} (ht : t ≠ 0) :
    (graphEuler one_pos (lineGraph (g := 1) p)).eval (algebraMap ℂ _ t) =
      algebraMap ℂ _ (if p = 0 then -2 * t else 2 * t) := by
  have hg := two_lt_numPoints (lineGraph (g := 1) p) ![]
  have hm : 0 < ∏ k, ((lineGraph (g := 1) p).degree k : ℕ) := one_pos
  have hw (v : Fin 1 ⊕ Fin 1) : (if v.isRight then -t else t) ≠ 0 := by
    split_ifs
    exacts [neg_ne_zero.2 ht, ht]
  have h := VertexChart.eval_sidesEuler_mul (fun v => vertexChart (v := v)
    (Γ := lineGraph (g := 1) p) one_pos hm (fun k => Finset.dvd_prod_of_mem
      (fun k => ((lineGraph (g := 1) p).degree k : ℕ)) (Finset.mem_univ k))
      (exists_isMarkCoordinates _ _ _).choose_spec) hg hm t
  rw [Finset.prod_congr rfl fun v _ =>
    congrArg _ (eval_evenEuler_lineGraph _ _ _ _ (hw v))] at h
  simp only [map_mul (evenPullback _), Finset.prod_mul_distrib, AlgHom.commutes] at h
  have hu := Finset.prod_induction (s := Finset.univ) (fun v => evenPullback
    (⟨fun x => x v, continuous_apply v⟩ : C(VertexModuli (lineGraph (g := 1) p), _))
    (dualHodgeClass ((lineGraph (g := 1) p).genus v) (numPoints (lineGraph p) ![] v)
      (if v.isRight then -t else t))) IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun v _ => by
    rw [← eulerAt_dual_hodgeBundle (hg v)]
    exact (CurveBundle.isUnit_eulerAt _ _ (hw v)).map _
  rw [← mul_assoc] at h
  replace h : (graphEuler one_pos (lineGraph (g := 1) p)).eval (algebraMap ℂ _ t) * _ = _ :=
    hu.mul_right_cancel h
  generalize (graphEuler one_pos (lineGraph (g := 1) p)).eval (algebraMap ℂ _ t) = y at h ⊢
  rw [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one, ← map_mul] at h
  match p with
  | 0 =>
    have h1 : branchNumber (lineGraph (g := 1) 0) (.inl 0) = 0 := rfl
    have h2 : branchNumber (lineGraph (g := 1) 0) (.inr 0) = 2 := rfl
    rw [h1, h2] at h
    refine ((IsUnit.mk0 (-t) (neg_ne_zero.2 ht)).map (algebraMap ℂ _)).mul_right_cancel
      ((congrArg (y * algebraMap ℂ _ ·) ?_).trans (h.trans ((congrArg _ ?_).trans
        (map_mul _ _ _))))
    · exact ((one_mul _).trans (pow_one _)).symm
    · simp
      ring
  | 1 =>
    have h1 : branchNumber (lineGraph (g := 1) 1) (.inl 0) = 2 := rfl
    have h2 : branchNumber (lineGraph (g := 1) 1) (.inr 0) = 0 := rfl
    rw [h1, h2] at h
    refine ((IsUnit.mk0 t ht).map (algebraMap ℂ _)).mul_right_cancel
      ((congrArg (y * algebraMap ℂ _ ·) ?_).trans (h.trans ((congrArg _ ?_).trans
        (map_mul _ _ _))))
    · exact ((mul_one _).trans (pow_one _)).symm
    · simp
      ring

end GromovWitten.FixedMaps
