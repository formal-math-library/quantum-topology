/-
The integral over the fixed maps to the sphere with one numbered graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.VirtualNormal
import Canon.Lemmas.GromovWitten.VirtualClass.GraphValue
import Canon.Lemmas.GromovWitten.VirtualClass.LocalForm

/-!
# The fixed maps to the sphere

A stable map to the sphere that the torus fixes is given by the curves at the vertices of its graph.
The virtual class of the space of stable maps takes the class of a fixed branch divisor to a sum of
numbers, one for every graph.  Each is the contribution of the graph to the virtual localisation
formula for the sphere.

## Main definitions

* `GromovWitten.FixedMaps.lineIntegral`: the contribution of a graph.

## Main results

* `GromovWitten.FixedMaps.graphIntegral_eq_lineIntegral`: it is the integral of the quotient of the
  Euler classes of obstructions and automorphisms by those of sections and deformations.
* `GromovWitten.FixedMaps.eval_localForm_one`: the values of the virtual class at the classes of the
  fixed branch divisors.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open Polynomial
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e)

/-- The weight of the torus on the tangent line of the sphere at the image of a vertex. -/
def lineWeight (t : ℂ) (v : Fin a ⊕ Fin b) : Fin 1 → ℂ :=
  ![if v.isRight then -t else t]

/-- The integral over the maps to the sphere with a given graph that the torus fixes. -/
def lineIntegral (t : ℂ) : ℂ :=
  let u := fun i => finSumFinEquiv.symm i
  FixedLocus.integral (fun i => Γ.genus (u i)) (fun i => lineWeight t (u i))
    (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
    (fun _ => ![2]) (fun j => Γ.degree j) fun _ => []

theorem lineWeight_zero (t : ℂ) (v : Fin a ⊕ Fin b) :
    lineWeight t v 0 = frameWeight t t 2 v.isRight := by
  rw [lineWeight, Matrix.cons_val_zero, frameWeight]
  congr 1
  push_cast
  ring

theorem lineWeight_ne_zero {t : ℂ} (ht : t ≠ 0) (v : Fin a ⊕ Fin b) : lineWeight t v 0 ≠ 0 := by
  rw [lineWeight, Matrix.cons_val_zero]
  split_ifs
  exacts [neg_ne_zero.2 ht, ht]

open Classical in
/-- The part of a vertex. -/
theorem vertexTerm_line_mul {t : ℂ} (ht : t ≠ 0) (hd : 0 < d) (v : Fin a ⊕ Fin b) :
    atVertex Γ ![] v (vertexTerm (Γ.genus v) (numPoints Γ ![] v) (lineWeight t v)
      (weightsAt Γ (lineWeight t) ![] v) ((marksAt ![] v).map ![])) *
        (algebraMap ℂ _ (lineWeight t v 0) * defTerm Γ ![] t v) =
      algebraMap ℂ _ (lineWeight t v 0 ^ (coverEnds Γ ![] v).card) *
        ((if IsPoint Γ ![] v then 1 else
          atVertex Γ ![] v (dualHodgeClass _ _ (lineWeight t v 0))) *
        algebraMap ℂ _ (if IsPoint Γ ![] v ∧ (slots Γ ![] v).length = 1 then
          ∑ s ∈ coverEnds Γ ![] v, endWeight Γ t s else 1)) := by
  have he : 0 < e := Nat.pos_of_ne_zero fun he => by
    subst he
    exact hd.ne (Γ.degree_sum.symm.trans (by simp)).symm
  obtain ⟨s, hs⟩ := exists_slotVertex_eq (Γ := Γ) (m := ![]) ⟨0, he⟩ v
  have hE : (coverEnds Γ ![] v).Nonempty := ⟨s, by simpa [coverEnds] using hs⟩
  have hk := hE.card_pos
  have hw := lineWeight_ne_zero ht v
  have hz : (weightsAt Γ (lineWeight t) ![] v).length = (coverEnds Γ ![] v).card := by
    rw [length_weightsAt Γ ![], univ_eq_empty, filter_empty, card_empty, zero_add]
  have hm : marksAt (![] : Fin 0 → Fin a ⊕ Fin b) v = [] := rfl
  have hl : (slots Γ ![] v).length = (coverEnds Γ ![] v).card :=
    (length_slots_eq Γ ![] (lineWeight t) ![] ![] v).trans hz
  have hend : ∀ s ∈ coverEnds Γ ![] v, lineWeight t v 0 / (Γ.degree s.1 : ℕ) = endWeight Γ t s :=
    fun s hs => by
      rw [lineWeight, Matrix.cons_val_zero, ← (mem_filter.1 hs).2, isRight_slotVertex, endWeight]
  have hS := sum_endWeight_ne_zero Γ ![] ht hE
  by_cases hv : IsPoint Γ ![] v
  · have hp : 2 * (Γ.genus v : ℕ) + (slots Γ ![] v).length ≤ 2 := hv
    have hsum : (weightsAt Γ (lineWeight t) ![] v).sum =
        ∑ s ∈ coverEnds Γ ![] v, endWeight Γ t s := by
      rw [← sum_congr rfl hend]
      exact prod_map_eq (M := Multiplicative ℂ) (nodup_endsAt Γ v) (fun s => mem_endsAt Γ ![]) _
    rw [vertexTerm_point (by omega) (by rw [numPoints, if_pos hv]; omega) _ _ _ (by
      rw [hm, List.map_nil, List.length_nil]; omega), hm, List.map_nil, List.map_nil, List.prod_nil,
      List.length_nil, hsum, hz, AlgHom.commutes, defTerm, if_pos hv, if_pos hv, one_mul, ← map_mul,
      ← map_mul, ← map_mul, hl]
    refine congrArg _ ?_
    obtain h2 | h2 : (coverEnds Γ ![] v).card = 2 ∨ (coverEnds Γ ![] v).card = 1 := by omega
    · simp [h2, hv]
      field_simp
    · simp [h2, hv]
      ring
  · have hU : (∏ s ∈ coverEnds Γ ![] v, atVertex Γ ![] v (Ring.inverse (algebraMap ℂ _
        (lineWeight t v 0 / (Γ.degree s.1 : ℕ)) - slotClass Γ ![] v (.inl s)))) *
        ∏ s ∈ coverEnds Γ ![] v, (algebraMap ℂ _ (endWeight Γ t s) -
          atVertex Γ ![] v (slotClass Γ ![] v (.inl s))) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun s hs => ?_
      rw [hend s hs, ← AlgHom.commutes (atVertex Γ ![] v), ← map_sub, ← map_mul,
        Ring.inverse_mul_cancel _ (isUnit_sub_slotClass Γ ![] (endWeight_ne_zero Γ ht s) v _),
        map_one]
    rw [vertexTerm_of_not_isPoint Γ ![] (lineWeight t) ![] hv, defTerm, if_neg hv, if_neg hv]
    simp only [univ_eq_empty, filter_empty, prod_empty, one_mul, mul_one, map_mul, map_prod,
      AlgHom.commutes, hv, false_and, if_false, map_one, hz, Fin.prod_univ_one]
    have h1 : algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ ![] v)))
        (lineWeight t v 0 ^ ((coverEnds Γ ![] v).card - 1 : ℤ)) *
          algebraMap ℂ _ (lineWeight t v 0) =
        algebraMap ℂ _ (lineWeight t v 0 ^ (coverEnds Γ ![] v).card) := by
      rw [← map_mul, ← zpow_add_one₀ hw, sub_add_cancel, zpow_natCast]
    generalize (∏ s ∈ coverEnds Γ ![] v, atVertex Γ ![] v (Ring.inverse (algebraMap ℂ _
        (lineWeight t v 0 / (Γ.degree s.1 : ℕ)) - slotClass Γ ![] v (.inl s)))) = P at hU ⊢
    generalize ∏ s ∈ coverEnds Γ ![] v, (algebraMap ℂ _ (endWeight Γ t s) -
          atVertex Γ ![] v (slotClass Γ ![] v (.inl s))) = Q at hU ⊢
    linear_combination atVertex Γ ![] v (dualHodgeClass _ _ (lineWeight t v 0)) * (P * Q * h1 +
      algebraMap ℂ _ (lineWeight t v 0 ^ (coverEnds Γ ![] v).card) * hU)

/-- **The integral over the fixed maps to the sphere** with one graph. -/
theorem graphIntegral_eq_lineIntegral (hd : 0 < d) {t : ℂ} (ht : t ≠ 0) {c : ℂ}
    {E : evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ ![] v))}
    (hE : E * ((sectionBundle Γ ![] t t 2).moving.eulerClass (two_lt_numPoints Γ ![]) *
        (defBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![])) =
      c • ((tangentObstruction Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) *
        (autBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![]))) :
    graphIntegral (fun v => Γ.genus v) (numPoints Γ ![]) E.1 / ∏ k, ((Γ.degree k : ℕ) : ℂ) =
      c * lineIntegral Γ t := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero fun he => by
    subst he
    exact hd.ne (Γ.degree_sum.symm.trans (by simp)).symm
  have hpt : ∀ v, IsPoint Γ ![] v → ∃ s, slotVertex Γ ![] (.inl s) = v :=
    fun v _ => exists_slotVertex_eq ⟨0, he⟩ v
  have hends : ∏ v, frameWeight t t 2 v.isRight ^ (coverEnds Γ ![] v).card =
      ∏ k : Fin e, (t * -t) := by
    have h1 (v : Fin a ⊕ Fin b) : frameWeight t t 2 v.isRight ^ (coverEnds Γ ![] v).card =
        ∏ s with slotVertex Γ ![] (.inl s) = v, if s.2 then -t else t := by
      rw [← prod_const]
      refine prod_congr rfl fun s hs => ?_
      rw [← lineWeight_zero, lineWeight, Matrix.cons_val_zero,
        ← isRight_slotVertex (Γ := Γ) (m := ![]) s, (mem_filter.1 hs).2]
    rw [prod_congr rfl fun v _ => h1 v, prod_fiberwise, Fintype.prod_prod_type]
    exact prod_congr rfl fun k _ => by rw [Fintype.prod_bool, mul_comm]; rfl
  have h0 := prod_congr (s₁ := univ) rfl fun v _ => vertexTerm_line_mul Γ ht hd v
  simp only [lineWeight_zero] at h0
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, ← map_prod
    (algebraMap ℂ _) fun v => frameWeight t t 2 v.isRight ^ (coverEnds Γ ![] v).card, hends,
    ← eulerClass_defBundle, ← eulerClass_tangentObstruction, ← eulerClass_autBundle hpt] at h0
  set V := ∏ v, atVertex Γ ![] v (vertexTerm (Γ.genus v) (numPoints Γ ![] v) (lineWeight t v)
      (weightsAt Γ (lineWeight t) ![] v) ((marksAt ![] v).map ![]))
  have h1 : (∏ k, coverClass t ![t] ![2] (Γ.degree k)) • V *
      ((sectionBundle Γ ![] t t 2).moving.eulerClass (two_lt_numPoints Γ ![]) *
        (defBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![])) =
      (tangentObstruction Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) *
        (autBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) := by
    rw [eulerClass_moving_sectionBundle Γ ![] fun v => by
      rw [← lineWeight_zero]
      exact lineWeight_ne_zero ht v]
    have h2 : algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ ![] v)))
        (∏ k, coverClass t ![t] ![2] (Γ.degree k)) * algebraMap ℂ _ (∏ k : Fin e, (t * -t)) *
          ∏ k, algebraMap ℂ _ (∏ r ∈ (Ioo (0 : ℤ) (2 * (Γ.degree k : ℕ))).filter
            fun r : ℤ => t - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0,
              (t - r * (t / (Γ.degree k : ℕ)))) = 1 := by
      rw [← map_prod, ← map_mul, ← map_mul, ← prod_mul_distrib, ← prod_mul_distrib,
        prod_eq_one fun k _ => ?_, map_one]
      rw [coverClass_sphere_mul ht (Γ.degree_pos k)]
      exact inv_mul_cancel₀ (prod_ne_zero_iff.2 fun r hr => (mem_filter.1 hr).2)
    rw [Algebra.smul_def]
    linear_combination algebraMap ℂ _ (∏ k, coverClass t ![t] ![2] (Γ.degree k)) *
      (∏ k, algebraMap ℂ _ (∏ r ∈ (Ioo (0 : ℤ) (2 * (Γ.degree k : ℕ))).filter
            fun r : ℤ => t - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0,
              (t - r * (t / (Γ.degree k : ℕ))))) * h0 +
      (tangentObstruction Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) *
        (autBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) * h2
  have hU : IsUnit ((sectionBundle Γ ![] t t 2).moving.eulerClass (two_lt_numPoints Γ ![]) *
      (defBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![])) := by
    rw [← eulerClass_moving_defBundle Γ ![] ht]
    exact (TorusBundle.isUnit_eulerClass_moving _ _).mul (TorusBundle.isUnit_eulerClass_moving _ _)
  have h2 : E = (c * ∏ k, coverClass t ![t] ![2] (Γ.degree k)) • V :=
    hU.mul_right_cancel (by
      rw [hE, ← h1, mul_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc])
  have h3 : lineIntegral Γ t = (∏ k, coverClass t ![t] ![2] (Γ.degree k)) *
      graphIntegral (fun v => Γ.genus v) (numPoints Γ ![]) V.1 / ∏ k, ((Γ.degree k : ℕ) : ℂ) :=
    integral_eq_graphIntegral (lineWeight t) ![] hpt ![]
  rw [h2, h3, Subalgebra.coe_smul, map_smul, smul_eq_mul, mul_assoc, mul_div_assoc]

/-- **The virtual class at the class of a fixed branch divisor**, as a sum over the graphs. -/
theorem eval_localForm_one (hd : 0 < d) {r : ℕ} (hr : r + 2 = 2 * g + 2 * d) (j : ℕ) {t : ℂ}
    (ht : t ≠ 0) : (localForm hd j (1 : MapCohomology g d)).eval t =
      ((-1) ^ (r - j) * j ! * (r - j)! * t ^ r) * sumFixedGraph g d 0 fun Γ =>
        if ∑ v, branchNumber Γ (.inl v) = j then lineIntegral Γ t else 0 := by
  rw [eval_localForm]
  simp only [sumFixedGraph, mul_sum, ← mul_div_assoc]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  split_ifs with hj
  · rw [map_one, eval_one, one_mul]
    exact graphIntegral_eq_lineIntegral Γ hd ht (eval_graphEuler_mul hd Γ ht hr hj)
  · rw [mul_zero]

end GromovWitten.FixedMaps
