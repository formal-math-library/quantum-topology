/-
The value of the virtual class at the Euler class of the obstructions of the resolved conifold.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.NormalBundle
import Canon.Lemmas.GromovWitten.VirtualClass.ConstantValue
import Canon.Lemmas.GromovWitten.VirtualClass.FixedSum
import Canon.Lemmas.GromovWitten.VirtualClass.GraphValue
import Canon.Lemmas.GromovWitten.VirtualClass.LocalForm
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionSum

/-!
# The virtual class and the resolved conifold

The value of the virtual class of the space of stable maps to the sphere at an equivariant class is
determined by the integrals over the fixed maps.  For the Euler class of the spaces
`H¹(C, f^*(O(-1) ⊕ O(-1)))` these are the contributions of the graphs to the invariant of the
resolved conifold.

## Main results

* `GromovWitten.FixedMaps.HasLocalForms.apply_eq_virtualIntegral`: the value at the Euler class.
-/

open AlgebraicTopology Finset GromovWitten.TorusKnotBrane FurtherNotions FurtherNotions.TorusKnotBrane
open StableMappingClass.Moduli StableMappingClass.Recon StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ}

/-- A linear combination of sums over the graphs. -/
theorem sum_mul_sumFixedGraph {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → ∀ {a b e : ℕ}, FixedGraph g d 0 a b e → ℂ) :
    ∑ j ∈ s, c j * sumFixedGraph g d 0 (f j) =
      sumFixedGraph g d 0 fun Γ => ∑ j ∈ s, c j * f j Γ := by
  simp only [sumFixedGraph, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun Γ _ => sum_congr rfl fun j _ => mul_div_assoc' _ _ _

/-- The weights of the torus at the vertices. -/
theorem conifoldWeight_eq (t : ℂ) (w : Fin 2 → ℂ) (v : Fin a ⊕ Fin b) :
    conifoldWeight t ![t, w 0, w 1] v = StatementNotions.GromovWitten.conifoldWeight t (w 0) (w 1)
      (triangle (vertexPlace v)) := by
  funext i
  rcases v with v | v <;> fin_cases i <;>
    simp [StatementNotions.GromovWitten.conifoldWeight, conifoldWeight, frameWeight, lineDegree,
      vertexPlace]
  ring

/-- The sections of the tangent bundle of the resolved conifold are vector fields on the sphere. -/
theorem eulerClass_moving_conifoldSections (he : e ≠ 0) (Γ : FixedGraph g d 0 a b e) {t : ℂ}
    {α : Fin 3 → ℂ} (hα : α 0 = t) :
    (conifoldSections Γ ![] t α).moving.eulerClass (two_lt_numPoints Γ ![]) =
      (sectionBundle Γ ![] t t 2).moving.eulerClass (two_lt_numPoints Γ ![]) := by
  have h0 : 0 < lineDegree 0 := two_pos
  have h1 : ¬ 0 < lineDegree 1 := by decide
  have h2 : ¬ 0 < lineDegree 2 := by decide
  rw [conifoldSections, TorusBundle.eulerClass_moving_pi, prod_coe_eq (fun i : Fin 3 => e = 0 ∨
    0 < lineDegree i) fun i => (sectionBundle Γ ![] t (α i) (lineDegree i)).moving.eulerClass
      (two_lt_numPoints Γ ![]), Fin.prod_univ_three]
  simp only [h0, h1, h2, he, or_true, or_false, if_true, if_false, mul_one, hα]
  rfl

/-- **The part of a graph**: if `E` is a multiple of the quotient of the Euler classes that belongs
to the maps to the sphere, its integral with the Euler class of the obstructions is the same multiple
of the integral over the fixed maps to the resolved conifold. -/
theorem graphIntegral_obstructionSum (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) {t : ℂ} (ht : t ≠ 0)
    (w : Fin 2 → ℂ) {E : evenRing (VertexModuli Γ)} {q : ℂ}
    (hE : E * ((sectionBundle Γ ![] t t 2).moving.eulerClass (two_lt_numPoints Γ ![]) *
        (defBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![])) =
      q • ((tangentObstruction Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) *
        (autBundle Γ ![] t).eulerClass (two_lt_numPoints Γ ![]))) :
    graphIntegral (fun v => Γ.genus v) (numPoints Γ ![])
        ((obstructionSum Γ ![] t w).eulerClass (two_lt_numPoints Γ ![]) * E).1 /
          ∏ k, ((Γ.degree k : ℕ) : ℂ) =
      q * FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
        (fun i => StatementNotions.GromovWitten.conifoldWeight t (w 0) (w 1)
          (triangle (vertexPlace (finSumFinEquiv.symm i))))
        (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
        (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) fun _ => [] := by
  have he : e ≠ 0 := (pos_of_fixedGraph hd Γ).ne'
  let α : Fin 3 → ℂ := ![t, w 0, w 1]
  have hα : α 0 = t := rfl
  have hpt : ∀ v, IsPoint Γ ![] v → ∃ s, slotVertex Γ ![] (.inl s) = v := fun v _ =>
    exists_slotVertex_eq_of_pos hd Γ v
  have h1 := prod_vertexTerm_mul ![] hpt ht hα (fun h => absurd h he) (fun i => i.elim0)
    (Fin.elim0 : Fin 0 → ℕ)
  have h2 := isUnit_eulerClass Γ ![] ht hα fun h => absurd h he
  have h3 : (conifoldObstructions Γ ![] t α).eulerClass (two_lt_numPoints Γ ![]) =
      (tangentObstruction Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) *
        (obstructionSum Γ ![] t w).eulerClass (two_lt_numPoints Γ ![]) := by
    rw [conifoldObstructions, TorusBundle.eulerClass_sum, TorusBundle.eulerClass_sum,
      TorusBundle.eulerClass_pi, Fin.prod_univ_two]
    rfl
  have h4 : ∏ v, markTerm Γ ![] (conifoldWeight t α) ![] t Fin.elim0 v = 1 :=
    (prod_markTerm Γ ![] ![] t α Fin.elim0).trans
      ((congrArg₂ (· * ·) (Fintype.prod_empty _) (Fintype.prod_empty _)).trans (one_mul 1))
  rw [h4, mul_one, h3, eulerClass_moving_conifoldSections he Γ hα] at h1
  rw [eulerClass_moving_conifoldSections he Γ hα] at h2
  have h5 : (obstructionSum Γ ![] t w).eulerClass (two_lt_numPoints Γ ![]) * E =
      (q * ∏ k, coverClass (α 0) α ![2, -1, -1] (Γ.degree k)) • ∏ v, atVertex Γ ![] v
        (vertexTerm (Γ.genus v) (numPoints Γ ![] v) (conifoldWeight t α v)
          (weightsAt Γ (conifoldWeight t α) ![] v) ((marksAt ![] v).map Fin.elim0)) := by
    refine h2.mul_right_cancel ?_
    rw [mul_smul, Algebra.smul_def q, Algebra.smul_def (∏ k, _)]
    rw [Algebra.smul_def] at hE
    linear_combination (obstructionSum Γ ![] t w).eulerClass (two_lt_numPoints Γ ![]) * hE -
      algebraMap ℂ _ q * h1
  rw [h5, Subalgebra.coe_smul, map_smul, smul_eq_mul, mul_assoc, mul_div_assoc]
  refine congrArg (q * ·) ((integral_eq_graphIntegral (conifoldWeight t α) ![] hpt
    (Fin.elim0 : Fin 0 → ℕ)).symm.trans ?_)
  exact congrArg (fun W => FixedLocus.integral _ W _ _ _ _ _)
    (funext fun i => conifoldWeight_eq t w _)

variable {r : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d} {k : MapCohomology g d}

/-- The sum of the values at the fixed branch divisors, each over the Euler class of the tangent
space there. -/
theorem sum_eval_localForm (hr : r + 2 = 2 * g + 2 * d) (w : Fin 2 → ℂ) {t : ℂ} (ht : t ≠ 0)
    (hk : ∀ {a b e} (Γ : FixedGraph g d 0 a b e), (graphPullback hd Γ k).eval (algebraMap ℂ _ t) =
      ((obstructionSum Γ ![] t fun i => w i * t).eulerClass (two_lt_numPoints Γ ![])).1) :
    ∑ j : Fin (r + 1), (∏ i ∈ univ.erase j, (((j : ℕ) : ℂ) - (i : ℕ)))⁻¹ *
      (localForm hd j k).eval t = t ^ r * virtualIntegral 1 g d (w 0) (w 1) := by
  have h1 := virtualIntegral_smul ht 1 g hd (w 0) (w 1)
  rw [mul_one, mul_comm t, mul_comm t, ← sumFixedGraph_integral_eq_virtualIntegral ht g hd] at h1
  have h2 := sum_mul_sumFixedGraph (g := g) (d := d) {()} (fun _ => t ^ r) fun _ {a b e} Γ =>
    FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
      (fun i => StatementNotions.GromovWitten.conifoldWeight t (w 0 * t) (w 1 * t)
        (triangle (vertexPlace (finSumFinEquiv.symm i))))
      (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
      (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) fun _ => []
  simp only [sum_singleton] at h2
  simp only [eval_localForm]
  rw [← h1]
  refine (sum_mul_sumFixedGraph _ _ _).trans (Eq.trans ?_ h2.symm)
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  have h3 := sum_branchNumber_add_two hd Γ
  rw [Fintype.sum_sum_type] at h3
  have h4 : ∑ v, branchNumber Γ (.inl v) < r + 1 := by omega
  refine (sum_eq_single ⟨_, h4⟩ (fun j _ hj => ?_) fun h => absurd (mem_univ _) h).trans ?_
  · rw [if_neg fun h => hj (Fin.ext h.symm), mul_zero]
  · rw [if_pos rfl, hk]
    refine (congrArg (_ * ·) (graphIntegral_obstructionSum hd Γ ht (fun i => w i * t)
      (eval_graphEuler_mul hd Γ ht hr rfl))).trans ?_
    rw [prod_erase_sub_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀, one_mul]
    simp [Nat.factorial_ne_zero]

/-- **The value of the virtual class** at an equivariant class that is the Euler class of the spaces
`H¹(C, f^*(O(-1) ⊕ O(-1)))` on the fixed maps, for any lift of the torus to the two line bundles: the
weights of the fibres over `0` are `w 0` and `w 1`. -/
theorem HasLocalForms.apply_eq_virtualIntegral {c} (hc : HasLocalForms hd hr c) (w : Fin 2 → ℂ)
    (hk : ∀ {a b e} (Γ : FixedGraph g d 0 a b e) (t : ℂ), t ≠ 0 →
      (graphPullback hd Γ k).eval (algebraMap ℂ _ t) =
        ((obstructionSum Γ ![] t fun i => w i * t).eulerClass (two_lt_numPoints Γ ![])).1) :
    c k = LaurentPolynomial.C (virtualIntegral 1 g d (w 0) (w 1)) :=
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  eq_C_of_pointClass _ hc.1 (fun j => hc.2 j k) fun _ ht =>
    sum_eval_localForm hr w ht fun Γ => hk Γ _ ht

end GromovWitten.FixedMaps
