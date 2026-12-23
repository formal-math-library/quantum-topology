/-
The Euler class of the maps near all vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.VertexFamily

/-!
# Both sides together

The vertices of a fixed map lie over `0` or over `∞`.  The stable maps near it are given by vectors
of the charts at the vertices.  A torus acts with positive weights on those of the vertices over `0`
and with negative weights on those over `∞`.  The equivariant Euler class of the residues and of all
branch points is the product of those of the two sides.

## Main definitions

* `GromovWitten.VertexChart.sidesEuler`: the Euler class.

## Main results

* `GromovWitten.VertexChart.eval_sidesEuler_mul`: its values.
-/

open AlgebraicTopology Finset FurtherNotions Polynomial StableMappingClass.Moduli
open StableMappingClass.Recon
open scoped Nat

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

namespace CurveBundle

variable {g n : ℕ} {ι : Type} [Fintype ι]

/-- The Euler class for a weight is a value of the equivariant Euler class. -/
theorem eval_evenEuler (V : CurveBundle g n fun _ : ι => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    (V.evenEuler (fun _ => one_pos) hg).eval (algebraMap ℂ _ a) = V.eulerAt hg a := by
  refine Subtype.ext ?_
  rw [coe_eulerAt, ← map_evenEuler, eval_map]
  exact (eval₂_at_apply (evenRing (Moduli g n)).val.toRingHom _).symm

/-- The Euler class of the duals of the regular differentials, with the weight `m` of the `m`-fold
cover of the torus. -/
theorem eval_evenEuler_hodgeBundle (hg : 2 < 2 * g + n) {m : ℕ} (hm : 0 < m) (h) (a : ℂ) :
    (((hodgeBundle g n).dual.power m).evenEuler h hg).eval (algebraMap ℂ _ (a / m)) =
      dualHodgeClass g n a := by
  rw [evenEuler_power _ _ (fun _ => one_pos) hm, eval_comp, eval_mul, eval_C, eval_X, ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'), eval_evenEuler, eulerAt_dual_hodgeBundle]

end CurveBundle

/-- Pull-backs of even classes along maps that follow each other. -/
theorem evenPullback_comp {X Y Z : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (h : C(Y, Z)) (x : evenRing Z) :
    evenPullback f (evenPullback h x) = evenPullback (h.comp f) x :=
  Subtype.ext (singularCohomologyRingMap_map ℂ _ _ _)

/-- The value of a polynomial whose coefficients are pulled back. -/
theorem eval_map_evenPullback {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (p : (evenRing Y)[X]) (c : ℂ) : (p.map (evenPullback f).toRingHom).eval (algebraMap ℂ _ c) =
      evenPullback f (p.eval (algebraMap ℂ _ c)) := by
  rw [eval_map, ← (evenPullback f).commutes]
  exact eval₂_at_apply (evenPullback f).toRingHom _

namespace VertexChart

section Family

variable {N m : ℕ} {g n r : Fin N → ℕ} (X : ∀ i, VertexChart (g i) (n i) m (r i))
  (hg : ∀ i, 2 < 2 * g i + n i) (hm : 0 < m)

/-- A value of the Euler class for several vertices, after a pull-back. -/
theorem eval_familyEuler_mul {B : Type 1} [TopologicalSpace B]
    (f : C(B, ∀ i, Moduli (g i) (n i))) (w : ℂ) :
    (((familyEuler X hg hm).map (evenPullback f).toRingHom).eval (algebraMap ℂ _ (w / m))) *
      ∏ i, evenPullback (.comp ⟨fun x => x i, continuous_apply i⟩ f)
        (((X i).bundle.evenEuler (X i).weight_pos (hg i)).eval (algebraMap ℂ _ (w / m))) =
    algebraMap ℂ _ ((∑ i, r i)! * w ^ (∑ i, r i)) *
      ∏ i, evenPullback (.comp ⟨fun x => x i, continuous_apply i⟩ f)
        (dualHodgeClass (g i) (n i) w) := by
  have h := congrArg (eval (algebraMap ℂ _ (w / m))) (familyEuler_mul X hg hm)
  simp only [eval_mul, eval_prod, eval_C, eval_X, eval_map_evenPullback, ← map_mul, ← map_prod,
    CurveBundle.eval_evenEuler_hodgeBundle _ hm] at h
  have h1 (k : ℕ) : ∏ l : Fin k, (m * (l + 1) : ℂ) * (w / m) = k ! * w ^ k := by
    have h2 (l : ℕ) : (m * (l + 1) : ℂ) * (w / m) = (l + 1 : ℕ) * w := by
      rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne'), Nat.cast_succ]
    rw [Fin.prod_univ_eq_prod_range (fun l => (m * (l + 1) : ℂ) * (w / m)) k,
      prod_congr rfl fun l _ => h2 l, prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial]
  rw [h1] at h
  have h2 := congrArg (evenPullback f) h
  simp only [map_mul, map_prod, evenPullback_comp] at h2
  rw [eval_map_evenPullback, h2, mul_comm, ← map_mul (evenPullback f), ← map_mul, AlgHom.commutes]

end Family

variable {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ} (X : ∀ v, VertexChart (g v) (n v) m (r v))
  (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m)

/-- The **Euler class** of the residues and the branch points for the vertices over `0` and over
`∞`, with the parameter of the torus, of which the charts have the `m`-fold cover. -/
def sidesEuler : (evenRing (∀ v, Moduli (g v) (n v)))[X] :=
  ((familyEuler (fun i => X (.inl i)) (fun i => hg _) hm).map (evenPullback
      ⟨fun x i => x (.inl i), by fun_prop⟩).toRingHom).comp (C (algebraMap ℂ _ (1 / m)) * .X) *
    ((familyEuler (fun i => X (.inr i)) (fun i => hg _) hm).map (evenPullback
      ⟨fun x i => x (.inr i), by fun_prop⟩).toRingHom).comp (C (algebraMap ℂ _ (-1 / m)) * .X)

/-- **The values of the Euler class**: with those of the bundles of the charts they give the Euler
classes of the duals of the Hodge bundles. -/
theorem eval_sidesEuler_mul (t : ℂ) : (sidesEuler X hg hm).eval (algebraMap ℂ _ t) *
      ∏ v, evenPullback ⟨fun x => x v, continuous_apply v⟩ (((X v).bundle.evenEuler
        (X v).weight_pos (hg v)).eval (algebraMap ℂ _ ((if v.isRight then -t else t) / m))) =
    algebraMap ℂ _ ((∑ i, r (.inl i))! * t ^ (∑ i, r (.inl i)) *
      ((∑ i, r (.inr i))! * (-t) ^ (∑ i, r (.inr i)))) *
      ∏ v, evenPullback ⟨fun x => x v, continuous_apply v⟩
        (dualHodgeClass (g v) (n v) (if v.isRight then -t else t)) := by
  have h0 := eval_familyEuler_mul (fun i => X (.inl i)) (fun i => hg _) hm
    (⟨fun x i => x (.inl i), by fun_prop⟩ : C(∀ v, Moduli (g v) (n v), _)) t
  have h1 := eval_familyEuler_mul (fun i => X (.inr i)) (fun i => hg _) hm
    (⟨fun x i => x (.inr i), by fun_prop⟩ : C(∀ v, Moduli (g v) (n v), _)) (-t)
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, sidesEuler, eval_mul, eval_comp, eval_comp,
    map_mul, mul_mul_mul_comm, mul_mul_mul_comm (algebraMap ℂ _ _)]
  simp only [eval_mul, eval_C, eval_X, ← map_mul, div_mul_eq_mul_div, one_mul, neg_one_mul,
    Sum.isRight_inl, Sum.isRight_inr, if_true, Bool.false_eq_true, if_false]
  exact congrArg₂ (· * ·) h0 h1

end VertexChart

end GromovWitten
