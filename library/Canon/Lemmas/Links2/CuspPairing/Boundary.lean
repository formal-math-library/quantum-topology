/-
Fluxes of corner weights against cycles on the cusps of an ideal triangulation.
-/
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies

/-!
# Fluxes of corner weights against cycles

The determinants of the fluxes of corner weights and of a cycle are sums of the weights times the
fluxes of the cycle out of the opposite sides.  For weights that come from the vertices of the cusp
triangulation their total is zero.
-/

namespace Published2.CuspPairing

open Equiv Finset TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A sum over the vertices of a tetrahedron in any order. -/
theorem sum_perm {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) (π : Perm (Fin 4)) :
    ∑ c, f c = f (π 0) + f (π 1) + f (π 2) + f (π 3) := by
  rw [← Equiv.sum_comp π, Fin.sum_univ_four]

/-- In one triangle the determinant is the sum of the weights times the fluxes out of the opposite
sides. -/
theorem det_sideFlux (w ψ : T.Tet → Fin 4 → Fin 4 → ℤ) (hd : ∀ t a, ψ t a a = 0)
    (hs : ∀ t a, ∑ b, ψ t a b = 0) (t : T.Tet) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    T.sideFlux w t (π 0) (π 1) * ψ t (π 0) (π 3) - T.sideFlux w t (π 0) (π 3) * ψ t (π 0) (π 1) =
      -∑ c, w t (π 0) c * ψ t (π 0) c := by
  have h1 := sideFlux_eq w t π hπ
  have h2 : T.sideFlux w t (π 0) (π 3) = w t (π 0) (π 1) - w t (π 0) (π 2) := by
    have h3 := sideFlux_eq w t (π * (swap 1 3 * swap 2 3)) (by
      rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
      rfl)
    have h (i j : Fin 4) (hij : (swap (1 : Fin 4) 3 * swap 2 3 : Perm (Fin 4)) i = j) :
        (π * (swap 1 3 * swap 2 3) : Perm (Fin 4)) i = π j := congrArg π hij
    rwa [h 0 0 (by decide), h 1 3 (by decide), h 2 1 (by decide), h 3 2 (by decide)] at h3
  have h4 := (sum_perm (ψ t (π 0)) π).symm.trans (hs t (π 0))
  rw [hd, zero_add] at h4
  rw [h1, h2, sum_perm _ π, hd]
  linear_combination (w t (π 0) (π 2)) * h4

/-- Every vertex begins three even orderings. -/
theorem sum_even (G : Fin 4 → ℤ) : ∑ π : Perm (Fin 4) with Perm.sign π = 1, G (π 0) = 3 * ∑ a, G a := by
  have h (a : Fin 4) : #{π : Perm (Fin 4) | Perm.sign π = 1 ∧ π 0 = a} = 3 := by
    revert a
    decide +kernel
  rw [← Finset.sum_fiberwise _ (fun π : Perm (Fin 4) => π 0), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter, sum_congr rfl fun π hπ => congrArg G (Finset.mem_filter.1 hπ).2.2,
    sum_const, h]
  simp

/-- The determinants add up to the weights times the fluxes out of the opposite sides. -/
theorem sum_det_sideFlux (w ψ : T.Tet → Fin 4 → Fin 4 → ℤ) (hd : ∀ t a, ψ t a a = 0)
    (hs : ∀ t a, ∑ b, ψ t a b = 0) :
    ∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1, (T.sideFlux w t (π 0) (π 1) * ψ t (π 0) (π 3) -
      T.sideFlux w t (π 0) (π 3) * ψ t (π 0) (π 1)) = -3 * ∑ t, ∑ a, ∑ c, w t a c * ψ t a c := by
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun π hπ => det_sideFlux w ψ hd hs t π (Finset.mem_filter.1 hπ).2,
    sum_neg_distrib, sum_even fun a => ∑ c, w t a c * ψ t a c]
  ring

/-- Weights at the vertices of the cusp triangulation are kept by the gluings. -/
theorem vertexWeight_gluingPerm (u : T.CuspVertex → ℤ) (t : T.Tet) {a b c : Fin 4} (ha : a ≠ b)
    (hc : c ≠ b) : T.vertexWeight u (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) =
      T.vertexWeight u t a c := by
  by_cases hac : a = c
  · subst hac
    simp [vertexWeight]
  · rw [vertexWeight_of_ne u t hac, vertexWeight_of_ne u _ ((T.gluingPerm t b).injective.ne hac),
      ← T.vertexAt_gluingPerm t b a c ha hc hac]

/-- For weights at the vertices of the cusp triangulation the sum of the weights times the fluxes of
a cycle out of the opposite sides is zero. -/
theorem sum_vertexWeight_mul (u : T.CuspVertex → ℤ) {ψ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hψ : ψ ∈ T.peripheralCycles) : ∑ t, ∑ a, ∑ c, T.vertexWeight u t a c * ψ t a c = 0 := by
  have h1 : ∑ x : T.Tet × Fin 4 × Fin 4, (∑ c, if c = x.2.2 then 0 else
      T.vertexWeight u x.1 x.2.1 c) * ψ x.1 x.2.1 x.2.2 = 0 := by
    refine sum_involution (fun x _ => ((T.neighbourSide x.1 x.2.2).1, T.gluingPerm x.1 x.2.2 x.2.1,
      (T.neighbourSide x.1 x.2.2).2)) (fun x _ => ?_) (fun x _ _ h => ?_) (fun _ _ => mem_univ _)
      (fun x _ => ?_)
    · obtain ⟨t, a, b⟩ := x
      by_cases hab : a = b
      · subst hab
        simp [hψ.1, T.gluingPerm_apply_self]
      · dsimp only
        have h2 : ∑ c, (if c = (T.neighbourSide t b).2 then 0 else T.vertexWeight u
            (T.neighbourSide t b).1 (T.gluingPerm t b a) c) =
              ∑ c, if c = b then 0 else T.vertexWeight u t a c := by
          rw [← Equiv.sum_comp (T.gluingPerm t b), ← T.gluingPerm_apply_self]
          refine sum_congr rfl fun c _ => ?_
          by_cases hc : c = b
          · simp [hc]
          · rw [if_neg hc, if_neg ((T.gluingPerm t b).injective.ne hc), vertexWeight_gluingPerm u t hab hc]
        rw [flux_neighbourSide hψ t hab, h2]
        ring
    · exact T.neighbourSide_ne x.1 x.2.2 (Prod.ext (congrArg (fun y => y.1) h)
        (congrArg (fun y => y.2.2) h))
    · obtain ⟨t, a, b⟩ := x
      have h2 := T.neighbourSide_neighbourSide t b
      dsimp only
      rw [h2, T.gluingPerm_neighbourSide, Equiv.symm_apply_apply]
  simp only [Fintype.sum_prod_type] at h1
  rw [← neg_eq_zero, ← h1, ← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h2 (b : Fin 4) : (∑ c, if c = b then 0 else T.vertexWeight u t a c) =
      ∑ c, T.vertexWeight u t a c - T.vertexWeight u t a b := by
    have h3 (c : Fin 4) : (if c = b then 0 else T.vertexWeight u t a c) =
        T.vertexWeight u t a c - if c = b then T.vertexWeight u t a b else 0 := by
      split_ifs with hc
      · rw [hc, sub_self]
      · rw [sub_zero]
    simp only [h3, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [h2, sub_mul, sum_sub_distrib, ← mul_sum, hψ.2.1, mul_zero, zero_sub]

end Published2.CuspPairing
