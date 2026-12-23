/-
The scaled gluing matrix of shapes with positive imaginary parts is regular.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.FrameCoords
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.TetDet
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SideShape
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.OneLoopValue
import Canon.Lemmas.LinearAlgebra.SquareDet
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# Regularity of the scaled gluing matrix

A combination of the scaled rows that vanishes has no loop in it, as the loops are translations
of their cusps and the edges have none.  The combinations of edge rows form an isotropic space,
so the sum of the areas `|N₀ - N₁|² Im z` of a vanishing one is zero.  So all its values on a
tetrahedron agree, it comes from labels of the cusps, and the omitted edges show that it is zero.

## Main results

* `TuraevViro.GluedTetrahedra.sum_pairWeight_wedge`: edge rows are isotropic.
* `TuraevViro.GluedTetrahedra.Decoration.det_scaledMatrix_ne_zero`: the scaled matrix is regular.
-/

noncomputable section

open Finset Matrix Equiv
open scoped ComplexConjugate

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The antisymmetric product of two edge weights at the two edges from `a` on the side opposite
to `b`. -/
def sideWedge (k k' : T.Edge → ℂ) (t : T.Tet) (a b : Fin 4) : ℂ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b,
    (k (T.joinEdge t a (π 2)) * k' (T.joinEdge t a (π 3)) -
      k (T.joinEdge t a (π 3)) * k' (T.joinEdge t a (π 2)))

theorem sideWedge_of_even (k k' : T.Edge → ℂ) (t : T.Tet) {π : Perm (Fin 4)}
    (hπ : Perm.sign π = 1) :
    sideWedge k k' t (π 0) (π 1) =
      k (T.joinEdge t (π 0) (π 2)) * k' (T.joinEdge t (π 0) (π 3)) -
        k (T.joinEdge t (π 0) (π 3)) * k' (T.joinEdge t (π 0) (π 2)) := by
  rw [sideWedge, Decoration.filter_even π hπ, sum_singleton]

theorem sideWedge_self (k k' : T.Edge → ℂ) (t : T.Tet) (a : Fin 4) :
    sideWedge k k' t a a = 0 := by
  rw [sideWedge, Decoration.filter_self, sum_empty]

/-- **The edge rows are isotropic.** -/
theorem sum_pairWeight_wedge (hO : T.IsOrientedIdeal) (k k' : T.Edge → ℂ) :
    ∑ t, ((T.pairWeight k t 0 - T.pairWeight k t 1) *
        (T.pairWeight k' t 2 - T.pairWeight k' t 1) -
      (T.pairWeight k t 2 - T.pairWeight k t 1) *
        (T.pairWeight k' t 0 - T.pairWeight k' t 1)) = 0 := by
  have key : ∀ t, ∑ a, ∑ b, sideWedge k k' t a b =
      -((T.pairWeight k t 0 - T.pairWeight k t 1) *
          (T.pairWeight k' t 2 - T.pairWeight k' t 1) -
        (T.pairWeight k t 2 - T.pairWeight k t 1) *
          (T.pairWeight k' t 0 - T.pairWeight k' t 1)) := by
    intro t
    let A : T.Edge → T.Edge → ℂ := fun x y => k x * k' y - k y * k' x
    have hv : ∀ π : Perm (Fin 4), Perm.sign π = 1 → ∑ b, sideWedge k k' t (π 0) b =
        A (T.joinEdge t (π 0) (π 2)) (T.joinEdge t (π 0) (π 3)) +
          A (T.joinEdge t (π 0) (π 3)) (T.joinEdge t (π 0) (π 1)) +
          A (T.joinEdge t (π 0) (π 1)) (T.joinEdge t (π 0) (π 2)) := by
      intro π hπ
      rw [Decoration.sum_eq_cyclic π _ (sideWedge_self k k' t _), sideWedge_of_even k k' t hπ]
      have h1 := sideWedge_of_even k k' t (Decoration.even_cycle π hπ).1
      have h2 := sideWedge_of_even k k' t (Decoration.even_cycle π hπ).2
      simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
        show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
        show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
        show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide,
        show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 0 = 0 by decide,
        show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 1 = 3 by decide,
        show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 2 = 1 by decide,
        show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = 2 by decide] at h1 h2
      rw [h1, h2]
    have e0 := hv 1 (by decide)
    have e1 := hv (swap 0 1 * swap 2 3) (by decide)
    have e2 := hv (swap 0 2 * swap 1 3) (by decide)
    have e3 := hv (swap 0 3 * swap 1 2) (by decide)
    simp [A, Perm.mul_apply, swap_apply_def] at e0 e1 e2 e3
    simp [Fin.sum_univ_four] at e0 e1 e2 e3 ⊢
    rw [e0, e1, e2, e3]
    simp only [pairWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Decoration.joinEdge_symm t 1 0, Decoration.joinEdge_symm t 2 0,
      Decoration.joinEdge_symm t 3 0, Decoration.joinEdge_symm t 2 1,
      Decoration.joinEdge_symm t 3 1, Decoration.joinEdge_symm t 3 2]
    ring
  have h := sum_eq_zero_of_glue (R := ℂ) (fun t a b => sideWedge k k' t a b)
    (sideWedge_self k k') fun t a b hab => by
      obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
      have hσ : Perm.sign (T.gluingPerm t (π 1) * π * swap 2 3) = 1 := by
        rw [Perm.sign_mul, Perm.sign_mul, hπ, hO.sign_gluingPerm, Perm.sign_swap (by decide)]
        rfl
      have h1 := sideWedge_of_even k k' (T.neighbourSide t (π 1)).1 hσ
      simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide, swap_apply_left, swap_apply_right,
        gluingPerm_apply_self] at h1
      have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
      rw [h1, sideWedge_of_even k k' t hπ,
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide))]
      ring
  simp only [key, sum_neg_distrib, neg_eq_zero] at h
  exact h

namespace Decoration

variable (D : T.Decoration)

/-- The scaled combination of edge rows. -/
theorem scaledRow_pairWeight (k : T.Edge → ℂ) (t : T.Tet) :
    D.scaledRow (T.pairWeight k) t =
      ∑ x, k x * D.scaledRow (fun t j => (T.edgeCount x t j : ℂ)) t := by
  simp only [scaledRow, mul_sum, ← T.sum_mul_edgeCount k, sum_mul, mul_assoc]
  exact sum_comm

open Classical in
/-- **The scaled gluing matrix is regular** for shapes with positive imaginary parts, loops with
translations and omitted edges with a regular incidence with the cusps. -/
theorem det_scaledMatrix_ne_zero {ι : Type*} [Fintype ι] (hO : T.IsOrientedIdeal)
    {z : T.Tet → ℂ} (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2))
    (him : ∀ t, 0 < (z t).im) (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop)
    (c : ι ≃ T.Cusp) (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (htr : ∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0)
    (hinc : (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet ≠ 0) :
    (D.scaledMatrix e r L).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  let k : T.Edge → ℂ := fun x => if e.symm x ∈ univ.map r then 0 else y (e.symm x)
  have hkr : ∀ m, k (e (r m)) = 0 := fun m => by simp [k]
  have hrow : ∀ t, D.scaledRow (T.pairWeight k) t +
      ∑ m, y (r m) * D.scaledRow (fun t j => ((L m).cornerCount t j : ℂ)) t = 0 := by
    intro t
    have h : ∑ i, y i * D.scaledMatrix e r L i t = 0 := congrFun hy t
    rw [← h, D.scaledRow_pairWeight, ← Equiv.sum_comp e, ← sum_add_sum_compl (univ.map r),
      ← sum_add_sum_compl (univ.map r) (fun i => y i * _), sum_map, sum_map]
    have e1 : ∀ m, D.scaledMatrix e r L (r m) t =
        D.scaledRow (fun t j => ((L m).cornerCount t j : ℂ)) t := fun m => by
      simp [scaledMatrix, gluingMatrix, r.injective.extend_apply]
    have e2 : ∀ i ∈ (univ.map r)ᶜ, k (e i) * D.scaledRow (fun t j => (T.edgeCount (e i) t j : ℂ)) t
        = y i * D.scaledMatrix e r L i t := fun i hi => by
      simp only [mem_compl] at hi
      have : ¬∃ m, r m = i := fun ⟨m, hm⟩ => hi (mem_map.2 ⟨m, mem_univ _, hm⟩)
      simp only [k, e.symm_apply_apply, if_neg hi]
      simp [scaledMatrix, gluingMatrix, Function.extend_apply' _ _ _ this]
    simp only [e1, hkr, zero_mul, sum_const_zero, zero_add, sum_congr rfl e2]
    ring
  -- no loop enters
  have hl : ∀ m, y (r m) = 0 := by
    intro m₀
    have h0 : ∑ t, ∑ a, (if T.cuspAt t a = c m₀ then
        D.relCoeff t a * D.scaledRow (T.pairWeight k) t else 0) = 0 := by
      have h := sum_eq_zero_of_glue (R := ℂ)
        (fun t a b => if T.cuspAt t a = c m₀ then D.edgeFlux k t a b else 0)
        (fun t a => by simp [D.edgeFlux_self]) fun t a b hab => by
          rw [T.cuspAt_neighbourSide hab, D.edgeFlux_glue hO k t hab]
          split_ifs <;> simp
      refine Eq.trans ?_ h
      refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [D.sum_edgeFlux]
    have h1 : ∑ t, ∑ a, (if T.cuspAt t a = c m₀ then D.relCoeff t a * (D.scaledRow
        (T.pairWeight k) t + ∑ m, y (r m) * D.scaledRow (fun t j => ((L m).cornerCount t j : ℂ)) t)
          else 0) = 0 := by simp [hrow]
    have h2 : ∀ t a, (if T.cuspAt t a = c m₀ then D.relCoeff t a * (D.scaledRow
        (T.pairWeight k) t + ∑ m, y (r m) * D.scaledRow (fun t j => ((L m).cornerCount t j : ℂ)) t)
          else 0) = (if T.cuspAt t a = c m₀ then D.relCoeff t a * D.scaledRow (T.pairWeight k) t
            else 0) + ∑ m, y (r m) * (if T.cuspAt t a = c m₀ then
              D.relCoeff t a * D.scaledRow (fun t j => ((L m).cornerCount t j : ℂ)) t else 0) := by
      intro t a
      split_ifs
      · rw [mul_add, mul_sum]
        exact congrArg _ (sum_congr rfl fun m _ => by ring)
      · simp
    simp only [h2, sum_add_distrib, h0, zero_add] at h1
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm] at h1
    simp only [← mul_sum, D.sum_loopRow, hc, c.injective.eq_iff] at h1
    simpa [htr] using h1
  have hk : ∀ t, D.scaledRow (T.pairWeight k) t = 0 := fun t => by simpa [hl] using hrow t
  -- the values on each tetrahedron agree
  set a := fun t => T.pairWeight k t 0 - T.pairWeight k t 1
  set b := fun t => T.pairWeight k t 2 - T.pairWeight k t 1
  have hb : ∀ t, b t = a t * (1 - z t) := fun t => by
    have h2 := D.pairProd_ne_zero t 2
    have hs := D.sum_pairProd t
    have h := hk t
    simp only [scaledRow, Fin.sum_univ_three] at h hs
    simp only [a, b, hz t]
    field_simp
    linear_combination h - T.pairWeight k t 0 * hs
  have hsum := sum_pairWeight_wedge hO k (fun x => conj (k x))
  have hconj : ∀ t j, T.pairWeight (fun x => conj (k x)) t j = conj (T.pairWeight k t j) :=
    fun t j => by simp [pairWeight]
  simp only [hconj, ← map_sub] at hsum
  change ∑ t, (a t * conj (b t) - b t * conj (a t)) = 0 at hsum
  simp only [hb] at hsum
  have hi : ∑ t, Complex.normSq (a t) * (2 * (z t).im) = 0 := by
    have := congrArg Complex.im hsum
    rw [Complex.im_sum, Complex.zero_im] at this
    rw [← this]
    refine sum_congr rfl fun t _ => ?_
    simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
    ring
  have ha : ∀ t, a t = 0 := fun t => by
    have := (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (Complex.normSq_nonneg _)
      (by have := him t; positivity)).1 hi t (mem_univ t)
    simpa [(him t).ne'] using this
  have heq : ∀ t j, T.pairWeight k t j = T.pairWeight k t 1 := by
    intro t j
    fin_cases j
    · exact sub_eq_zero.1 (ha t)
    · rfl
    · exact sub_eq_zero.1 ((hb t).trans (by rw [ha t, zero_mul]))
  -- the labels vanish
  obtain ⟨w, hw⟩ := T.exists_labelling k heq
  let w' : T.Cusp → ℂ := w
  let R : Matrix ι T.Cusp ℂ := Matrix.of fun m h => (T.cuspIncidence h (e (r m)) : ℂ)
  have hRw : R *ᵥ w' = 0 := funext fun m => by
    obtain ⟨t, x, x', hne, he⟩ := T.exists_joinEdge (e (r m))
    have h2 := hw t x x' hne
    rw [← he, hkr, mul_zero] at h2
    simp only [R, Matrix.mulVec, dotProduct, Matrix.of_apply, he, cuspIncidence_joinEdge _ t hne,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib, sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
    exact h2.symm
  have hw0 : w' = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := Rᵀ * R) hinc ?_
    rw [← Matrix.mulVec_mulVec, hRw, Matrix.mulVec_zero]
  have hk0 : k = 0 := funext fun x => by
    obtain ⟨t, x₁, x₂, hne, rfl⟩ := T.exists_joinEdge x
    have h2 := hw t x₁ x₂ hne
    change 2 * k _ = w' (T.cuspAt t x₁) + w' (T.cuspAt t x₂) at h2
    simpa [hw0] using h2
  refine hy0 (funext fun i => ?_)
  by_cases hi : i ∈ univ.map r
  · obtain ⟨m, -, rfl⟩ := mem_map.1 hi
    exact hl m
  · have := congrFun hk0 (e i)
    simp only [k, e.symm_apply_apply, if_neg hi, Pi.zero_apply] at this
    exact this

end Decoration

end TuraevViro.GluedTetrahedra

end
