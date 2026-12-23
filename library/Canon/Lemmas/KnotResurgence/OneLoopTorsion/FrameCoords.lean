/-
Coordinates of complex fluxes in an integral frame.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.UnimodularFrame
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Canon.ThreeDIndex.Index
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# Coordinates in a frame

A complex flux is a combination of the fluxes of an integral frame.  The coefficient of the flux
out of a triangle is the sum of the flux in that triangle; a cycle has no others than those of
boundaries and of the basic cycles, and the latter are its pairings with the basic cycles.

## Main results

* `TuraevViro.GluedTetrahedra.CuspFrame.exists_coords`: the coordinates.
* `TuraevViro.GluedTetrahedra.CuspFrame.triangle_coord`,
  `TuraevViro.GluedTetrahedra.CuspFrame.cuspPairing_cycle`: their values.
* `TuraevViro.GluedTetrahedra.Decoration.edgeFlux_cuspIncidence`: the ends of a cusp as weights.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The number of ends on a cusp of the edge at two vertices. -/
theorem cuspIncidence_joinEdge (h : T.Cusp) (t : T.Tet) {a b : Fin 4}
    (hab : a ≠ b) : T.cuspIncidence h (T.joinEdge t a b) =
      (if T.cuspAt t a = h then 1 else 0) + if T.cuspAt t b = h then 1 else 0 := by
  have hs : (TetEdge.join a b).1 = {a, b} := by simp [TetEdge.join, TetEdge.mk', hab]
  refine (show T.cuspIncidence h (T.joinEdge t a b) =
    ((TetEdge.join a b).1.filter fun c => T.cuspAt t c = h).card from rfl).trans ?_
  rw [card_filter, hs, sum_pair hab]

/-- Fluxes on different cusps do not pair. -/
theorem cuspPairing_eq_zero_of_disjoint {φ ψ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (h : ∀ t a, (∀ b, φ t a b = 0) ∨ ∀ b, ψ t a b = 0) : T.cuspPairing φ ψ = 0 := by
  rw [cuspPairing, sum_eq_zero fun t _ => sum_eq_zero fun π _ => ?_, zero_div]
  rcases h t (π 0) with h | h <;> simp [h]

/-- The pairing of a combination. -/
theorem cuspPairing_sum_left {α : Type*} (s : Finset α) (c : α → ℂ)
    (φ : α → T.Tet → Fin 4 → Fin 4 → ℂ) (ψ : T.Tet → Fin 4 → Fin 4 → ℂ) :
    T.cuspPairing (∑ i ∈ s, c i • φ i) ψ = ∑ i ∈ s, c i * T.cuspPairing (φ i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact cuspPairing_eq_zero_of_disjoint fun t a => Or.inl fun b => rfl
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, cuspPairing_add_left, cuspPairing_smul_left, ih]

open Classical in
/-- An integral boundary on one cusp is the boundary flux of its weights. -/
theorem complexFlux_boundaryMap (h : T.Cusp) (u : T.CuspPoint h → ℤ) :
    T.complexFlux (T.boundaryMap h u) = T.boundaryFlux fun v =>
      ((if hv : CuspVertex.cusp T v = h then u ⟨v, hv⟩ else 0 : ℤ) : ℂ) := by
  funext t a b
  show ((T.sideFlux (T.vertexWeight _) t a b : ℤ) : ℂ) = T.boundaryFlux _ t a b
  rw [sideFlux, boundaryFlux, Int.cast_sum]
  refine sum_congr rfl fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  obtain ⟨-, rfl, -⟩ := hπ
  rw [vertexWeight_of_ne _ t (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    vertexWeight_of_ne _ t (π.injective.ne (by decide : (0 : Fin 4) ≠ 3)), Int.cast_sub,
    cornerWeight, cornerWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]

namespace Decoration

variable (D : T.Decoration)

/-- The flux of edge weights on the other side of a glued side is the opposite one. -/
theorem edgeFlux_glue (h : T.IsOrientedIdeal) (k : T.Edge → ℂ) (t : T.Tet) {a b : Fin 4}
    (hab : a ≠ b) :
    D.edgeFlux k (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
      -D.edgeFlux k t a b := by
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  have hσ : Perm.sign (T.gluingPerm t (π 1) * π * swap 2 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_mul, hπ, h.sign_gluingPerm, Perm.sign_swap (by decide)]
    rfl
  have h1 := D.edgeFlux_of_even k (T.neighbourSide t (π 1)).1 hσ
  simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, swap_apply_left, swap_apply_right,
    gluingPerm_apply_self] at h1
  have hj : ∀ {i j : Fin 4}, i ≠ 1 → j ≠ 1 → i ≠ j →
      T.joinEdge (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) (π i))
        (T.gluingPerm t (π 1) (π j)) = T.joinEdge t (π i) (π j) := fun hi hj hij =>
    T.joinEdge_neighbourSide (π.injective.ne hij) (π.injective.ne hi) (π.injective.ne hj)
  rw [h1, D.edgeFlux_of_even k t hπ, D.sideLen_glue t (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)), D.sideLen_swap t _ (π 3) (π 2),
    hj (by decide) (by decide) (by decide), hj (by decide) (by decide) (by decide),
    hj (by decide) (by decide) (by decide), joinEdge_symm t (π 3) (π 2)]
  ring

open Classical in
/-- The ends on a cusp as edge weights give twice the side vectors of that cusp. -/
theorem edgeFlux_cuspIncidence (h : T.Cusp) (t : T.Tet) (a b : Fin 4) :
    D.edgeFlux (fun e => (T.cuspIncidence h e : ℂ)) t a b =
      if T.cuspAt t a = h then 2 * D.sideVec t a b else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [D.edgeFlux_self, D.sideVec_self, mul_zero, ite_self]
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  rw [D.edgeFlux_of_even _ t hπ, D.sideVec_of_even t hπ,
    cuspIncidence_joinEdge h t (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    cuspIncidence_joinEdge h t (π.injective.ne (by decide : (0 : Fin 4) ≠ 3)),
    cuspIncidence_joinEdge h t (π.injective.ne (by decide : (2 : Fin 4) ≠ 3))]
  push_cast
  split_ifs <;> ring

open Classical in
/-- The sums of the flux of one edge are its scaled row times the relations. -/
theorem sum_edgeFlux_single (e : T.Edge) (t : T.Tet) (a : Fin 4) :
    ∑ b, D.edgeFlux (Pi.single e 1) t a b =
      D.relCoeff t a * D.scaledRow (fun t j => (T.edgeCount e t j : ℂ)) t := by
  rw [D.sum_edgeFlux]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => congrArg (· * _) ?_)
  rw [← T.sum_mul_edgeCount]
  simp [Pi.single_apply]

end Decoration

namespace CuspFrame

variable (F : T.CuspFrame)

/-- The frame consists of fluxes. -/
theorem isFlux_flux (hT : T.IsTorusCusped) (i : F.Index) :
    (∀ t a, F.flux i t a a = 0) ∧ ∀ t a b, a ≠ b →
      F.flux i (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
        -F.flux i t a b := by
  obtain ⟨h, hh⟩ : ∃ h, F.flux i ∈ T.cuspFluxes h := by
    rcases i with v | x | x
    · exact ⟨_, (boundaryMap_mem hT.1 _).1⟩
    · exact ⟨_, (F.cycle_mem x).1⟩
    · exact ⟨_, F.lift_mem x.1⟩
  exact ⟨hh.1, fun _ _ _ hab => glue_of_mem_cuspFluxes hh hab⟩

open Classical in
/-- The boundary of a free vertex in the frame. -/
theorem complexFlux_flux_inl (v : F.FreeVertex) :
    T.complexFlux (F.flux (.inl v)) = T.boundaryFlux (Pi.single v.1 1) := by
  refine (complexFlux_boundaryMap _ _).trans (congrArg T.boundaryFlux (funext fun w => ?_))
  by_cases hw : w = v.1
  · subst hw
    rw [dif_pos rfl, Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
  · rw [Pi.single_eq_of_ne hw]
    split_ifs with hv
    · rw [Pi.single_eq_of_ne (fun c => hw (congrArg Subtype.val c)), Int.cast_zero]
    · exact Int.cast_zero

/-- **A complex flux is a combination of the frame.** -/
theorem exists_coords (hT : T.IsTorusCusped) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hself : ∀ t a, φ t a a = 0)
    (hglue : ∀ t a b, a ≠ b →
      φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b) :
    ∃ c : F.Index → ℂ, ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ) := by
  classical
  choose k hk using fun x : T.SideIndex => F.exists_combination (Pi.single x 1)
  refine ⟨fun i => ∑ x, T.sideCoords φ x * (k x i : ℂ), fun t a b => ?_⟩
  refine congrFun (congrFun (congrFun (sideCoords_ext (φ := φ) (ψ := fun t a b =>
    ∑ i, (∑ x, T.sideCoords φ x * (k x i : ℂ)) * (F.flux i t a b : ℂ)) ?_ hglue ?_ ?_) t) a) b
  · intro t a
    rw [hself, sum_eq_zero fun i _ => by rw [(F.isFlux_flux hT i).1 t a, Int.cast_zero, mul_zero]]
  · intro t a b hab
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [(F.isFlux_flux hT i).2 t a b hab, Int.cast_neg, mul_neg]
  · funext y
    show T.sideCoords φ y = ∑ i, (∑ x, T.sideCoords φ x * (k x i : ℂ)) * _
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    have h1 : ∀ x, ∑ i, (k x i : ℂ) * ((T.sideCoords (F.flux i) y : ℤ) : ℂ) =
        ((Pi.single x (1 : ℤ) : T.SideIndex → ℤ) y : ℂ) := fun x => by
      rw [← congrFun (hk x) y]
      simp [sideCoords, Finset.sum_apply]
    change _ = ∑ x, ∑ i, T.sideCoords φ x * ((k x i : ℂ) * ((T.sideCoords (F.flux i) y : ℤ) : ℂ))
    simp [← mul_sum, h1, Pi.single_apply]

open Classical in
/-- The sums of a combination in the triangles. -/
theorem sum_combination (hT : T.IsTorusCusped) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    {c : F.Index → ℂ} (hc : ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ))
    (y : T.Tet × Fin 4) : ∑ b, φ y.1 y.2 b = ∑ x : F.FreeTriangle, c (.inr (.inr x)) *
      ((if y = x.1 then 1 else 0) - if y = F.root (T.cuspAt x.1.1 x.1.2) then 1 else 0) := by
  have hcyc : ∀ {h} {ψ : T.Tet → Fin 4 → Fin 4 → ℤ}, ψ ∈ T.cuspCycles h →
      ∑ b, (ψ y.1 y.2 b : ℂ) = 0 := fun hψ =>
    (isCuspCycle_of_mem hψ).map.sum_eq_zero y.1 y.2
  simp only [hc]
  rw [sum_comm, Fintype.sum_sum_type, Fintype.sum_sum_type,
    sum_eq_zero fun v _ => by rw [← mul_sum, show F.flux (.inl v) = T.boundaryMap _ _ from rfl,
      hcyc (boundaryMap_mem hT.1 _), mul_zero], zero_add,
    sum_eq_zero fun x _ => by rw [← mul_sum, show F.flux (.inr (.inl x)) = F.cycle x from rfl,
      hcyc (F.cycle_mem x), mul_zero], zero_add]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  refine congrArg (_ * ·) ?_
  show ∑ b, (F.lift x.1 y.1 y.2 b : ℂ) = _
  rw [← Int.cast_sum, F.sum_lift]
  push_cast
  rfl

open Classical in
/-- The coefficient at a free triangle is the sum there. -/
theorem triangle_coord (hT : T.IsTorusCusped) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    {c : F.Index → ℂ} (hc : ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ))
    (x : F.FreeTriangle) : c (.inr (.inr x)) = ∑ b, φ x.1.1 x.1.2 b := by
  rw [F.sum_combination hT hc, sum_eq_single x]
  · rw [if_pos rfl, if_neg x.2, sub_zero, mul_one]
  · intro y _ hy
    rw [if_neg (fun e => hy (Subtype.ext e.symm)), if_neg, sub_zero, mul_zero]
    intro e
    exact x.2 (by rw [e, F.cuspAt_root])
  · simp

open Classical in
/-- The sums of a flux add up to zero on every cusp. -/
theorem sum_cusp (hT : T.IsTorusCusped) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    {c : F.Index → ℂ} (hc : ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ)) (h : T.Cusp) :
    ∑ y : T.Tet × Fin 4 with T.cuspAt y.1 y.2 = h, ∑ b, φ y.1 y.2 b = 0 := by
  simp only [F.sum_combination hT hc]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [← mul_sum, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp [F.cuspAt_root]

/-- **The pairing of a cycle with the basic cycles of a cusp**: the coefficient at the other one
times their pairing. -/
theorem cuspPairing_cycle (hT : T.IsTorusCusped) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hsum : ∀ t a, ∑ b, φ t a b = 0) {c : F.Index → ℂ}
    (hc : ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ)) (h : T.Cusp) (s : Bool) :
    T.cuspPairing φ (T.complexFlux (F.cycle (h, s))) =
      c (.inr (.inl (h, !s))) *
        T.cuspPairing (T.complexFlux (F.cycle (h, !s))) (T.complexFlux (F.cycle (h, s))) := by
  classical
  have hz : T.IsCuspCycle (T.complexFlux (F.cycle (h, s))) :=
    (isCuspCycle_of_mem (F.cycle_mem (h, s))).map
  have e : φ = ∑ i, c i • T.complexFlux (F.flux i) := by
    funext t a b
    simp [hc, complexFlux, Finset.sum_apply]
  rw [e, cuspPairing_sum_left, Fintype.sum_sum_type, Fintype.sum_sum_type,
    sum_eq_zero (s := (univ : Finset F.FreeTriangle)) fun x _ => by
      rw [F.triangle_coord hT hc x, hsum, zero_mul],
    add_zero, sum_eq_zero fun v _ => by
      rw [show F.flux (.inl v) = T.boundaryMap _ _ from rfl, complexFlux_boundaryMap,
        cuspPairing_boundary hz _ (fun t π hπ => boundaryFlux_of_even _ t hπ), mul_zero],
    zero_add, Fintype.sum_prod_type, sum_eq_single h]
  · rw [Fintype.sum_bool]
    cases s <;>
      simp [show ∀ b, F.flux (.inr (.inl (h, b))) = F.cycle (h, b) from fun b => rfl,
        cuspPairing_self]
  · intro h' _ hne
    refine sum_eq_zero fun b _ => ?_
    rw [show F.flux (.inr (.inl (h', b))) = F.cycle (h', b) from rfl,
      cuspPairing_eq_zero_of_disjoint fun t a => ?_, mul_zero]
    by_cases ha : T.cuspAt t a = h
    · refine Or.inl fun x => ?_
      show ((F.cycle (h', b) t a x : ℤ) : ℂ) = 0
      rw [eq_zero_of_mem_cuspCycles (F.cycle_mem (h', b)) (t := t) (a := a)
          (ha.trans_ne hne.symm) x,
        Int.cast_zero]
    · refine Or.inr fun x => ?_
      show ((F.cycle (h, s) t a x : ℤ) : ℂ) = 0
      rw [eq_zero_of_mem_cuspCycles (F.cycle_mem (h, s)) (t := t) (a := a) ha x, Int.cast_zero]
  · simp

/-- The pairing of the basic cycles of a cusp is a sign. -/
theorem cycle_pairing_sq (hT : T.IsTorusCusped) (h : T.Cusp) :
    T.cuspPairing (T.complexFlux (F.cycle (h, false))) (T.complexFlux (F.cycle (h, true))) ^ 2
      = 1 := by
  rcases cuspPairing_basis hT.1 (F.cycle_mem (h, false)) (F.cycle_mem (h, true)) (F.cycle_span h)
    (F.cycle_ind h) with e | e <;> rw [e] <;> norm_num

end CuspFrame

end TuraevViro.GluedTetrahedra

end
