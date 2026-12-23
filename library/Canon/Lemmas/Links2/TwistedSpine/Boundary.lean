/-
The boundary maps of the dual spine with twisted coefficients compose to zero.
-/
import Canon.Published2.TwistedSpine.Boundary
import Mathlib.Tactic.Abel

/-!
# The boundary maps of the dual spine

At every vertex of the spine the six discs enter and leave through its four edges, each disc once in
either way, so the boundary of the boundary of a chain on the discs vanishes.

* `Published2.TwistedSpine.faceBoundary_edgeBoundary`: the boundary maps compose to zero.
-/

universe u v w

open TuraevViro

namespace Published2.TwistedSpine

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type v} [Ring R]
  {V : T.Tet → Type w} [∀ t, AddCommGroup (V t)] [∀ t, Module R (V t)]

section Transport

variable {A : ∀ f : T.Face, V (T.side (f, false)).1 ≃ₗ[R] V (T.side (f, true)).1}
  {Y : ∀ t, Fin 4 → Fin 4 → V t} (hY : Y ∈ edgeChains A)
include hY

/-- The coefficients of the discs at a vertex of the spine cancel. -/
theorem sum_edgeChain (t : T.Tet) : ∑ d, ∑ b, Y t b d = 0 := by
  simp only [Fin.sum_univ_four, hY.1]
  rw [hY.2.1 t 0 1, hY.2.1 t 0 2, hY.2.1 t 0 3, hY.2.1 t 1 2, hY.2.1 t 1 3, hY.2.1 t 2 3]
  abel

/-- The transport of the coefficient of a disc that leaves through a face. -/
theorem transport_edgeChain (f : T.Face) (b : Fin 4) :
    A f (Y (T.side (f, false)).1 b (T.side (f, false)).2) =
      -Y (T.side (f, true)).1 (T.perm f b) (T.side (f, true)).2 := by
  by_cases hb : b = (T.side (f, false)).2
  · rw [hb, T.perm_apex, hY.1, hY.1, map_zero, neg_zero]
  · rw [← hY.2.2 f b hb, hY.2.1]

/-- The transport of the coefficient of a disc that enters through a face. -/
theorem transport_edgeChain_symm (f : T.Face) (b : Fin 4) :
    A f (Y (T.side (f, false)).1 (T.side (f, false)).2 ((T.perm f).symm b)) =
      Y (T.side (f, true)).1 b (T.side (f, true)).2 := by
  rw [hY.2.1, map_neg, transport_edgeChain hY, neg_neg, Equiv.apply_symm_apply]

end Transport

variable (A : Coefficients T R V)

/-- The boundary of a chain on the edges of the spine. -/
theorem faceBoundary_eq_sum [DecidableEq T.Tet] (X : ∀ f : T.Face, V (T.side (f, false)).1) :
    faceBoundary A X = ∑ f, (Pi.single (T.side (f, true)).1 (A.transport f (X f)) -
      Pi.single (T.side (f, false)).1 (X f)) := by
  simp only [faceBoundary, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply,
    LinearMap.single_apply, LinearEquiv.coe_coe]
  congr!

theorem edgeBoundary_apply (Y : edgeChains A.transport) (f : T.Face) :
    edgeBoundary A Y f = ∑ b, Y.1 (T.side (f, false)).1 b (T.side (f, false)).2 :=
  rfl

/-- The coefficient of the boundary of a chain on the discs, read at the second side of a face. -/
theorem transport_edgeBoundary (Y : edgeChains A.transport) (f : T.Face) :
    A.transport f (edgeBoundary A Y f) =
      -∑ b, Y.1 (T.side (f, true)).1 b (T.side (f, true)).2 := by
  rw [← Equiv.sum_comp (T.perm f), ← Finset.sum_neg_distrib, edgeBoundary_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => transport_edgeChain Y.2 f b

/-- **The boundary maps of the dual spine compose to zero.** -/
theorem faceBoundary_edgeBoundary (Y : edgeChains A.transport) :
    faceBoundary A (edgeBoundary A Y) = 0 := by
  classical
  let P : T.Tet × Fin 4 → ∀ t, V t := fun x => Pi.single x.1 (∑ b, Y.1 x.1 b x.2)
  have hP : ∑ x, P x = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ => ?_
    refine (map_sum (AddMonoidHom.single V t) (fun d => ∑ b, Y.1 t b d) Finset.univ).symm.trans ?_
    rw [sum_edgeChain Y.2, map_zero]
  rw [faceBoundary_eq_sum, ← neg_eq_zero, ← hP, ← Equiv.sum_comp T.side, Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_bool, transport_edgeBoundary, Pi.single_neg]
  show -(-P (T.side (f, true)) - P (T.side (f, false))) = _
  abel

end Published2.TwistedSpine
