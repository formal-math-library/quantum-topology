/-
The Euler classes of the deformations and automorphisms of curves that are put together along a
graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.MarkBundle
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionBundle

/-!
# Deformations and automorphisms of joined curves

The curves that are put together along a graph are given by the curves at its vertices.  Their
deformations and infinitesimal automorphisms, without those that a torus fixes, form the bundles
`defBundle` and `autBundle`.  Their Euler classes are products over the vertices.

## Main definitions

* `GromovWitten.CurveGraph.slotClass`: the cotangent line classes of the curve at a vertex.
* `GromovWitten.CurveGraph.nodeTerm`: the smoothings of the nodes at a vertex.
* `GromovWitten.CurveGraph.markTerm`: the cotangent line classes of the joined curve.

## Main results

* `GromovWitten.CurveGraph.eulerClass_defBundle`, `GromovWitten.CurveGraph.eulerClass_autBundle`,
  `GromovWitten.CurveGraph.neg_eulerClass_markBundle`.
-/

open Finset FurtherTheory FurtherNotions StableNodalCurve StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (TorusBundle psiAt prod_coe_eq)

variable {V E : Type} [DecidableEq V] {n : ℕ} (Γ : CurveGraph V E n)

/-- The cotangent line class of the curve at a vertex, at the end of an edge or a marked point. -/
def slotClass (v : V) (x : E × Bool ⊕ Fin n) : evenRing (Moduli (Γ.genus v) (Γ.numPoints v)) :=
  psiAt _ _ (Γ.place x)

theorem isUnit_sub_slotClass {z : ℂ} (hz : z ≠ 0) (v : V) (x : E × Bool ⊕ Fin n) :
    IsUnit (algebraMap ℂ _ z - Γ.slotClass v x) := by
  rw [sub_eq_add_neg]
  refine IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ?_) ?_ (Commute.all _ _)
  · rw [slotClass, psiAt]
    split_ifs
    · exact ⟨_, Subtype.ext (DeligneMumford.psi_pow_eq_zero _ (Nat.lt_succ_self _))⟩
    · exact IsNilpotent.zero
  · exact (IsUnit.mk0 z hz).map _

variable [Fintype E] (c : E → ℂ)

/-- The part of a vertex in the Euler class of the deformations: the smoothings of the nodes at the
edges that end there. -/
def nodeTerm (v : V) : evenRing (Moduli (Γ.genus v) (Γ.numPoints v)) :=
  if Γ.IsPoint v then
    algebraMap ℂ _ (if (Γ.edgeEnds v).card = 2 then ∑ s ∈ Γ.edgeEnds v, endWeight c s else 1)
  else ∏ s ∈ Γ.edgeEnds v, (algebraMap ℂ _ (endWeight c s) - Γ.slotClass v (.inl s))

/-- The cotangent line class of the joined curve at a marked point `y` of a vertex. -/
def markTerm (v : V) (y : Fin n) : evenRing (Moduli (Γ.genus v) (Γ.numPoints v)) :=
  if Γ.IsPoint v then algebraMap ℂ _ (-∑ s ∈ Γ.edgeEnds v, endWeight c s)
  else Γ.slotClass v (.inr y)

/-- The cotangent line class at a marked point is minus the Euler class of the tangent lines. -/
theorem neg_eulerClass_markBundle (y : Fin n) :
    -(Γ.markBundle c y).eulerClass Γ.two_lt_numPoints =
      Γ.atVertex (Γ.mark y) (Γ.markTerm c (Γ.mark y) y) := by
  by_cases hy : Γ.IsPoint (Γ.mark y)
  · rw [eulerClass_markBundle_of_isPoint hy, markTerm, if_pos hy, AlgHom.commutes, map_neg]
  · have h1 : Γ.place (.inr y) < Γ.numPoints (Γ.mark y) := place_lt hy
    rw [eulerClass_markBundle_of_not_isPoint hy, neg_neg, markTerm, if_neg hy, slotClass, psiAt,
      dif_pos h1]

variable [Fintype V]

/-- The **Euler class of the deformations** of the joined curves that the torus moves. -/
theorem eulerClass_defBundle :
    (Γ.defBundle c).eulerClass Γ.two_lt_numPoints = ∏ v, Γ.atVertex v (Γ.nodeTerm c v) := by
  have h1 (s : Γ.CurveEnd) : (TorusBundle.single (Γ.slotVertex (.inl s.1))
      (tangentBundle (endMark s)) (Γ.nodeWeight c (.inl s))).eulerClass Γ.two_lt_numPoints =
      Γ.atVertex (Γ.slotVertex (.inl s.1)) (algebraMap ℂ _ (endWeight c s.1) -
        Γ.slotClass _ (.inl s.1)) := by
    rw [TorusBundle.eulerClass_single, eulerAt_tangentBundle, slotClass, psiAt,
      dif_pos (place_lt s.2)]
    rfl
  rw [defBundle, TorusBundle.eulerClass_sum, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_pi,
    prod_congr rfl fun s _ => h1 s]
  simp only [TorusBundle.eulerClass_line, nodeWeight, Sum.elim_inr]
  rw [prod_coe_eq (fun s : E × Bool => ¬ Γ.IsPoint (Γ.slotVertex (.inl s))) fun s =>
      Γ.atVertex (Γ.slotVertex (.inl s)) (algebraMap ℂ _ (endWeight c s) -
        Γ.slotClass (Γ.slotVertex (.inl s)) (.inl s)),
    prod_coe_eq (fun v => Γ.IsPoint v ∧ (Γ.edgeEnds v).card = 2) fun v =>
      algebraMap ℂ _ (∑ s ∈ Γ.edgeEnds v, endWeight c s),
    ← prod_fiberwise univ fun s => Γ.slotVertex (.inl s), ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  have h2 (s : E × Bool) (hs : s ∈ ({s | Γ.slotVertex (.inl s) = v} : Finset _)) :
      (if ¬ Γ.IsPoint (Γ.slotVertex (.inl s)) then Γ.atVertex (Γ.slotVertex (.inl s))
        (algebraMap ℂ _ (endWeight c s) - Γ.slotClass _ (.inl s)) else 1) =
      if ¬ Γ.IsPoint v then Γ.atVertex v (algebraMap ℂ _ (endWeight c s) - Γ.slotClass v (.inl s))
        else 1 := by
    obtain rfl := (mem_filter.1 hs).2
    rfl
  rw [prod_congr rfl h2, nodeTerm]
  by_cases hv : Γ.IsPoint v
  · simp only [hv, not_true, if_false, prod_const_one, one_mul, true_and, if_true, AlgHom.commutes]
    split_ifs
    exacts [rfl, (map_one _).symm]
  · simp only [hv, not_false_iff, if_true, false_and, if_false, mul_one, map_prod]
    rfl

variable {Γ} in
/-- The **Euler class of the infinitesimal automorphisms** of the joined curves that the torus
moves: the spheres whose end is not a special point have one more. -/
theorem eulerClass_autBundle (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) :
    (Γ.autBundle c).eulerClass Γ.two_lt_numPoints = ∏ v, algebraMap ℂ _
      (if Γ.IsPoint v ∧ (Γ.slots v).length = 1 then ∑ s ∈ Γ.edgeEnds v, endWeight c s else 1) := by
  rw [autBundle, TorusBundle.eulerClass_pi]
  simp only [TorusBundle.eulerClass_line]
  rw [prod_coe_eq (fun s : E × Bool => Γ.IsPoint (Γ.slotVertex (.inl s)) ∧
      (Γ.slots (Γ.slotVertex (.inl s))).length = 1) fun s => algebraMap ℂ _ (endWeight c s),
    ← prod_fiberwise univ fun s => Γ.slotVertex (.inl s)]
  refine prod_congr rfl fun v _ => ?_
  have h2 (s : E × Bool) (hs : s ∈ ({s | Γ.slotVertex (.inl s) = v} : Finset _)) :
      (if Γ.IsPoint (Γ.slotVertex (.inl s)) ∧ (Γ.slots (Γ.slotVertex (.inl s))).length = 1
        then algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (Γ.numPoints v))) (endWeight c s)
          else 1) = if Γ.IsPoint v ∧ (Γ.slots v).length = 1 then
            algebraMap ℂ _ (endWeight c s) else 1 := by
    rw [(mem_filter.1 hs).2]
  rw [prod_congr rfl h2]
  split_ifs with hv
  · obtain ⟨s, hs⟩ := hpt v hv.1
    have h3 : Γ.edgeEnds v = {s} := by
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hv.2
      refine eq_singleton_iff_unique_mem.2 ⟨mem_edgeEnds.2 hs, fun s' hs' => ?_⟩
      have h4 (s : E × Bool) (hs : Γ.slotVertex (.inl s) = v) : .inl s = y :=
        List.mem_singleton.1 (hy ▸ mem_slots.2 hs)
      exact Sum.inl_injective ((h4 s' (mem_edgeEnds.1 hs')).trans (h4 s hs).symm)
    change ∏ s ∈ Γ.edgeEnds v, _ = _
    rw [h3, prod_singleton, sum_singleton]
  · rw [prod_const_one, map_one]

end GromovWitten.CurveGraph
