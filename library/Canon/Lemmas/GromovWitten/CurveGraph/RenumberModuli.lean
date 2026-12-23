/-
What new numbers do to the curves at the vertices of a curve graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Renumber
import Canon.Lemmas.GromovWitten.FixedMaps.GraphAutomorphisms

/-!
# Renumberings and the curves at the vertices

A renumbering of a curve graph permutes the moduli spaces of the curves at its vertices, and gives
the marked points of these curves new numbers.

## Main definitions

* `GromovWitten.CurveGraph.IsRenumbering.homeomorph`: what a renumbering does to the curves.

## Main results

* `GromovWitten.CurveGraph.IsRenumbering.homeomorph_trans`: one renumbering after the other.
-/

open Function StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)
open FixedMaps (relabelModuli)

namespace CurveGraph

variable {V V' V'' E E' E'' : Type} {n : ℕ} [DecidableEq V] [DecidableEq V'] [DecidableEq V'']

/-- A vertex that is a point has genus zero, if something lies there. -/
theorem genus_eq_zero_of_isPoint {Γ : CurveGraph V E n} {x : E × Bool ⊕ Fin n}
    (hx : Γ.IsPoint (Γ.slotVertex x)) : Γ.genus (Γ.slotVertex x) = 0 := by
  have := List.length_pos_of_mem (mem_slots.2 (rfl : Γ.slotVertex x = _))
  rw [IsPoint] at hx
  omega

/-- The curve at a vertex that is a point has no moduli, if the genus is zero. -/
theorem subsingleton_moduli {Γ : CurveGraph V E n} {v : V} (hv : Γ.IsPoint v)
    (hg : Γ.genus v = 0) : Subsingleton (Moduli (Γ.genus v) (Γ.numPoints v)) := by
  rw [hg, numPoints, if_pos hv]
  exact subsingleton_moduli_zero_three

namespace IsRenumbering

variable {ρ : Renumbering V E V' E'} {σ : Renumbering V' E' V'' E''} {Γ : CurveGraph V E n}
  {Γ' : CurveGraph V' E' n} {Γ'' : CurveGraph V'' E'' n} (hρ : IsRenumbering ρ Γ Γ')
  (hσ : IsRenumbering σ Γ' Γ'')

/-- What a renumbering does to the curves at the vertices: the moduli spaces are permuted, and the
marked points get new numbers. -/
def homeomorph : (∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) ≃ₜ
    ∀ v, Moduli (Γ'.genus v) (Γ'.numPoints v) :=
  Homeomorph.piCongr ρ.vertex fun v => relabelModuli (hρ.genus v).symm (hρ.label v)

theorem homeomorph_apply (x : ∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) (v : V) :
    hρ.homeomorph x (ρ.vertex v) = relabelModuli (hρ.genus v).symm (hρ.label v) (x v) :=
  Equiv.piCongr_apply_apply _ _ _ _

/-- **One renumbering after the other**, if the vertices that are points have genus zero. -/
theorem homeomorph_trans (hpt : ∀ v, Γ.IsPoint v → Γ.genus v = 0)
    (x : ∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) :
    (hρ.trans hσ).homeomorph x = hσ.homeomorph (hρ.homeomorph x) := by
  ext1 w
  obtain ⟨w, rfl⟩ := σ.vertex.surjective w
  obtain ⟨v, rfl⟩ := ρ.vertex.surjective w
  rw [homeomorph_apply, homeomorph_apply, FixedMaps.relabelModuli_trans]
  refine ((hρ.trans hσ).homeomorph_apply x v).trans ?_
  by_cases hv : Γ.IsPoint v
  · have := subsingleton_moduli hv (hpt v hv)
    exact (relabelModuli ((hρ.trans hσ).genus v).symm
      ((hρ.trans hσ).label v)).symm.injective.subsingleton.elim _ _
  · refine congrArg (fun τ => relabelModuli ((hρ.trans hσ).genus v).symm τ (x v))
      ((hρ.trans hσ).label_eq hv fun x s hs => ?_)
    rw [Renumbering.slot_trans]
    exact (hσ.getElem?_slots_label (mt hρ.isPoint_iff.1 hv) _ _).2
      ((hρ.getElem?_slots_label hv x s).2 hs)

/-- The renumbering that changes nothing keeps the curves. -/
theorem homeomorph_refl (hpt : ∀ v, Γ.IsPoint v → Γ.genus v = 0)
    (x : ∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) :
    (IsRenumbering.refl Γ).homeomorph x = x :=
  (IsRenumbering.refl Γ).homeomorph.injective
    ((IsRenumbering.refl Γ).homeomorph_trans (.refl Γ) hpt x).symm

end IsRenumbering

end CurveGraph

end GromovWitten
