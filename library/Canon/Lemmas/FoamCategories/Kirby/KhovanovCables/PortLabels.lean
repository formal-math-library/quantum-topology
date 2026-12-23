/-
Functions on the components over composed smoothings.
-/
import Canon.Lemmas.BarNatan.CurveLabel
import Canon.Lemmas.FoamCategories.Kirby.DottedRigidity

/-!
# Functions on the components over composed smoothings

Smoothings are placed into the holes of an arc diagram without closed arcs.  Functions on their
components that agree at the ends of the arcs give a function on the components of the result.

## Main results

* `FoamCat.exists_portLabel`
-/

open BarNatan

namespace FoamCat

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks N)

/-- **Functions on the components of smoothings in the holes** that agree along the arcs are one
function on the components of the composed smoothing. -/
theorem exists_portLabel (hD : D.IsDrawable) (hl : D.loops = 0) (O : ∀ i, Smoothing (ks i))
    {α : Type*} (f : ArcEnd ι ks N → α) (hf : ∀ x, f (D.pair x) = f x)
    (G : ∀ i, Port (O i) (O i) → α)
    (hG : ∀ i x y, (Cobordism.id (O i)).rel.r x y → G i x = G i y)
    (hfG : ∀ i p, f (.inr ⟨i, p⟩) = G i (.inl p)) :
    ∃ g : Port (D.smoothing O) (D.smoothing O) → α,
      (∀ x y, (Cobordism.id (D.smoothing O)).rel.r x y → g x = g y) ∧
      ∀ i p, ∃ x, D.dotMap (dotInHole O i p) = dotAt (D.smoothing O) x ∧ g x = G i p := by
  have h₂ : ∀ i p, f (Sum.inr ⟨i, (O i).pair p⟩) = f (Sum.inr ⟨i, p⟩) := fun i p => by
    rw [hfG, hfG]
    exact (hG i _ _ ((Cobordism.id (O i)).rel_pair p)).symm
  let Φ : D.IdCurve O → α := Sum.elim
    (Quotient.lift (fun z => f (ArcDiagram.seamEnd z)) fun _ _ h => D.apply_seamEnd_eq O f hf h₂ h)
    (Sum.elim (fun l => absurd l.isLt (by omega)) fun l => G l.1 (.inr (.inl l.2)))
  have hΦ : ∀ i p, Φ (D.idCurve O (D.holePort O O i p)) = G i p := by
    rintro i (p | l | l)
    · exact hfG i p
    · rfl
    · exact hG i _ _ rfl
  have hglue : ∀ {u v}, (D.mapGlue fun i => Cobordism.id (O i)).r u v →
      Φ (D.idCurve O u) = Φ (D.idCurve O v) := fun h =>
    Relation.EqvGen.eq_of_forall_eq (fun u => Φ (D.idCurve O u))
      (fun u v huv => congrArg Φ (ArcDiagram.idCurve_eq_of_mapAdj D (hD.smoothing_pair O) huv)) h
  refine ⟨fun x => Φ (D.idCurve O (D.outPort O O x)),
    fun x y h => hglue (ArcDiagram.mapGlue_id_of_idLabel_eq D h), fun i p => ?_⟩
  obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort (fun i => Cobordism.id (O i)) (D.holePort O O i p)
  exact ⟨x, dotMap_dotInHole D hD O ((D.mapGlue _).symm hx), (hglue hx).symm.trans (hΦ i p)⟩

end FoamCat
