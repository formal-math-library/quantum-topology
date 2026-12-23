/-
Two families of curves and the maps of cut necks.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Curves
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Insert

/-!
# Two families of curves and cut necks

The shape of two families of plane curves is the union of their shapes.  A diagram with one ball
that a neck cuts has in `gl₂` homology the map of the cut diagram dotted at one tip plus that of it
dotted at the other.

## Main results

* `FoamCat.KirbyColour.planarShape_sum_elim`: the shape of two families of curves.
* `Lasagna.TubeNeck.totalMap_eq_add`: the map of a cut neck.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function

noncomputable section

namespace Lasagna.TubeNeck

open FoldModel (neckLink)

attribute [local instance] optionOrder

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {K K' : SphereLink}
  {W S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink}
  {O : Diagram (fun i : Option Unit => i.elim neckLink fun _ => K) K'}
  {D D₀ : Diagram (fun _ : Unit => K) K'}
  {G : Bool → Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'}

/-- **The map of a cut neck.** -/
theorem totalMap_eq_add (hA : A.HasUnlinkValues) (hx : A.IsDot x) (hW : IsTubeModel W)
    (hS : IsDiscsModel S)
    (hD : IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface)
    (hD₀ : IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball) D₀.surface)
    (hG : ∀ b, D₀.IsDottedOn (G b))
    (hc : ∀ b, ((G b).ball none).toFun 0 = (O.ball none).toFun (tipPoint b)) :
    A.totalMap D = A.dotMap (G true) x + A.dotMap (G false) x := by
  refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.lof_eq_of, Theory.dotMap_of,
    Theory.totalMap_of]
  refine (of_evaluate_tube hA hx hW hS hD hD₀ hG hc (fun _ => d) fun _ => v).trans ?_
  congr 3 <;> funext b <;> rcases b with _ | ⟨⟩ <;> rfl

end Lasagna.TubeNeck

namespace FoamCat.KirbyColour


variable {n : ℕ} {κ κ' : Type} {d : ℝ} {comp : κ → Fin n} {comp' : κ' → Fin n}
  {c : κ → ℝ → ℝ × ℝ} {e : κ' → ℝ → ℝ × ℝ}

/-- The shape of two families of curves is the union of their shapes. -/
theorem planarShape_sum_elim :
    planarShape d (Sum.elim comp comp') (Sum.elim c e) =
      planarShape d comp c ∪ planarShape d comp' e := by
  ext q
  constructor
  · rintro ⟨α | β, u, hu, r, hr, h⟩
    exacts [.inl ⟨α, u, hu, r, hr, h⟩, .inr ⟨β, u, hu, r, hr, h⟩]
  · rintro (⟨α, u, hu, r, hr, h⟩ | ⟨β, u, hu, r, hr, h⟩)
    exacts [⟨.inl α, u, hu, r, hr, h⟩, ⟨.inr β, u, hu, r, hr, h⟩]

end FoamCat.KirbyColour

end
