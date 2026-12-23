/-
Cabling functors along the ribbon tubes of a drawn link.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.ColouredValues
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.LinkFraming
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.RibbonCable
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Models.FurtherNotions.ColouredUnique.Change

/-!
# Cabling functors along ribbon tubes

Let a link be drawn by a framed tangle diagram.  The mirror image of its projection to the plane has
ribbon tubes with the mirrored framing, so the cabling functors of every tube with this framing are
cabling functors of the ribbon tubes.

## Main results

* `FoamCat.KirbyColour.IsKhovanovCablingFunctor.eventually_exists_isRibbon`: the change of tube.
-/

open scoped Manifold Topology
open Filter Diagram

noncomputable section

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- The mirror image has the same self-crossings. -/
theorem overCrossings_mirror_self (D : PlaneDiagram n) (i : Fin n) :
    D.mirror.overCrossings i i = D.overCrossings i i := by
  have h : ∀ D : PlaneDiagram n, D.mirror.overCrossings i i ⊆ D.overCrossings i i := by
    rintro D p ⟨s, t, hs, ht, ho, hu⟩
    have hs' : D i s = p := hs
    have ht' : D i t = p := ht
    have hne : ¬ SameParam i i t s := fun h' => hu ((D.mirror.over_iff_of_sameParam h').2 ho)
    exact ⟨t, s, ht', hs', (D.isOver_xor (ht'.trans hs'.symm) hne).2 ho.2, ho.2⟩
  refine (h D).antisymm ?_
  have h' := h D.mirror
  rwa [D.mirror_mirror] at h'

end Diagram.PlaneDiagram

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {A : Lasagna.Theory.{0} k 2}
  {F : MultilinearFunctor k r}

/-- A cabling functor does not depend on the tube. -/
theorem IsKhovanovCablingFunctor.of_linkingNumber_eq
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {τ : Knot.Tube L} {τ' : Knot.Tube L'}
    (hF : IsKhovanovCablingFunctor A τ F) (h : L.IsotopicB L')
    (hlk : ∀ i, (τ.corePair i).linkingNumber 0 1 = (τ'.corePair i).linkingNumber 0 1) :
    IsKhovanovCablingFunctor A τ' F :=
  ⟨hF.isFoamKhRAlgebra, exists_isCableIso_congr (fun t m p => by simp [cableDegree])
    (hF.toCablingFunctor.of_linkingNumber_eq h hlk).exists_cableIso⟩

/-- **Cabling functors along ribbon tubes**: let the rows of `T` be read off the projection `D` of a
link `L₁` that is isotopic to `L`.  A cabling functor along a tube of the mirror image of `L` with
the mirrored framing is one along every narrow ribbon tube of the mirror image of `L₁`. -/
theorem IsKhovanovCablingFunctor.eventually_exists_isRibbon {T : FramedTangle r [] []}
    {o : (Sliced.toPD T.rows).Orientation} {D : PlaneDiagram r}
    {comp : (Sliced.toPD T.rows).Dart → Fin r} {par : (Sliced.toPD T.rows).Dart → ℝ}
    (hm : (Sliced.toPD T.rows).IsMarking o D comp par)
    (hc : ∀ c i, let g := (Sliced.dartEnds T.rows).getD (4 * c.val + i.val) (0, false, 0)
      ∃ up : Bool, T.strandAtEnd g = some (some (comp (c, i)), up) ∧ o.out (c, i) = (g.2.1 == up))
    {L L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (hL : L.IsotopicB L₁)
    (hD : D.IsProjectionOf L₁) {τ : Knot.Tube L.mirror}
    (hτ : ∀ i, (τ.corePair i).linkingNumber 0 1 = -T.framing i)
    (hF : IsKhovanovCablingFunctor A τ F) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ τ₁ : Knot.Tube L₁.mirror,
      τ₁.IsRibbon ε ∧ IsKhovanovCablingFunctor A τ₁ F := by
  filter_upwards [Knot.eventually_exists_isRibbon hD.mirror.deriv_horizontal,
    Knot.Tube.IsRibbon.eventually_linkingNumber_corePair hD.mirror] with ε ⟨τ₁, hτ₁⟩ hlk
  refine ⟨τ₁, hτ₁, hF.of_linkingNumber_eq hL.mirror fun i => ?_⟩
  rw [hτ, hlk τ₁ hτ₁ i, ← T.finsum_overCrossings_eq_framing hm hc i, D.overCrossings_mirror_self,
    ← finsum_mem_neg_distrib]
  · simp only [D.localWrithe_mirror]
  · exact D.finite_crossings.subset (D.overCrossings_subset i i)

end FoamCat.KirbyColour

end
