import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Maps of families commute with transport

A map of coCartesian fibrations over an arbitrary base that carries coCartesian edges to
coCartesian edges commutes with associated functors up to natural equivalence.

See more: Lurie, *Higher topos theory*, 5.2.1.

## Main results

* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A map over the base that carries coCartesian edges to such edges commutes with associated
functors up to natural equivalence. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap {X Y S : SSet.{u}} {p : X ⟶ S}
    {q : Y ⟶ S} (hq : IsCoCartesianFibration q) (i : X ⟶ Y) (h : i ≫ q = p)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e))
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hF : IsAssociatedFunctor p f F) {G : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hG : IsAssociatedFunctor q f G) :
    AreNaturallyEquivalent (F ≫ fibreMap i h t) (fibreMap i h s ≫ G) := by
  obtain ⟨m, ⟨hmp, hmc⟩, hm₀, hm₁⟩ := hF
  obtain ⟨n, ⟨hnq, hnc⟩, hn₀, hn₁⟩ := hG
  have hι : ∀ v, fibreMap i h v ≫ (fibre q v).ι = (fibre p v).ι ≫ i := fun v =>
    Subcomplex.lift_ι _ _
  refine Straightening.areNaturallyEquivalent_of_transformations hq f.tgt_eq (G := m ≫ i)
    (G' := fibreMap i h s ▷ Δ[1] ≫ n) ⟨by rw [Category.assoc, h, hmp], fun k => ?_⟩
    ⟨by rw [Category.assoc, hnq, whiskerRight_snd_assoc], fun k => ?_⟩ ?_ ?_ ?_
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hc _ (hmc k)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hnc _
  · rw [ι₀_comp_assoc, hn₀, hι, ← Category.assoc ι₀, hm₀]
  · rw [← Category.assoc, hm₁, Category.assoc, Category.assoc, hι]
  · rw [ι₁_comp_assoc, hn₁, Category.assoc]

end InfinityCat
