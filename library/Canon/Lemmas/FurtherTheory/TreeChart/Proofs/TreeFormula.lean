/-
The maps of lasagna diagrams that are cut open along a tree.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.RadialDiagram
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.RowInShell
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.RowOfBalls
import Canon.Lemmas.FurtherTheory.TreeChart.RowUnion
import Canon.Lemmas.FurtherTheory.TreeChart.ShellReading

/-!
# The tree formula

In a lasagna algebra that is read as foam homology, every lasagna diagram acts as the source says:
what is left of the ball outside a tree is space times an interval, the surface is a cobordism
there, and the map of the diagram is the map of this cobordism after the product of the classes.

## Main results

* `FurtherTheory.TreeChart.eval_of_isTreeChart`: **the tree formula**.
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **The tree formula.**  The complement of a tree and the balls of a lasagna diagram is space
times an interval, in which the surface is a cobordism from a row of drawn links.  The diagram
sends classes of these links to the value of the map of this cobordism at their product. -/
theorem eval_of_isTreeChart (hA : IsReading A e) {n : ℕ} {L : Fin n → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) {X : Fin n → DrawnLink} {Y : Fin (n + 1) → DrawnLink} {Z : DrawnLink}
    (hX : ∀ i, IsVerticalLink (L i) (X i).link) (hZ : IsVerticalLink T Z.link)
    {Φ : Space × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hΦ : IsTreeChart D X (fun _ => Diffeomorph.refl _ _ ∞) (Diffeomorph.refl _ _ ∞) Φ)
    (hY : IsRow X Y) {S : LinkCobordism (Y (Fin.last n)).link Z.link} (hS : IsCobordismIn D Φ S)
    {f : KhR N k (Y (Fin.last n)).diagram →ₗ[k] KhR N k Z.diagram}
    (hf : IsMovieMap N k (Y (Fin.last n)) Z S f) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) {y : ∀ j, KhR N k (Y j).diagram}
    (hy : IsRowProduct N k (fun i => (e (X i) (L i) (hX i) (d i) (v i)).1) y) :
    (e Z T hZ _ (A.evaluate D d v)).1 = f (y (Fin.last n)) := by
  obtain ⟨M, hM⟩ := exists_isVerticalLink (Y (Fin.last n))
  obtain ⟨hMt, hMf⟩ := tangents_framing_of_isRow hY hX hM
  have hc : (Y (Fin.last n)).link.carrier = ⋃ i, (X i).link.carrier := by
    refine image_injective.2 stereoInv_injective ?_
    rw [← KhovanovStudies.LasagnaOne.carrier_eq_image hM, image_iUnion]
    simp only [← KhovanovStudies.LasagnaOne.carrier_eq_image (hX _), OrientedFramedLink.carrier, hMt,
      image_iUnion]
  obtain ⟨D', K, a, ha, ha', hK, hKK, hcap, hball, hD', hS', hv'⟩ :=
    exists_radialDiagram A D hX hΦ hc hS
  obtain ⟨D₁, E, hrow, hE, hv⟩ := exists_rowInShell A D' ha ha' (fun i => (hK i).1)
    (fun i => (hK i).2.1) (fun i => (hK i).2.2.1) (fun i p hp => by
      rw [KhovanovStudies.LasagnaOne.carrier_eq_image (hX i)] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, (hK i).2.2.2 hx, rfl⟩) hcap hball hM hMt hMf hD' hS'
  rw [← reading_eq_of_of_eq (e Z T hZ) (hv' d v), ← reading_eq_of_of_eq (e Z T hZ) (hv d v),
    hA.shell _ _ _ _ hM hZ S f E hE hf, eval_row hA hrow hKK hX hM hY d v hy]

end FurtherTheory.TreeChart

end
