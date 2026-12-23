/-
Readings of lasagna algebras from the formula for arbitrary links.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.OfTreeFormula
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.RowProduct
import Canon.Lemmas.Lasagna.DiagramReindex

/-!
# From the formula for arbitrary links to readings

The map of a lasagna diagram with arbitrary links is given by a tree and by isotopies of the spheres
that make the links vertical.  Where the links are vertical already the isotopies may be constant,
and the product of the classes is unique.  So the formula for arbitrary links contains the one for
vertical links, which makes the identifications a reading.

## Main results

* `FurtherTheory.TreeChart.isReading_of_formula`: **the formula gives readings.**
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **The formula for arbitrary links gives readings**: natural identifications that turn the map of
every lasagna diagram cut open along a tree into the map of a movie after a product of the classes,
whichever isotopies make the links vertical, read the lasagna algebra as foam homology. -/
theorem isReading_of_formula (hn : IsTransportNatural A e)
    (h : ∀ (n : ℕ) (L K : Fin n → SphereLink) (T M : SphereLink) (D : Lasagna.Diagram L T)
      (g : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hg : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i))
      (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
      (hL : ∀ i, (L i).IsMappedTo (g i) (K i)) (hT : T.IsMappedTo g₀ M)
      (X : Fin n → DrawnLink) (Y : Fin (n + 1) → DrawnLink) (Z : DrawnLink)
      (hX : ∀ i, IsVerticalLink (K i) (X i).link) (hZ : IsVerticalLink M Z.link)
      (Φ : Space × ℝ → EuclideanSpace ℝ (Fin 4)) (S : LinkCobordism (Y (Fin.last n)).link Z.link)
      (f : KhR N k (Y (Fin.last n)).diagram →ₗ[k] KhR N k Z.diagram),
      (∀ i, ∃ G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) ∧
        (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = g i x) →
      (∃ G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) ∧
        (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = g₀ x) →
      IsTreeChart D X g g₀ Φ → IsRow X Y → IsCobordismIn D Φ S →
      IsMovieMap N k (Y (Fin.last n)) Z S f →
      ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        ∃ y : ∀ j, KhR N k (Y j).diagram,
          IsRowProduct N k (fun i => (e (X i) (K i) (hX i) (d i)
            (A.transport (g i) (hg i) (L i) (K i) (hL i) (d i) (v i))).1) y ∧
          (e Z M hZ _ (A.transport g₀ hg₀ T M hT _ (A.evaluate D d v))).1 =
            f (y (Fin.last n))) :
    IsReading A e := by
  refine isReading_of_treeFormula hn fun n L T D X Y Z hX hZ Φ S f hΦ hY hS hf d v y hy => ?_
  have hid := (Manifold.sphereOrientation 3).preserves_diffeomorph_refl
  have hG : ∃ G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = Diffeomorph.refl (𝓡 3) _ ∞ x :=
    ⟨fun _ => Diffeomorph.refl _ _ ∞, contMDiff_snd, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', hy', hval⟩ := h n L L T T D _ _ (fun _ => hid) hid (fun i => (L i).isMappedTo_refl)
    T.isMappedTo_refl X Y Z hX hZ Φ S f (fun _ => hG) hG hΦ hY hS hf d v
  simp only [A.transport_refl'] at hy' hval
  rw [isRowProduct_unique hY hy hy', hval]

end FurtherTheory.TreeChart

end
