/-
The complex of a diagram without the weights that are not bounded.
-/
import Canon.Lemmas.FoamCategories.Invariance.DirectComplex
import Canon.Lemmas.FoamCategories.Invariance.FarSlides
import Canon.Lemmas.FoamCategories.Invariance.KilledLayers

/-!
# The complex of a diagram without unbounded weights

The complexes of the layers of a diagram are bounded once the weights that are not `n`-bounded
are killed, so the diagram has a composite complex there.  Every foamation sends it to the complex
of the diagram without turned crossings.

* `FoamCat.killedLayer`: the complex of a layer.
* `FoamCat.killedDiagram`: the complex of a diagram.
* `FoamCat.IsFoamation.nonempty_directComplex_killedDiagram`: **its image is the complex of the
  diagram**.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits KacMoody Diagram.Layered
open scoped ZeroObject

noncomputable section

namespace FoamCat

variable (k : Type u) [Field k] {n : ℕ} (s : ℕ)

/-- The complex of a layer is bounded without the unbounded weights. -/
theorem isBounded_toKilled_layer (l : LinkLayer n) :
    (((toKilled (k := k) n _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (glLayerComplex (k := k) s l)).IsBounded := by
  have single : ∀ {lam mu : Fin (2 * s) → ℤ} (X : GlCompletedHom (k := k) lam mu),
      (((toKilled (k := k) n lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj X)).IsBounded := fun X =>
    (Set.finite_singleton 0).subset fun p hp => by_contra fun hne => hp
      ((toKilled (k := k) n _ _).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X p hne))
  obtain ⟨u, f | x | x | ⟨x, y, over⟩, v⟩ := l
  · exact f.elim
  · exact single _
  · exact single _
  · change (((toKilled (k := k) n _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (if hp : u.length < 2 * s - 1 then glCrossingComplex (k := k) x y over ⟨u.length, hp⟩ _ _
        else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0)).IsBounded
    split
    · rename_i hp
      refine if h : _ then isBounded_toKilled_crossing n x y over ⟨u.length, hp⟩ _ _ h else ?_
      rw [glCrossingComplex, dif_neg h]
      exact single _
    · exact single _

/-- The complex of a layer without the unbounded weights. -/
def killedLayer (l : LinkLayer n) :
    BoundedHomComplex (killedWeight (k := k) n (stageWeight s (l.dom Strand.reverse PEmpty.elim)))
      (killedWeight n (stageWeight s (l.cod Strand.reverse PEmpty.elim))) :=
  killedComplex n (glLayerComplex (k := k) s l) (isBounded_toKilled_layer k s l)

/-- The complex of a diagram without the unbounded weights. -/
def killedDiagram (D : LinkDiagram n) :
    BoundedHomComplex (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))))
      (killedWeight n (stageWeight s ([] : List (Strand n)))) :=
  pathComplex (fun u => killedWeight n (stageWeight s u)) (killedLayer k s) D.1 [] [] D.2

variable {k s} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The complex of a layer is the image of the one without unbounded weights. -/
theorem IsFoamation.nonempty_layerComplex_killedLayer (h : IsFoamation n Φ) (l : LinkLayer n) :
    Nonempty ((layerComplex Φ h.additive h.rickardBounded l).1 ≅
      (h.killedImage (killedLayer k s l)).1) :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The composite complex of a sequence of layers is the image of the one without unbounded
weights. -/
theorem IsFoamation.nonempty_pathComplex_killedLayer (h : IsFoamation n Φ) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (hp : IsTanglePath u ls v),
      Nonempty (HomotopyEquiv
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ h.additive h.rickardBounded) ls u v hp).1
        (h.killedImage (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u))
          (killedLayer k s) ls u v hp)).1)
  | [], u, v, hp => by
    obtain rfl : u = v := hp
    obtain ⟨e⟩ := h.nonempty_killedImage_identity (stageWeight s u)
    exact ⟨.ofIso e.symm⟩
  | l :: ls, u, v, hp => by
    obtain ⟨rfl, hp⟩ := hp
    obtain ⟨e⟩ := h.nonempty_layerComplex_killedLayer l
    obtain ⟨f⟩ := nonempty_pathComplex_killedLayer h ls _ v hp
    obtain ⟨c⟩ := h.nonempty_killedImage_hcompComplex (killedLayer k s l)
      (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u)) (killedLayer k s) ls _ v hp)
    exact ⟨(hcompComplexHomotopyEquiv (.ofIso e) f).trans (.ofIso c)⟩

/-- **The image of the complex without unbounded weights is the complex of the diagram.** -/
theorem IsFoamation.nonempty_directComplex_killedDiagram (h : IsFoamation n Φ)
    (D : LinkDiagram n) :
    Nonempty (HomotopyEquiv (directComplex h D.1 D.2).1
      (h.killedImage (killedDiagram k s D)).1) :=
  h.nonempty_pathComplex_killedLayer D.1 [] [] D.2

end FoamCat

end
