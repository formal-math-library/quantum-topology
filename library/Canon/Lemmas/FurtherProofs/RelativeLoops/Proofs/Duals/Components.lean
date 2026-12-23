/-
Components of staircases.
-/
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Basic

/-!
# Components of staircases

A component of a staircase is, up to isomorphism, a degenerate simplex on the edge along which it
moves.  So its other edges are degenerate, and they are invertible for the tensor product when the
objects are.

## Main statements

* `FurtherProofs.RelativeLoops.IsStaircase.nonempty_iso_image`: the images of the components.
* `FurtherProofs.RelativeLoops.HasInverse.map`: images of invertible objects are invertible.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram

section HasInverse

variable {P P' : SegalGamma ⥤ Cat.{v, u}} {hP : SegalDiagram P}

/-- An object isomorphic to an invertible object is invertible. -/
theorem HasInverse.of_iso {x x' : gammaLevel P 1} (h : HasInverse hP x) (e : x ≅ x') :
    HasInverse hP x' := by
  obtain ⟨y, ⟨i⟩⟩ := h
  exact ⟨y, ⟨hP.tensorFunctor.mapIso (Iso.prod e.symm (Iso.refl y)) ≪≫ i⟩⟩

/-- A map of diagrams takes invertible objects to invertible objects. -/
theorem HasInverse.map (η : P ⟶ P') (hP' : SegalDiagram P') {x : gammaLevel P 1}
    (h : HasInverse hP x) : HasInverse hP' ((levelFunctor η 1).obj x) := by
  obtain ⟨y, ⟨i⟩⟩ := h
  exact ⟨(levelFunctor η 1).obj y, ⟨tensorMapIso η hP hP' x y ≪≫ (levelFunctor η 1).mapIso i ≪≫
    (unitMapIso η hP hP').symm⟩⟩

end HasInverse

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m))

/-- Images under two maps of labels are images under their composite. -/
theorem mapPoint_mapPoint {m k l : SegalGamma} {g : m ⟶ k} {h : k ⟶ l} {c : m ⟶ l}
    (e : g ≫ h = c) {a : ℕ} (x : levelPoint (W.obj m) a) :
    mapPoint (W.map h) (mapPoint (W.map g) x) = mapPoint (W.map c) x := by
  subst e
  rw [W.map_comp]
  rfl

/-- The edges of an image under a composite are the images of the edges. -/
theorem edgeOf_mapPoint {m k l : SegalGamma} {g : m ⟶ k} {h : k ⟶ l} {c : m ⟶ l}
    (e : g ≫ h = c) {N : ℕ} (x : levelPoint (W.obj m) N) (i j : Fin (N + 1)) :
    edgeOf _ (mapPoint (W.map c) x) i j =
      mapPoint (W.map h) (edgeOf _ (mapPoint (W.map g) x) i j) := by
  rw [IsPinned.mapPoint_edgeOf, mapPoint_mapPoint e]

variable {hW} {Z : levelPoint (W.obj (3 : ℕ)) 3} {x : Fin 3 → levelPoint (W.obj (1 : ℕ)) 1}

/-- The image of a component of a staircase under an operator is that of its moving edge. -/
theorem IsStaircase.nonempty_iso_image (hZ : IsStaircase hW Z x) (q : Fin 3) {l : ℕ}
    {θ : ⦋l⦌ ⟶ ⦋3⦌} {ψ : ⦋l⦌ ⟶ ⦋1⦌} (h : θ ≫ stepMap q = ψ) {z : levelPoint (W.obj (1 : ℕ)) l}
    (hz : levelMap θ (mapPoint (W.map (SegalGamma.segalMorphism 3 q)) Z) = z) :
    Nonempty ((⟨z⟩ : HoPoint ((hW (1 : ℕ)).segal l)) ≅ ⟨levelMap ψ (x q)⟩) := by
  subst hz
  rw [← IsPinned.levelMap_levelMap h]
  exact (hZ q).map (HoPoint.map ((W.obj (1 : ℕ)).map θ.op)).mapIso

/-- The operator from an edge of the 3-simplex to the edge which moves at the step `q`. -/
abbrev edgeStep (i j : Fin 4) (q : Fin 3) : ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ stepMap q

/-- The degenerate operator at a vertex of the edge. -/
abbrev vertexMap (v : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v

/-- The edges along which a component of a staircase does not move are invertible for the tensor
product when the objects are. -/
theorem IsStaircase.hasInverse_edge (hZ : IsStaircase hW Z x)
    (hP : ∀ l, SegalDiagram (simplexDiagram hW l))
    (hinv : ∀ a : gammaLevel (simplexDiagram hW 0) 1, HasInverse (hP 0) a) {q : Fin 3}
    {i j : Fin 4} (v : Fin 2) (h : edgeStep i j q = vertexMap v) {z : levelPoint (W.obj (1 : ℕ)) 1}
    (hz : edgeOf _ (mapPoint (W.map (SegalGamma.segalMorphism 3 q)) Z) i j = z) :
    HasInverse (hP 1) ⟨z⟩ := by
  obtain ⟨e⟩ := hZ.nonempty_iso_image q h hz
  rw [← IsPinned.levelMap_levelMap rfl] at e
  exact ((hinv ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (x q)⟩).map
    (simplexMap hW (SimplexCategory.σ (0 : Fin 1))) (hP 1)).of_iso e.symm

end FurtherProofs.RelativeLoops
