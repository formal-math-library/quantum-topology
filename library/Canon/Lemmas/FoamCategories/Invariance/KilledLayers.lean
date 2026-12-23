/-
Two layers exchanged without unbounded weights are exchanged under a foamation.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarSlides
import Canon.Lemmas.FoamCategories.Invariance.KilledCarrier
import Canon.Lemmas.FoamCategories.Invariance.SingleTerms

/-!
# Layers as images of complexes without unbounded weights

The complexes of the layers are images, under a foamation, of complexes without unbounded weights,
so an exchange of two such complexes exchanges the layers.

* `FoamCat.IsFoamation.nonempty_layerComplex_killedCrossing`: the layer of a crossing.
* `FoamCat.IsFoamation.nonempty_layerComplex_killedWord`: the layer of a word.
* `FoamCat.IsFoamation.nonempty_pathComplex_of_killed`: exchanged layers.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody HomologicalComplex Diagram.Layered

namespace FoamCat

variable {k : Type u} [Field k] {n : ℕ}

section Image

variable {m : ℕ} {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The image of a 1-morphism alone in degree `0`. -/
theorem IsFoamation.nonempty_killedImage_singleComplex (h : IsFoamation n Φ)
    {lam mu : Fin m → ℤ} (f : killedWeight (k := k) n lam ⟶ killedWeight n mu) :
    Nonempty ((h.killedImage (singleComplex f)).1 ≅
      (singleComplex ((h.killedHomFunctor lam mu).obj f)).1) :=
  haveI := h.killedHomFunctor_additive lam mu
  haveI : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  haveI : HasZeroObject (completedObj Φ lam ⟶ completedObj Φ mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  ⟨(singleMapHomologicalComplex (h.killedHomFunctor lam mu) (ComplexShape.up ℤ) 0).app f⟩

end Image

section Layers

variable {s : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **The layer of a crossing** is the image of the complex of the crossing without unbounded
weights. -/
theorem IsFoamation.nonempty_layerComplex_killedCrossing (h : IsFoamation n Φ)
    {p q : List (Strand n)} {x y : Strand n} {over : Bool} {u w : List (Strand n)}
    (h₁ : Layer.dom Strand.reverse PEmpty.elim (p, Piece.cross x y over, q) = u)
    (h₂ : Layer.cod Strand.reverse PEmpty.elim (p, Piece.cross x y over, q) = w)
    {i : Fin (2 * s - 1)} (hp : p.length = i)
    (hr : glReflect i (stageWeight s u) = stageWeight s w) :
    Nonempty ((castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₁)
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₂)
        (layerComplex Φ h.additive h.rickardBounded (p, Piece.cross x y over, q))).1 ≅
      (h.killedImage (killedCrossing k n x y over i (stageWeight s u)
          (stageWeight s w) hr)).1) := by
  obtain ⟨hJ, e⟩ := exists_layerComplex_cross (k := k) Φ h.additive h.rickardBounded h₁ h₂ hp
    (over := over)
  rw [e]
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- **The layer of a word** is the image of its product of divided powers in degree `0`. -/
theorem IsFoamation.nonempty_layerComplex_killedWord (h : IsFoamation n Φ) {l : LinkLayer n}
    {u w : List (Strand n)} (h₁ : l.dom Strand.reverse PEmpty.elim = u)
    (h₂ : l.cod Strand.reverse PEmpty.elim = w)
    {word : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    (hl : glLayerComplex (k := k) s l = glWordComplex word _ _)
    (hw : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) word = stageWeight s w) :
    Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₁)
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₂)
        (layerComplex Φ h.additive h.rickardBounded l)).1
      (h.killedImage (singleComplex (killedDividedPower k n word _ _ hw))).1) := by
  have : ∀ a b : LocalIdempotentCompletion (NFoam k n), HasZeroObject (a ⟶ b) :=
    fun _ _ => hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨e⟩ := nonempty_layerComplex_word Φ h.additive h.rickardBounded h₁ h₂ hl hw
  obtain ⟨f⟩ := h.nonempty_killedImage_singleComplex (killedDividedPower k n word _ _ hw)
  exact ⟨e.trans (.ofIso f.symm)⟩

/-- **Exchanged layers.**  Two pairs of layers whose complexes are the images of complexes
without unbounded weights with homotopy equivalent composites have the same complex. -/
theorem IsFoamation.nonempty_pathComplex_of_killed (h : IsFoamation n Φ)
    {l₁ l₂ l₁' l₂' : LinkLayer n} {u v v' w : List (Strand n)}
    (hp : IsTanglePath u [l₁, l₂] w) (hp' : IsTanglePath u [l₁', l₂'] w)
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = v)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = v) (h₄ : l₂.cod Strand.reverse PEmpty.elim = w)
    (h₁' : l₁'.dom Strand.reverse PEmpty.elim = u) (h₂' : l₁'.cod Strand.reverse PEmpty.elim = v')
    (h₃' : l₂'.dom Strand.reverse PEmpty.elim = v') (h₄' : l₂'.cod Strand.reverse PEmpty.elim = w)
    {K : BoundedHomComplex (killedWeight (k := k) n (stageWeight s u))
      (killedWeight n (stageWeight s v))}
    {L : BoundedHomComplex (killedWeight (k := k) n (stageWeight s v))
      (killedWeight n (stageWeight s w))}
    {L' : BoundedHomComplex (killedWeight (k := k) n (stageWeight s u))
      (killedWeight n (stageWeight s v'))}
    {K' : BoundedHomComplex (killedWeight (k := k) n (stageWeight s v'))
      (killedWeight n (stageWeight s w))}
    (eK : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₁)
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₂)
        (layerComplex Φ h.additive h.rickardBounded l₁)).1 (h.killedImage K).1))
    (eL : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₃)
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₄)
        (layerComplex Φ h.additive h.rickardBounded l₂)).1 (h.killedImage L).1))
    (eL' : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₁')
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₂')
        (layerComplex Φ h.additive h.rickardBounded l₁')).1 (h.killedImage L').1))
    (eK' : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₃')
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₄')
        (layerComplex Φ h.additive h.rickardBounded l₂')).1 (h.killedImage K').1))
    (e : Nonempty (HomotopyEquiv (hcompComplex K L).1 (hcompComplex L' K').1)) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun a => completedObj Φ (stageWeight s a))
        (layerComplex Φ h.additive h.rickardBounded) [l₁, l₂] u w hp).1
      (pathComplex (fun a => completedObj Φ (stageWeight s a))
        (layerComplex Φ h.additive h.rickardBounded) [l₁', l₂'] u w hp').1) := by
  obtain ⟨eK⟩ := eK
  obtain ⟨eL⟩ := eL
  obtain ⟨eL'⟩ := eL'
  obtain ⟨eK'⟩ := eK'
  obtain ⟨e⟩ := e
  obtain ⟨a⟩ := h.nonempty_killedImage_hcompComplex K L
  obtain ⟨a'⟩ := h.nonempty_killedImage_hcompComplex L' K'
  exact nonempty_pathComplex_swap _ _ h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄' hp hp'
    ⟨(((hcompComplexHomotopyEquiv eK eL).trans (.ofIso a)).trans
      (h.killedImageHomotopyEquiv e)).trans
        ((HomotopyEquiv.ofIso a'.symm).trans (hcompComplexHomotopyEquiv eL'.symm eK'.symm))⟩

end Layers

end FoamCat

end
