/-
The complexes of vertices in a transitive system, through other diagrams.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ReadVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialMap

/-!
# Readings through carried diagrams

The surface of a vertex may be marked by that of a pointed diagram whose circles are carried to
those of a vertex of a transitive system.  Then the complex of the vertex in the system is read
through the complex of the diagram.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedDiagram.symm`: circles are carried back.
* `FurtherProofs.FloerNaturality.IsReadVertex.comp_transport_hom`: readings through a diagram.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Symm

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (h : IsCarriedDiagram P Q Φ)
include h

/-- **The circles are carried back** by the inverse. -/
theorem IsCarriedDiagram.symm : IsCarriedDiagram Q P Φ.symm where
  one := h.one'
  one' := h.one
  orientation := MOV.isOrientationPreservingOn_symm h.orientation
  basepoint m m' := Φ.toEquiv.symm_apply_eq.2 (h.basepoint m' m).symm
  lower := range_range_symm_comp Φ.toEquiv h.lower
  upper := range_range_symm_comp Φ.toEquiv h.upper

/-- Paths that are carried there and back are copies. -/
theorem IsCarriedDiagram.isCopy_castPath {Y : MarkedSurface Q.Surface}
    (K : (markedDiagram Q Y).target.Path Q.d) :
    IsCopy (Z := Y) (Z' := markedThrough h.symm.surface (markedThrough h.surface Y)) K
      (castPath (S := Y.Carrier) h.symm.d_eq (castPath (S := Y.Carrier) h.d_eq K)) :=
  IsCopy.of_intertwinesPaths (κ := Homeomorph.refl Y.Carrier)
    ⟨mdifferentiable_id, mdifferentiable_id⟩ (fun p => congrArg Y.map (Φ.apply_symm_apply p).symm)
    ((intertwinesPaths_castPath_castPath (S := Y.Carrier) h.symm.d_eq h.d_eq K).symm
      (h := Homeomorph.refl Y.Carrier) (exists_diffeomorph_carries_of_mdifferentiable
        mdifferentiable_id mdifferentiable_id rfl))

end Symm

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {Q : PointedDiagram}
  {m : Fin Q.k} {S : TupleSystem Q}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily Q} [Fact (1 ≤ (3 : ℝ≥0∞))] {n : FloerVertex X f s}
  {ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} {w : CircleVertex m f S R a₀ b₀}
  (hw : IsReadVertex n ψ w) {P : PointedDiagram} {Ψ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (C : IsCarriedDiagram P (withCircles w.isLower w.isUpper w.crosses) Ψ)
  {κ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} (hκ : ∀ p, ψ (Ψ p) = κ p)
  (H : IsDiagramMarking P n.diagram κ) {T : Set P.Generator}
  (hT : ReadsGenerators n.diagram s κ T)
  (hS : ∀ x ∈ T, C.generatorEquiv x ∈ {x | x.1 ∈ S w.lower w.upper})
include hw C hκ

/-- The path of `n` over its own surface is a copy of that of `w`. -/
theorem IsReadVertex.isCopy_datum : IsCopy (H.vertexDatum T).2.1 (C.datum hS w.path).2.1 := by
  obtain ⟨k, hk, hmap, hJ⟩ := hw.path
  have e : n.diagram.genus + 1 - 1 = Q.d := hw.marking.points_eq
  refine IsCopy.of_intertwinesPaths (κ := k.symm) ⟨hk.2, hk.1⟩
    (fun p => k.symm_apply_eq.2 ((hκ p).symm.trans (hmap _).symm)) ?_
  have h₁ := hJ.symm (exists_diffeomorph_carries_of_mdifferentiable hk.1 hk.2 e)
  have h₂ := (intertwinesPaths_castPath_self (S := w.surface.Carrier) C.d_eq w.path.2.1).symm
    (h := Homeomorph.refl _) (exists_diffeomorph_carries_of_mdifferentiable mdifferentiable_id
      mdifferentiable_id C.d_eq)
  have h₃ := (H.intertwinesPaths n.path).comp h₁ (exists_diffeomorph_carries_of_mdifferentiable
    (h := Homeomorph.refl n.diagram.Surface) mdifferentiable_id mdifferentiable_id H.points_eq)
    (exists_diffeomorph_carries_of_mdifferentiable (h := k.symm) hk.2 hk.1 e.symm)
  exact h₃.comp h₂ (exists_diffeomorph_carries_of_mdifferentiable (h := k.symm) hk.2 hk.1 C.d_eq)
    (exists_diffeomorph_carries_of_mdifferentiable (h := Homeomorph.refl _) mdifferentiable_id
      mdifferentiable_id C.d_eq.symm)

/-- **The complex of `n` in that of `w`** is read through every diagram that is carried to `w`. -/
theorem IsReadVertex.comp_transport_hom {m₁ : Fin P.k} (hc : IsClassClosed P T)
    (hord : HasDomainOrder P T) : (H.vertexIso hT m₁).hom ≫
      (transport m₁ f C.one hc hord (H.vertexDatum T) (C.datum hS w.path)).hom ≫
        C.hom hS m₁ f m hc w.path = hw.hom C.one' := by
  obtain ⟨h₀, e⟩ := IsCopy.isIdentityTransport (m := m₁) (f := f) (hk := C.one) (hS := hc)
    (hord := hord) (hw.isCopy_datum C hκ H hS)
  rw [e]
  have h₁ := (H.isEquivariantChainMap_complexMap (f := f) hT m₁ n.path).1
  have h₂ := C.isEquivariantChainMap_chainsOn hS m₁ f m hc w.path.2.1
  let L := lowComplex m₁ f T H.surface (H.vertexDatum T).2.1
  let L' := lowComplex m₁ f T (markedThrough C.surface w.surface) (C.datum hS w.path).2.1
  refine (congrArg ((H.vertexIso hT m₁).hom ≫ ·) (VariableComplex.homMk_comp (C := L) (C' := L')
    (C'' := w.complex) h₀ h₂)).trans ((VariableComplex.homMk_comp (C := vertexComplex n) (C' := L)
      (C'' := w.complex) h₁ (h₂.comp h₀)).trans (homMk_congr (C := vertexComplex n)
        (C' := w.complex) _ _ ?_))
  obtain ⟨e, he⟩ := H.exists_spinEquiv hT
  rw [show complexMap n.diagram f s κ T = relabel (ZMod 2) f.levels e from
    levelMap_pointCoefficient_equiv e he f.levels]
  refine (Finsupp.lmapDomain_comp _ _ _ _).symm.trans (congrArg _ (funext fun x => ?_))
  exact Prod.ext (hw.carries_iff.1 (carries_of_comp_eq (funext hκ) (C.carries_iff.2 rfl)
    ((he x.1 _).2 rfl))) rfl

omit hw in
/-- The same for another path over the circles of `w`. -/
theorem IsReadVertex.comp_transport_hom_vertexIso (hR : IsSidedClass m S R)
    (hE : HasReferences m R a₀ b₀) (hs : R .minus ![w.lower, w.upper] {0} {1}) {m₁ : Fin P.k}
    (hc : IsClassClosed P T) (hord : HasDomainOrder P T) {Z : MarkedSurface Q.Surface}
    {q : CirclePath S w.isLower w.isUpper w.crosses Z}
    (hw : IsReadVertex n ψ { w with surface := Z, path := q }) :
    (H.vertexIso hT m₁).hom ≫
        (transport m₁ f C.one hc hord (H.vertexDatum T) (C.datum hS w.path)).hom ≫
        C.hom hS m₁ f m hc w.path =
      hw.hom C.one' ≫ (vertexIso hR hE { w with surface := Z, path := q } w).hom := by
  have hc' := (hR.isSided hs).isStrong (i := 0) (j := 1) (ha := w.isLower) (hb := w.isUpper)
    (hx := w.crosses) (by simp) (by simp)
  have e₁ : (vertexIso hR hE { w with surface := Z, path := q } w).hom = _ :=
    (isEdgeRelation_vertexIso hR hE).transport { w with surface := Z, path := q } w.path
      (hk := C.one') (hS := hc'.1) (hord := hc'.2) hs
  have e₂ := hw.comp_transport_hom C hκ H hT hS hc hord (m₁ := m₁)
  have e₃ := C.transport_comp_hom hS hc hord hc'.1 hc'.2 q w.path (m := m₁) (f := f) (m' := m)
  rw [← transport_trans m₁ f C.one hc hord (H.vertexDatum T) (C.datum hS q) (C.datum hS w.path),
    Iso.trans_hom, Category.assoc, e₃, ← e₂, e₁, Category.assoc, Category.assoc]

end FurtherProofs.FloerNaturality
