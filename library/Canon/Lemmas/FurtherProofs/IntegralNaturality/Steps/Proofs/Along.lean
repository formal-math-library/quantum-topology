/-
Maps of diffeomorphisms between objects that are read through diagrams.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SideIsotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HomotopicCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadBends
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Steps.Proofs.DiagramReading

/-!
# Maps of diffeomorphisms

Objects are read through the diagrams at the vertices of a based manifold. The map that belongs to a
diffeomorphism from one side to another is unique, and these maps compose. An isotopy that keeps a
side acts by the identity.

## Main results

* `FurtherProofs.IntegralNaturality.DiagramReading.IsAlong.unique`
* `FurtherProofs.IntegralNaturality.DiagramReading.IsAlong.trans`
* `FurtherProofs.IntegralNaturality.DiagramReading.isAlong_id_of_isSideIsotopy`
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.FloerNaturality.BasedSurface
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.IntegralNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {F : BasedSurface}
  {P : BodyPair F} {δ ε : BasedDiffeomorphism X X}

/-- The pair of a diagram that is carried along is that of the diagram. -/
theorem isDiagramPair_of_carried {D : AnalyticDiagram X.orientation}
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hs : δ.PushesForward s s)
    (h : IsDiagramPair s (carriedDiagram δ D) d P) : IsDiagramPair s D d P where
  isReadOn := h.isReadOn
  lower := h.lower
  upper := h.upper
  exists_label := by
    obtain ⟨κ, hκ, hx⟩ := h.exists_label
    exact ⟨κ, hκ, fun x hxs => hx x
      ((spinGenerators_pushforwardDiagram D δ.toDiffeomorph δ.preserves hs).symm ▸ hxs)⟩

section Vertices

variable (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
  {a b c : FloerVertex X f s}
include hne

/-- A diffeomorphism from one side to another is the identity for a reading of the second diagram on
the surface of the first. -/
theorem exists_reading_along (hδ : δ.PushesForward s s) (hab : a.side.image δ = b.side)
    {d : a.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (h : IsDiagramPair s a.diagram d P) :
    ∃ d' : b.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F, IsDiagramPair s b.diagram d' P ∧
      b.diagram.inclusion ∘ d'.symm = δ ∘ a.diagram.inclusion ∘ d.symm := by
  have hl : b.diagram.lowerBody = (a.push δ hδ).diagram.lowerBody :=
    lowerBody_eq_of_side_eq (hab.symm.trans (side_push _ _ _).symm)
  obtain ⟨d', hd'⟩ : ∃ d' : b.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F,
    b.diagram.inclusion ∘ d'.symm = δ ∘ a.diagram.inclusion ∘ d.symm :=
    (h.carried hδ).exists_reading hl
  exact ⟨d', (h.carried hδ).of_lowerBody_eq (hne (a.push δ hδ)) hl
    (b.inclusion_basepoint.trans (a.push δ hδ).inclusion_basepoint.symm) hd', hd'⟩

/-- A diffeomorphism from one side to another is the identity for a reading of the first diagram on
the surface of the second. -/
theorem exists_reading_back (hδ : δ.PushesForward s s) (hab : a.side.image δ = b.side)
    {d' : b.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (h : IsDiagramPair s b.diagram d' P) :
    ∃ d : a.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F, IsDiagramPair s a.diagram d P ∧
      b.diagram.inclusion ∘ d'.symm = δ ∘ a.diagram.inclusion ∘ d.symm := by
  have hl : (a.push δ hδ).diagram.lowerBody = b.diagram.lowerBody :=
    lowerBody_eq_of_side_eq ((side_push _ _ _).trans hab)
  obtain ⟨d, hd⟩ : ∃ d : a.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F,
    δ ∘ a.diagram.inclusion ∘ d.symm = b.diagram.inclusion ∘ d'.symm := h.exists_reading hl
  have h' : IsDiagramPair s (a.push δ hδ).diagram d P := h.of_lowerBody_eq (hne b) hl
    ((a.push δ hδ).inclusion_basepoint.trans b.inclusion_basepoint.symm) hd
  exact ⟨d, isDiagramPair_of_carried hδ h', hd.symm⟩

variable {𝒞 : Type u} [Category.{v} 𝒞] {M : ModelTheory bodyPairs 𝒞} {A B C : 𝒞}
  {R : DiagramReading M s a.diagram A} {R' : DiagramReading M s b.diagram B}
  {R'' : DiagramReading M s c.diagram C}

/-- **The map of a diffeomorphism is unique.** -/
theorem DiagramReading.IsAlong.unique (hg : 0 < b.diagram.genus) (hδ : δ.PushesForward s s)
    (hab : a.side.image δ = b.side) {m m' : A ⟶ B} (hm : R.IsAlong R' δ m)
    (hm' : R.IsAlong R' δ m') : m = m' := by
  obtain ⟨v⟩ := nonempty_vertexReading hg (hne b)
  obtain ⟨d, h, hd⟩ := exists_reading_back hne hδ hab v.isDiagramPair
  have := R'.mono_homAll v.isDiagramPair
  exact (cancel_mono (R'.homAll v.isDiagramPair)).1
    ((hm.comp_homAll h v.isDiagramPair hd).trans (hm'.comp_homAll h v.isDiagramPair hd).symm)

/-- **The maps of diffeomorphisms compose.** -/
theorem DiagramReading.IsAlong.trans (hδ : δ.PushesForward s s) (hab : a.side.image δ = b.side)
    {m : A ⟶ B} {m' : B ⟶ C} (hm : R.IsAlong R' δ m) (hm' : R'.IsAlong R'' ε m') :
    R.IsAlong R'' (ε ∘ δ) (m ≫ m') := by
  intro g d d'' P h h'' hd
  obtain ⟨d', h', hd'⟩ := exists_reading_along hne hδ hab h
  rw [Category.assoc, hm' h' h'' (hd.trans (congrArg (ε ∘ ·) hd'.symm)), hm h h' hd']

end Vertices

section Diagrams

variable {𝒞 : Type u} [Category.{v} 𝒞] {M : ModelTheory bodyPairs 𝒞} {A B : 𝒞}
  {D D' : AnalyticDiagram X.orientation} (R : DiagramReading M s D A)

variable {R} in
/-- The inverse of the map of a diffeomorphism. -/
theorem DiagramReading.IsAlong.symm {R' : DiagramReading M s D' B} {m : A ≅ B}
    (hm : R.IsAlong R' δ m.hom) (hε : ∀ x, δ (ε x) = x) : R'.IsAlong R ε m.inv := by
  intro g d' d P h' h hd
  refine (Iso.inv_comp_eq m).2 (hm h h' ?_).symm
  rw [hd]
  exact funext fun x => (hε _).symm

/-- The identity is a map of the diffeomorphisms that fix the surface. -/
theorem DiagramReading.isAlong_id {δ : X.carrier → X.carrier}
    (h : ∀ p, δ (D.inclusion p) = D.inclusion p) : R.IsAlong R δ (𝟙 A) := by
  intro g d d' P h₁ h₂ hd
  obtain rfl : d' = d := Diffeomorph.ext fun x => by
    have h1 := congrFun hd (d' x)
    simp only [Function.comp_apply, h, d'.symm_apply_apply] at h1
    exact (d.symm_apply_eq.1 (D.isDiagram.complexStructure.isEmbedding.injective h1).symm)
  exact Category.id_comp _

/-- **Isotopies that keep a side** act by the identity. -/
theorem DiagramReading.isAlong_id_of_isSideIsotopy {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : IsSideIsotopy D.lowerBody Ψ) (hw : D.inclusion D.basepoint = X.basepoint) :
    R.IsAlong R (Ψ 1) (𝟙 A) := by
  intro g d d' P h₁ h₂ hd
  obtain ⟨Φ, hΦ, hΦi⟩ := hΨ.exists_restrict hw
  have hinj := D.isDiagram.complexStructure.isEmbedding.injective
  obtain ⟨e, he, hed⟩ := BasedSurface.exists_isTrivial_of_diffeotopy d' Φ hΦ.contMDiff
    (fun p => Manifold.contMDiffAt_symm_family hΦ.contMDiff BoundarylessManifold.isInteriorPoint)
    hΦ.apply_zero fun t => by
      rw [← h₂.isReadOn.map_point, d'.symm_apply_apply]
      exact hΦ.eq_of_mem t _ rfl
  have hd' : d'.trans e.toDiffeomorph = d := Diffeomorph.ext fun p => by
    have h1 := congrFun hd (d p)
    simp only [Function.comp_apply, d.symm_apply_apply, ← hΦi] at h1
    exact (hed p).trans (d'.symm_apply_eq.1 (hinj h1)).symm
  have h3 := R.hom_map e h₂ (bodyPairs.move_of_isTrivial e he P) (hd'.symm ▸ h₁)
  have h4 := congrArg (R.hom h₂ ≫ Iso.hom ·) (M.map_of_isTrivial e he
    (bodyPairs.move_of_isTrivial e he P))
  refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans (h4.symm.trans (h3.trans ?_)))
  simp only [hd']

end Diagrams

end FurtherProofs.IntegralNaturality

end
