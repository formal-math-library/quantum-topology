/-
Moves of the parts of a triangulated bordism.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.UnionSystems
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Moved

/-!
# Moves of a disjoint union

Moves inside the tetrahedra of two triangulated bordisms make up a move of their disjoint union.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isMove_union`.
-/

open AbstractSimplicialComplex DefectTQFT Function FurtherNotions.DualGraph Set
open FieldTheoryResults.Orbifold (IsPart)
open TriangulationB (comp_mem_closedFace_image)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {X X₁ Y Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {W₁ : BordismB X₁ Y₁}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {τ₁ : OrderedTriangulation X₁}
  {τ₁' : OrderedTriangulation Y₁} {t : BordismTriangulation W τ τ'}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f : W₁.carrier → W.carrier} {φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier}
  {φ₁ : t₁.toTriangulation.complex.stdRealization ≃ₜ W₁.carrier}

/-- A move of a part that is seen in the whole. -/
private theorem isPart_moved (hP : IsPart t₁ t α f) (h₁ : IsMove t₁ φ₁) (h : IsMove t φ)
    (happly : ∀ y y', (∀ v, y'.1 (α v) = y.1 v) → φ y' = f (φ₁ y)) :
    IsPart (moved t₁ h₁) (moved t h) α f :=
  ⟨hP.strictMono, hP.mem, hP.exists_of_mem, happly, hP.sign_eq, hP.in_iff, hP.out_iff⟩

/-- A move of a part fixes its triangles. -/
private theorem apply_eq_of_mem (hP : IsPart t₁ t α f) (h₁ : IsMove t₁ φ₁)
    (happly : ∀ y y', (∀ v, y'.1 (α v) = y.1 v) → φ y' = f (φ₁ y))
    (F : t₁.toTriangulation.Simplex 2) {y : t.toTriangulation.complex.stdRealization}
    (hy : y.1 ∈ closedFace (F.1.image α)) : φ y = t.toTriangulation.toHomeomorph y := by
  have h := (comp_mem_closedFace_image hP.strictMono.injective hy).1
  let z : t₁.toTriangulation.complex.stdRealization :=
    ⟨_, closedFace_subset_realization _ F.2.1 h⟩
  rw [happly z y fun v => rfl, hP.apply z y fun v => rfl, h₁.2 F z h]

variable {X₂ Y₂ : BordismB.ClosedOrientedManifold 2} {W₂ : BordismB X₂ Y₂}
  {σ : OrderedTriangulation (X₁.sum X₂)} {σ' : OrderedTriangulation (Y₁.sum Y₂)}
  {τ₂ : OrderedTriangulation X₂} {τ₂' : OrderedTriangulation Y₂}
  {t₂ : BordismTriangulation W₂ τ₂ τ₂'} {s : BordismTriangulation (W₁.sum W₂) σ σ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin s.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin s.toTriangulation.numVertices}
  {φ₂ : t₂.toTriangulation.complex.stdRealization ≃ₜ W₂.carrier}

/-- **Moves of the parts of a disjoint union make up a move.** -/
theorem exists_isMove_union (hP₁ : IsPart t₁ s α Sum.inl) (hP₂ : IsPart t₂ s β Sum.inr)
    (hv : Bijective (Sum.elim α β)) (h₁ : IsMove t₁ φ₁) (h₂ : IsMove t₂ φ₂) :
    ∃ (φ : _) (h : IsMove s φ), IsPart (moved t₁ h₁) (moved s h) α Sum.inl ∧
      IsPart (moved t₂ h₂) (moved s h) β Sum.inr := by
  let φ : s.toTriangulation.complex.stdRealization ≃ₜ (W₁.sum W₂).carrier :=
    s.toTriangulation.toHomeomorph.trans (Homeomorph.sumCongr
      (t₁.toTriangulation.toHomeomorph.symm.trans φ₁)
      (t₂.toTriangulation.toHomeomorph.symm.trans φ₂))
  have hl (y : t₁.toTriangulation.complex.stdRealization)
      (y' : s.toTriangulation.complex.stdRealization) (h : ∀ v, y'.1 (α v) = y.1 v) :
      φ y' = Sum.inl (φ₁ y) := by
    show Sum.map _ _ (s.toTriangulation.toHomeomorph y') = _
    rw [hP₁.apply y y' h, Sum.map_inl]
    exact congrArg (fun z => Sum.inl (φ₁ z)) (Homeomorph.symm_apply_apply _ y)
  have hr (y : t₂.toTriangulation.complex.stdRealization)
      (y' : s.toTriangulation.complex.stdRealization) (h : ∀ v, y'.1 (β v) = y.1 v) :
      φ y' = Sum.inr (φ₂ y) := by
    show Sum.map _ _ (s.toTriangulation.toHomeomorph y') = _
    rw [hP₂.apply y y' h, Sum.map_inr]
    exact congrArg (fun z => Sum.inr (φ₂ z)) (Homeomorph.symm_apply_apply _ y)
  have h : IsMove s φ := by
    refine ⟨⟨le_rfl, fun q hq => ?_⟩, fun F y hy => ?_⟩
    · obtain ⟨v, hvq⟩ := s.toTriangulation.nonempty_of_mem _ hq
      obtain ⟨v | v, rfl⟩ := hv.2 v
      · obtain ⟨r, hr', rfl⟩ := hP₁.exists_of_mem q hq v hvq
        exact h₁.1.exists_extension_image (T' := .ofHomeomorph _ φ)
          (fun p => isLocalDiffeomorphAt_inl (n := ∞) p) (by simp) hP₁.strictMono.injective hl hr'
      · obtain ⟨r, hr', rfl⟩ := hP₂.exists_of_mem q hq v hvq
        exact h₂.1.exists_extension_image (T' := .ofHomeomorph _ φ)
          (fun p => isLocalDiffeomorphAt_inr (n := ∞) p) (by simp) hP₂.strictMono.injective hr hr'
    · obtain ⟨F | F, rfl⟩ := (bijective_mapSimplex hP₁ hP₂ hv 2).2 F
      exacts [apply_eq_of_mem hP₁ h₁ hl F hy, apply_eq_of_mem hP₂ h₂ hr F hy]
  exact ⟨φ, h, isPart_moved hP₁ h₁ h hl, isPart_moved hP₂ h₂ h hr⟩

end FurtherTheorems.GeneralisedOrbifolds

end
