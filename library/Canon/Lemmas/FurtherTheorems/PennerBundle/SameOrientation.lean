/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.PuncturedTorus
import Canon.Lemmas.FurtherTheorems.PennerBundle.Orientation
import Canon.Lemmas.Topology.PlanarSignConstant
import Canon.Teichmuller.IdealArc

/-!
# Ideal triangulations with a given orientation

The mirror image of an ideal triangulation has the same arcs and orients the surface in the other
way.  As a punctured surface is connected, two ideal triangulations of it have one orientation or
one has that of the mirror image of the other.  So every ideal triangulation, given by its arcs, has
faces that orient the surface as a given triangulation does.

## Main results

* `FurtherTheorems.PennerBundle.positiveCharts_eq_or_mirrored`: there are two orientations.
* `FurtherTheorems.PennerBundle.exists_idealTriangulation_positiveCharts_eq`: faces with a given
  orientation.
-/

open Topology Filter Set Surface FurtherTheory Teichmuller ComplexConjugate

namespace FurtherTheorems.PennerBundle

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E F' E' : Type*}

/-- Two ideal triangulations whose positive charts change with local degree one have the same
positive charts. -/
theorem positiveCharts_eq_of_forall (hS : IsPuncturedSurface ι g n) (T : IdealTriangulation S F E)
    (T' : IdealTriangulation S F' E') (h : ∀ e ∈ positiveCharts T, ∀ e' ∈ positiveCharts T',
      ∀ x ∈ e.source, x ∈ e'.source → IsOrientationPreservingAt (e' ∘ e.symm) (e x)) :
    positiveCharts T' = positiveCharts T := by
  have hT := isOrientedAtlas_positiveCharts hS T
  have hsub : positiveCharts T' ⊆ positiveCharts T := fun e' he' =>
    mem_positiveCharts_congr hT.1 (.refl S) fun e he x hx hx' => h e he e' he' x hx hx'
  exact hsub.antisymm fun e he => mem_positiveCharts_congr
    (isOrientedAtlas_positiveCharts hS T').1 (.refl S) fun e' he' x hx' hx =>
      hT.2 e' (hsub he') e he x ⟨hx', hx⟩

/-- A chart followed by the complex conjugation. -/
noncomputable def conjChart (e : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S ℂ :=
  e.trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

/-- The reflection of the plane triangle followed by the complex conjugation. -/
theorem isOrientationPreservingAt_conj_mirror (z : ℂ) :
    IsOrientationPreservingAt (fun w : ℂ => 1 - w - (w.im : ℂ)) z := by
  let L : ℂ →L[ℝ] ℂ := -(ContinuousLinearMap.id ℝ ℂ) - Complex.ofRealCLM.comp Complex.imCLM
  have hdet : L.det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
  refine (((isOrientationPreservingAt_add_left 1 _).comp
    (L.isOrientationPreservingAt_of_det_pos (hdet ▸ one_pos) z))).congr
    (Eventually.of_forall fun w => ?_)
  simp [L]
  ring

/-- The conjugates of the positive charts of an ideal triangulation are positive charts of its
mirror image. -/
theorem conjChart_mem_positiveCharts_mirrored (T : IdealTriangulation S F E)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ positiveCharts T) :
    conjChart e ∈ positiveCharts T.mirrored := by
  intro f σ hσ z h0 h1 h2 hz
  let ν : ℂ → ℂ := fun w => 1 - w - (w.im : ℂ)
  have hν : ∀ w, conj (ν w) = ⟨1 - w.re - w.im, w.im⟩ := fun w => by
    apply Complex.ext <;> simp [ν]
  have hσ' : ∀ w : ℂ, 0 < w.re → 0 < w.im → w.re + w.im < 1 →
      σ w = T.faceMap f (complexTriangle (conj (ν w))) := fun w h0 h1 h2 => by
    have h := hσ (complexTriangle w)
    have hc := complexTriangle_coordinate (IdealTriangulation.mirror (complexTriangle w))
    simp only [IdealTriangulation.mirror_apply, coe_complexTriangle h0 h1.le h2] at h hc
    rw [hν, ← show (_ : ℂ) = ⟨1 - w.re - w.im, w.im⟩ from ?_, hc]
    · simpa using h
    · apply Complex.ext <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hconj := (he f (fun w => T.faceMap f (complexTriangle w))
    (fun x => by rw [complexTriangle_coordinate]) (conj (ν z)) (by rw [hν]; dsimp only; linarith)
    (by rw [hν]; exact h1) (by rw [hν]; dsimp only; linarith)
    (by rw [← hσ' z h0 h1 h2]; simpa [conjChart] using hz)).conj Complex.conjCLE
  have hz' : Complex.conjCLE (conj (ν z)) = ν z := by simp
  rw [hz'] at hconj
  refine (hconj.comp (isOrientationPreservingAt_conj_mirror z)).congr ?_
  filter_upwards [isOpen_openTriangle.mem_nhds ⟨h0, h1, h2⟩] with w ⟨h0, h1, h2⟩
  simp only [Function.comp_apply, hσ' w h0 h1 h2]
  rfl

/-- Preserving orientation passes to composites of changes of charts. -/
theorem isOrientationPreservingAt_change {e₁ e₂ e₃ : OpenPartialHomeomorph S ℂ} {x : S}
    (h₁ : x ∈ e₁.source) (h₂ : x ∈ e₂.source)
    (h : IsOrientationPreservingAt (e₂ ∘ e₁.symm) (e₁ x))
    (h' : IsOrientationPreservingAt (e₃ ∘ e₂.symm) (e₂ x)) :
    IsOrientationPreservingAt (e₃ ∘ e₁.symm) (e₁ x) := by
  rw [← congrArg e₂ (e₁.left_inv h₁)] at h'
  refine (h'.comp h).congr ?_
  have hu : e₁ x ∈ (e₁.symm.trans e₂).source := ⟨e₁.map_source h₁, by simpa [e₁.left_inv h₁]⟩
  filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hu] with y hy
  exact congrArg e₃ (e₂.left_inv hy.2)

/-- **A punctured surface has two orientations**: one of two ideal triangulations orients it as the
other or as the mirror image of the other. -/
theorem positiveCharts_eq_or_mirrored (hS : IsPuncturedSurface ι g n)
    (T : IdealTriangulation S F E) (T' : IdealTriangulation S F' E') :
    positiveCharts T' = positiveCharts T ∨ positiveCharts T'.mirrored = positiveCharts T := by
  have := hS.isOfType.connectedSpace
  have hA := isOrientedAtlas_positiveCharts hS T
  have hA' := isOrientedAtlas_positiveCharts hS T'
  let U : Set S := {x | ∃ e ∈ positiveCharts T, ∃ e' ∈ positiveCharts T', x ∈ e.source ∧
    x ∈ e'.source ∧ IsOrientationPreservingAt (e' ∘ e.symm) (e x)}
  have hU : ∀ e ∈ positiveCharts T, ∀ e' ∈ positiveCharts T', ∀ x ∈ e.source, x ∈ e'.source →
      x ∈ U → IsOrientationPreservingAt (e' ∘ e.symm) (e x) := by
    rintro e he e' he' x hx hx' ⟨e₁, he₁, e₂, he₂, hx₁, hx₂, h⟩
    exact isOrientationPreservingAt_change hx hx₁ (hA.2 e he e₁ he₁ x ⟨hx, hx₁⟩)
      (isOrientationPreservingAt_change hx₁ hx₂ h (hA'.2 e₂ he₂ e' he' x ⟨hx₂, hx'⟩))
  have hconj : ∀ e ∈ positiveCharts T, ∀ e' ∈ positiveCharts T', ∀ x ∈ e.source, x ∈ e'.source →
      x ∉ U → IsOrientationPreservingAt (conjChart e' ∘ e.symm) (e x) :=
    fun e he e' he' x hx hx' h => (Complex.isOrientationPreservingAt_or_conj
      (e.symm.trans e').open_source (e.symm.trans e').continuousOn (e.symm.trans e').injOn
      ⟨e.map_source hx, by simpa [e.left_inv hx]⟩).resolve_left
        fun h' => h ⟨e, he, e', he', hx, hx', h'⟩
  have hev : ∀ (e e' : OpenPartialHomeomorph S ℂ) (x : S), x ∈ e.source → x ∈ e'.source →
      IsOrientationPreservingAt (e' ∘ e.symm) (e x) →
      ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ e'.source ∧ IsOrientationPreservingAt (e' ∘ e.symm) (e y) :=
    fun e e' x hx hx' h => (e.open_source.eventually_mem hx).and <|
      (e'.open_source.eventually_mem hx').and <| (e.continuousAt hx).eventually <|
        Complex.eventually_isOrientationPreservingAt (e.symm.trans e').open_source
          (e.symm.trans e').continuousOn (e.symm.trans e').injOn
          ⟨e.map_source hx, by simpa [e.left_inv hx]⟩ h
  have hclopen : IsClopen U := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 ?_⟩
    · obtain ⟨e, he, hxe⟩ := hA.1 x
      obtain ⟨e', he', hxe'⟩ := hA'.1 x
      have hsource : ∀ y, y ∈ (conjChart e').source ↔ y ∈ e'.source := fun y => by simp [conjChart]
      filter_upwards [hev e (conjChart e') x hxe ((hsource x).2 hxe')
        (hconj e he e' he' x hxe hxe' hx)] with y ⟨hy, hy', h⟩ hyU
      exact Complex.not_isOrientationPreservingAt_conj
        (hU e he e' he' y hy ((hsource y).1 hy') hyU) h
    · rintro x ⟨e, he, e', he', hx, hx', h⟩
      filter_upwards [hev e e' x hx hx' h] with y ⟨hy, hy', h⟩
      exact ⟨e, he, e', he', hy, hy', h⟩
  rcases isClopen_iff.1 hclopen with h | h
  · refine Or.inr (positiveCharts_eq_of_forall hS T T'.mirrored fun e he e'' he'' x hx hx'' => ?_)
    obtain ⟨e', he', hx'⟩ := hA'.1 x
    have hx₁ : x ∈ (conjChart e').source := by simpa [conjChart] using hx'
    exact isOrientationPreservingAt_change hx hx₁ (hconj e he e' he' x hx hx' (by simp [h]))
      ((isOrientedAtlas_positiveCharts hS T'.mirrored).2 _
        (conjChart_mem_positiveCharts_mirrored T' he') e'' he'' x ⟨hx₁, hx''⟩)
  · exact Or.inl (positiveCharts_eq_of_forall hS T T' fun e he e' he' x hx hx' =>
      hU e he e' he' x hx hx' (h ▸ mem_univ x))

/-- **Faces with a given orientation**: the arcs of an ideal triangulation are the edges of one
that orients the surface as `T` does. -/
theorem exists_idealTriangulation_positiveCharts_eq (hS : IsPuncturedSurface ι g n)
    (T : IdealTriangulation S F E) {σ : Set (IsotopyClass S)}
    (hσ : IsotopyClass.IsIdealTriangulation σ) :
    ∃ (F' : Type) (T' : IdealTriangulation S F' σ),
      (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) ∧ positiveCharts T' = positiveCharts T := by
  obtain ⟨F', E', T', rfl⟩ := hσ
  let ψ := Equiv.ofInjective _ (PtolemyRepresentation.injective_mk_edgeSet hS T')
  have h : ∀ c, IsotopyClass.mk ((T'.relabel ψ).edgeSet c) = c := fun c => by
    obtain ⟨e, rfl⟩ := ψ.surjective c
    rw [T'.relabel_edgeSet]
    rfl
  rcases positiveCharts_eq_or_mirrored hS T (T'.relabel ψ) with h' | h'
  · exact ⟨F', _, h, h'⟩
  · exact ⟨F', _, fun c => by rw [IdealTriangulation.mirrored_edgeSet, h], h'⟩

end FurtherTheorems.PennerBundle
