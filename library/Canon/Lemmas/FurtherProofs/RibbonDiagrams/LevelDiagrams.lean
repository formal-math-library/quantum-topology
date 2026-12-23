/-
Diagrams on one surface whose circles are joined by isotopies and handleslides.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined

/-!
# Level diagrams

Two pointed diagrams are level when an orientation preserving diffeomorphism of their surfaces
carries the basepoints along and each family of circles to one that isotopies and handleslides off
the basepoints join to that of the other diagram.  These are the moves which keep the genus.

## Main definitions

* `FurtherProofs.RibbonDiagrams.AreLevel`: level diagrams.

## Main results

* `FurtherProofs.RibbonDiagrams.AreLevel.symm`, `FurtherProofs.RibbonDiagrams.AreLevel.trans`.
* `FurtherProofs.RibbonDiagrams.areLevel_of_isPointedDiffeomorphism`,
  `FurtherProofs.RibbonDiagrams.areLevel_of_isIsotopic`,
  `FurtherProofs.RibbonDiagrams.areLevel_of_isHandleslide`: the moves.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV

/-- The diagrams lie on one surface, up to an orientation preserving diffeomorphism which carries
the basepoints along, and isotopies and handleslides off the basepoints join their circles. -/
def AreLevel (D D' : PointedDiagram) : Prop :=
  ∃ (h : D.d = D'.d) (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
    IsOrientationPreservingOn φ univ ∧ φ '' range D.w = range D'.w ∧
      SystemsJoined (range D'.w) (fun i => φ ∘ D.lower i) (fun i => D'.lower (Fin.cast h i)) ∧
      SystemsJoined (range D'.w) (fun i => φ ∘ D.upper i) (fun i => D'.upper (Fin.cast h i))

section Systems

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {avoid : Set X} {n m : ℕ}

/-- Joined systems stay joined when their index is renamed. -/
theorem systemsJoined_cast (h : n = m) {γ γ' : Fin m → Circle → X}
    (hj : SystemsJoined avoid γ γ') :
    SystemsJoined avoid (fun i => γ (Fin.cast h i)) fun i => γ' (Fin.cast h i) := by
  subst h
  exact hj

/-- Systems with the same circles are joined. -/
theorem systemsJoined_of_range_eq {γ γ' : Fin n → Circle → X} (h : IsSystem avoid γ)
    (h' : IsSystem avoid γ') (he : range (range ∘ γ') = range (range ∘ γ)) :
    SystemsJoined avoid γ γ' :=
  .single ⟨h, h', .inl (h.isSmoothCircleIsotopy he)⟩

/-- An isotopy to a family with another name for the index. -/
theorem isSmoothCircleIsotopy_cast (h : n = m) {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X}
    (hi : IsSmoothCircleIsotopy avoid γ γ') :
    IsSmoothCircleIsotopy avoid γ fun i => γ' (Fin.cast h i) := by
  subst h
  exact hi

/-- A handleslide to a family with another name for the index. -/
theorem isSmoothHandleslide_cast (h : n = m) {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X}
    (hi : IsSmoothHandleslide avoid γ γ') :
    IsSmoothHandleslide avoid γ fun i => γ' (Fin.cast h i) := by
  subst h
  exact hi

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- The circles of a family with another name for the index. -/
theorem range_range_cast (h : n = m) (γ : Fin m → Circle → X) :
    range (range ∘ fun i => γ (Fin.cast h i)) = range (range ∘ γ) := by
  subst h
  rfl

end Systems

variable {D D' D'' : PointedDiagram}

/-- The lower circles under a diffeomorphism which carries the basepoints along. -/
theorem isSystem_lower_map (hk : D.k = 1) (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (hw : φ '' range D.w = range D'.w) : IsSystem (range D'.w) fun i => φ ∘ D.lower i :=
  hw ▸ ((isSystem_lower (z := ∅) hk fun _ => disjoint_empty _).mono subset_union_left).map φ

/-- The upper circles under a diffeomorphism which carries the basepoints along. -/
theorem isSystem_upper_map (hk : D.k = 1) (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (hw : φ '' range D.w = range D'.w) : IsSystem (range D'.w) fun i => φ ∘ D.upper i :=
  hw ▸ ((isSystem_upper (z := ∅) hk fun _ => disjoint_empty _).mono subset_union_left).map φ

/-- The lower circles with another name for the index. -/
theorem isSystem_lower_cast (hk : D.k = 1) {n : ℕ} (h : n = D.d) :
    IsSystem (range D.w) fun i => D.lower (Fin.cast h i) :=
  ((isSystem_lower (z := ∅) hk fun _ => disjoint_empty _).mono subset_union_left).reindex
    (finCongr h)

/-- The upper circles with another name for the index. -/
theorem isSystem_upper_cast (hk : D.k = 1) {n : ℕ} (h : n = D.d) :
    IsSystem (range D.w) fun i => D.upper (Fin.cast h i) :=
  ((isSystem_upper (z := ∅) hk fun _ => disjoint_empty _).mono subset_union_left).reindex
    (finCongr h)

/-- A diagram is level with itself. -/
theorem AreLevel.refl (D : PointedDiagram) : AreLevel D D :=
  ⟨rfl, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, isOrientationPreservingOn_refl D, image_id _,
    .refl _ _, .refl _ _⟩

/-- Level diagrams are level in either order. -/
theorem AreLevel.symm (h : AreLevel D D') : AreLevel D' D := by
  obtain ⟨hd, φ, hφ, hw, hl, hu⟩ := h
  have hw' : φ.symm '' range D'.w = range D.w := by simp [← hw, image_image]
  have key : ∀ {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface},
      SystemsJoined (range D'.w) (fun i => φ ∘ γ i) (fun i => γ' (Fin.cast hd i)) →
      SystemsJoined (range D.w) (fun i => φ.symm ∘ γ' i) fun i => γ (Fin.cast hd.symm i) := by
    intro γ γ' h
    have h1 := systemsJoined_cast hd.symm (h.map φ.symm).symm
    rw [hw'] at h1
    simpa [← comp_assoc, show φ.symm ∘ φ = id from funext φ.symm_apply_apply] using h1
  exact ⟨hd.symm, φ.symm, isOrientationPreservingOn_symm hφ, hw', key hl, key hu⟩

/-- Being level is transitive. -/
theorem AreLevel.trans (h : AreLevel D D') (h' : AreLevel D' D'') : AreLevel D D'' := by
  obtain ⟨hd, φ, hφ, hw, hl, hu⟩ := h
  obtain ⟨hd', ψ, hψ, hw', hl', hu'⟩ := h'
  have key : ∀ {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface}
      {γ'' : Fin D''.d → Circle → D''.Surface},
      SystemsJoined (range D'.w) (fun i => φ ∘ γ i) (fun i => γ' (Fin.cast hd i)) →
      SystemsJoined (range D''.w) (fun i => ψ ∘ γ' i) (fun i => γ'' (Fin.cast hd' i)) →
      SystemsJoined (range D''.w) (fun i => (φ.trans ψ) ∘ γ i)
        fun i => γ'' (Fin.cast (hd.trans hd') i) := by
    intro γ γ' γ'' h h'
    have h1 := h.map ψ
    rw [hw'] at h1
    exact h1.trans (systemsJoined_cast hd h')
  refine ⟨hd.trans hd', φ.trans ψ, fun x _ => BP.det_mfderiv_comp_pos (f := φ)
    (g := ψ) (φ.mdifferentiable (by simp) x) (ψ.mdifferentiable (by simp) _) (hφ _ trivial)
    (hψ _ trivial), ?_, key hl hl', key hu hu'⟩
  rw [← hw', ← hw, image_image]
  rfl

/-- Diffeomorphic diagrams with one basepoint are level. -/
theorem areLevel_of_isPointedDiffeomorphism (hk : D.k = 1) (hk' : D'.k = 1)
    {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (h : D.IsPointedDiffeomorphism D' φ) :
    AreLevel D D' := by
  obtain ⟨ho, hl, hu, hw⟩ := h
  have hd : D.d = D'.d := d_eq_of_equiv φ.toHomeomorph hw
  exact ⟨hd, φ, ho, hw, systemsJoined_of_range_eq (isSystem_lower_map hk φ hw)
      (isSystem_lower_cast hk' hd) ((range_range_cast hd _).trans hl.symm),
    systemsJoined_of_range_eq (isSystem_upper_map hk φ hw)
      (isSystem_upper_cast hk' hd) ((range_range_cast hd _).trans hu.symm)⟩

/-- Isotopic diagrams with one basepoint are level. -/
theorem areLevel_of_isIsotopic (hk : D.k = 1) (hk' : D'.k = 1) (h : D.IsIsotopic ∅ D' ∅) :
    AreLevel D D' := by
  obtain ⟨e, hw, -, hl, hu⟩ := h
  rw [union_empty] at hl hu
  have hd : D.d = D'.d := d_eq_of_equiv e.toHomeomorph hw
  exact ⟨hd, realDiffeomorph e, BP.isOrientationPreservingOn_biholomorphism e, hw,
    .single ⟨isSystem_lower_map hk (realDiffeomorph e) hw, isSystem_lower_cast hk' hd,
      .inl (isSmoothCircleIsotopy_cast hd hl)⟩,
    .single ⟨isSystem_upper_map hk (realDiffeomorph e) hw, isSystem_upper_cast hk' hd,
      .inl (isSmoothCircleIsotopy_cast hd hu)⟩⟩

/-- Diagrams with one basepoint which differ by a handleslide are level. -/
theorem areLevel_of_isHandleslide (hk : D.k = 1) (hk' : D'.k = 1) (h : D.IsHandleslide ∅ D' ∅) :
    AreLevel D D' := by
  obtain ⟨e, hw, -, hs⟩ := h
  simp only [union_empty] at hs
  have hd : D.d = D'.d := d_eq_of_equiv e.toHomeomorph hw
  have sl := isSystem_lower_map hk (realDiffeomorph e) hw
  have su := isSystem_upper_map hk (realDiffeomorph e) hw
  have sl' := isSystem_lower_cast hk' hd
  have su' := isSystem_upper_cast hk' hd
  refine ⟨hd, realDiffeomorph e, BP.isOrientationPreservingOn_biholomorphism e, hw, ?_⟩
  rcases hs with ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact ⟨systemsJoined_of_range_eq sl sl' ((range_range_cast hd _).trans hl.symm),
      .single ⟨su, su', .inr (isSmoothHandleslide_cast hd hu)⟩⟩
  · exact ⟨.single ⟨sl, sl', .inr (isSmoothHandleslide_cast hd hl)⟩,
      systemsJoined_of_range_eq su su' ((range_range_cast hd _).trans hu.symm)⟩

end FurtherProofs.RibbonDiagrams

end
