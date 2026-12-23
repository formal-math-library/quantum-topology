import Canon.Lemmas.FurtherTheorems.TangleCobordism.Classes
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Arcs
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMorphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Moved
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Ends
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Retimed
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.Shifts

/-!
# Isomorphisms inside a disc

The class of an isomorphism of the parts of two marked tangle diagrams inside a disc, tensored with
the identity outside, is an isomorphism of the complexes in the category `K_w`.  So are the maps of
the isotopies of the plane and of the Reidemeister moves.

## Main results

* `FurtherTheorems.TangleMovieMap.exists_comp_eq_id`: the inverse of such a class.
* `FurtherTheorems.TangleMovieMap.isMarkMatching_marks`,
  `FurtherTheorems.TangleMovieMap.exists_comp_eq_id_of_isStepMap`: an isotopy of the plane and a
  Reidemeister move match the marks, and their maps are isomorphisms.
-/

open CategoryTheory FurtherTheorems.TangleMovie
open FurtherTheorems.TangleCobordism (IsMarkMatching IsMorphism IsNullMorphism chainParity
  exists_endsAgree exists_isClosedMarks exists_presents isMarkMatching_of_agreeOff
  isMarkMatching_of_moved isMorphism_of_isInsideMap openDisc_subset_disc smul_eq_smul_of_isClass)

namespace FurtherTheorems.TangleMovieMap

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M N : MarkedCode ε}

/-- A map of chains that is homotopic to the identity has the class of the identity. -/
theorem eq_id_of_isNullHomotopic {R : M.Mark → M.Mark → Prop} {Q : M.Position → M.Position → Prop}
    (hR : ∀ p, R (M.marking.boundaryMark _ p) (M.marking.boundaryMark _ p))
    {f : M.Chain n →ₗ[ℚ] M.Chain n} (hf : IsNullHomotopic R Q n (f - LinearMap.id))
    {φ : ShiftedHom (M.complex n) (M.complex n) (0 : ZMod 2 × ℤ)} (hφ : IsClass φ f) :
    φ = ShiftedHom.mk₀ 0 rfl (𝟙 _) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  have e : chainParity M M 0 = 0 := by
    rw [chainParity, add_assoc, CharTwo.add_self_eq_zero]
    rfl
  have h : IsNullMorphism (chainParity M M 0) (-(0 : ZMod 2 × ℤ).2)
      ((1 : ℤ) • f - (1 : ℤ) • LinearMap.id) := by
    rw [e, one_smul, one_smul]
    exact ⟨η, K, fun i => h₁.1 _ _ (hR i), h₂, fun v => (h₃ v).trans (one_smul ℤ _).symm,
      fun i => h₄.1 _ _ (hR i), by simpa using h₅, fun v => (h₆ v).trans (by
        rw [show MatrixFactorization.paritySign 0 = 1 from rfl, one_smul])⟩
  have := smul_eq_smul_of_isClass hφ (isClass_id M rfl) h
  rwa [one_smul, one_smul] at this

/-- **The class of an isomorphism inside a disc is an isomorphism.** -/
theorem exists_comp_eq_id {R : M.Mark → N.Mark → Prop} (hR : IsMarkMatching R)
    {f : M.Chain n →ₗ[ℚ] N.Chain n} (hf : IsInsideIso R n f)
    {φ : ShiftedHom (M.complex n) (N.complex n) (0 : ZMod 2 × ℤ)} (hφ : IsClass φ f) :
    ∃ ψ : ShiftedHom (N.complex n) (M.complex n) (0 : ZMod 2 × ℤ),
      φ.comp ψ (add_zero 0) = .mk₀ 0 rfl (𝟙 _) ∧ ψ.comp φ (add_zero 0) = .mk₀ 0 rfl (𝟙 _) := by
  obtain ⟨-, g, hg, h₁, h₂⟩ := hf
  have hg' : IsMorphism (chainParity N M 0) (-(0 : ZMod 2 × ℤ).2) g :=
    isMorphism_of_isInsideMap hR.flip hg
  obtain ⟨ψ, hψ⟩ := hg'.exists_isClass
  exact ⟨ψ, eq_id_of_isNullHomotopic (fun p => ⟨rfl, _, hR.boundary p⟩) h₁ (isClass_comp hφ hψ _),
    eq_id_of_isNullHomotopic (fun p => ⟨rfl, _, hR.boundary p⟩) h₂ (isClass_comp hψ hφ _)⟩

variable {F G : Frame ε}

/-- An isotopy of the plane and a Reidemeister move match the marks and the end points. -/
theorem isMarkMatching_marks (s : Step F G)
    (hs : s.kind = some .isotopy ∨ s.kind = some .reidemeister) : IsMarkMatching s.marks := by
  obtain ⟨S', -⟩ := exists_presents s
  obtain ⟨δ, hδ, ht⟩ := S'.top'
  obtain ⟨_, _, he⟩ := exists_endsAgree S' (ht 1 (sub_lt_self 1 hδ))
  obtain ⟨_, _, hM⟩ := exists_isClosedMarks (.refl F.tangle)
  obtain ⟨_, _, hM'⟩ := exists_isClosedMarks he
  obtain ⟨F₀, F₁, S, r, t, -, -, -, h⟩ := s.exists_shows
  rcases hs with hs | hs <;> rw [hs] at h
  · obtain ⟨Φ, g, -, -, -, hg, -, hR, -⟩ := h
    exact isMarkMatching_of_moved hM hM' (hg t) hR (g t).injective
  · obtain ⟨Φ, c, ρ, t₀, -, -, hρ, -, -, -, hR, -⟩ := h
    exact isMarkMatching_of_agreeOff hM hM' (openDisc_subset_disc.trans hρ) hR

/-- **The map of an isotopy of the plane or of a Reidemeister move is an isomorphism.** -/
theorem exists_comp_eq_id_of_isStepMap (s : Step F G)
    (hs : s.kind = some .isotopy ∨ s.kind = some .reidemeister) (e : stepShift n s.kind = 0)
    {φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n) (stepShift n s.kind)}
    (hφ : IsStepMap n s φ) :
    ∃ ψ : ShiftedHom (G.diagram.complex n) (F.diagram.complex n) (0 : ZMod 2 × ℤ),
      φ.comp ψ ((zero_add _).trans e) = .mk₀ 0 rfl (𝟙 _) ∧
        ψ.comp φ ((add_zero _).trans e) = .mk₀ 0 rfl (𝟙 _) := by
  have hR := isMarkMatching_marks s hs
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨κ, R, h⟩ := s
  rcases hs with rfl | rfl
  · exact exists_comp_eq_id hR hf hφ
  · exact exists_comp_eq_id hR hf hφ

end FurtherTheorems.TangleMovieMap
