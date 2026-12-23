/-
Exchanges whose morphisms complement the action of a circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.NaturalLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.Complements
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.NeckMorphisms

/-!
# Morphisms that complement the action of a circle

When the maps of a change of the upper circles complement the action of points over one marked
surface, the morphism between the complexes of all paths complements the action of their parity.

## Main results

* `FurtherProofs.FloerNaturality.IsComplement.isComplementHom`: chain maps.
* `FurtherProofs.FloerNaturality.IsTopCorner.exists_isComplementHom`: changes of the upper
  circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Chain maps** that complement an endomorphism, as morphisms. -/
theorem IsComplement.isComplementHom {R : Type*} [CommRing R] {C C' : VariableComplex R}
    {φ : C.carrier →ₗ[R] C'.carrier} {a : Module.End R C'.carrier} (h : IsComplement C.variableMap
      C.differential C'.variableMap C'.differential a φ) (hφ ha) :
    IsComplementHom (VariableComplex.homMk (C := C') (C' := C') a ha)
      (VariableComplex.homMk (C := C) (C' := C') φ hφ) := by
  obtain ⟨-, p, s, e, hp, hs, he, h₁, h₂, h₃⟩ := h
  refine ⟨VariableComplex.homMk p hp, VariableComplex.homMk s hs, VariableComplex.homMk e he,
    ?_, ?_, ?_⟩
  · exact (VariableComplex.homMk_eq_iff _ _).2 h₁
  · exact (VariableComplex.homMk_eq_iff _ _).2 h₃.symm
  · exact (VariableComplex.homMk_eq_iff _ _).2 h₂

variable {N : ℕ} {M : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f : Flavour}
  {Z : MarkedSurface M.Surface}

/-- Maps that correspond to ones that complement each other do so. -/
theorem IsReadOn.isComplement {a b a' b' : Fin N} (hab : a ≠ b) (hab' : a' ≠ b')
    {S : Set (M.Generator a b)} {S' : Set (M.Generator a' b')} {P R : MarkedPath Z}
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)}
    {α : Module.End (ZMod 2) (S' × f.levels →₀ ZMod 2)}
    {β : Module.End (ZMod 2) (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)}
    (h : IsReadOn Z φ ψ) (h' : IsReadOn Z α β)
    (H : IsComplement (lowerLevel (ZMod 2) (markedPoint M Z a b '' S) f.levels)
      (pathDifferential (D := markedMulti M Z) m f (markedPoint M Z a b '' S) P)
      (lowerLevel (ZMod 2) (markedPoint M Z a' b' '' S') f.levels)
      (pathDifferential (D := markedMulti M Z) m f (markedPoint M Z a' b' '' S') R) β ψ) :
    IsComplement (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount (D := M.pair a b hab) m S Z P) f.levels)
      (lowerLevel (ZMod 2) S' f.levels)
      (levelDifferential (markedCount (D := M.pair a' b' hab') m S' Z R) f.levels) α φ := by
  obtain ⟨hψ, p, s, e, hp, hs, he, h₁, h₂, h₃⟩ := H
  obtain ⟨p', hp'⟩ := exists_isReadOn p
  obtain ⟨s', hs'⟩ := exists_isReadOn s
  obtain ⟨e', he'⟩ := exists_isReadOn e
  have hid : ∀ {a b : Fin N} {S : Set (M.Generator a b)}, IsReadOn Z
    (LinearMap.id : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] _) LinearMap.id := rfl
  have hadd : IsReadOn Z (φ ∘ₗ p' + s' ∘ₗ α) (ψ ∘ₗ p + s ∘ₗ β) := by
    have h₁ : IsReadOn Z (φ ∘ₗ p') (ψ ∘ₗ p) := comp_comp_eq hp' h
    have h₂ : IsReadOn Z (s' ∘ₗ α) (s ∘ₗ β) := comp_comp_eq h' hs'
    rw [IsReadOn, LinearMap.add_comp, LinearMap.comp_add]
    exact congrArg₂ (· + ·) h₁ h₂
  exact ⟨(h.areEquivariantlyHomotopic hab hab' h hψ.homotopic).1, p', s', e',
    (hp'.areEquivariantlyHomotopic hab' hab hp' hp.homotopic).1,
    (hs'.areEquivariantlyHomotopic hab' hab' hs' hs.homotopic).1,
    (he'.areEquivariantlyHomotopic hab hab' he' he.homotopic).1,
    IsReadOn.areEquivariantlyHomotopic hab hab (comp_comp_eq h hp') hid h₁,
    IsReadOn.areEquivariantlyHomotopic hab hab (comp_comp_eq (comp_comp_eq he' h') hp') hid h₂,
    IsReadOn.areEquivariantlyHomotopic hab' hab' hid hadd h₃⟩

variable {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {hk : M.k = 1}

/-- **A change of the upper circles** complements the action of a parity, when its maps over one
marked surface complement the action of points with this parity. -/
theorem IsTopCorner.exists_isComplementHom (C : IsTopCorner M m f (torsionGenerators M m) i hjl)
    {Δ : MultiAnalyticData M} {ι : Type*} [Fintype ι] {q : ι → M.Surface}
    (hq : ∀ c, q c ∉ ⋃ e, familySet M.curve e) (hcard : Even (Fintype.card ι))
    {μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2} (hμ : HasParity μ (M.curve i) (M.curve l) q)
    (H : ∀ P R φ, (markedMultiData Z Δ).IsRegularPath 3 i j hij P →
      (markedMultiData Z Δ).IsRegularPath 3 i l hil R →
        IsUpperMap (S₁ := torsionGenerators (markedMulti M Z) m i j)
          (S₃ := torsionGenerators (markedMulti M Z) m i l) (markedMultiData Z Δ) m f hjl P R φ →
          IsComplement (lowerLevel (ZMod 2) (torsionGenerators (markedMulti M Z) m i j) f.levels)
            (pathDifferential (D := markedMulti M Z) m f
              (torsionGenerators (markedMulti M Z) m i j) P)
            (lowerLevel (ZMod 2) (torsionGenerators (markedMulti M Z) m i l) f.levels)
            (pathDifferential (D := markedMulti M Z) m f
              (torsionGenerators (markedMulti M Z) m i l) R)
            (loopMap (D := markedMulti M Z) m f (torsionGenerators (markedMulti M Z) m i l)
              (Z.map ∘ q) R) φ)
    {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)} (h₁ : S₁ = torsionGenerators M m i j)
    (h₃ : S₃ = torsionGenerators M m i l) {hS : IsDiscSetting (M.pair i j hij) f S₁}
    {hS' : IsDiscSetting (M.pair i l hil) f S₃} {g : PathMaps hij hil m f S₁ S₃}
    (hg : IsRuleHom m (IsTurnRule hjl m f _ _) hk hS hS' g) :
    ∃ r t, IsComplementHom (loopHom (D := M.pair i l hil) μ m f hk hS' t) (g Z r t) := by
  subst h₁ h₃
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := C.exists_eq hg hP hR
  refine ⟨⟨_, lowPathOf _ hP⟩, ⟨_, lowPathOf _ hR⟩, ?_⟩
  have hoff : ∀ x, q x ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve l) := fun x =>
    FloerTheory.mem_offCurves_of_notMem (M.notMem_circle (hq x) i) (M.notMem_circle (hq x) l)
  rw [e, loopHom_eq_pathLoop (D := M.pair i l hil) m f hk hS' _ hoff hcard hμ]
  have key : ∀ {S₁ : Set ((markedMulti M Z).Generator i j)}
      {S₃ : Set ((markedMulti M Z).Generator i l)}, S₁ = torsionGenerators (markedMulti M Z) m i j →
      S₃ = torsionGenerators (markedMulti M Z) m i l →
      ∀ {ψ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)},
        IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ →
          IsComplement (lowerLevel (ZMod 2) S₁ f.levels)
            (pathDifferential (D := markedMulti M Z) m f S₁ P) (lowerLevel (ZMod 2) S₃ f.levels)
            (pathDifferential (D := markedMulti M Z) m f S₃ R)
            (loopMap (D := markedMulti M Z) m f S₃ (Z.map ∘ q) R) ψ := by
    rintro _ _ rfl rfl ψ hψ
    exact H P R ψ hP hR hψ
  exact IsComplement.isComplementHom (hφ.isComplement hij hil (isReadOn_levelMap fun _ _ _ => rfl)
    (key (image_markedPoint_torsionGenerators m hij Z) (image_markedPoint_torsionGenerators m hil Z)
      hψ)) _ _

end FurtherProofs.FloerNaturality
