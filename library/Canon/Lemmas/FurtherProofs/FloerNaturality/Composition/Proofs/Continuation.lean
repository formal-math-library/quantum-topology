/-
Continuation maps of paths that are regular in low index compose.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.LowTop

/-!
# Composition of continuation maps

Let a corner that is a cycle have one bijective triangle map.  Then two continuation maps that
follow each other are chain homotopic to every continuation map between their ends: after the
bijective triangle map and a continuation map both are triangle maps with the same path at the top
vertex.  So on homology continuation maps compose, and each of them depends on its ends only.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleMap.joining_comp`: a continuation map after a triangle
  map.
* `FurtherProofs.FloerNaturality.IsTriangleCorner.comp_joining`: two continuation maps.
* `FloerAnalysis.InducesOnHomology.eq_of_areEquivariantlyHomotopic`: what it gives on homology.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerAnalysis.FlavourLevels (HasStrongDomainAntichain restrictCoeff)
open scoped ENNReal Polynomial

noncomputable section

namespace FloerAnalysis

variable {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ} {a : G → G → ℤ → R}
  {b : G' → G' → ℤ → R}

/-- **Chain homotopic maps induce one map.** -/
theorem InducesOnHomology.eq_of_areEquivariantlyHomotopic
    {φ φ' : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)} {g g' : levelHomology a L →ₗ[R[X]] levelHomology b L}
    (h : InducesOnHomology φ g) (h' : InducesOnHomology φ' g')
    (e : AreEquivariantlyHomotopic (lowerLevel R G L) (levelDifferential a L) (lowerLevel R G' L)
      (levelDifferential b L) φ φ') : g = g' := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective y
  obtain ⟨hv, e₁⟩ := h.2.2 v hy
  obtain ⟨hv', e₂⟩ := h'.2.2 v hy
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  obtain ⟨-, -, H, -, hH⟩ := e
  have h0 : levelDifferential a L v = 0 := by
    have := hy 1
    rwa [one_smul, LinearEquiv.symm_apply_apply] at this
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨φ v - φ' v, ⟨H v, ?_⟩, ?_⟩)
  · rw [← LinearMap.sub_apply, hH, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      h0, map_zero, add_zero]
  · exact map_sub _ _ _

end FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {f : Flavour} {J : Fin N → Fin N → D.PathOn}
  {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  {θ : D.Generator j l} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  (H : IsTriangleCorner Δ p m f J G₁ G₂ G₃ θ hij hjl hil) (hp : 2 < p) (hp' : p ≠ ⊤)
  (h₁ : (-1 : ℤ) ∈ f.levels → HasStrongDomainAntichain (D.pair i j hij) G₁)
  (h₃ : (-1 : ℤ) ∈ f.levels → HasStrongDomainAntichain (D.pair i l hil) G₃)
  {P₀ P P' P'' : D.PathOn}
  {φ φ' : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)}

include H hp hp' h₁ h₃

/-- **A continuation map after a triangle map** is chain homotopic to every triangle map with the
other path at the top vertex. -/
theorem IsTriangleMap.joining_comp (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ)
    (hφ' : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P' φ') {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S P P' T) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G₁ f.levels)
      (levelDifferential (restrictCoeff (discs m (J i j)) G₁ G₁) f.levels)
      (lowerLevel (ZMod 2) G₃ f.levels)
      (levelDifferential (restrictCoeff (discs m P') G₃ G₃) f.levels)
      (levelMap (restrictCoeff (strips m S) G₃ G₃) f.levels ∘ₗ φ) φ' := by
  convert (hφ.comp_joining H hp hp' h₃ hS).areEquivariantlyHomotopic H hp hp' h₁ h₃ hS.isPath_top
    hS.top hφ' using 1

/-- **Continuation maps compose** up to chain homotopy, if the corner has one bijective triangle
map. -/
theorem IsTriangleCorner.comp_joining (hP₀ : (Δ.pairData i l hil).IsPath P₀)
    (hlow : IsLowRegular (D := D.pair i l hil) p G₃ P₀)
    (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P₀ φ) (hbij : Function.Bijective φ)
    {S S' S'' : ℝ → D.PathOn} {T T' T'' : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S P P' T)
    (hS' : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S' P' P'' T')
    (hS'' : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S'' P P'' T'') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G₃ f.levels)
      (levelDifferential (restrictCoeff (discs m P) G₃ G₃) f.levels)
      (lowerLevel (ZMod 2) G₃ f.levels)
      (levelDifferential (restrictCoeff (discs m P'') G₃ G₃) f.levels)
      (levelMap (restrictCoeff (strips m S') G₃ G₃) f.levels ∘ₗ
        levelMap (restrictCoeff (strips m S) G₃ G₃) f.levels)
      (levelMap (restrictCoeff (strips m S'') G₃ G₃) f.levels) := by
  obtain ⟨S₀, hS₀, -⟩ := exists_isLowRegularJoining (Δ.pairData i l hil) hp hp' hlow hS.bot hP₀
    hS.isPath_bot
  obtain ⟨g, hg, hB, -⟩ := hS₀.exists_bijective_inducesOnHomology H.one m hp hp' H.closed₃ f
    H.antichain₃ h₃
  have hφ₀ := hφ.comp_joining H hp hp' h₃ hS₀
  refine AreEquivariantlyHomotopic.of_comp_right
    (hφ₀.isEquivariantChainMap H hp hp' h₁ h₃ hS.isPath_bot hS.bot) (hB.comp hbij) ?_
  convert ((hφ₀.comp_joining H hp hp' h₃ hS).comp_joining H hp hp' h₃ hS').areEquivariantlyHomotopic
    H hp hp' h₁ h₃ hS''.isPath_top hS''.top (hφ₀.comp_joining H hp hp' h₃ hS'') using 1
  exact LinearMap.ext fun _ => rfl

end FurtherProofs.FloerNaturality
