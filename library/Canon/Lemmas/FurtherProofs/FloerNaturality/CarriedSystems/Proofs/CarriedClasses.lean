/-
Classes of discs and their domains on carried diagrams.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.VertexReading
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Classes of discs on carried diagrams

A diffeomorphism that carries the circles of one pointed diagram, in any order, to those of another
one carries the classes of Whitney discs, with their indices and their multiplicities.  So the order
of the domains and sets of generators that are closed under classes are carried back.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedDiagram.exists_equiv_class`: the classes.
* `FurtherProofs.FloerNaturality.IsCarriedDiagram.hasDomainOrder`: the order of the domains.
* `FurtherProofs.FloerNaturality.isClassClosed_of_readsGenerators`: the generators of a `Spin^c`
  structure.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (h : IsCarriedDiagram P Q Φ)

/-- **The classes are carried**, with their indices and multiplicities. -/
theorem IsCarriedDiagram.exists_equiv_class (x y : P.Generator) :
    ∃ Ψ : Degeneration.Cls P.lower P.upper x y ≃
        Degeneration.Cls Q.lower Q.upper (h.generatorEquiv x) (h.generatorEquiv y),
      ∀ φ, (∀ μ, IsMaslovIndex (range ∘ Q.lower) (range ∘ Q.upper) (Ψ φ) μ ↔
          IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) φ μ) ∧
        ∀ p k, IsClassMultiplicity (range ∘ Q.lower) (range ∘ Q.upper) (Φ p) (Ψ φ) k ↔
          IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) p φ k := by
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  let K : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d) := fun _ _ => 0
  have hcar : ∀ x : P.Generator, Carries (Homeomorph.refl Q.Surface)
      (markedGenerator P h.surface x).1 (h.generatorEquiv x).1 := fun x =>
    let ⟨p, σ, hp, hy⟩ := h.carries_iff.2 (Eq.refl (h.generatorEquiv x))
    ⟨Φ ∘ p, σ, (SymFamily.symmetricMap_mk Φ p).symm.trans (congrArg _ hp), hy⟩
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass (a := range ∘ (markedDiagram P h.surface).lower)
    (b := range ∘ (markedDiagram P h.surface).upper) (a' := range ∘ Q.lower) (b' := range ∘ Q.upper)
    (τ := π) (ρ := ρ) h.d_eq (h := Homeomorph.refl Q.Surface) mdifferentiable_id mdifferentiable_id
    (intertwinesPaths_castPath_self (S := Q.Surface) h.d_eq K) (fun i => (hπ i).trans (by simp))
    (fun i => (hρ i).trans (by simp)) (hcar x) (hcar y) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  refine ⟨(P.pushClass Φ h.orientation x.1 y.1).trans Ψ, fun φ => ⟨fun μ => ?_, fun p k => ?_⟩⟩
  · exact ((hΨ _).isMaslovIndex_iff μ).trans (P.isMaslovIndex_pushClass_iff Φ h.orientation x y φ μ)
  · exact ((hΨ _).isClassMultiplicity_iff _ k).trans
      (P.isClassMultiplicity_pushClass_iff Φ h.orientation x.1 y.1 φ p k)

variable {S : Set P.Generator} {S' : Set Q.Generator}

include h in
/-- The points off the circles are carried to each other. -/
theorem IsCarriedDiagram.mem_offCurves_iff (p : P.Surface) :
    Φ p ∈ offCurves (range ∘ Q.lower) (range ∘ Q.upper) ↔
      p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) := by
  have key : ∀ {c : Fin P.d → Circle → P.Surface} {c' : Fin Q.d → Circle → Q.Surface},
      (range fun i => range (Φ ∘ c i)) = range (range ∘ c') →
        ((Φ p ∈ ⋃ i, range (c' i)) ↔ p ∈ ⋃ i, range (c i)) := fun {c c'} e => by
    have e' : ⋃ i, range (c' i) = ⋃ i, range (Φ ∘ c i) :=
      sUnion_range (range ∘ c') ▸ e ▸ sUnion_range fun i => range (Φ ∘ c i)
    simp only [e', mem_iUnion, mem_range, comp_apply]
    exact exists₂_congr fun _ _ => Φ.injective.eq_iff
  exact not_congr (or_congr (key h.lower) (key h.upper))

/-- **The order of the domains** is carried back. -/
theorem IsCarriedDiagram.hasDomainOrder (hS : ∀ x ∈ S, h.generatorEquiv x ∈ S')
    (hord : HasDomainOrder Q S') : HasDomainOrder P S := by
  intro x hx y hy φ φ' f f' μ μ' hμ hμ' hf hf' hle hff q hq
  obtain ⟨Ψ, hΨ⟩ := h.exists_equiv_class x y
  have hoff := h.mem_offCurves_iff
  have hsymm : ∀ {p}, p ∈ offCurves (range ∘ Q.lower) (range ∘ Q.upper) →
      Φ.symm p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) := fun {p} hp =>
    (hoff _).1 ((Φ.apply_symm_apply p).symm ▸ hp)
  have hd : ∀ {φ f}, IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f →
      IsDomain (range ∘ Q.lower) (range ∘ Q.upper) (Ψ φ) (f ∘ Φ.symm) := fun {φ f} hf p hp k => by
    have h1 := (hΨ φ).2 (Φ.symm p) k
    rw [Φ.apply_symm_apply] at h1
    exact h1.trans (hf _ (hsymm hp) k)
  have key := hord _ (hS x hx) _ (hS y hy) (Ψ φ) (Ψ φ') (f ∘ Φ.symm) (f' ∘ Φ.symm) μ μ'
    (((hΨ φ).1 μ).2 hμ) (((hΨ φ').1 μ').2 hμ') (hd hf) (hd hf') hle (fun p hp => hff _ (hsymm hp))
    (Φ q) ((hoff q).2 hq)
  simpa using key

/-- **Sets that are closed under classes** are carried back. -/
theorem IsCarriedDiagram.isClassClosed (hS : ∀ x, x ∈ S ↔ h.generatorEquiv x ∈ S')
    (hc : IsClassClosed Q S') : IsClassClosed P S := fun x y ⟨φ⟩ =>
  (hS x).trans ((hc _ _ ⟨(h.exists_equiv_class x y).choose φ⟩).trans (hS y).symm)

/-- **The generators of a `Spin^c` structure** on another surface are closed under classes. -/
theorem isClassClosed_of_readsGenerators {X : BasedThreeManifold} {s : X.SpinClass}
    {D : AnalyticDiagram X.orientation} {κ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (H : IsDiagramMarking P D κ) (hk : P.k = 1) (hS : ReadsGenerators D s κ S) :
    IsClassClosed P S := by
  have h : IsCarriedDiagram P (AnalyticBridge.pointed D H.genus_pos) κ :=
    ⟨hk, rfl, H.orientation, fun m _ => H.basepoint m, H.lower, H.upper⟩
  refine h.isClassClosed (fun x => (hS x).trans ⟨fun ⟨y, hy⟩ => ?_, fun hx =>
    ⟨⟨h.generatorEquiv x, hx⟩, h.carries_iff.2 rfl⟩⟩) (isClassClosed_spinGenerators' H.genus_pos s)
  exact (h.carries_iff (y := y.1)).1 hy ▸ y.2

end FurtherProofs.FloerNaturality
