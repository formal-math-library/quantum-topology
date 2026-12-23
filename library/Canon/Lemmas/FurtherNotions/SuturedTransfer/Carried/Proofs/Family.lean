/-
A family of systems of orientations on all diagrams of a sutured manifold.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.DiagramSystems
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Systems
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Transfer

/-!
# A system carried to all diagrams

A system of an admissible diagram with cappings that link only linked generators has twisted groups
for each `Spin^c` structure.  These pass to all admissible diagrams.  So each of them has, with any
data, a system such that the systems with one difference from these have the same groups.

## Main results

* `FurtherNotions.SuturedTransfer.exists_carried`: the systems.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Sutured FarFloer.Sutured
open FurtherTheory.SuturedGraded
open StatementNotions (IsSuturedFloerHomology)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- Systems chosen for the single structures, put together: the systems that differ from the one by
characters differ by them from the chosen ones. -/
theorem exists_differsIn_glue [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (ors : γ.Spinc → T.Orientations) :
    ∃ or : T.Orientations, ∀ (s : γ.Spinc) (χ : Character M) (or₁ : T.Orientations),
      DiffersIn {s} χ or or₁ → DiffersIn {s} χ (ors s) or₁ := by
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  refine ⟨glueSystems cls (fun x y φ => (D.existsUnique_isGeneratorSpinc y).unique
    ((isGeneratorSpinc_iff_of_class φ _).1 (hcls x)) (hcls y)) ors,
    fun s χ or₁ hd x hx φ P η hP hη => ?_⟩
  obtain rfl : cls x = s := (mem_generatorsIn_iff (hcls x)).1 hx
  exact hd x hx φ P η hP hη

/-- **A system carried to all diagrams.**  A system of an admissible diagram whose surface is
connected, or has two circles in each component that has one, belongs to a family of systems on all
diagrams: the systems that differ from these by one family of characters have the same groups. -/
theorem exists_carried (hγ : γ.IsBalanced) {D₀ : BalancedDiagram γ} [Nonempty D₀.Surface]
    (h₀ : D₀.IsAdmissible) (hc : ConnectedSpace D₀.Surface ∨
      ∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1))
    (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper)) (or₀ : T₀.Orientations) :
    ∃ carried : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
        (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), T.Orientations,
      carried D₀ T₀ = or₀ ∧
        ∀ δ, ∃ (A : ModuleCat ℤ) (B : γ.Spinc → ModuleCat ℤ),
          ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
            ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
              SurfaceFloerData.IsDifference (carried D T) or δ → IsSuturedFloerHomology or A B := by
  choose G hG hgen using fun s : γ.Spinc => exists_hasTwistedGroupsIn (O := {s}) h₀
    (hasTwistedCore hγ h₀) (exists_linkedCappings (hc.imp_right Or.inl)) T₀ or₀
  -- the systems with their groups
  have hX : ∀ (D : BalancedDiagram γ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), ∃ or : T.Orientations,
        (D₀ = D → HEq T₀ T → HEq or₀ or) ∧ (D.IsAdmissible → ∀ s χ or₁,
          DiffersIn {s} χ or or₁ → T.HoldsForGenericPath fun J =>
            Nonempty (T.homology J or₁ (generatorsIn {s} D) ≃+ G s χ)) := fun D hne T => by
    by_cases h : D₀ = D ∧ HEq T₀ T
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      exact ⟨or₀, fun _ _ => HEq.rfl, fun _ => hgen⟩
    have h' : ∀ {or : T.Orientations}, D₀ = D → HEq T₀ T → HEq or₀ or := fun h₁ h₂ =>
      absurd ⟨h₁, h₂⟩ h
    by_cases hD : D.IsAdmissible
    · choose ors hors using fun s => ((hG s).transfer hγ h₀ hD).exists_orientations hD T
      obtain ⟨or, hor⟩ := exists_differsIn_glue ors
      exact ⟨or, h', fun _ s χ or₁ hd => hors s χ or₁ (hor s χ or₁ hd)⟩
    · obtain ⟨or⟩ := SurfaceFloerData.nonempty_orientations T
      exact ⟨or, h', fun h => absurd h hD⟩
  choose c hc₀ hc using hX
  refine ⟨fun D hne T => c D hne T, (eq_of_heq (hc₀ D₀ _ T₀ rfl HEq.rfl)).symm,
    fun δ => ⟨ModuleCat.of ℤ (⨁ s, G s (δ s)), fun s => G s (δ s), fun D _ hD T or hd =>
      isSuturedFloerHomology_directSum hD fun s => ?_⟩⟩
  refine (hc D _ T hD s (δ s) or fun x hx φ P η hP hη => ?_).mono fun J hJ => ?_
  · exact isDifference_iff.1 hd x s (by rwa [generatorsIn_singleton] at hx) φ P η hP hη
  · rwa [generatorsIn_singleton] at hJ

end FurtherNotions.SuturedTransfer

end
