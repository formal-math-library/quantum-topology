/-
The models of slides give the comparisons of the minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Handleslide
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TriangleEquivalence
import Canon.Lemmas.FloerAnalysis.TRI.Levels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid

/-!
# Comparisons from the models of slides

The quadruple of the model of a slide has pairs isotopic to the two diagrams.  The choice of
structures that gives the facts of a handleslide can also meet any further generic condition, so
it meets the one under which these facts and the rank inequality backwards make the triangle map
with the top generator an equivalence of the minus complexes.

## Main definitions

* `FloerAnalysis.MinusMoves.HasMinusModels`: models with that condition.

## Main results

* `FloerAnalysis.MinusMoves.hasSlideComparison_of_models`: the comparisons.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis _root_.FloerAnalysis.MinusMoves
open FurtherProofs.RationalSurgery

variable (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)

/-- Every slide of an upper circle between valid diagrams has an admissible quadruple of families
isotopic to those before and after it with the properties of a model for all data and with
equivalences of minus complexes by triangles through the top generator. -/
def HasMinusModels : Prop :=
  ∀ (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
    P.IsValid → Q.IsValid → e '' range P.D.w = range Q.D.w → e '' {P.z} = {Q.z} →
    range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
    IsSmoothHandleslide (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) Q.D.upper →
    ∃ (c : Fin 4 → Fin Q.D.d → Circle → Q.D.Surface)
      (hc : ∀ a, Isotopy.IsDiagramFamily Q.D (c a))
      (hx : ∀ a b, a ≠ b → CurveFamily.Crosses (c a) (c b))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅),
      IsSmoothCircleIsotopy (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.lower i) (c 0) ∧
      IsSmoothCircleIsotopy (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) (c 1) ∧
      IsSmoothCircleIsotopy (range Q.D.w ∪ {Q.z}) Q.D.upper (c 2) ∧
      (HS.familiesQuadruple Q.D c hc hx h3).IsAdmissible ∧
      ∀ Δ : MultiAnalyticData (HS.familiesQuadruple Q.D c hc hx h3),
        ∃ O θ θ' θ'', HS.QuadrupleModel Δ {Q.z} O θ θ' θ'' ∧
          HasTriangleEquivalence Good (M := HS.familiesQuadruple Q.D c hc hx h3) Q.k_eq_one Q.m
            Q.z Δ θ

variable {Good}

/-- **The comparisons.**  Models, squares zero and the theorem on triangles give comparisons for
all slides of upper circles between valid diagrams. -/
theorem hasSlideComparison_of_models
    (hsquare : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (htriangles : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hmodels : HasMinusModels Good) (P Q : DoublyPointed)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hP : P.IsValid) (hQ : Q.IsValid)
    (hw : e '' range P.D.w = range Q.D.w) (hez : e '' {P.z} = {Q.z})
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : IsSmoothHandleslide (range Q.D.w ∪ {Q.z}) (fun i => e ∘ P.D.upper i) Q.D.upper) :
    DoublyPointed.HasSlideComparison DoublyPointed.IsValid Good P Q := by
  obtain ⟨c, hc, hx, h3, h₀, h₁, h₂, hadm, hmodel⟩ := hmodels P Q e hP hQ hw hez hl hu
  obtain ⟨Δ⟩ := (HS.familiesQuadruple Q.D c hc hx h3).nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', M, hR⟩ := hmodel Δ
  let P₁ : DoublyPointed :=
    DoublyPointed.ofPair (HS.familiesQuadruple Q.D c hc hx h3) Q.m Q.k_eq_one Q.z 0 1 (by decide)
  let Q₁ : DoublyPointed :=
    DoublyPointed.ofPair (HS.familiesQuadruple Q.D c hc hx h3) Q.m Q.k_eq_one Q.z 0 2 (by decide)
  have hdis : Pairwise fun i j => Disjoint (range (e ∘ P.D.lower i)) (range (e ∘ P.D.lower j)) :=
    fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.injective (P.D.lower_disjoint hij)
  have hiP : P.D.IsIsotopic {P.z} P₁.D {P₁.z} := ⟨e, hw, hez, h₀, h₁⟩
  have hiQ : Q.D.IsIsotopic {Q.z} Q₁.D {Q₁.z} :=
    ⟨Diffeomorph.refl 𝓘(ℂ) Q.D.Surface ∞, image_id _, image_id _,
      HS.isSmoothCircleIsotopy_of_range_eq_left h₀ hl.symm hdis Q.D.lower_disjoint, h₂⟩
  have vP := (DoublyPointed.isValid_iff_of_isIsotopic hiP).1 hP
  have vQ := (DoublyPointed.isValid_iff_of_isIsotopic hiQ).1 hQ
  refine ⟨P₁, Q₁, Δ.pairData 0 1 (by decide), Δ.pairData 0 2 (by decide), ⟨hiP, vP⟩, ⟨hiQ, vQ⟩,
    fun G H hG hH => ?_⟩
  have hv₁ : P₁.D.VanishesOnPeriodic {Q.z} := vP.isRigid.vanishes
  have hv₂ : Q₁.D.VanishesOnPeriodic {Q.z} := vQ.isRigid.vanishes
  obtain ⟨J, K, hJG, hJH, hf, hequiv⟩ := HS.exists_quadrupleFacts_and M
    (fun i j h => hsquare _ (hadm.pair h.ne) (Δ.pairData i j h.ne))
    (fun u hu hv => htriangles _ Δ u hadm hu hv)
    (fun hv => MultiDiagram.exists_isLevelSystem _ M.notMem hv) hR G H hG hH
  exact ⟨J 0 1, J 0 2, hJG, hJH, (hf.conditional ⟨fun _ => hv₂, fun _ => hv₁⟩).1,
    fun hrev hA hB => hequiv hf hrev hA hB⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves
