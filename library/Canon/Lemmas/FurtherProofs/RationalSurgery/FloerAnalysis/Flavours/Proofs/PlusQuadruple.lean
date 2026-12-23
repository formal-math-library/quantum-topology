/-
A quadruple gives a chain map of all multiplicities between the counts of two of its pairs.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.HS.SlideReduction
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusRelation

/-!
# The counts of two pairs of a quadruple

When the triangles of each multiplicity of the first three families of a quadruple have their
ends, a top generator is a cycle of each multiplicity and the quadruple has the facts of a
handleslide, the triangles through the top give coefficients that commute with the counts of
discs of the pairs `(0, 1)` and `(0, 2)` in every multiplicity.  At multiplicity zero they are
injective on hat homology, so bijective when the ranks do not grow backwards.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasLevelEnds`: the ends hold at generic paths and families.

## Main results

* `FloerAnalysis.FlavourLevels.exists_isEquivUpTo_of_quadrupleFacts`: the equivalence.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels

/-- On admissible quadruples with one basepoint the triangles of each multiplicity of the first
three families have their ends, at generic paths and families. -/
def HasLevelEnds : Prop :=
  ∀ (M : MultiDiagram 4) (m : Fin M.k) (Δ : MultiAnalyticData M), M.k = 1 → M.IsAdmissible →
    Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.LevelEnds (M.curve 0) (M.curve 1) (M.curve 2) (M.w m) (J 0 1) (J 1 2) (J 0 2)
        (K 0 1 2)

/-- An injective linear map to a finite space whose rank is not larger is bijective. -/
theorem bijective_of_injective_of_finrank_le {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (hW : Module.Finite K W) {f : V →ₗ[K] W}
    (hf : Function.Injective f) (h : Module.finrank K W ≤ Module.finrank K V) :
    Function.Bijective f := by
  have hV : Module.Finite K V := Module.Finite.of_injective f hf
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) h)).1 hf⟩

/-- With constant levels the associated graded is the map itself. -/
theorem sameLevel_const {G G' Γ : Type*} (a : Γ) (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) :
    HS.sameLevel (fun _ => a) (fun _ => a) F = F :=
  HS.projEntries_eq_self fun _ _ _ => rfl

variable {Q : MultiDiagram 4} {u : Finset Q.Surface}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {θ : Q.Generator 1 2}

/-- **The triangles through a top generator are an equivalence up to every multiplicity** from
the counts of the pair `(0, 1)` to those of the pair `(0, 2)`. -/
theorem exists_isEquivUpTo_of_quadrupleFacts (hk : Q.k = 1) (m : Fin Q.k)
    (hf : HS.QuadrupleFacts Q u J K θ)
    (hrev : HS.RankLE (Q.pair 0 2 (by decide)) (J 0 2) u (Q.pair 0 1 (by decide)) (J 0 1) u)
    (hends : MinusTriangle.LevelEnds (Q.curve 0) (Q.curve 1) (Q.curve 2) (Q.w m) (J 0 1) (J 1 2)
      (J 0 2) (K 0 1 2))
    (hθ : ∀ (y : Q.Generator 1 2) (n : ℤ),
      levelCount SymmetricProductSpace.mk (range ∘ Q.curve 1) (range ∘ Q.curve 2) (Q.w m) (J 1 2)
        θ.1 y.1 n = 0) :
    ∃ f : ↥(univ : Set (Q.pair 0 1 (by decide)).Generator) →
        ↥(univ : Set (Q.pair 0 2 (by decide)).Generator) → ℤ → ZMod 2,
      (∀ x y n, f x y n ≠ 0 → ∃ ψ : TriangleClass (torus (range ∘ Q.curve 0))
        (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2)) x.1.1 θ.1 y.1.1,
          IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ 0 ∧
            IsTriangleMultiplicity (Q.w m) ψ n) ∧
      ∀ N : ℕ, IsEquivUpTo N (plusCount (Q.pair 0 1 (by decide)) m (J 0 1))
        (plusCount (Q.pair 0 2 (by decide)) m (J 0 2)) f := by
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  have : Finite (Degeneration.Gen (Q.curve 0) (Q.curve 1)) :=
    (Q.pair 0 1 (by decide)).finite_generator
  have : Finite (Degeneration.Gen (Q.curve 1) (Q.curve 2)) :=
    (Q.pair 1 2 (by decide)).finite_generator
  have : Finite (Degeneration.Gen (Q.curve 0) (Q.curve 2)) :=
    (Q.pair 0 2 (by decide)).finite_generator
  refine MinusTriangle.exists_forall_isEquivUpTo (Q.pair 0 1 (by decide)).isCurveFamily_lower
    (Q.pair 1 2 (by decide)).isCurveFamily_lower (Q.pair 0 2 (by decide)).isCurveFamily_upper
    (Q.pair 0 1 (by decide)).crosses (Q.pair 1 2 (by decide)).crosses
    (Q.pair 0 2 (by decide)).crosses Q.w m hends θ hθ hf.plain.comm₁ ?_
  have key : ∀ (f : (Q.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 2 →₀ ZMod 2))
      (d : (Q.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 1 →₀ ZMod 2))
      (d' : (Q.Generator 0 2 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 2 →₀ ZMod 2)),
      f = HS.sameLevel (fun _ => (0 : ℚ)) (fun _ => (0 : ℚ) - 0)
        (HS.slot (HS.tri Q K 0 1 2) θ) →
      d = HS.sameLevel (fun _ => (0 : ℚ)) (fun _ => (0 : ℚ))
        ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1)) →
      d' = HS.sameLevel (fun _ => (0 : ℚ) - 0) (fun _ => (0 : ℚ) - 0)
        ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2)) →
      ∀ h : f ∘ₗ d = d' ∘ₗ f, Function.Bijective (homologyMap f h) := by
    rintro f d d' rfl rfl rfl h
    have hfin : Finite (Q.Generator 0 2) := (Q.pair 0 2 (by decide)).finite_generator
    refine bijective_of_injective_of_finrank_le ?_ hf.plain.injective ?_
    · first
        | infer_instance
        | exact Module.Finite.quotient _ _
        | exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have h' := hrev.1
    erw [sameLevel_const, sameLevel_const] at h' ⊢
    exact h'
  exact key _ _ _ (HS.projEntries_eq_self fun _ _ _ => by simp).symm
    (HS.projEntries_eq_self fun _ _ _ => rfl).symm
    (HS.projEntries_eq_self fun _ _ _ => rfl).symm _

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
