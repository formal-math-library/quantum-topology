/-
On a diagram without periodic domains `μ - 2 n_w` is the difference of a grading.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Rigid

/-!
# A grading of a rigid diagram

Let `μ - 2 n_w` of a class depend on its ends only, as on a diagram with one basepoint whose
periodic domains vanish.  It adds under juxtaposition.  So, with one generator chosen among those
joined by classes, it is the difference of an integer function of the generators, whether or not all
generators are joined.

## Main results

* `FloerAnalysis.PointedDiagram.exists_grading_of_rigid`, `exists_grading_of_periodic_null`: the
  function.
-/

open Set HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable (D : PointedDiagram) (i₀ : Fin D.k)

/-- **A grading.**  Where two classes with the same ends agree on `μ - 2 n_w`, this is the
difference at the ends of an integer function of the generators. -/
theorem exists_grading_of_rigid
    (hrigid : ∀ (x y : D.Generator)
      (φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (μ μ' n n' : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ' →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ' n' →
        μ - 2 * n = μ' - 2 * n') :
    ∃ M : D.Generator → ℤ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
          μ - 2 * n = M x - M y := by
  classical
  let R : D.Generator → D.Generator → Prop := fun x y =>
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
  have hsymm : ∀ {x y}, R x y → R y x := fun {x y} ⟨φ⟩ => by
    obtain ⟨ψ, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 y.2 φ
    exact ⟨ψ⟩
  have htrans : ∀ {x y z}, R x y → R y z → R x z := fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩
  have hrefl : ∀ x, R x x := fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm
    (Path.Homotopic.Quotient.refl _)⟩
  let rep : D.Generator → D.Generator := fun x => @Classical.epsilon _ ⟨x⟩ (R x)
  have hrep : ∀ x, R x (rep x) := fun x => Classical.epsilon_spec ⟨x, hrefl x⟩
  have heq : ∀ {x y}, R x y → rep x = rep y := fun {x y} h => by
    have : R x = R y := funext fun z => propext ⟨fun h' => htrans (hsymm h) h', htrans h⟩
    simp only [rep, this]
  let φ₀ := fun x => Classical.choice (hrep x)
  choose μ₀ hμ₀ _ using fun x => TR.existsUnique_isMaslovIndex (φ₀ x)
  choose n₀ hn₀ _ using fun x => CLS.existsUnique_hasClassMultiplicity
    (fun k h => D.w_notMem i₀ (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => D.w_notMem i₀ (Or.inr (mem_iUnion.2 ⟨k, h⟩))) (φ₀ x)
  refine ⟨fun x => μ₀ x - 2 * n₀ x, fun x y φ μ n hμ hn => ?_⟩
  have key : ∀ r, r = rep y → ∀ (c : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 r.1) (ν m : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) c ν →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) c m →
        ν - 2 * m = μ + μ₀ y - 2 * (n + n₀ y) := by
    rintro r rfl c ν m hν hm
    exact hrigid _ _ c _ ν _ m _ hν
      ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        x.2 y.2 (rep y).2 hμ (hμ₀ y) _).2 rfl) hm
      (isClassMultiplicity_juxtapose (D.w_notMem i₀) x.2 y.2 (rep y).2 hn (hn₀ y))
  have := key (rep x) (heq ⟨φ⟩) (φ₀ x) _ _ (hμ₀ x) (hn₀ x)
  dsimp only
  omega

/-- **A grading without periodic domains.** -/
theorem exists_grading_of_periodic_null [Subsingleton (Fin D.k)]
    (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) f →
        ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f p = 0) :
    ∃ M : D.Generator → ℤ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
          μ - 2 * n = M x - M y :=
  D.exists_grading_of_rigid i₀ fun _ _ _ _ _ _ _ _ hμ hμ' hn hn' =>
    (D.rigid_of_periodic_null hnull i₀ (D.w_notMem i₀) hμ hμ' hn hn' hn hn').1

end FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram
