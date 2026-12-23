/-
The definitions of the invariant Υ agree.
-/
import Canon.Lemmas.FurtherNotions.Upsilon.Degrees
import Canon.Lemmas.FurtherNotions.Upsilon.Proofs.GenericPath
import Canon.FurtherNotions.Agreement.Upsilon

/-!
# The definitions of the invariant Υ agree

Ozsváth, Stipsicz and Szabó define `Υ(t)` as the greatest degree of a homogeneous non-torsion class
of the `t`-modified knot Floer homology over the long power series in `v`.  For rational `t` the
polynomials in a root of `v` do as well, and then `Υ` is the continuous extension.  Both definitions
agree with `KnotFloer.IsUpsilon`, which is Livingston's description by the levels of `CFK^∞`.

## Main definitions

* `FurtherNotions.Upsilon.HoldsForKnot K P`: the property `P` of diagrams with a path of almost complex
  structures holds for the diagrams of the knot `K` at generic paths.

## Main results

* `FurtherNotions.isUpsilonOfKnot_iff`: the agreement for real `t`.
* `FurtherNotions.isUpsilonOfKnot_iff_rational`: the agreement for rational `t`.
-/

open HeegaardFloer KnotFloer
open Metric (sphere)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

namespace Upsilon

/-- The property `P` of doubly pointed diagrams with a path of almost complex structures holds for
the knot `K`: data for `Υ` of the knot exist, and for all of them `P` holds at a generic path. -/
def HoldsForKnot (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      {d : ℕ} (_a _b : Fin d → Set S) (_w _z : S), (ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop) : Prop :=
  (∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      IsUpsilon.IsData a b w z B V η K) ∧
    ∀ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
      (h : IsUpsilon.IsData a b w z B V η K), HoldsForGenericPath h.2.2.2 fun J => P a b w z J

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {f : Set.Icc (0 : ℝ) 2 → ℝ}

/-- The condition on the complex of a path that defines `Υ` may be replaced by one that is
equivalent for the complexes of generic paths. -/
theorem isUpsilon_iff_holdsForKnot
    {P : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      {d : ℕ} (a b : Fin d → Set S) (_w _z : S), (ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) →
      (↥(torus a ∩ torus b) → ℤ) → (↥(torus a ∩ torus b) → Fin 1 → ℚ) → Prop}
    (hP : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      {d : ℕ} {a b : Fin d → Set S} {w z : S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
      {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ},
      PathLaws a b w z J M A →
        (IsUpsilon.IsFunctionOfComplex (minusDifferential a b (fun _ : Fin 1 => w) J) M A f ↔
          P a b w z J M A)) :
    IsUpsilon K f ↔ HoldsForKnot K fun a b w z J => ∃ M A,
      IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧ P a b w z J M A := by
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun d => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun w => forall_congr' fun z => forall_congr' fun B => forall_congr' fun V =>
    forall_congr' fun η => forall_congr' fun h => ?_
  have := h.compactSpace
  have hlaws := holdsForGenericPath_pathLaws h
  constructor <;> intro h' <;> obtain ⟨U, hU, hUd, hUP⟩ := hlaws.and_of_compactSpace h' <;>
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩ <;> obtain ⟨hp, M, A, hMA, h⟩ := hUP J hJ
  · exact ⟨M, A, hMA, (hP (hp M A hMA)).1 h⟩
  · exact ⟨M, A, hMA, (hP (hp M A hMA)).2 h⟩

end Upsilon

open Upsilon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {f : Set.Icc (0 : ℝ) 2 → ℝ}

/-- **The definitions of Υ agree**: the greatest degrees of the non-torsion classes of the modified
knot Floer homologies are `-2` times the least levels of `CFK^∞` with a class. -/
theorem isUpsilonOfKnot_iff : IsUpsilonOfKnot K f ↔ IsUpsilon K f :=
  (isUpsilon_iff_holdsForKnot PathLaws.isFunctionOfComplex_iff).symm

/-- **Υ for rational parameters**: the function `f` is `Υ` of the knot exactly if it is continuous
and, for every diagram and generic path, `f t` is for every rational `t = m / n` the greatest degree
of a homogeneous class of the `t`-modified knot Floer homology, over the polynomials in
`v ^ (1 / n)`, that no power of `v` kills. -/
theorem isUpsilonOfKnot_iff_rational :
    IsUpsilonOfKnot K f ↔ Continuous f ∧ HoldsForKnot K fun a b w z J => ∃ M A,
      IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧
        ∀ (t : Set.Icc (0 : ℝ) 2) (m n : ℕ), 0 < n → (t : ℝ) = m / n →
          IsGreatest (rationalNonTorsionDegrees (minusDifferential a b ![w, z] J) M
            (fun x => A x 0) m n) (f t) := by
  have key := isUpsilon_iff_holdsForKnot (K := K) (f := f) PathLaws.isFunctionOfComplex_iff_rational
  rw [isUpsilonOfKnot_iff]
  by_cases hf : Continuous f
  · simpa [hf] using key
  · refine iff_of_false (fun h => hf ?_) fun h => hf h.1
    obtain ⟨⟨S, _, _, _, _, d, a, b, w, z, B, V, η, hdata⟩, hall⟩ := key.1 h
    obtain ⟨J, M, A, -, hc, -⟩ := (hall S _ _ _ _ d a b w z B V η hdata).exists_path
    exact hc

end FurtherNotions
