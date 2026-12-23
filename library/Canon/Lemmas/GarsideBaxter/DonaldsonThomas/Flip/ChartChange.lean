import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.BoundaryPosition
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedRun

/-!
# Changes of triangulation as runs of mutations

A run of mutations is regular at a point when no step meets a zero or a pole.  Two triangulations
of one decorated surface are joined by a run and a bijection of their inner vertices when the run
carries the one exchange matrix to the other, each frozen vertex staying at its position on its
boundary interval, and, wherever it is regular, the coordinates of every
framed local system in the one chart to those in the other.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.IsRegularRun`: no zero and no pole along a run.
* `GarsideBaxter.DonaldsonThomas.IsRunBetween`: two triangulations joined by a run.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_isRegularRun`: regularity outside a polynomial.
-/

open Cluster MvPolynomial FockGoncharov

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

section Run

variable {I : Type*} [DecidableEq I] {K : Type*} [Field K]

/-- The run is **regular** at the point `x`: when its turn comes, the coordinate of each mutated
vertex is neither `0` nor `-1`. -/
def IsRegularRun : Matrix I I ℤ → List I → (I → K) → Prop
  | _, [], _ => True
  | ε, k :: ks, x =>
    x k ≠ 0 ∧ 1 + x k ≠ 0 ∧ IsRegularRun (matrixMutation id ε k) ks (xMutationValue ε k x)

/-- A regular concatenation is made of two regular runs. -/
theorem isRegularRun_append {ks ls : List I} :
    ∀ {ε : Matrix I I ℤ} {x : I → K}, IsRegularRun ε (ks ++ ls) x ↔ IsRegularRun ε ks x ∧
      IsRegularRun (ks.foldl (matrixMutation id) ε) ls (xMutationRun ε ks x) := by
  induction ks with
  | nil => simp [IsRegularRun, xMutationRun]
  | cons k ks ih => simp [IsRegularRun, xMutationRun, ih, and_assoc]

/-- A run is regular outside the zeros of a polynomial that is not zero at the positive points. -/
theorem exists_isRegularRun {I : Type*} [DecidableEq I] (ks : List I) :
    ∀ (ε : Matrix I I ℤ) (f : I → ∀ (K : Type) [Field K] [CharZero K], (I → K) → K),
      (∀ i, IsPositiveRational (f i)) →
      ∃ q : MvPolynomial I ℚ, (∀ x : I → ℝ, (∀ i, 0 < x i) → 0 < aeval x q) ∧
        ∀ (K : Type) [Field K] [CharZero K] (x : I → K), aeval x q ≠ 0 →
          IsRegularRun ε ks fun i => f i K x := by
  induction ks with
  | nil => exact fun _ _ _ => ⟨1, fun _ _ => by simp, fun _ _ _ _ _ => trivial⟩
  | cons k ks ih =>
    intro ε f hf
    obtain ⟨q, hq, hq'⟩ := ih (matrixMutation id ε k)
      (fun i K _ _ x => xMutationValue ε k (fun j => f j K x) i)
      fun i => isPositiveRational_run [k] ε f hf i
    obtain ⟨q₀, N, D, hpos, hval⟩ := hf k
    obtain ⟨q₁, N₁, D₁, hpos₁, hval₁⟩ := IsPositiveRational.one.add (hf k)
    refine ⟨q₀ * q₁ * q, fun x hx => ?_, fun K _ _ x hx => ?_⟩
    · simp only [map_mul]
      exact mul_pos (mul_pos (hpos x hx).1 (hpos₁ x hx).1) (hq x hx)
    · simp only [map_mul, mul_ne_zero_iff] at hx
      obtain ⟨h0, h1, h2⟩ := hval K x hx.1.1
      obtain ⟨h0', h1', h2'⟩ := hval₁ K x hx.1.2
      refine ⟨h2.trans_ne (div_ne_zero h0 h1), Eq.trans_ne ?_ (div_ne_zero h0' h1'), hq' K x hx.2⟩
      exact h2'

end Run

section Triangulations

variable {M : Type*} [TopologicalSpace M] {P : Finset M} {m : ℕ}
  {F F' E E' : Type*} [Fintype F] [Fintype F']
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}

/-- The triangulations `T` and `T'` are **joined by the run** `ks` and the bijection `σ` of their
inner vertices: they join the whole seeds, keeping the positions of the frozen vertices on the
boundary intervals, and coordinates in the chart of `T` at which the run is
regular give those in the chart of `T'`. -/
def IsRunBetween (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E') (m : ℕ)
    (ks : List (InnerVertex T.side m)) (σ : InnerVertex T'.side m ≃ InnerVertex T.side m) : Prop :=
  IsSeedRunWith T.side T'.side m (IsBoundaryTracked T T' id) ks σ ∧
    ∀ (K : Type) [Field K] (L : FramedLocalSystem K m P) (x : InnerVertex T.side m → K),
      HasInnerCoordinates T L x → IsRegularRun (mTriangulationExchange T m) ks x →
        HasInnerCoordinates T' L fun i => xMutationRun (mTriangulationExchange T m) ks x (σ i)

end Triangulations

end GarsideBaxter.DonaldsonThomas
