/-
The terms of families of equations between the links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InsideTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.PairTerms

/-!
# The terms of the families of a cube

The links in `B` show the last two pictures, so that they are vertices of a small cube.  Between two
links there is a family of equations for all times of the changes, and its terms live near the links
in between: they are the perturbation of the link and those of the pairs of links.  If two parts of
the changes have a small distance, then the links between them do not count.

## Main definitions

* `FurtherProofs.Orbifold.TermSpace N`: spaces of perturbations of a slice.
* `FurtherProofs.Orbifold.Passage.wallSlice`: the connections on the slices near a wall.
* `FurtherProofs.Orbifold.Passage.HasCubeTerms`: families with these terms.
* `FurtherProofs.Orbifold.Passage.IsPairTerm`: the perturbations of pairs of links.
* `FurtherProofs.Orbifold.WallPart.AreEarlyEnds`: ends which begin near the inner boundary of the
  neighbourhoods of the walls.
-/

open scoped Manifold Quaternion NNReal
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

/-- **A space of perturbations of a slice**: a sequence of slice terms with weights, whose weighted
series are slice terms.  The terms detect the coclosed one-forms. -/
structure TermSpace (N : SliceDatum (𝓡 3)) where
  /-- The slice terms. -/
  term : ℕ → SliceTerm N.bundle
  /-- The weights. -/
  weight : ℕ → ℝ≥0
  weight_pos (k : ℕ) : 0 < weight k
  exists_hasSum (C : ℝ≥0) : ∃ D : ℝ≥0, ∀ x : SumSpace, ‖x‖₊ ≤ C → ∃ S : SliceTerm N.bundle,
    S.majorant.bound ≤ D ∧ ∀ B, N.bundle.IsConnection B → ∀ y,
      HasSum (fun k => (x k / weight k) • (term k).toFun B y) (S.toFun B y)
  detects : SliceTerm.Detects (range term)

/-- The sum of `a` times the perturbation of the slice and the series with the coefficients `x`. -/
def TermSpace.value {N : SliceDatum (𝓡 3)} (V : TermSpace N) (a : ℝ) (x : SumSpace)
    (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : N.Slice) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  a • N.term.toFun B y + ∑' k, (x k / V.weight k) • (V.term k).toFun B y

variable {n m : ℕ}

/-- The vertex of the small cube which a link shows. -/
def resolution (v : Fin n → Fin (m + 2)) (i : Fin n) : Fin 2 := if v i = 0 then 0 else 1

/-- The times of the last changes. -/
def lastPieces (l : Fin n × Fin (m + 1) → ℝ) (i : Fin n) : ℝ := l (i, 0)

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- **Early ends** of a part, which begin by the time `b` earlier than the given ones. -/
def WallPart.AreEarlyEnds {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
    {ε : κ → ℝ} (X : WallPart w ε) (b : ℝ) (W : X.bundle.Ends N ε) : Prop :=
  X.ends.IsShift W ∧ ∀ k t y, 0 < t →
    ((W.endAt k).map (ε k * t, y) : M) = (w k).map (ε k * endPlace r (t - b), y)

namespace Passage

variable {S : (Fin n → Fin (m + 2)) → FloerSlice} {B : Set (Fin n → Fin (m + 2))}
  {K : ∀ v : B, Wall F (S v).datum r} {v u : B}

open Classical in
/-- **The connection on the slice** at the place `q` near the wall `s`. -/
def wallSlice (p : Passage (K v) (K u)) (s : B) (A : p.part → FormSpace) (q : ℝ) (y : (S s).Space) :
    PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  if h : (K s).map (q, y) ∈ p.part then WithLp.toLp 2 fun i => ∑ j,
    (if s = v ∨ s = u then (1 : Matrix (Fin 4) (Fin 4) ℝ) else
      (K s).metric.toFun ((K s).map (q, y))) i.succ j • A ⟨(K s).map (q, y), h⟩ j
  else 0

/-- **The terms of the family** between `v` and `u` are those for the perturbations `d` of pairs.
Near the wall of the link `s`, at the place `q`, the time after the changes before `s` is
`r + 33 / 8 + q`, and that before the changes after `s` is `r + 33 / 8 - q`. -/
structure HasCubeTerms (p : Passage (K v) (K u)) (R : ℝ) (V : ∀ s : B, TermSpace (S s).datum)
    (d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n)
    (P : Family p.bundle (Times (changes v.1 u.1))) : Prop where
  term_eq {s : B} (hu : u ≤ s) (hv : s ≤ v) {l : Times (changes v.1 u.1)} :
    cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1) ≠ 0 →
      ∀ {A}, p.bundle.IsConnection A → ∀ {q y} (h : (K s).map (q, y) ∈ p.part), |q| < r + 4 →
        P.term l A ⟨(K s).map (q, y), h⟩ = liftForm ((V s).value
          (vertexOnset R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
            (r + 33 / 8 + q) (r + 33 / 8 - q))
          (pairSum d R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
            (r + 33 / 8 + q) (r + 33 / 8 - q)) (p.wallSlice s A q) y)
  term_eq_zero {l : Times (changes v.1 u.1)} {A} (hA : p.bundle.IsConnection A) {x : p.part} :
    (∀ s : B, u ≤ s → s ≤ v →
      cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1) ≠ 0 →
        r + 4 ≤ |(K s).place x|) → P.term l A x = 0

/-- **A perturbation of the pair** of the links `s` and `w`: it is the path `β` of perturbations at
the wall of `s`, before the changes, and the path `α` at the wall of `w`, after them. -/
structure IsPairTerm (p : Passage (K v) (K u)) (V : ∀ s : B, TermSpace (S s).datum) (s w : B)
    (β α : ℝ → SumSpace) (P : Perturbation p.bundle) : Prop where
  isInside : P.IsInside {x | r + 33 / 8 - (K s).place x ∈ Icc (1 / 4) (3 / 4) ∨
    r + 33 / 8 + (K w).place x ∈ Icc (1 / 4) (3 / 4)}
  eq_before {A} (hA : p.bundle.IsConnection A) {q y} (h : (K s).map (q, y) ∈ p.part) :
    |q| < r + 4 → P.toFun A ⟨(K s).map (q, y), h⟩ =
      liftForm ((V s).value 0 (β (r + 33 / 8 - q)) (p.wallSlice s A q) y)
  eq_after {A} (hA : p.bundle.IsConnection A) {q y} (h : (K w).map (q, y) ∈ p.part) :
    |q| < r + 4 → P.toFun A ⟨(K w).map (q, y), h⟩ =
      liftForm ((V w).value 0 (α (r + 33 / 8 + q)) (p.wallSlice w A q) y)

end Passage

end FurtherProofs.Orbifold
