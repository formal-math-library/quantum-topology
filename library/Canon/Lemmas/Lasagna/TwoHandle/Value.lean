/-
The value of a filling that is transverse to the cocores of a handle chart.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.TwoHandle.HandleChart
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams

/-!
# The value of a transverse filling

A standard filling has a value in the cabled homology: the class of the value of its diagram.
A filling transverse to the cocores has the values of the standard fillings to which it is
isotopic through transverse fillings.  The proof of the two-handle formula shows that there is
exactly one such value, that it does not depend on the position of the cocores, and that it is
invariant under all isotopies.

## Main definitions

* `Lasagna.cabledValue A D d v`: the class of the value of a diagram with a cable as output.
* `Lasagna.Filling.IsIsotopyTo ψ F F'`: the ambient isotopy `ψ` ends carrying `F` to `F'`.
* `Lasagna.HandleChart.TransverseIsotopic`, `Lasagna.HandleChart.HasValue`.
* `Lasagna.Theory.IsNeckCutting`: the properties of link homology that the proof uses.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}

/-- The class in the cabled homology of the value of a diagram whose output link is a cable. -/
def cabledValue (A : Theory.{v} R N) {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (D : Diagram Ls (cable T k)) (d : ι → ℤ × ℤ)
    (v : ∀ j, A.space (Ls j) (d j)) : ⨁ α : Fin m → ℤ, CabledHomology A T α :=
  DirectSum.lof R (Fin m → ℤ) (fun α => CabledHomology A T α)
    (fun i => (k.1 i : ℤ) - k.2 i)
    (CabledHomology.mk k (fun _ => rfl) (D.surface.degree N d) (A.evaluate D d v))

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

/-- The smooth isotopy `ψ` of `W` fixes the boundary and ends carrying the filling `F` to `F'`,
the parametrisations of the balls included. -/
def Filling.IsIsotopyTo (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × W => ψ q.1 q.2) ∧
    (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
    (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ 1 ((F.ball j).toFun p) = (F'.ball j).toFun p) ∧
    ψ 1 '' F.surface.carrier = F'.surface.carrier ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
      F.surface.frames = F'.surface.frames ∧
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' F.surface.normal = F'.surface.normal

namespace HandleChart

variable {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  (H : HandleChart o g η T)

/-- An ambient isotopy carries `F` to `F'` through fillings that are transverse to the cocores. -/
def TransverseIsotopic (F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W, F.IsIsotopyTo ψ F' ∧
    ∀ u ∈ Icc (0 : ℝ) 1, H.IsTransverse (fun j => ψ u '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames)

/-- The filling `F` with labels `v` has the value `x`: it is transversely isotopic to a standard
filling whose diagram has the value `x` on these labels. -/
def HasValue [Fintype ι] [LinearOrder ι] (A : Theory.{v} R N)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (d : ι → ℤ × ℤ)
    (v : ∀ j, A.space (Ls j) (d j)) (x : ⨁ α : Fin m → ℤ, CabledHomology A T α) : Prop :=
  ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ) (D : Diagram Ls (cable T k))
    (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
    H.TransverseIsotopic F G ∧ H.IsStandard r D G ∧ x = cabledValue A D d v

end HandleChart

/-- The properties of link homology used by the two-handle formula: split diagrams over two round
circles span, the round unknot has a class of `N - 1` dots which spans all but the classes of
homological degree `0` and lower quantum degree, and the empty link has nothing in negative quantum
degree. -/
structure Theory.IsNeckCutting (A : Theory.{v} R N) : Prop where
  /-- The values of a split diagram over two round circles span the module of its output link. -/
  span_split : ∀ E : Diagram FoldModel.sideLink FoldModel.neckLink, E.IsSplit →
    Submodule.span R (range fun q :
      Σ d : Bool → ℤ × ℤ, ∀ b, A.space (FoldModel.sideLink b) (d b) =>
        DirectSum.of (fun p => A.space FoldModel.neckLink p) (E.surface.degree N q.1)
          (A.evaluate E q.1 q.2)) = ⊤
  /-- A class of `N - 1` dots spans the unknot's module outside the bidegrees `(0, j)`, `j` below
  it. -/
  exists_isDot : ∃ x : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot x ∧
    ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), (p.1 = 0 ∧ p.2 < (N : ℤ) - 1) ∨
      ∃ c : R, DirectSum.of (fun q => A.space roundUnknot q) p y =
        c • DirectSum.of (fun q => A.space roundUnknot q) (0, (N : ℤ) - 1) x
  /-- The empty link has no classes of negative quantum degree. -/
  eq_zero_of_neg : ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p.2 < 0 → y = 0

end Lasagna

end
