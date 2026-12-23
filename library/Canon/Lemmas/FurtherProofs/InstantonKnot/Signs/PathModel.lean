/-
Equations on paths which are realised by bounded operators, seen from different times.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Equations on paths over a long cylinder

Two equations on paths are put far apart on the line.  The equation which arises looks near each of
two times like one of them.  Its sections, weights and borders are compared with those of the two.

## Main definitions

* `FurtherProofs.InstantonKnot.WeakSpaces.IsPathModel`: an equation on paths which is realised by
  a bounded operator.
* `FurtherProofs.InstantonKnot.IsPathHalf`: halves of a long line.
* `FurtherProofs.InstantonKnot.IsSeen`: terms and weights near a time.
* `FurtherProofs.InstantonKnot.IsMovedBorder`: borders which are moved in time.
-/

open Filter MeasureTheory Module Set UniformSpace
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {X : Type*} [AddCommGroup X] [Module ℝ X] {U U₀ : Submodule ℝ X}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (v : F →ₗᵢ[ℝ] Lp (Completion S) 2 (volume : Measure ℝ)) (path : E →L[ℝ] ℝ →ᵇ Completion S)
  {ι : Type*} (l : Filter ι)

/-- The sections in `U` are by `Φ` paths of smooth vectors, and their elements of `F` are these
paths after the weight `exp φ`.  On them the map `D` is `d/dt - T + K(t)`, and it is realised by
`L`. -/
structure WeakSpaces.IsPathModel (W : WeakSpaces U E F) (D : X → X) (L : E →L[ℝ] F)
    (Φ : U →ₗ[ℝ] ℝ → S) (K : ℝ → End ℝ S) (φ : ℝ → ℝ) : Prop where
  realises : W.Realises D L
  continuous : Continuous φ
  coeFn_incl (x : E) : v (W.incl x) =ᵐ[volume] path x
  coeFn_value (u : U) : v (W.value u) =ᵐ[volume] fun t => Real.exp (φ t) • (Φ u t : Completion S)
  contDiff (u : U) (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (Φ u t)
  continuous_term {p : ℝ → S} (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) (n : ℕ) :
    Continuous fun t => hT.embed n (K t (p t))
  solvesPath {u w : U} : D u = w → SolvesPath T K (Φ w) (Φ u)

/-- One of the halves into which the elements of `E` and `F` are cut is moved by the time `c i` and
multiplied by the cut-off `χ i`. -/
structure IsPathHalf (g : ι → E →L[ℝ] E) (gF : ι → F →L[ℝ] F) (χ : ι → ℝ → ℝ) (c : ι → ℝ) :
    Prop where
  abs_le_one (i : ι) (t : ℝ) : |χ i t| ≤ 1
  eventually_eq_one (R : ℝ) : ∀ᶠ i in l, ∀ t ∈ Icc (-R) R, χ i (t + c i) = 1
  path_apply (i : ι) (x : E) (t : ℝ) : path (g i x) t = χ i t • path x (t - c i)
  coeFn_apply (i : ι) (y : F) : v (gF i y) =ᵐ[volume] fun t => χ i t • v y (t - c i)

/-- The terms `K i` and the weights `φ i` look from the times `c i` like `K₀` and `φ₀`, the weights
up to the constants `κ i`. -/
structure IsSeen (K : ι → ℝ → End ℝ S) (φ : ι → ℝ → ℝ) (c κ : ι → ℝ) (K₀ : ℝ → End ℝ S)
    (φ₀ : ℝ → ℝ) : Prop where
  term {p : ℝ → S} (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) (n : ℕ) :
    TendstoLocallyUniformly (fun i t => hT.embed n (K i (t + c i) (p t)))
      (fun t => hT.embed n (K₀ t (p t))) l
  weight (R : ℝ) : ∀ᶠ i in l, ∀ t ∈ Icc (-R) R, φ i (t + c i) + κ i = φ₀ t
  exists_weight_le : ∃ C, ∀ i t, φ i (t + c i) + κ i ≤ φ₀ t + C

/-- The vectors of the border `f` for the sections `U₀` are moved by the maps `τ i`, as paths by the
time `c i`.  Its functions are values of paths, and the maps `τ' i` move these back. -/
structure IsMovedBorder (f : Border X X) (Φ₀ : U₀ →ₗ[ℝ] ℝ → S) (Φ : ι → U →ₗ[ℝ] ℝ → S) (c : ι → ℝ)
    (τ τ' : ι → X → X) : Prop where
  vector (j : Fin f.m) : ∃ u : U₀, f.ψ j = u ∧
    ∀ i, ∃ w : U, τ i (f.ψ j) = w ∧ ∀ t, Φ i w t = Φ₀ u (t - c i)
  function (k : Fin f.n) : ∃ (t₀ : ℝ) (n : ℕ) (q : Completion S →L[ℝ] ℝ),
    (∀ u : U₀, f.Q u k = q (hT.embed n (Φ₀ u t₀))) ∧
      ∀ i (u : U), f.Q (τ' i u) k = q (hT.embed n (Φ i u (t₀ + c i)))

end FurtherProofs.InstantonKnot
