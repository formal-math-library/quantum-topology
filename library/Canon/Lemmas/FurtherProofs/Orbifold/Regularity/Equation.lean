/-
Regularity of solutions of equations of Dirac type for sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Class

/-!
# Regularity of solutions on Riemannian four-orbifolds

A section `f` of class `L²_1` on compact sets which solves the equation
`∑ i, γ i (∇ i f) + Z f + q f f = κ`, with a parallel Dirac symbol `γ`, fields `Z` and `q` which are
smooth on the manifold and a right side `κ`, is smooth if `κ` is as regular as `f`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.ae_eq`: the covariant derivative of `f` is
  determined.
* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.exists_isSmooth`: smoothness.
-/

open scoped Manifold ContDiff
open MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {Z : X → V →L[ℝ] W}

/-- The covariant derivative of a section of local class `L²_1` is determined. -/
theorem IsLocalJet.ae_eq {f : X → V} {a b : X → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f a)
    (h' : F.IsLocalJet f b) : a =ᵐ[T.volume] b :=
  T.ae_volume_iff.2 (InstantonKnot.MetricBundle.IsLocalJet.ae_eq h.comp_proj h'.comp_proj)

/-- **Solutions are smooth**, if the right side is as regular as the solution. -/
theorem IsLocalJet.exists_isSmooth (hE : finrank ℝ E = 4) (hγ : IsParallelSymbol F F' γ)
    (hD : IsDiracSymbol γ) (hZ : ∀ y u, F.cover.IsSmoothAt u y →
      F'.cover.IsSmoothAt (fun z => Z (proj z) (u z)) y)
    {q : V →ₗ[ℝ] V →ₗ[ℝ] W} (hq : IsParallelPairing F F F' q) {f : X → V}
    {g : X → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f g) {κ : X → W}
    (heq : ∀ᵐ x ∂T.volume, ∑ i, γ i (g x i) + Z x (f x) + q (f x) (f x) = κ x)
    (hκ : ∀ m, F.MemLoc (m + 1) f → F'.MemLoc (m + 1) κ) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w := by
  obtain ⟨w, hw, hfw⟩ := InstantonKnot.MetricBundle.IsLocalJet.exists_isSmooth hE hγ hD hZ hq
    h.comp_proj (T.ae_volume_iff.1 heq) hκ
  exact exists_isSmooth_of_forall_memLoc fun m =>
    InstantonKnot.MetricBundle.MemLoc.congr_ae (hw.memLoc m) hfw.symm

end FurtherProofs.Orbifold.MetricBundle
