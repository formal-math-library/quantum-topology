/-
The orbit of a flat bundle among the frames of bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ClosedOrbit
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ConstantSubspaces
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Isomorphisms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RationalLine
import Canon.Lemmas.FurtherProofs.UnitaryBundles.TraceForm

/-!
# The orbit of a flat bundle is closed

A flat unitary bundle is a sum of stable bundles.  So the spaces of sections of its twist that are
as large as their rank allows come from summands, and the orbit of the bundle among the bundles with
a frame is closed.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.isClosedOrbit`
-/

noncomputable section

open Module TensorProduct BundleQuotient LaszloTheta FlatConnection LaszloLoops QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ShortProofs.GoodLocus (IsClosedOrbit)
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
  {K : Type} [Group K] [TopologicalSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
  {ρ : RelatorGroup g →* K} {D : Setting C A}
  {l : Fin (D.r * D.e) → Fin D.r → ℂ} {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L]
  [HopfAlgebra ℂ L] {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
  {γ : Fin D.a → Fin D.a → L} {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction}
  {x : B →ₐ[ℂ] ℂ}

/-- **The orbit of a flat bundle is closed.** -/
theorem Cover.IsFlatAt.isClosedOrbit [Algebra.FiniteType ℂ B] [IsDomain L] [Algebra.FiniteType ℂ L]
    (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ} (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hι : IsComplexification ι)
    {V : K →* Matrix.specialUnitaryGroup (Fin D.n) ℂ}
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hT : D.IsUniversal l T v) (hγ : IsBlockLinear ℂ D.frameBlock γ)
    (hv : D.IsFrameAction T v γ hP) (hx : U.IsFlatAt ι ρ T x) : IsClosedOrbit hP x := by
  obtain ⟨T₁, ⟨h₁⟩⟩ := T.exists_hom x
  let F := FractionRing C.A₀
  let φ : ℂ ⊗[ℂ] C.A₀ →ₐ[ℂ] F := (IsScalarTower.toAlgHom ℂ C.A₀ F).comp
    (Algebra.TensorProduct.lid ℂ C.A₀).toAlgHom
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective C.A₀ F).comp (Algebra.TensorProduct.lid ℂ C.A₀).injective
  have hD : ∀ s, Matrix.of (fun i j ↦ (ι s).ofConv (D.c i j)) ∈ Matrix.unitaryGroup (Fin D.n) ℂ :=
    fun s ↦ by
      have h1 : Matrix.of (fun i j ↦ (ι s).ofConv (D.c i j)) = (V s).1 :=
        Matrix.ext fun i j ↦ (hV s i j).symm
      exact h1 ▸ (V s).2.1
  have hw := hT.isThetaFrame.map h₁
  exact BundleQuotient.Setting.IsUniversal.isClosedOrbit hT hγ hv
    (hι.nondegenerate_traceForm D.isComatrix D.adjoin_eq_top hD) h₁ hφ fun G₀ G₁ hG S hS ↦
      Cover.IsFlatAt.exists_idempotent hg hh hU hD hn
        ((Cover.isFlatAt_comp_iff h₁ (AlgHom.id ℂ ℂ)).1 hx) hw.isFrame
        (TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hw.surjective_cech hw.isFrame) hG hφ hS

end UnitaryBundles
