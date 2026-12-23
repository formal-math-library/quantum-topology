/-
Closures of sutured manifolds and of knot exteriors as marked manifolds.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.InstantonFloer.Admissible.ClosureHomology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Finite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Closures as marked manifolds: basic lemmas

A closure of a balanced sutured manifold is a connected closed 3-manifold with a surface, and data
for its instanton homology contain a closed curve.  So it is a marked manifold, and what is proved
of the summands of marked manifolds holds for sutured instanton homology and for instanton knot
homology.

## Main definitions

* `InstantonKnot.Marked.ofClosure`: a closure with a curve and a grading.
* `InstantonKnot.Marked.ofKnotData D`: the closure that belongs to data for the instanton homology
  of a knot.

## Main results

* `InstantonKnot.nonempty_suturedHomology_equiv`: sutured instanton homology.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible Sutured
open FurtherProofs.PropertyP (IsCircleMap)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

section Marked

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- A closure of a sutured manifold with a closed curve that crosses its surface an odd number of
times, and with the grading given by the map `θ`. -/
def Marked.ofClosure (C : γ.Closure oY) {w : Set Y} (hw : MeetsOddly C.fibreSurface w) {θ : Y → ℂ}
    (hθ : IsCircleMap θ) : Marked where
  Y := Y
  orientation := oY
  surface := C.dual
  contMDiff_surface := C.contMDiff_dual
  norm_surface := C.norm_dual
  regular_surface := C.dual_regular
  grading := θ
  contMDiff_grading := hθ.contMDiff
  norm_grading := hθ.norm_eq_one
  curve := w
  isTransverseCurve := hw.1
  odd_ncard := (congrArg (fun s => Odd (w ∩ s).ncard) C.fibreSurface.2.1).mp hw.2
  genus := C.genus

end Marked

section Summands

/-- The dimension of a summand is that of its even and of its odd part together, in any order. -/
theorem GradedOperators.finrank_summand {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (G : GradedOperators V) (g i : ℤ) (s : ZMod 2) :
    finrank ℂ ↥(G.summand g i) = finrank ℂ ↥(G.summand g i ⊓ G.part (0 + s)) +
      finrank ℂ ↥(G.summand g i ⊓ G.part (1 + s)) := by
  have h := G.isGradedBy_summand (g := g) i
  have h1 : G.summand g i ⊓ G.part 0 ⊔ G.summand g i ⊓ G.part 1 = G.summand g i :=
    le_antisymm (sup_le inf_le_left inf_le_left) h.2
  have h2 : G.summand g i ⊓ G.part 0 ⊓ (G.summand g i ⊓ G.part 1) = ⊥ :=
    (h.1.mono inf_le_right inf_le_right).eq_bot
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (G.summand g i ⊓ G.part 0)
    (G.summand g i ⊓ G.part 1)
  rw [h1, h2, finrank_bot, add_zero] at h3
  obtain rfl | rfl := eq_zero_or_eq_one s
  · rwa [add_zero, add_zero]
  · rw [zero_add, show (1 + 1 : ZMod 2) = 0 from rfl, add_comm, h3]

variable {L : Laws} {A B : Marked}

/-- Manifolds with the same summands have isomorphic summands, for all data. -/
theorem Marked.HasSameSummands.nonempty_equiv (h : A.HasSameSummands B L)
    {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {b : FloerData B.orientation B.curve} (d' : OrientationData b) (i : ℤ) :
    Nonempty (↥(doubledEigenPart (topEigenspace (d.muOfMap A.surface) d.muPoint A.genus)
        (d.muOfMap A.grading) i) ≃ₗ[ℂ]
      ↥(doubledEigenPart (topEigenspace (d'.muOfMap B.surface) d'.muPoint B.genus)
        (d'.muOfMap B.grading) i)) := by
  have := finiteDimensional_homology d
  have := finiteDimensional_homology d'
  obtain ⟨ε, hε⟩ := L.exists_isParity d
  obtain ⟨ε', hε'⟩ := L.exists_isParity d'
  obtain ⟨s, hs⟩ := h d hε d' hε'
  have h1 := (operators L d hε).finrank_summand A.genus i 0
  rw [add_zero, add_zero] at h1
  exact ⟨.ofFinrankEq _ _ (h1.trans ((congrArg₂ (· + ·) (hs i 0) (hs i 1)).trans
    ((operators L d' hε').finrank_summand B.genus i s).symm))⟩

end Summands

section Closures

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ : SuturedManifold o}
  {γ' : SuturedManifold o'} {Y Y' : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y']
  [CompactSpace Y'] [ConnectedSpace Y'] {oY' : Manifold.Orientation (𝓡 3) Y'} {L : Laws}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
theorem isCircleMap_neg_one : IsCircleMap fun _ : Y => (-1 : ℂ) :=
  ⟨contMDiff_const, fun _ => by simp⟩

/-- The grading by the empty surface is trivial. -/
theorem doubledEigenPart_mu_neg_one {C : γ.Closure oY} {w : Set Y}
    (hw : MeetsOddly C.fibreSurface w) (L : Laws) {a : FloerData oY w} (d : OrientationData a) :
    doubledEigenPart (d.suturedHomology C.fibreSurface) (d.muOfMap fun _ => -1) 0 =
      d.suturedHomology C.fibreSurface := by
  have h : d.muOfMap (fun _ => -1) = 0 := by
    have h1 := (L.isAdditive_mu (A := .ofClosure C hw isCircleMap_neg_one) d).exp
      (f := fun _ => Real.pi) contMDiff_const
    simp only [Complex.exp_pi_mul_I] at h1
    exact h1
  rw [doubledEigenPart, h, inf_eq_left]
  refine fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
  simp

/-- **Sutured instanton homology does not depend on the closure** if the closures have the same
summands. -/
theorem nonempty_suturedHomology_equiv {C : γ.Closure oY} {w : Set Y}
    (hw : MeetsOddly C.fibreSurface w) {C' : γ'.Closure oY'} {w' : Set Y'}
    (hw' : MeetsOddly C'.fibreSurface w')
    (h : (Marked.ofClosure C hw isCircleMap_neg_one).HasSameSummands
      (.ofClosure C' hw' isCircleMap_neg_one) L)
    {a : FloerData oY w} (d : OrientationData a) {a' : FloerData oY' w'}
    (d' : OrientationData a') :
    Nonempty (↥(d.suturedHomology C.fibreSurface) ≃ₗ[ℂ]
      ↥(d'.suturedHomology C'.fibreSurface)) := by
  rw [← doubledEigenPart_mu_neg_one hw L d, ← doubledEigenPart_mu_neg_one hw' L d',
    d.suturedHomology_closure hw, d'.suturedHomology_closure hw']
  exact h.nonempty_equiv d d' 0

end Closures

end FurtherProofs.InstantonKnot
