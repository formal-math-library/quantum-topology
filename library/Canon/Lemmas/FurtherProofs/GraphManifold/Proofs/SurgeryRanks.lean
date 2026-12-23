/-
The hat ranks of the integral surgeries on a knot.
-/
import Canon.FloerAnalysis.HatSurgeryTriangle.Proofs
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatBridge

/-!
# The hat ranks of integral surgeries

By the surgery exact triangle the ranks of the hat homology of two surgeries on a knot in the
three-sphere with neighbouring integral slopes differ by at most one.

## Main definitions

* `GraphManifold.IsSurgeryRank T R`: `R n` is the hat rank of the surgery of slope `n`.

## Main results

* `GraphManifold.exists_isSurgeryRank`: the ranks and their steps.
-/

open Set Function Module HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherProofs.GraphManifold

section Triangle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {o : Manifold.Orientation (𝓡 3) M} {o₀ : Manifold.Orientation (𝓡 3) N}
  {o₁ : Manifold.Orientation (𝓡 3) P} {r r₀ r₁ : ℕ}

/-- The bound of the second rank in an exact triangle. -/
theorem le_add_of_hasHatTriangle (h : IsHatRank o r) (h₀ : IsHatRank o₀ r₀)
    (h₁ : IsHatRank o₁ r₁) (ht : HasHatTriangle o o₀ o₁) : r₀ ≤ r + r₁ := by
  obtain ⟨D, hk, hA, hD, ⟨A⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o
  obtain ⟨D₀, hk₀, hA₀, hD₀, ⟨A₀⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₀
  obtain ⟨D₁, hk₁, hA₁, hD₁, ⟨A₁⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₁
  obtain ⟨J, hJ, hr⟩ := INV.exists_and A.toNearlySymmetricData
    (ht D D₀ D₁ hk hk₀ hk₁ hA hA₀ hA₁ hD hD₀ hD₁ A A₀ A₁) (h D hk hD hA A)
  obtain ⟨J₀, hJ₀, hr₀⟩ := INV.exists_and A₀.toNearlySymmetricData hJ (h₀ D₀ hk₀ hD₀ hA₀ A₀)
  obtain ⟨J₁, ⟨f, g, -, hfg, -, -⟩, hr₁⟩ :=
    INV.exists_and A₁.toNearlySymmetricData hJ₀ (h₁ D₁ hk₁ hD₁ hA₁ A₁)
  have := finite_hatFloerHomology_diagram D J
  have := finite_hatFloerHomology_diagram D₀ J₀
  have := finite_hatFloerHomology_diagram D₁ J₁
  rw [← hr, ← hr₀, ← hr₁]
  exact finrank_le_add_of_exact hfg

end Triangle

/-- The dimension of the hat homology is the hat rank of every orientation. -/
theorem isHatRank_finrank {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : IsHatHomology M V) : IsHatRank o (finrank (ZMod 2) V) :=
  isHatRank_of_isHatHomology BDC.moveInputs (BDC.areJoinedByAdmissibleMoves M o)
    BDC.countsPolygons_of_nice (fun _ h => CodeCells.indexOneDomainsArePolygons h) hV

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- The surgery of slope `n` along the tube has the hat rank `R n`. -/
def IsSurgeryRank (T : Knot.Tube K) (R : ℤ → ℕ) : Prop :=
  ∀ (n : ℤ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M),
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1) o →
      IsHatRank o (R n)

/-- **The hat ranks of the integral surgeries on a knot** change by at most one from slope to
slope. -/
theorem exists_isSurgeryRank (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ R, IsSurgeryRank T R ∧ ∀ n, R (n + 1) ≤ R n + 1 ∧ R n ≤ R (n + 1) + 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  choose N hTop hT2 hComp hCh hMan oN hN using
    fun n : ℤ => exists_isOrientedDehnSurgery_int hT n
  have hconn : ∀ n, ConnectedSpace (N n) := fun n =>
    have := (hN n).pathConnectedSpace
    inferInstance
  have hjoin := BDC.areJoinedByAdmissibleMoves
  choose R hR using fun n => exists_isHatRank (o := oN n) BDC.moveInputs (hjoin (N n) (oN n))
  refine ⟨R, fun n M _ _ _ _ o ho => ?_, fun n => ?_⟩
  · obtain ⟨φ, hφ⟩ := (hN n).exists_diffeomorph ho
    exact (hR n).of_diffeomorph φ hφ
  · have h0 := (isOrientedDehnSurgery_twist_iff (oY := Manifold.sphereOrientation 3) (T := T)
      (oM := oN n) 0 n).2 (by simpa using hN n)
    have h1 := (isOrientedDehnSurgery_twist_iff (oY := Manifold.sphereOrientation 3) (T := T)
      (oM := oN (n + 1)) 1 n).2 (by simpa [add_comm] using hN (n + 1))
    have ht : HasHatTriangle (Manifold.sphereOrientation 3) (oN n) (oN (n + 1)) :=
      (exists_hat_surgery_exact_triangle_proved _ _ _ _ (N n) (oN n) h0 (N (n + 1)) (oN (n + 1))
        h1).2
    have hs := isHatRank_sphere BDC.moveInputs (Manifold.sphereOrientation 3) (hjoin _ _)
    exact ⟨hs.le_add (hR n) (hR (n + 1)) ht,
      (le_add_of_hasHatTriangle hs (hR n) (hR (n + 1)) ht).trans_eq (add_comm _ _)⟩

end FurtherProofs.GraphManifold

end
