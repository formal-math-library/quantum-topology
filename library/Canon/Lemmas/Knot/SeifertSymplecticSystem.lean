/-
Closed curves crossing in pairs on a compact surface of Euclidean 3-space with one boundary circle.
-/
import Canon.Lemmas.Knot.SeifertSmoothDiscs
import Canon.Lemmas.Knot.SeifertSmoothPath
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Surface.ChordsArcs
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.TypeCircle

/-!
# A symplectic system of closed curves on a surface with one boundary circle

A compact smooth surface `F` in `ℝ³` of genus `g` with one boundary circle carries `2g` smooth
closed curves `α k`, `β k` such that `α k` and `β k` cross exactly once, transversally, all other
pairs are disjoint, and the classes of the curves generate the first homology of `F`
(`Knot.exists_symplectic_curves`).

The surface has `g` pairwise disjoint smooth discs (`Knot.exists_smooth_discs`).  By the
classification of surfaces, these discs carry chords that cross, joined by arcs outside the discs
such that the loops made of a chord and an arc generate the first homology
(`Surface.IsOfType.exists_chords_arcs`).  The arcs are made smooth (`Knot.exists_smooth_path`),
and each chord closes up with its arc to a smooth closed curve
(`Knot.exists_symplectic_curves_of_chords`).
-/

open scoped Manifold ContDiff Topology unitInterval
open Metric Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Closed curves on a surface crossing in pairs.**  Let `F` be a compact smooth surface in
`ℝ³` of genus `g` with one boundary circle, the closed curve `C`.  Then there are `2g` closed
curves `α k`, `β k` on `F`, smooth as periodic curves of `ℝ³`, such that `α k` and `β k` meet for
exactly one pair of parameters modulo `2π`, with linearly independent velocities, curves with
different indices are disjoint, and the classes of the curves generate the abelianised
fundamental group of `F`. -/
theorem exists_symplectic_curves (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0)
    (hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ C) :
    ∃ α β : Fin g → C(Circle, F),
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ∃ s₀ t₀ : ℝ,
        (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
        (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
          (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
        LinearIndependent ℝ
          ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
            deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀]) ∧
      (∀ k l, k ≠ l → ∀ z w,
        (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
          (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w) ∧
      ∀ (x₀ : F) (γα γβ : Fin g → FundamentalGroup F x₀),
        (∀ k, FundamentalGroup.RepresentsLoop (γα k) (α k)) →
        (∀ k, FundamentalGroup.RepresentsLoop (γβ k) (β k)) →
          Subgroup.closure (Set.range (fun k => Abelianization.of (γα k)) ∪
            Set.range (fun k => Abelianization.of (γβ k))) = ⊤ := by
  have hne : (F \ C).Nonempty := by
    obtain ⟨x⟩ := hType.nonempty
    exact nonempty_diff_of_isSurfaceWithEdgeAt ⟨x, x.2⟩ hedge
  obtain ⟨ψ, hmem, hψsm, hψder, hψemb, hψdisj⟩ := exists_smooth_discs hC hint hne g
  have hdisj : Pairwise fun k l =>
      Disjoint ((fun x => (⟨ψ k x, (hmem k x).1⟩ : F)) '' closedBall 0 1)
        ((fun x => (⟨ψ l x, (hmem l x).1⟩ : F)) '' closedBall 0 1) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.1 (hψdisj hkl) ⟨a, ha, rfl⟩ ⟨b, hb, congrArg Subtype.val hab⟩
  obtain ⟨P, hPn, hPi, hcross, ca, cb, hcapl, hcbpl, hcad, hcbd, hcacb, hcc, hgen⟩ :=
    hType.exists_chords_arcs (fun k x => (⟨ψ k x, (hmem k x).1⟩ : F)) hψemb hdisj
  exact exists_symplectic_curves_of_chords (fun γ _ hη => exists_smooth_path hC hint γ hη)
    (fun k x => (⟨ψ k x, (hmem k x).1⟩ : F)) hψemb hψsm hψder hdisj P hPn hPi hcross ca cb
    (fun k t => (hplanar _).1 (hcapl k t)) (fun k t => (hplanar _).1 (hcbpl k t)) hcad hcbd
    hcacb hcc hgen

end Knot
