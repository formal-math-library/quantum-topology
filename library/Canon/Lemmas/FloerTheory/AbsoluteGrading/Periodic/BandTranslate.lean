/-
The triple of two waves in common bands with a third system.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DiscTranslate
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# The triangles of two waves in common bands

Let the second and third system of a pointed triple be the graphs of two different small waves in
common bands off the basepoint.  The periodic classes of disks of a band move the boundary of a
class of triangles along the third system freely, without changing its index or its multiplicity
at the basepoint.  So, when the periodic classes of disks at the first vertex have index twice
their multiplicity at the basepoint, all classes of triangles with the same vertices have the same
shifted index: the third vertex has the same property, all Chern pairings vanish, and as the
circles of the two systems have no algebraic intersection the number `(c₁² - 2 χ - 3 σ) / 4` is
zero.

## Main results

* `FloerTheory.AbsoluteGrading.eq_two_mul_of_waves`: the third vertex.
* `FloerTheory.AbsoluteGrading.hasTriangleShift_zero_of_waves`: the shift.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

open Isotopy (IsBandFamily bandCurve)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a : Fin d → Circle → S} {z : S} {K : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ}
  {x θ y : SymmetricProductSpace S d}
  (hT : IsPointedTriple a (bandCurve G v) (bandCurve G v') z) (hG : IsBandFamily K G) (hzK : z ∈ K)
  (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')

include hT
include hG hzK hv hv' hne

omit hT in
/-- The periodic discs of two waves: any jumps along the second, index zero. -/
theorem exists_periodicDisc_of_waves
    (hθ : θ ∈ torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v')) (m : Fin d → ℤ) :
    ∃ (φT : WhitneyClass (torus (range ∘ bandCurve G v)) (torus (range ∘ bandCurve G v')) θ θ)
      (fT : S → ℤ), IsDomain (range ∘ bandCurve G v) (range ∘ bandCurve G v') φT fT ∧
        IsMaslovIndex (range ∘ bandCurve G v) (range ∘ bandCurve G v') φT 0 ∧ fT z = 0 ∧
        ∀ k t, (∀ j, bandCurve G v' k (Circle.exp t) ∉ range (bandCurve G v j)) →
          HasJump fT (bandCurve G v' k) t (m k) := by
  obtain ⟨φT, fT, hfT, hμT, hout, -, hjc⟩ :=
    hG.exists_periodicClass hv hv' hne hθ.1 hθ.2 fun k => -m k
  exact ⟨φT, fT, hfT, hμT, hout z fun i q hq e => hG.notMem i q hq (e ▸ hzK),
    fun k t h => by simpa using hjc k t h⟩

/-- **The third vertex**: the periodic classes of disks there have index twice their
multiplicity. -/
theorem eq_two_mul_of_waves (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v))
    (hθ : θ ∈ torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v'))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v'))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ bandCurve G v) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ bandCurve G v) z γ n →
        μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v))
      (torus (range ∘ bandCurve G v')) x θ y)
    {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v')) y y} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ bandCurve G v') γ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ bandCurve G v') z γ
      n) : μ = 2 * n :=
  eq_two_mul_of_periodicDiscs hT (exists_periodicDisc_of_waves hG hzK hv hv' hne hθ) hx hθ hy h0 ψ
    hμ hn

/-- **The shift** of a class of triangles of two waves is zero. -/
theorem hasTriangleShift_zero_of_waves
    (hT2 : IsTwoHandleTriple a (bandCurve G v) (bandCurve G v') z 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v))
    (hθ : θ ∈ torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v'))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ bandCurve G v) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ bandCurve G v) z γ n →
        μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v))
      (torus (range ∘ bandCurve G v')) x θ y) : HasTriangleShift z 0 ψ 0 := by
  have hdisc := exists_periodicDisc_of_waves hG hzK hv hv' hne hθ
  simpa using hasTriangleShift_of_pairing_zero (ψ := ψ) hT2
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [algebraicIntersection_eq_zero_of_periodicDiscs hT hdisc])
    fun P hP => hasTriangleChernPairing_zero_of_periodicDiscs hT hdisc hx h0 ψ hP

end FloerTheory.AbsoluteGrading

end
