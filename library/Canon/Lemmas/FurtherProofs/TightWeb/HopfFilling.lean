/-
Orbifolds which arise when solid tori with singular cores are glued to a part of a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum

/-!
# Fillings by singular solid tori

The outside of solid tori in the manifold `N` is a part of a closed manifold `Z`.  The solid tori
are parts of the three-sphere with a Hopf link: each one is the neighbourhood of a circle of the
link.  So `N` is an orbifold with the angle `π` along the cores.

## Main definitions

* `FurtherProofs.TightWeb.hopfTube`: neighbourhoods of the two circles of the Hopf link.
* `FurtherProofs.TightWeb.IsHopfFilling F₀ F a V j m FN`: the orbifold `N` and its bundle.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold

/-- Neighbourhoods of the two circles of the Hopf link.  The circle `true` is the one at the height
minus infinity of `hopfCollar`. -/
def hopfTube (s : Bool) (p : Circle × ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(√(1 + ‖p.2‖ ^ 2))⁻¹ • bif s then !₂[p.2.re, p.2.im, (p.1 : ℂ).re, (p.1 : ℂ).im] else
    !₂[(p.1 : ℂ).re, (p.1 : ℂ).im, p.2.re, p.2.im], by
    have h1 : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    have h2 : p.2.re ^ 2 + p.2.im ^ 2 = ‖p.2‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have h3 : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_eq_one₀ (Real.sqrt_pos.2 h3).ne', EuclideanSpace.norm_eq]
    congr 1
    cases s <;> simp [Fin.sum_univ_four] <;> linarith⟩

/-- The manifold `N` is an orbifold with the bundle `FN`.  Outside the solid tori of radius one in
the tubes `V` it is a part of the orbifold `Y` by the map `a ∘ j`, and the solid torus `k` of radius
two is the neighbourhood of the circle `(m k).2` of the Hopf link. -/
structure IsHopfFilling {N Z Y ι μ : Type} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N]
    [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (F₀ : QuaternionBundle T₀) [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {T : MetricFrame (𝓡 3) Y 3} (F : QuaternionBundle T) (a : Z → Y) (V : μ → Circle × ℂ → N)
    (j : N → Z) (m : μ → ι × Bool) {TN : MetricFrame (𝓡 3) N 3} (FN : QuaternionBundle TN) :
    Prop where
  agreesAt {x : N} : x ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} →
    FN.AgreesAt F.toMetricBundle (fun x => a (j x)) x
  exists_tube (k : μ) :
    ∃ t : OpenPartialHomeomorph N (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      t.source = V k '' {p | ‖p.2‖ < 2} ∧ (∀ p, ‖p.2‖ < 2 → t (V k p) = hopfTube (m k).2 p) ∧
        FN.AgreesAlong F₀.toMetricBundle t

end FurtherProofs.TightWeb

end
