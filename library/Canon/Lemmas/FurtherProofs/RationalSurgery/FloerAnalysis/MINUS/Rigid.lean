/-
On a diagram without periodic domains two classes with the same ends have the same gradings.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# Rigidity of the gradings

On a diagram with one basepoint `w` whose periodic domains vanish, the domains of two classes
with the same ends differ by a constant, so `μ - 2 n_w` and `n_z - n_w` depend only on the ends.

## Main results

* `FloerAnalysis.PointedDiagram.domain_eq_add_of_periodic_null`: the domains differ by a constant.
* `FloerAnalysis.PointedDiagram.rigid_of_periodic_null`: both differences depend on the ends only.
-/

open Set HeegaardFloer
open scoped Manifold

namespace FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable (D : PointedDiagram) [Subsingleton (Fin D.k)]
  (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
    (Manifold3.circleSet D.upper) (range D.w) f →
      ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f p = 0)
  (i₀ : Fin D.k) {x y : D.Generator}
  {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}

include hnull in
/-- Without periodic domains the domains of two classes with the same ends differ off the curves
by the difference of their values at the basepoint. -/
theorem domain_eq_add_of_periodic_null {f f' : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    f' q = f q + (f' (D.w i₀) - f (D.w i₀)) := by
  obtain ⟨ψ, -, -, hdom, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 y.2 φ
  have h := D.isPeriodicDomain_sub_const (isDomain_juxtapose x.2 y.2 x.2 hf' (hdom f hf))
    (c := f' (D.w i₀) - f (D.w i₀)) fun m => by
      obtain rfl := Subsingleton.elim m i₀
      exact (sub_eq_add_neg _ _).symm
  have h0 := hnull _ h q hq
  simp only [Pi.add_apply, Pi.neg_apply] at h0
  linarith

include hnull in
/-- **Rigidity.**  Without periodic domains `μ - 2 n_w` and `n_z - n_w` depend only on the ends of
a class, for every point `z` off the curves. -/
theorem rigid_of_periodic_null {z : D.Surface}
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {μ μ' n n' m m' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n)
    (hn' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ' n')
    (hm : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ m)
    (hm' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ' m') :
    μ - 2 * n = μ' - 2 * n' ∧ m - n = m' - n' := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  have h := fun q (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) =>
    D.domain_eq_add_of_periodic_null hnull i₀ hf hf' hq
  have hk : (D.k : ℤ) = 1 := by
    exact_mod_cast le_antisymm (Fin.subsingleton_iff_le_one.1 ‹_›) i₀.pos
  have hw : D.w i₀ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i₀
  have hshift := D.isMaslovIndex_eq_add hμ hμ' hf hf' h
  rw [hk] at hshift
  rw [(hf _ hw n).1 hn, (hf' _ hw n').1 hn', (hf z hz m).1 hm, (hf' z hz m').1 hm']
  exact ⟨by linarith, by linarith [h z hz]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram
