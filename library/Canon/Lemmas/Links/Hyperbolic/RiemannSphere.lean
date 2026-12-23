/-
The sphere at infinity of hyperbolic space of dimension three as the Riemann sphere.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Links.Hyperbolic.BoundaryLimit

/-!
# The Riemann sphere at infinity

In dimension three the upper half-space model is also given by the pairs `(z, t)` of a complex
number and a height. Its sphere at infinity is then the Riemann sphere `ℂ ∪ {∞}`, with the same
convergence of points of hyperbolic space to points at infinity.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

/-- The point of the sphere at infinity `ℝ² ∪ {∞}` that belongs to a point of the Riemann sphere. -/
def ofRiemannSphere (w : OnePoint ℂ) : OnePoint (EuclideanSpace ℝ (Fin 2)) :=
  w.map fun z => !₂[z.re, z.im]

/-- Points of hyperbolic space of dimension three converge to a point at infinity in the coordinates
`(x, y, t)` if they do so in the coordinates `(x + i y, t)`. -/
theorem tendsto_ofRiemannSphere_iff {ι : Type*} {l : Filter ι} {f : ι → UpperHalfSpace}
    (w : OnePoint ℂ) :
    Tendsto (fun i => upperHalfSpaceIsometryEquiv (f i)) l (nhdsAtInfinity (ofRiemannSphere w)) ↔
      Tendsto f l (idealNhds w) := by
  let φ : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun v => (Complex.equivRealProdCLM.symm (v 0, v 1), v 2)
      left_inv := fun p => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      right_inv := fun v => by ext i; fin_cases i <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact Complex.continuous_re.comp continuous_fst
        · exact Complex.continuous_im.comp continuous_fst
        · exact continuous_snd)
      continuous_invFun := by fun_prop }
  induction w using OnePoint.rec with
  | infty =>
    rw [ofRiemannSphere, OnePoint.map_infty, tendsto_nhdsAtInfinity_infty,
      tendsto_idealNhds_infty_iff, tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact,
      ← φ.comap_cocompact, tendsto_comap_iff]
    rfl
  | coe z =>
    have hz : vector !₂[z.re, z.im] 0 = φ (z, 0) := by
      ext i
      fin_cases i <;> rfl
    rw [ofRiemannSphere, OnePoint.map_some, tendsto_nhdsAtInfinity_coe, tendsto_idealNhds_coe_iff,
      hz, φ.isInducing.tendsto_nhds_iff]
    rfl

end Published.Hyperbolic

end
