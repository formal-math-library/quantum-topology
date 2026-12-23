import Canon.Lemmas.FloerAnalysis.SURG.Filling
import Canon.Lemmas.Knot.TubeTopology
import Canon.Published2.Slope

/-!
# The circles of a slope on the boundary torus of a tube

The proofs about surgeries write a circle on the boundary torus of a tube of a knot as a graph in
the coordinates of the solid torus that the surgery glues in, `FloerAnalysis.Surgery.slopeLoop`.
In the coordinates that the tube gives to its boundary torus, the first along the meridian and the
second along the knot, this circle has the slope `p / q`.

## Main statements

* `Published2.Links.Slope.slopeLoop_eq`: the circle in the coordinates of the boundary torus.
* `Published2.Links.Slope.ofCurve_range_slopeCircle`: its slope.
-/

open FloerAnalysis Set
open scoped Manifold unitInterval

noncomputable section

namespace Published2.Links.Slope

variable {p q r s : ℤ} {f : Circle → ℝ}

/-- The circle in the torus that is the graph of the real function `f` in the coordinates whose
axes are the circles with `p` meridians and `q` longitudes and with `r` meridians and `s`
longitudes. -/
def slopeCircle (p q r s : ℤ) (f : Circle → ℝ) (u : Circle) : Circle × Circle :=
  Torus.linMap p r q s (u, Circle.exp (f u))

/-- The circle of the proofs is this graph on the boundary torus of the tube, where the first
coordinate runs along the meridian and the second along the knot. -/
theorem slopeLoop_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) (p q r s : ℤ) (f : Circle → ℝ) (u : Circle) :
    Surgery.slopeLoop T p q r s f u = T 0 (Complex.arg ((slopeCircle p q r s f u).2 : ℂ),
      ((slopeCircle p q r s f u).1 : ℂ)) := by
  have h (m n : ℤ) : u ^ m * Circle.exp (f u) ^ n =
      Circle.exp (m * Complex.arg (u : ℂ) + n * f u) := by
    rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul, Circle.exp_arg]
  rw [slopeCircle, Torus.linMap, h, h, T.apply_arg_exp, Surgery.slopeLoop]

/-- For a matrix of determinant one the graph of a continuous function is isotopic to its first
axis. -/
theorem ambientIsotopic_range_slopeCircle (h : p * s - r * q = 1) (hf : Continuous f) :
    Knot.AmbientIsotopic (range fun z : Circle => (z ^ p, z ^ q))
      (range (slopeCircle p q r s f)) := by
  let shear (t : ℝ) : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun x := (x.1, Circle.exp (t * f x.1) * x.2)
      invFun x := (x.1, Circle.exp (-(t * f x.1)) * x.2)
      left_inv x := by simp
      right_inv x := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : Continuous fun x : I × (Circle × Circle) =>
      (x.2.1, Circle.exp (x.1 * f x.2.1) * x.2.2) := by fun_prop
  have hshear := (Knot.AmbientIsotopic.of_family (fun t : I => shear t) hc
    (by ext x <;> simp [shear]) (range fun z : Circle => (z, 1))).image
      (Torus.linDiffeomorph h).toHomeomorph
  rw [← range_comp, ← range_comp, ← range_comp] at hshear
  convert hshear using 2
  · funext z
    show _ = Torus.linMap p r q s (z, 1)
    simp [Torus.linMap]
  · funext z
    show _ = Torus.linMap p r q s (z, Circle.exp (1 * f z) * 1)
    rw [one_mul, mul_one, slopeCircle]

/-- **The circles of the proofs have the slope `p / q`**: for a matrix of determinant one and a
continuous function `f`, the circle is an essential curve of the boundary torus, isotopic to `p`
meridians plus `q` longitudes. -/
theorem ofCurve_range_slopeCircle (h : p * s - r * q = 1) (hf : Continuous f) :
    ∃ hC : Surface.IsEssentialCurve (range (slopeCircle p q r s f)),
      Published2.Slope.ofCurve (range (slopeCircle p q r s f)) hC =
        Published2.Slope.ofCoprime p q ⟨s, -r, by linarith⟩ := by
  obtain ⟨C, hC⟩ := Quotient.exists_rep (Published2.Slope.ofCoprime p q ⟨s, -r, by linarith⟩)
  have hiso : Knot.AmbientIsotopic C.1 (range (slopeCircle p q r s f)) :=
    (Quotient.exact hC).trans (ambientIsotopic_range_slopeCircle h hf)
  obtain ⟨g, hg⟩ := hiso.exists_homeomorph
  exact ⟨hg ▸ C.2.image g, (Quotient.sound hiso.symm).trans hC⟩

end Published2.Links.Slope
