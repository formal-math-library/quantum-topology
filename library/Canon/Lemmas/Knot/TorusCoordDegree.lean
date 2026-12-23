/-
The degree of a closed curve of a boundary torus of a tube along the component of the link is
preserved by continuous maps that fix the component.
-/
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Topology.CircleDegree

/-!
# The degree along the component is preserved

Let `T` and `T'` be two tubes around a link `L`, and read the `i`-th boundary torus of each in
the angular coordinates `(u, w) ↦ T i (arg u, w)` on `S¹ × S¹`.  A closed curve `γ` of the torus
`S¹ × S¹` has a degree along the component, the degree of its first coordinate.

The result of this file, `Knot.Tube.degree_fst_eq_of_apply_eq`, says that a continuous map `h` of
the ambient manifold that fixes the `i`-th component pointwise and carries the `i`-th solid torus
of `T` into the image of the `i`-th parametrization of `T'` preserves this degree.  The proof
shrinks the curve radially to the component inside the solid torus of `T` and follows the image
under `h` with the circle coordinate of `T'`.
-/

open scoped Manifold unitInterval

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **The degree along the component is preserved.**  Let `h` be a continuous map of the ambient
manifold that fixes the `i`-th component of a link pointwise and carries the `i`-th solid torus
of the tube `T` into the image of the `i`-th parametrization of the tube `T'`.  If `h` carries a
closed curve `γ` of the `i`-th boundary torus of `T`, read in the angular coordinates
`(u, w) ↦ T i (arg u, w)`, to the closed curve `γ'` in the angular coordinates of `T'`, then the
two curves have the same degree along the component. -/
theorem degree_fst_eq_of_apply_eq (T T' : Tube L) (i : Fin n) {h : M → M} (hc : Continuous h)
    (hfix : ∀ t, h (L i t) = L i t)
    (hmem : ∀ t (w : ℂ), ‖w‖ ≤ 1 → h (T i (t, w)) ∈ Set.range (T' i))
    (γ γ' : C(Circle, Circle × Circle))
    (hγ : ∀ z, h (T i (Complex.arg ((γ z).1 : ℂ), ((γ z).2 : ℂ))) =
      T' i (Complex.arg ((γ' z).1 : ℂ), ((γ' z).2 : ℂ))) :
    Circle.degree (ContinuousMap.fst.comp γ') = Circle.degree (ContinuousMap.fst.comp γ) := by
  -- the curve shrunk radially to the radius `r`, carried along by `h`
  let F : I × Circle → M := fun p =>
    h (T i (Complex.arg ((γ p.2).1 : ℂ), ((p.1 : ℝ) : ℂ) * ((γ p.2).2 : ℂ)))
  have hnorm : ∀ p : I × Circle, ‖((p.1 : ℝ) : ℂ) * ((γ p.2).2 : ℂ)‖ ≤ 1 := by
    intro p
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2
  have hF : Continuous F := by
    have h1 := T.continuous_apply_int_mul_arg i 1
    have h2 : Continuous fun p : I × Circle =>
        ((γ p.2).1, ((p.1 : ℝ) : ℂ) * ((γ p.2).2 : ℂ)) := by fun_prop
    have h3 := hc.comp (h1.comp h2)
    simp only [Int.cast_one, one_mul] at h3
    exact h3
  have hFmem : ∀ p, F p ∈ Set.range (T' i) := fun p => hmem _ _ (hnorm p)
  -- its circle coordinate with respect to `T'` is a homotopy between the first coordinates
  have hH : Continuous fun p : I × Circle => T'.angleCoord i ⟨F p, hFmem p⟩ :=
    (T'.continuous_angleCoord i).comp (hF.subtype_mk hFmem)
  have h0 : ∀ z : Circle, T'.angleCoord i ⟨F (0, z), hFmem (0, z)⟩ = (γ z).1 := by
    intro z
    have hF0 : F (0, z) = T' i (Complex.arg ((γ z).1 : ℂ), 0) := by
      simp only [F, Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul]
      rw [T.core, hfix, T'.core]
    have h1 : (⟨F (0, z), hFmem (0, z)⟩ : Set.range (T' i)) =
        T'.rangeMap i (Complex.arg ((γ z).1 : ℂ), 0) := Subtype.ext hF0
    rw [h1, angleCoord_rangeMap, Circle.exp_arg]
  have h1 : ∀ z : Circle, T'.angleCoord i ⟨F (1, z), hFmem (1, z)⟩ = (γ' z).1 := by
    intro z
    have hF1 : F (1, z) = T' i (Complex.arg ((γ' z).1 : ℂ), ((γ' z).2 : ℂ)) := by
      simp only [F, Set.Icc.coe_one, Complex.ofReal_one, one_mul]
      exact hγ z
    have h1 : (⟨F (1, z), hFmem (1, z)⟩ : Set.range (T' i)) =
        T'.rangeMap i (Complex.arg ((γ' z).1 : ℂ), ((γ' z).2 : ℂ)) := Subtype.ext hF1
    rw [h1, angleCoord_rangeMap, Circle.exp_arg]
  have hhom : (ContinuousMap.fst.comp γ).Homotopic (ContinuousMap.fst.comp γ') :=
    ⟨{ toFun := fun p => T'.angleCoord i ⟨F p, hFmem p⟩
       continuous_toFun := hH
       map_zero_left := h0
       map_one_left := h1 }⟩
  exact (Circle.degree_eq_of_homotopic hhom).symm

end Knot.Tube
