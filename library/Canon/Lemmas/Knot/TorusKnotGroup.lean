/-
The fundamental group of the complement of a torus knot in the 3-sphere.
-/
import Canon.Knot.Torus
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Knot.TorusKnotGroupModel

/-!
# The group of a torus knot

For coprime integers `p` and `q` the fundamental group of the complement of the torus knot
`Knot.torusKnot p q h` in the 3-sphere is `⟨x, y | x ^ p = y ^ q⟩`.

In the complex coordinates `(a, c) = (x₀ + i x₁, x₂ + i x₃)` of `ℝ⁴` the knot is the set of the
points of the unit sphere with `|a|² = 1/2` and `dir a ^ p = dir c ^ q`, where `dir z = z / |z|`;
its complement is therefore the union of the two pieces of
`Canon.Lemmas.Knot.TorusKnotGroupModel`, whose fundamental group is computed there by the theorem
of Seifert and van Kampen.

## Main results

* `Knot.torusKnotComplementHomeomorph`: the complement of the knot, in complex coordinates.
* `Knot.pathConnectedSpace_complement_torusKnot`: the complement is path-connected.
* `Knot.nonempty_mulEquiv_fundamentalGroup_complement_torusKnot`: the group of the knot is
  `⟨x, y | x ^ p = y ^ q⟩`.
-/

open Set Topology
open scoped Manifold

namespace Knot

open TorusComplement

/-- The two complex coordinates `(x₀ + i x₁, x₂ + i x₃)` of a point of `ℝ⁴`. -/
noncomputable def complexCoordinates (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)

/-- The complex coordinates are continuous. -/
theorem continuous_complexCoordinates : Continuous complexCoordinates := by
  unfold complexCoordinates
  refine Continuous.prodMk ?_ ?_
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 0).prodMk
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 1))
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 2).prodMk
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) => x 3))

/-- The squared norms of the complex coordinates of a point of the unit sphere add up to `1`. -/
theorem norm_sq_complexCoordinates (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(complexCoordinates x.1).1‖ ^ 2 + ‖(complexCoordinates x.1).2‖ ^ 2 = 1 := by
  have h := sum_sq_apply_sphere x
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  change x.1 0 * x.1 0 + x.1 1 * x.1 1 + (x.1 2 * x.1 2 + x.1 3 * x.1 3) = 1
  linarith

/-- A point of the unit sphere lies on the torus knot `T(p, q)` exactly when its complex
coordinates `(a, c)` satisfy `|a|² = 1/2` and `dir a ^ p = dir c ^ q`. -/
theorem mem_carrier_torusKnot_iff_dir (p q : ℤ) (h : Int.gcd p q = 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusKnot p q h).carrier ↔ ‖(complexCoordinates x.1).1‖ ^ 2 = 1 / 2 ∧
      dir (complexCoordinates x.1).1 ^ p = dir (complexCoordinates x.1).2 ^ q := by
  have hpq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.2 h
  rw [carrier_torusKnot_eq_range_cliffordCurve, range_cliffordCurve_eq_setOf_zpow_eq hpq]
  have hs := norm_sq_complexCoordinates x
  have h1 : ‖(complexCoordinates x.1).1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x.1 0 * x.1 0 + x.1 1 * x.1 1 = _
    ring
  have h2 : ‖(complexCoordinates x.1).2‖ ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x.1 2 * x.1 2 + x.1 3 * x.1 3 = _
    ring
  have key : ∀ z : ℂ, ‖z‖ ^ 2 = 1 / 2 → dir z = ((Real.sqrt 2 : ℝ) : ℂ) * z := by
    intro z hz
    have hn : ‖z‖ = (Real.sqrt 2)⁻¹ := by
      have h3 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
      have h4 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
      exact (sq_eq_sq₀ (norm_nonneg z) h4).1 (hz.trans h3.symm)
    unfold dir
    rw [hn, Complex.ofReal_inv, div_inv_eq_mul, mul_comm]
  change (x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 ∧
    (((Real.sqrt 2 : ℝ) : ℂ) * (complexCoordinates x.1).1) ^ p =
      (((Real.sqrt 2 : ℝ) : ℂ) * (complexCoordinates x.1).2) ^ q) ↔ _
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : ‖(complexCoordinates x.1).1‖ ^ 2 = 1 / 2 := by linarith
    have h6 : ‖(complexCoordinates x.1).2‖ ^ 2 = 1 / 2 := by linarith
    exact ⟨h5, by rw [key _ h5, key _ h6]; exact h4⟩
  · rintro ⟨h5, h4⟩
    have h6 : ‖(complexCoordinates x.1).2‖ ^ 2 = 1 / 2 := by linarith
    refine ⟨by linarith, ?_⟩
    rw [key _ h5, key _ h6] at h4
    exact h4

/-- The complement of the torus knot `T(p, q)` in the 3-sphere is homeomorphic, through the complex
coordinates, to the union of the two pieces of `Canon.Lemmas.Knot.TorusKnotGroupModel`. -/
noncomputable def torusKnotComplementHomeomorph (p q : ℤ) (h : Int.gcd p q = 1) :
    ↥(torusKnot p q h).complement ≃ₜ ↥(pieceU p q ∪ pieceV p q) where
  toFun x := ⟨complexCoordinates x.1.1, mem_pieceU_union_pieceV_iff.2
    ⟨norm_sq_complexCoordinates x.1, fun hx =>
      x.2 ((mem_carrier_torusKnot_iff_dir p q h x.1).2 hx)⟩⟩
  invFun y := ⟨⟨!₂[y.1.1.re, y.1.1.im, y.1.2.re, y.1.2.im], by
      rw [mem_sphere_zero_iff_norm]
      refine norm_vec_four_eq_one ?_
      have h1 := (mem_pieceU_union_pieceV_iff.1 y.2).1
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1
      linarith⟩, by
      intro hy
      rw [mem_carrier_torusKnot_iff_dir] at hy
      exact (mem_pieceU_union_pieceV_iff.1 y.2).2 hy⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_complexCoordinates.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
    · exact Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val)

/-- The complement of a torus knot in the 3-sphere is path-connected. -/
theorem pathConnectedSpace_complement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    PathConnectedSpace ↥(torusKnot p q h).complement := by
  have hpc : PathConnectedSpace ↥(pieceU p q ∪ pieceV p q) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_union (Int.isCoprime_iff_gcd_eq_one.2 h))
  exact (torusKnotComplementHomeomorph p q h).symm.surjective.pathConnectedSpace
    (torusKnotComplementHomeomorph p q h).symm.continuous

/-- **The group of a torus knot.**  For coprime integers `p` and `q`, the fundamental group of the
complement of the torus knot `T(p, q)` in the 3-sphere, at any base point, is isomorphic to the
group `⟨x, y | x ^ p = y ^ q⟩`. -/
theorem nonempty_mulEquiv_fundamentalGroup_complement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (x : ↥(torusKnot p q h).complement) :
    Nonempty (FundamentalGroup ↥(torusKnot p q h).complement x ≃*
      PresentedGroup {FreeGroup.zpowRelator p q}) := by
  obtain ⟨Φ⟩ := nonempty_mulEquiv_presentedGroup (Int.isCoprime_iff_gcd_eq_one.2 h)
    ((torusKnotComplementHomeomorph p q h).toHomotopyEquiv x)
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv
    (torusKnotComplementHomeomorph p q h).toHomotopyEquiv x).trans Φ⟩

end Knot
