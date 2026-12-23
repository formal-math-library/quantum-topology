/-
Tubes and the complement of a link: the boundary tori lie in the complement, and loops on them
have commuting classes.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.FundamentalGroup.TorusLoop

/-!
# Boundary tori of a tube in the complement of the link

For a tube `T` of a link `L`, every point `T i (t, w)` with `w ≠ 0` lies in the complement of
`L`.  In particular the torus `(u, v) ↦ T i (2π u, e^{2π i v})` is a torus in the complement, and
the loops on it that are given by their values satisfy the relations of the lattice `ℤ × ℤ`.

* `Knot.Tube.mem_complement`: points off the cores lie in the complement.
* `Knot.Tube.torusMap`: the `i`-th boundary torus as a doubly periodic map of the plane into the
  complement.
* `Knot.Tube.torus_mul`, `Knot.Tube.torus_commute`, `Knot.Tube.torus_eq_zpow_mul_zpow`: for a
  family `c p q` of loops with values `T i (2π q s, e^{2π i p s})`, the class of `c p q` is
  additive in `(p, q)`, any two classes commute, and the class of `c p q` is the `p`-th power of
  the class of `c 1 0` times the `q`-th power of the class of `c 0 1`.
-/

open scoped Manifold
open unitInterval

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- A point of a solid torus of a tube that is not on its core lies in the complement of the
link. -/
theorem mem_complement (T : Tube L) (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T i (t, w) ∈ L.complement := by
  rw [Link.mem_complement]
  intro j s h
  rw [← T.core j s] at h
  exact hw (T.injective h).2.1.symm

/-- The `i`-th boundary torus of a tube as a map of the plane into the complement of the link:
`(u, v) ↦ T i (2π u, e^{2π i v})`, of period `1` in each variable. -/
noncomputable def torusMap (T : Tube L) (i : Fin n) (x : ℝ × ℝ) : L.complement :=
  ⟨T i (2 * Real.pi * x.1, Complex.exp (2 * Real.pi * x.2 * Complex.I)),
    T.mem_complement i _ (Complex.exp_ne_zero _)⟩

theorem continuous_torusMap (T : Tube L) (i : Fin n) : Continuous (T.torusMap i) :=
  Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _

theorem torusMap_add_one_left (T : Tube L) (i : Fin n) (u v : ℝ) :
    T.torusMap i (u + 1, v) = T.torusMap i (u, v) := by
  apply Subtype.ext
  show T i (2 * Real.pi * (u + 1), _) = T i (2 * Real.pi * u, _)
  rw [mul_add, mul_one, T.periodic]

theorem torusMap_add_one_right (T : Tube L) (i : Fin n) (u v : ℝ) :
    T.torusMap i (u, v + 1) = T.torusMap i (u, v) := by
  apply Subtype.ext
  show T i (_, Complex.exp (2 * Real.pi * ((v + 1 : ℝ) : ℂ) * Complex.I)) =
    T i (_, Complex.exp (2 * Real.pi * (v : ℂ) * Complex.I))
  have h : Complex.exp (2 * Real.pi * ((v + 1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * (v : ℂ) * Complex.I) := by
    push_cast
    rw [mul_add, add_mul, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
  rw [h]

/-- A loop with values `T i (2π q s, e^{2π i p s})` is the loop of the torus map that winds `q`
times in the first direction and `p` times in the second. -/
theorem eq_gridLoop_torusMap (T : Tube L) (i : Fin n) {y : L.complement} (p q : ℤ)
    (c : Path y y)
    (hc : ∀ s : I, (c s : M) =
      T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I)))
    (hy : T.torusMap i (0, 0) = y) :
    c = FundamentalGroup.gridLoop (T.continuous_torusMap i) (T.torusMap_add_one_left i)
      (T.torusMap_add_one_right i) hy q p := by
  ext s
  rw [FundamentalGroup.gridLoop_apply, hc]
  show _ = T i (2 * Real.pi * ((0 : ℝ) + s * q),
    Complex.exp (2 * Real.pi * (((0 : ℝ) + s * p : ℝ) : ℂ) * Complex.I))
  congr 2
  · ring
  · push_cast
    ring_nf

variable (T : Tube L) (i : Fin n) {y : L.complement} (c : ℤ → ℤ → Path y y)

/-- The base point of a family of loops with values `T i (2π q s, e^{2π i p s})` is the point
`T i (0, 1)`. -/
theorem torusMap_zero_eq
    (hc : ∀ (p q : ℤ) (s : I), (c p q s : M) =
      T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I))) :
    T.torusMap i (0, 0) = y := by
  apply Subtype.ext
  have h := hc 0 0 0
  rw [(c 0 0).source] at h
  rw [h]
  show T i (2 * Real.pi * (0 : ℝ), Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = _
  simp

/-- For a family `c p q` of loops in the complement with values `T i (2π q s, e^{2π i p s})` on
a boundary torus of a tube, the class of `c (p + p') (q + q')` is the product of the classes of
`c p q` and `c p' q'`. -/
theorem torus_mul
    (hc : ∀ (p q : ℤ) (s : I), (c p q s : M) =
      T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I)))
    (p q p' q' : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c (p + p') (q + q'))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c p q)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c p' q')) := by
  have hy := torusMap_zero_eq T i c hc
  rw [eq_gridLoop_torusMap T i _ _ (c (p + p') (q + q')) (hc _ _) hy,
    eq_gridLoop_torusMap T i _ _ (c p q) (hc _ _) hy,
    eq_gridLoop_torusMap T i _ _ (c p' q') (hc _ _) hy]
  exact FundamentalGroup.gridLoop_add _ _ _ hy q p q' p'

/-- For a family `c p q` of loops in the complement with values `T i (2π q s, e^{2π i p s})` on
a boundary torus of a tube, any two classes commute. -/
theorem torus_commute
    (hc : ∀ (p q : ℤ) (s : I), (c p q s : M) =
      T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I)))
    (p q p' q' : ℤ) :
    Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c p q)))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c p' q'))) := by
  have hy := torusMap_zero_eq T i c hc
  rw [eq_gridLoop_torusMap T i _ _ (c p q) (hc _ _) hy,
    eq_gridLoop_torusMap T i _ _ (c p' q') (hc _ _) hy]
  exact FundamentalGroup.gridLoop_commute _ _ _ hy q p q' p'

/-- For a family `c p q` of loops in the complement with values `T i (2π q s, e^{2π i p s})` on
a boundary torus of a tube, the class of `c p q` is the `p`-th power of the class of the meridian
loop `c 1 0` times the `q`-th power of the class of the parallel loop `c 0 1`. -/
theorem torus_eq_zpow_mul_zpow
    (hc : ∀ (p q : ℤ) (s : I), (c p q s : M) =
      T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I)))
    (p q : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c p q)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c 1 0)) ^ p *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c 0 1)) ^ q := by
  have hy := torusMap_zero_eq T i c hc
  have h := FundamentalGroup.gridLoop_eq_zpow_mul_zpow (T.continuous_torusMap i)
    (T.torusMap_add_one_left i) (T.torusMap_add_one_right i) hy q p
  rw [← eq_gridLoop_torusMap T i _ _ (c p q) (hc _ _) hy,
    ← eq_gridLoop_torusMap T i _ _ (c 0 1) (hc _ _) hy,
    ← eq_gridLoop_torusMap T i _ _ (c 1 0) (hc _ _) hy] at h
  rw [h]
  exact ((torus_commute T i c hc 0 1 1 0).zpow_zpow q p).eq

end Tube

end Knot
