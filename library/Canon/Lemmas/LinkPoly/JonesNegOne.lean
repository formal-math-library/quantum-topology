/-
The Jones polynomial at `t = -1`: a value of the Conway polynomial, and for a knot the value at
`-1` of the Alexander polynomial.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.JonesNegOneClosure
import Canon.Lemmas.LinkPoly.SkeinModels

/-!
# The Jones polynomial at `t = -1`

At a square root `x` of `-1`, standing for `t ^ (1 / 2)`, the skein relation
`t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)` of the Jones polynomial
reads `V(L₊) - V(L₋) = -2 x V(L₀)`: it is Conway's relation with `z = -2 x`.  So the value of
the Jones polynomial of a link there is the value of its Conway polynomial at `z = -2 x`, as
soon as `2` is not a zero divisor.  For a knot, whose Conway polynomial `C` and Conway-normalised
Alexander polynomial `Δ` satisfy `C(T - T⁻¹) = Δ(T²)`, the choice `T = -x` gives
`V(-1) = Δ(-1)`.

## Main results

* `LinkPoly.jonesAt_eq_eval₂_of_sq_eq_neg_one`: its value on a diagram of a link is the value at
  `z = -2 x` of a function with Conway's relations on any diagram of the link.
* `LinkPoly.eval₂_jones_eq_eval₂_neg_one_of_knot`: the Jones polynomial of a knot at `t = -1` is
  the value at `-1` of its Conway-normalised Alexander polynomial.

Conway's relations for the state sum and its value on closed braids are in
`Canon.Lemmas.LinkPoly.JonesNegOneClosure`.
-/

open scoped Manifold LaurentPolynomial

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- **The Jones polynomial at `t = -1` is a value of the Conway polynomial.**  Let `x` be a
square root of `-1` in a commutative ring in which `2` is not a zero divisor, and `F` a function
on oriented diagrams with Conway's relations.  On every diagram of a link of the 3-sphere with
at least one component the Jones state sum at `t ^ (1 / 2) = x` is the value at `z = -2 x` of
`F` on any diagram of the link. -/
theorem jonesAt_eq_eval₂_of_sq_eq_neg_one (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    (h2 : IsLeftRegular (2 : R)) {F : (Σ D : PD, D.Orientation) → Polynomial ℤ}
    (hF : IsHomflyPT (1 : (Polynomial ℤ)ˣ) Polynomial.X F) {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {D D' : Σ D : PD, D.Orientation} (hD : D.1.IsDiagramOfSphere D.2 K)
    (hD' : D'.1.IsDiagramOfSphere D'.2 K) :
    jonesAt x D.1 D.2 = Polynomial.eval₂ (Int.castRingHom R) (-(2 * (x : R))) (F D') := by
  have hJ := isHomflyPT_jonesAt_of_sq_eq_neg_one x hx
  have hC : IsHomflyPT (1 : Rˣ) (-(2 * (x : R)))
      (fun X => Polynomial.eval₂ (Int.castRingHom R) (-(2 * (x : R))) (F X)) := by
    have h := hF.map (Polynomial.eval₂RingHom (Int.castRingHom R) (-(2 * (x : R))))
    simpa using h
  have hz : IsLeftRegular (-(2 * (x : R))) := by
    have hx' : IsLeftRegular (x : R) := x.isUnit.isRegular.left
    intro a b hab
    apply hx'
    apply h2
    simp only at hab ⊢
    linear_combination -hab
  obtain ⟨PJ, hPJ, hPJD⟩ := Homfly.exists_isHomflyPolynomial_of_isHomflyPT hz hJ
  obtain ⟨PC, hPC, hPCD⟩ := Homfly.exists_isHomflyPolynomial_of_isHomflyPT hz hC
  have h := Homfly.IsHomflyPolynomial.ext hPJ hPC
  rw [← hPJD n K D hD, h, hPCD n K D' hD']

/-- **The Jones polynomial of a knot at `t = -1`.**  Let `K` be a knot of the 3-sphere, `(P, o)`
an oriented diagram of `K` and `Δ` the Conway-normalised Alexander polynomial of `K`.  At a
square root `x` of `-1`, in a commutative ring in which `2` is not a zero divisor, substituted
for `t ^ (1 / 2)`, the Jones polynomial of `(P, o)` takes the value `Δ(-1)`. -/
theorem eval₂_jones_eq_eval₂_neg_one_of_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hΔn : Alexander.IsConwayNormalized Δ) (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    (h2 : IsLeftRegular (2 : R)) :
    eval₂ (Int.castRingHom R) x (jones P o) =
      ((eval₂ (RingHom.id ℤ) (-1) Δ : ℤ) : R) := by
  obtain ⟨F, hF⟩ := exists_isHomflyPT (1 : (Polynomial ℤ)ˣ) Polynomial.X 0 (by simp)
  -- the knot as a closure of a braid, whose Burau polynomial is `Δ`
  obtain ⟨k, n, β, hK, hβ⟩ := Alexander.exists_isClosure_of_knot K
  have hΔβ := hΔn.eq_alexander_of_isClosure hΔ hK hβ
  obtain ⟨w, L, rfl, hL, hiso⟩ := hβ
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hdiag : (Braid.closureDiagram w).IsDiagramOfSphere (Braid.closureOrientation w) K :=
    ⟨L, hK.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm, hL.isDiagramOf⟩
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w k ⟨w, L, rfl, hL, hiso⟩
  have hev : Even (((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum
      (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)))) := by
    rw [Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred (Nat.succ_pos n)]
    exact ColoredJones.even_of_isCycleOn (Nat.succ_pos n) w hcyc
  -- the value of the Jones polynomial is the value of the Conway polynomial at `-2 x`
  have hjones : eval₂ (Int.castRingHom R) x (jones P o) = jonesAt x P o := by
    rw [jones, map_jonesAt]
    congr 1
    ext
    simp
  rw [hjones, jonesAt_eq_eval₂_of_sq_eq_neg_one x hx h2 hF (D := ⟨P, o⟩)
    (D' := ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩) hP hdiag,
    hF.apply_closureDiagram_eq_conwayPolynomial w]
  -- Conway's change of variable at `T = -x`
  have hx2 : (-x) ^ 2 = (-1 : Rˣ) := Units.ext (by simpa using hx)
  have hinv : (((-x)⁻¹ : Rˣ) : R) = (x : R) := by
    have h1 : -x * x = 1 := by
      rw [neg_mul, ← sq]
      exact Units.ext (by simp [hx])
    rw [inv_eq_of_mul_eq_one_right h1]
  have h := congrArg (eval₂ (Int.castRingHom R) (-x))
    (Burau.aeval_conwayPolynomial_of_even _ hev)
  rw [eval₂_mapDomain_two_mul, hx2, ← hΔβ, eval₂_intCast_neg_one, Polynomial.aeval_def,
    Polynomial.hom_eval₂] at h
  rw [← h]
  congr 1
  · exact RingHom.ext_int _ _
  · rw [map_sub, eval₂_T, eval₂_T, zpow_one, zpow_neg_one, hinv, Units.val_neg]
    ring

end LinkPoly
