/-
The elements of torus knots in the spherical double affine Hecke algebra.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Scaling
import Canon.FurtherTheorems.RefinedTorusKnots

/-!
# Elements of torus knots through polynomials in the `X`

The element of the torus knot `T(m, l)` is the image of `f(X) e` under each word whose matrix has
the first column `(m, l)`, up to the factor of the `Y_j`.  For a homogeneous `f` this factor comes
out as a scalar.

## Main results

* `FurtherTheorems.RefinedTorusKnots.isTorusKnotElement_iff`: the elements of torus knots.
* `FurtherTheorems.RefinedTorusKnots.isTorusKnotElement_iff_smul`: those of homogeneous polynomials.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- **The elements of torus knots**: for symmetric `f` and the unit `e` of the spherical algebra the
element of `T(m, l)` is `γ(f(X)) e` for each word `γ` whose matrix has the first column `(m, l)`,
with the factor put into the `Y_j`. -/
theorem isTorusKnotElement_iff {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    {m l : ℤ} {g : FreeGroup (Fin 2)}
    (hg : (modularImage g).1 0 0 = m ∧ (modularImage g).1 1 0 = l)
    (H : DAHA.TypeA.Algebra n (r ^ 2) v) (c : ℤ) :
    IsTorusKnotElement r v f m l H c ↔
      H = scaleHom 1 (v ^ c) (tauWord n r v g (ofLaurent f)) * e := by
  have key : ∀ w : FreeGroup (Fin 2), (modularImage w).1 0 1 = m ∧ (modularImage w).1 1 1 = l →
      scaleHom 1 (v ^ c) (tauWord n r v w (e * yLaurent f * e)) =
        scaleHom 1 (v ^ c) (tauWord n r v g (ofLaurent f)) * e := fun w hw => by
    rw [unit_mul_yLaurent_mul hf he, map_mul, map_mul, tauWord_unit w he, scaleHom_unit he,
      tauWord_yLaurent hf (hg.1.trans hw.1.symm) (hg.2.trans hw.2.symm)]
  constructor
  · rintro ⟨-, w, F, e', θ, hw, hF, he', hθ, rfl⟩
    obtain rfl : F = yLaurent := laurent_algHom_ext fun j => (hF j).trans (yLaurent_mon_eps j).symm
    obtain rfl : e' = e := (he.2 e' he'.1).1.symm.trans (he'.2 e he.1).2
    obtain rfl := forall_eq_smul_iff.1 hθ
    exact key w hw
  · rintro rfl
    refine ⟨hf, g * sigmaWord, yLaurent, e, _, ?_, yLaurent_mon_eps, he, forall_eq_smul_iff.2 rfl,
      (key _ ?_).symm⟩
    all_goals
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, coe_modularImage_sigmaWord]
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hg

/-- **The elements of homogeneous polynomials**: for degree `d` the factor `t^(c/2)` of the `Y_j`
comes out as `t^(c l d / 2)`. -/
theorem isTorusKnotElement_iff_smul {f : Laurent K n} (hf : f ∈ symmetricLaurent K n) {d : ℤ}
    (hd : f ∈ degreePart K n d) {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    {m l : ℤ} {g : FreeGroup (Fin 2)}
    (hg : (modularImage g).1 0 0 = m ∧ (modularImage g).1 1 0 = l)
    (H : DAHA.TypeA.Algebra n (r ^ 2) v) (c : ℤ) :
    IsTorusKnotElement r v f m l H c ↔
      H = (v ^ (c * l * d)).val • (tauWord n r v g (ofLaurent f) * e) := by
  rw [isTorusKnotElement_iff hf he hg, tauWord_eq_scalarTauWord, scaleHom_comp_scalarTauWord,
    scaleHom_ofLaurent, degreeScaleHom_eq_smul hd, map_smul, map_smul, smul_mul_assoc, one_zpow,
    one_mul, hg.2, ← zpow_mul, ← zpow_mul, mul_assoc c]

end FurtherTheorems.RefinedTorusKnots

end
