/-
The model of the torus knots on two strands and the group of its complement.
-/
import Canon.Knot.Torus.Witnesses.Radius
import Canon.Lemmas.Links3.Knot.TrefoilModular
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Transfer
import Canon.Published3.Knot.TorusKnotGroup

/-!
# The torus knots on two strands

The proofs about the torus knots `T(2, 2n + 1)` use a subset of the 3-sphere, the points `(z, w)`
with `|z| = √3 |w|` for which `w²` is a positive multiple of `z ^ (2n + 1)`.  It is the set of
points of a knot isotopic to the official torus knot.  The group of its complement is the official
group of the torus knot, and its homomorphisms to another group are the official ones.

## Main results

* `Published3.Links.TwoStrandTorusKnot.knot_agreement`: the knot.
* `Published3.Links.TwoStrandTorusKnot.toGroup_agreement`: the group and its homomorphisms.
-/

open Canon.TwoStrandTorusKnot Knot Real
open scoped Manifold

namespace Published3.Links.TwoStrandTorusKnot

/-- **The knot.**  The model of the torus knot `T(2, 2n + 1)` is the set of points of a knot of the
3-sphere that is isotopic to the official torus knot. -/
theorem knot_agreement (n : ℕ) (h : Int.gcd (2 * n + 1) 2 = 1) :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsotopicB (torusKnot (2 * n + 1) 2 h) ∧ K.carrier = knot n := by
  have hα : π / 6 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  refine ⟨(TorusRadius.onTorus (2 * n + 1) 2 (π / 6) hα).component ⟨0, h ▸ Nat.one_pos⟩,
    (TorusRadius.onTorus_isotopic_torusLink _ _ _ hα).component _, ?_⟩
  let x₀ : Canon.SphereThree := Canon.SphereThree.ofCoords ((√3 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have h₁ : Canon.SphereThree.firstCoord x₀ = ((√3 / 2 : ℝ) : ℂ) :=
    Canon.SphereThree.firstCoord_ofCoords ..
  have h₂ : Canon.SphereThree.secondCoord x₀ = ((1 / 2 : ℝ) : ℂ) :=
    Canon.SphereThree.secondCoord_ofCoords ..
  rw [← weightedOrbit_eq_knot n h₁ h₂, Link.carrier_component]
  ext x
  rw [Canon.SphereThree.mem_weightedOrbit, h₁, h₂]
  set L := TorusRadius.onTorus (2 * n + 1) 2 (π / 6) hα ⟨0, h ▸ Nat.one_pos⟩ with hL
  have key : ∀ t : ℝ, (L t : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (√3 / 2) (1 / 2) ((2 : ℕ) * t) ((2 * n + 1 : ℕ) * t) := fun t => by
    rw [hL, TorusRadius.onTorus_apply, TorusRadius.curve, cos_pi_div_six, sin_pi_div_six]
    simp [h]
  have hexp : ∀ (k : ℕ) (t r : ℝ), ((Circle.exp t ^ k : Circle) : ℂ) * (r : ℂ) =
      ⟨r * cos (k * t), r * sin (k * t)⟩ := fun k t r => by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, mul_comm]
    exact Complex.ext (by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
      (by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im])
  have hz : ∀ t, ((Circle.exp t ^ 2 : Circle) : ℂ) * ((√3 / 2 : ℝ) : ℂ) =
      Canon.SphereThree.firstCoord (L t) := fun t => by
    rw [hexp, Canon.SphereThree.firstCoord, key]
    rfl
  have hw : ∀ t, ((Circle.exp t ^ ((2 * n + 1 : ℕ) : ℤ) : Circle) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
      Canon.SphereThree.secondCoord (L t) := fun t => by
    rw [zpow_natCast, hexp, Canon.SphereThree.secondCoord, key]
    rfl
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp t, hz t, hw t⟩
  · rintro ⟨u, hu₁, hu₂⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    exact ⟨t, Canon.SphereThree.ext_coord ((hz t).symm.trans hu₁) ((hw t).symm.trans hu₂)⟩

/-- **The group of the complement.**  At a base point in both solid tori, the group of the
complement of the model is the official group of the torus knot, the loops that turn once about the
two cores being the generators, and the homomorphisms to a group `H` given by two elements `a`, `b`
with `a ^ 2 = b ^ (2n + 1)` are the same. -/
theorem toGroup_agreement {n : ℕ} {x : Complement n} (hx : x.1 ∈ innerSet n ∩ outerSet n) :
    ∃ φ : TorusKnotGroup 2 (2 * n + 1) ≃* FundamentalGroup (Complement n) x,
      φ (TorusKnotGroup.a _ _) = innerGen hx ∧ φ (TorusKnotGroup.b _ _) = outerGen hx ∧
      ∀ {H : Type*} [Group H] (a b : H) (hab : a ^ 2 = b ^ (2 * n + 1)),
        (toGroup hab x).comp φ.toMonoidHom =
          TorusKnotGroup.lift (p := 2) (q := 2 * n + 1) a b (by exact_mod_cast hab) := by
  have hrel : innerGen hx ^ (2 : ℤ) = outerGen hx ^ (2 * n + 1 : ℤ) := by
    exact_mod_cast innerGen_sq hx
  have hrel' : TorusKnotGroup.a 2 (2 * n + 1) ^ 2 =
      TorusKnotGroup.b 2 (2 * n + 1) ^ (2 * n + 1) := by
    exact_mod_cast TorusKnotGroup.a_zpow 2 (2 * n + 1)
  let f := TorusKnotGroup.lift (innerGen hx) (outerGen hx) hrel
  have ha : f (TorusKnotGroup.a _ _) = innerGen hx := TorusKnotGroup.lift_a ..
  have hb : f (TorusKnotGroup.b _ _) = outerGen hx := TorusKnotGroup.lift_b ..
  have hid : (toGroup hrel' x).comp f = MonoidHom.id _ := TorusKnotGroup.hom_ext
    ((congrArg _ ha).trans (toGroup_innerGen hrel' hx))
    ((congrArg _ hb).trans (toGroup_outerGen hrel' hx))
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_generators hx, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [⟨_, ha⟩, ⟨_, hb⟩]
  have hinj : Function.Injective f :=
    Function.LeftInverse.injective (g := toGroup hrel' x) (DFunLike.congr_fun hid)
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩, ha, hb, fun a b hab => TorusKnotGroup.hom_ext
      (((congrArg _ ha).trans (toGroup_innerGen hab hx)).trans (TorusKnotGroup.lift_a ..).symm)
      (((congrArg _ hb).trans (toGroup_outerGen hab hx)).trans (TorusKnotGroup.lift_b ..).symm)⟩

end Published3.Links.TwoStrandTorusKnot
