/-
The value of a two-cochain on a disc.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.CommonDisc

/-!
# Values of cochains on discs

The closed disc is a singular chain with the boundary circle as boundary.  So a two-cochain has a
value on a map of the disc, and the value of a coboundary is that of the primitive on the rim.

## Main definitions

* `FurtherNotions.QuadraticCorrection.discChain`: the chain of the closed disc.
* `FurtherNotions.QuadraticCorrection.discValue`: the value of a cochain on a map of the disc.

## Main results

* `FurtherNotions.QuadraticCorrection.discValue_coboundary`: the value of a coboundary.
* `FurtherNotions.QuadraticCorrection.discValue_sub_eq_of_homotopy`: families of discs.
-/

open Set Metric AlgebraicTopology SingularSimplex FloerTheory.NegativeDefinite
  FloerTheory.NegativeDefinite.SpinC
open FloerTheory.NegativeDefinite.TraceSquare (seg_congr)
open scoped Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

/-- Polar coordinates of the closed disc. -/
def polar : C(ℝ × ℝ, closedBall (0 : ℂ) 1) where
  toFun p := ⟨((SingularCochain.clampI p.1 : ℝ) : ℂ) * (Circle.exp (2 * π * p.2) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (SingularCochain.clampI p.1).2.1]
    exact (SingularCochain.clampI p.1).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (SingularCochain.clampI.continuous.comp continuous_fst))).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp
          (continuous_const.mul continuous_snd)))

theorem coe_polar (p : ℝ × ℝ) : (polar p : ℂ) =
    ((SingularCochain.clampI p.1 : ℝ) : ℂ) * (Circle.exp (2 * π * p.2) : ℂ) := rfl

/-- The chain of the closed disc. -/
def discChain : singularChain (closedBall (0 : ℂ) 1) 2 :=
  Finsupp.single (tri polar (0, 0) (1, 0) (1, 1)) 1 -
    Finsupp.single (tri polar (0, 0) (0, 1) (1, 1)) 1 +
      Finsupp.single (tri polar (0, 0) (0, 1) (0, 1)) 1

/-- The boundary of the disc is its rim. -/
theorem singularChainBoundary_discChain : singularChainBoundary (closedBall (0 : ℂ) 1) 2 discChain =
    Finsupp.single (ofPath (loopPath discRim)) 1 := by
  have hside : seg polar ((0, 0) : ℝ × ℝ) (1, 0) = seg polar (0, 1) (1, 1) :=
    seg_congr fun s _ => Subtype.ext (by simp [coe_polar])
  have hcentre : seg polar ((0, 1) : ℝ × ℝ) (0, 1) = seg polar (0, 0) (0, 1) :=
    seg_congr fun s _ => Subtype.ext (by simp [coe_polar, SingularCochain.clampI_zero])
  have hrim : seg polar ((1, 0) : ℝ × ℝ) (1, 1) = ofPath (loopPath discRim) :=
    seg_eq_ofPath polar _ _ (loopPath discRim) fun t => by
      refine Subtype.ext ?_
      have h1 : (polar ((1 - (t : ℝ)) • ((1, 0) : ℝ × ℝ) + (t : ℝ) • ((1, 1) : ℝ × ℝ)) : ℂ) =
          Circle.exp (2 * π * t) := by
        rw [coe_polar]
        simp [SingularCochain.clampI_one]
      refine h1.trans ?_
      show (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ)
      congr 2
      ring
  rw [discChain, map_add, map_sub, singularChainBoundary_single_tri polar,
    singularChainBoundary_single_tri polar, singularChainBoundary_single_tri polar, hside, hcentre,
    hrim]
  abel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R G : Type*} [CommRing R]
  [AddCommGroup G] [Module R G]

/-- The value of a two-cochain on a map of the disc. -/
def discValue (y : singularCochain X G 2) (f : C(closedBall (0 : ℂ) 1, X)) : G :=
  Finsupp.linearCombination ℤ y (singularChainPush 2 f discChain)

variable (R) in
/-- The value of a pulled back cochain. -/
theorem discValue_map (y : singularCochain Y G 2) (h : C(X, Y)) (f : C(closedBall (0 : ℂ) 1, X)) :
    discValue (singularCochainMap R G 2 h y) f = discValue y (h.comp f) := by
  rw [discValue, discValue, linearCombination_singularCochainMap_eq, singularChainPush_comp]

theorem discValue_sub (x y : singularCochain X G 2) (f : C(closedBall (0 : ℂ) 1, X)) :
    discValue (x - y) f = discValue x f - discValue y f := by
  simp only [discValue, Finsupp.linearCombination_apply, Pi.sub_apply, smul_sub, Finsupp.sum_sub]

theorem discValue_comp {G' : Type*} [AddCommGroup G'] (g : G →+ G') (x : singularCochain X G 2)
    (f : C(closedBall (0 : ℂ) 1, X)) :
    discValue (fun s => g (x s) : singularCochain X G' 2) f = g (discValue x f) := by
  simp only [discValue, Finsupp.linearCombination_apply, map_finsuppSum, map_zsmul]

variable (R) in
/-- **The value of a coboundary.** -/
theorem discValue_coboundary (η : singularCochain X G 1) (f : C(closedBall (0 : ℂ) 1, X)) :
    discValue (singularCoboundary R X G 1 η) f = loopValue η (f.comp discRim) := by
  rw [discValue, linearCombination_singularCoboundary_eq, singularChainBoundary_singularChainPush,
    singularChainBoundary_discChain]
  rw [← loopValue_map (R := ℤ)]
  rw [singularChainPush_single]
  exact (Finsupp.linearCombination_single ℤ _ _).trans (one_smul _ _)

variable (R) in
/-- A closed two-cochain on a contractible space is exact. -/
theorem exists_coboundary_eq [ContractibleSpace X] {y : singularCochain X G 2}
    (hy : singularCoboundary R X G 2 y = 0) : ∃ K, singularCoboundary R X G 1 K = y := by
  have h0 : (Submodule.Quotient.mk ⟨_, mem_singularCocycles_iff.2 hy⟩ :
      singularCohomologyB R X G 2) = 0 :=
    @Subsingleton.elim _ (subsingleton_singularCohomology_of_contractibleSpace R X G two_ne_zero) _ _
  exact mem_singularCoboundaries_succ_iff.1
    (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h0))

instance : ContractibleSpace (closedBall (0 : ℂ) 1) :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

variable (R) in
/-- **Families of discs.**  The value of a cocycle on a disc less that of a primitive on the rim is
constant in a family. -/
theorem discValue_sub_eq_of_homotopy {y : singularCochain X G 2}
    (hy : singularCoboundary R X G 2 y = 0) {j : C(Y, X)} {η : singularCochain Y G 1}
    (hη : singularCoboundary R Y G 1 η = singularCochainMap R G 2 j y)
    (H : C(unitInterval × closedBall (0 : ℂ) 1, X)) (l : C(unitInterval × Circle, Y))
    (h : ∀ r z, H (r, discRim z) = j (l (r, z))) :
    discValue y (H.comp ⟨fun a => (0, a), by fun_prop⟩) - loopValue η (l.comp (annulusRim 0)) =
      discValue y (H.comp ⟨fun a => (1, a), by fun_prop⟩) - loopValue η (l.comp (annulusRim 1)) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 H y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero])
  let e : C(unitInterval × Circle, unitInterval × closedBall (0 : ℂ) 1) :=
    (ContinuousMap.id unitInterval).prodMap discRim
  have hslice : ∀ r : unitInterval, discValue y (H.comp ⟨fun a => (r, a), by fun_prop⟩) =
      loopValue K (e.comp (annulusRim r)) := fun r => by
    rw [← discValue_map R, ← hK, discValue_coboundary R]
    rfl
  obtain ⟨C, hC⟩ := exists_annulusChain
  have hd : singularCoboundary R (unitInterval × Circle) G 1
      (singularCochainMap R G 1 e K - singularCochainMap R G 1 l η) = 0 := by
    rw [map_sub, ← singularCochainMap_singularCoboundary, hK,
      ← singularCochainMap_singularCoboundary, hη, ← LinearMap.comp_apply,
      ← singularCochainMap_comp, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      show H.comp e = j.comp l from ContinuousMap.ext fun q => h q.1 q.2, sub_self]
  have h1 := (linearCombination_singularCoboundary_eq (R := R) 1
    (singularCochainMap R G 1 e K - singularCochainMap R G 1 l η) C).symm
  rw [hd, hC, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul, Finsupp.linearCombination_zero_apply] at h1
  have h2 : loopValue K (e.comp (annulusRim 1)) - loopValue η (l.comp (annulusRim 1)) =
      loopValue K (e.comp (annulusRim 0)) - loopValue η (l.comp (annulusRim 0)) := by
    simp only [← loopValue_map (R := R)]
    exact sub_eq_zero.1 h1
  rw [hslice 0, hslice 1, h2]

end FurtherNotions.QuadraticCorrection

end
