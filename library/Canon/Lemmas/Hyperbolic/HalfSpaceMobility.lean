/-
Isometries of hyperbolic space that carry one finite set of points to another.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LorentzIsometry
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Horoball

/-!
# Free mobility of hyperbolic space

Two points of hyperbolic space are exchanged by a reflection, which fixes the points at the same
distance from both. So an isometry between finite sets of points extends to an isometry of the
whole space.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_reflection`
* `Hyperbolic.HalfSpaceModel.exists_isometryEquiv_of_dist_eq`
-/

open Real LowDimensionalTopology Hyperbolic.HyperboloidCoord

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

theorem hyperboloid_injective : Function.Injective (hyperboloid (n := n)) := fun _ _ h =>
  isModel_coord.injective (congrArg Prod.snd h)

/-- The reflection of the hyperboloid in the hyperplane orthogonal to `v`. -/
def lorentzReflection (v : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    (ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearMap.id ℝ _ -
    (LinearMap.toContinuousLinearMap ((2 / lorentzProd v v) • lorentzProd.flip v)).smulRight v

theorem lorentzReflection_apply (v z : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzReflection v z = z - (2 / lorentzProd v v * lorentzProd z v) • v :=
  rfl

theorem lorentzProd_lorentzReflection {v : ℝ × EuclideanSpace ℝ (Fin (n + 1))}
    (hv : lorentzProd v v ≠ 0) (z w : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzProd (lorentzReflection v z) (lorentzReflection v w) = lorentzProd z w := by
  simp only [lorentzReflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, lorentzProd_comm v w]
  field_simp
  ring

/-- **Reflections.** Two points are exchanged by an isometry that fixes every point at the same
distance from both. -/
theorem exists_reflection (x y : HalfSpaceModel n) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      g x = y ∧ g y = x ∧ ∀ z, dist z x = dist z y → g z = z := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.refl _, rfl, rfl, fun _ _ => rfl⟩
  set v := hyperboloid x - hyperboloid y with hv
  have hprod : ∀ z, lorentzProd (hyperboloid z) v = cosh (dist z x) - cosh (dist z y) := fun z => by
    rw [hv, map_sub, lorentzProd_hyperboloid, lorentzProd_hyperboloid]
  have hq : lorentzProd v v = 2 - 2 * cosh (dist x y) := by
    rw [show lorentzProd v v = lorentzProd (hyperboloid x) v - lorentzProd (hyperboloid y) v by
      rw [← LinearMap.sub_apply, ← map_sub], hprod, hprod, dist_self, dist_self, cosh_zero,
      dist_comm y x]
    ring
  have hd : 1 - cosh (dist x y) ≠ 0 :=
    (sub_neg_of_lt (one_lt_cosh.2 (dist_ne_zero.2 hxy))).ne
  have hq0 : lorentzProd v v ≠ 0 := by
    rw [hq, show 2 - 2 * cosh (dist x y) = 2 * (1 - cosh (dist x y)) by ring]
    exact mul_ne_zero two_ne_zero hd
  have hx : lorentzReflection v (hyperboloid x) = hyperboloid y := by
    rw [lorentzReflection_apply, hprod, hq, dist_self, cosh_zero,
      show 2 / (2 - 2 * cosh (dist x y)) * (1 - cosh (dist x y)) = 1 by field_simp, one_smul, hv,
      sub_sub_cancel]
  have hy : lorentzReflection v (hyperboloid y) = hyperboloid x := by
    rw [lorentzReflection_apply, hprod, hq, dist_self, cosh_zero, dist_comm y x,
      show 2 / (2 - 2 * cosh (dist x y)) * (cosh (dist x y) - 1) = -1 by field_simp; ring,
      neg_one_smul, sub_neg_eq_add, hv, add_sub_cancel]
  have he : lorentzProd ((1, 0) : ℝ × EuclideanSpace ℝ (Fin (n + 1))) (1, 0) = 1 := by
    simp [lorentzProd_apply]
  have hfut : 0 < (lorentzReflection v (1, 0)).1 := by
    refine pos_of_lorentzProd_pos (w := hyperboloid y)
      (by rw [lorentzProd_lorentzReflection hq0, he])
      (by rw [lorentzProd_hyperboloid, dist_self, cosh_zero]) (time_pos _) ?_
    rw [← hx, lorentzProd_lorentzReflection hq0, lorentzProd_apply]
    simpa [hyperboloid, lift] using time_pos (coord x)
  obtain ⟨g, hg⟩ := exists_isometry_of_lorentz _ (lorentzProd_lorentzReflection hq0) hfut
  have hg' : ∀ z, hyperboloid (g z) = lorentzReflection v (hyperboloid z) := fun z => by
    rw [← linearRep_hyperboloid, hg]
  refine ⟨g, hyperboloid_injective ((hg' x).trans hx), hyperboloid_injective ((hg' y).trans hy),
    fun z hz => hyperboloid_injective ?_⟩
  rw [hg', lorentzReflection_apply, hprod, hz, sub_self, mul_zero, zero_smul, sub_zero]

/-- **Free mobility.** An isometry between two finite sets of points extends to hyperbolic space. -/
theorem exists_isometryEquiv_of_dist_eq {k : ℕ} (x y : Fin k → HalfSpaceModel n)
    (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ i, g (x i) = y i := by
  induction k with
  | zero => exact ⟨.refl _, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih (fun i => x i.castSucc) (fun i => y i.castSucc) fun i j => h _ _
    obtain ⟨r, hr, -, hfix⟩ := exists_reflection (g (x (Fin.last k))) (y (Fin.last k))
    refine ⟨g.trans r, Fin.lastCases hr fun i => ?_⟩
    show r (g (x i.castSucc)) = y i.castSucc
    rw [hg]
    refine hfix _ ?_
    rw [← h, ← hg, g.dist_eq]

end Hyperbolic.HalfSpaceModel

end
