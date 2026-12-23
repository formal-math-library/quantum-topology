/-
A smooth projective scheme with an action of the multiplicative group has stable charts.
-/
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.IntegralCharts
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.OrbitRow
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.SectionCharts
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.StablePoints

/-!
# A smooth projective scheme with an action of the multiplicative group has stable charts

The coefficients of the homogeneous coordinates of the orbits are sections of the twisting sheaf.
They are semi-invariant and add up to the coordinates of the scheme, so the loci where they are not
zero are stable charts.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_stable_chartData`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  LaurentCoaction SmoothLifting

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {Y : Over (Spec (.of ℂ))}

/-- The points of an affine open where a function is not zero. -/
theorem top_le_preimage_basicOpen_iff {K : Type} [Field K] [Algebra ℂ K] {U : Y.left.Opens}
    (hU : IsAffineOpen U) (f : Functions Y.hom U →ₐ[ℂ] K) (a : Γ(Y.left, U)) :
    ⊤ ≤ (specOver f ≫ affineOver hU).left ⁻¹ᵁ Y.left.basicOpen a ↔ f a ≠ 0 := by
  have h1 : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have h2 := isUnit_valueAt_iff (top_le_preimage_comp h1 (R' := K) f.toRingHom) a
  have h3 := (valueAt_comp h1 (R' := K) f.toRingHom a).trans (congrArg f (valueAt_fromSpec hU h1 a))
  rw [h3] at h2
  exact h2.symm.trans isUnit_iff_ne_zero

variable [ModObj multiplicativeGroup Y] {D : ProjectiveChartData Y.hom}

/-- The value of a Laurent polynomial at one is the sum of its coefficients. -/
theorem valueOne_eq_sum {A : Type} [CommRing A] [Algebra ℂ A] (f : A[T;T⁻¹]) {S : Finset ℤ}
    (hS : f.coeff.support ⊆ S) : valueOne A f = ∑ d ∈ S, f.coeff d :=
  (eval₂_one_eq_sum f).trans (Finsupp.sum_of_support_subset _ hS _ fun _ _ => rfl)

/-- The coefficients of the coordinates of the orbits are sections of the twisting sheaf. -/
theorem IsOrbitRow.res_coeff {j l : D.index} [IsDomain Γ(Y.left, D.chart j)]
    [IsDomain Γ(Y.left, D.chart l)] {p : D.index → (ChartRing D j)[T;T⁻¹]}
    {q : D.index → (ChartRing D l)[T;T⁻¹]} (hp : IsOrbitRow D j p) (hq : IsOrbitRow D l q)
    (k : D.index) (d : ℤ) :
    res Y.hom (inf_le_left : D.chart j ⊓ D.chart l ≤ _) (D.ratio j l) *
        res Y.hom inf_le_right ((q k).coeff d) = res Y.hom inf_le_left ((p k).coeff d) := by
  classical
  by_cases hne : D.chart j ⊓ D.chart l = ⊥
  · exact TopCat.Presheaf.section_ext Y.left.sheaf _ _ _ fun y hy => (hne.le hy).elim
  have hC : IsDomain (Functions Y.hom (D.chart j ⊓ D.chart l)) :=
    (injective_res_of_le (inf_le_left : D.chart j ⊓ D.chart l ≤ _) rfl hne).1
  have hV := isAffineOpen_chart_inf D j l
  let f : ChartRing D j →ₐ[ℂ] Functions Y.hom (D.chart j ⊓ D.chart l) := res Y.hom inf_le_left
  let g : ChartRing D l →ₐ[ℂ] Functions Y.hom (D.chart j ⊓ D.chart l) := res Y.hom inf_le_right
  obtain ⟨e, m, h⟩ := exists_coeff_eq (t := 1) hp.hasCoordinates hq.hasCoordinates (f := f)
    (f' := g) (by
      rw [specOver_unitPoint_one, one_smul, specOver_res_affineOver _ hV,
        specOver_res_affineOver _ hV])
  have h0 (k d) : g ((q k).coeff (d + m)) = e * f ((p k).coeff d) :=
    (h k d).trans (by rw [one_zpow, Units.val_one, one_mul])
  have hm : m = 0 := hp.shift_eq_zero hq hne e.isUnit h0
  simp only [hm, add_zero] at h0
  have h1 : g (D.ratio l j) = e := by
    rw [← hq.valueOne, valueOne_eq_sum _ Finset.subset_union_left, map_sum]
    simp only [h0]
    rw [← Finset.mul_sum, ← map_sum, ← valueOne_eq_sum _ Finset.subset_union_right, hp.valueOne,
      D.ratio_self]
    exact (congrArg (_ * ·) (map_one f)).trans (mul_one _)
  have h2 : f (D.ratio j l) * g (D.ratio l j) = 1 := by
    refine (D.ratio_mul j l j).trans ?_
    rw [D.ratio_self, map_one]
    rfl
  show f (D.ratio j l) * g ((q k).coeff d) = f ((p k).coeff d)
  rw [h0, ← h1, ← mul_assoc, h2, one_mul]

/-- **A smooth projective scheme with an action of the multiplicative group has stable charts.** -/
theorem exists_stable_chartData [Smooth Y.hom] [IsProper Y.hom] (D : ProjectiveChartData Y.hom) :
    ∃ D' : ProjectiveChartData Y.hom, ∀ i, IsStableOpen multiplicativeGroup (D'.chart i) := by
  classical
  obtain ⟨D, hD⟩ := exists_chartData_isDomain D
  have (j : D.index) : IsDomain Γ(Y.left, D.chart j) := (hD j).1
  have (j : D.index) : IsIntegrallyClosed Γ(Y.left, D.chart j) := (hD j).2
  choose p hp using fun j : D.index => exists_isOrbitRow j
  cases nonempty_fintype D.index
  let S : Finset ℤ := Finset.univ.biUnion fun j : D.index =>
    Finset.univ.biUnion fun k => (p j k).coeff.support
  let z (j : D.index) (a : D.index × S) : Γ(Y.left, D.chart j) := (p j a.1).coeff a.2
  have hS (j k : D.index) : (p j k).coeff.support ⊆ S :=
    (Finset.subset_biUnion_of_mem (fun k => (p j k).coeff.support) (Finset.mem_univ k)).trans
      (Finset.subset_biUnion_of_mem (fun j => Finset.univ.biUnion fun k => (p j k).coeff.support)
        (Finset.mem_univ j))
  obtain ⟨D', e, he⟩ := D.exists_of_sections z (fun j l a => (hp j).res_coeff (hp l) a.1 a.2)
    fun k => by
      refine ⟨fun a => if a.1 = k then 1 else 0, fun j => ?_⟩
      rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp only [if_true, map_one, one_mul]
        exact ((hp j).valueOne k).symm.trans ((valueOne_eq_sum _ (hS j k)).trans
          (Finset.sum_coe_sort S fun d => (p j k).coeff d).symm)
      · intro i _ hi
        simp only [if_neg hi, map_zero, zero_mul, Finset.sum_const_zero]
      · exact fun h => absurd (Finset.mem_univ k) h
  have hchart {K : Type} [Field K] [Algebra ℂ K]
      (x : (Spec (.of K)).asOver (Spec (.of ℂ)) ⟶ Y) : ∃ (j : D.index) (f : ChartRing D j →ₐ[ℂ] K),
      specOver f ≫ affineOver (D.isAffineOpen_chart j) = x := by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (D.iSup_chart.ge
      (TopologicalSpace.Opens.mem_top (x.left (IsLocalRing.closedPoint K))))
    exact ⟨j, exists_specOver_comp (D.isAffineOpen_chart j) x (top_le_preimage_of_isLocalRing hj)⟩
  refine ⟨D', fun a => isStableOpen_of_field fun K _ _ t x hx => ?_⟩
  obtain ⟨j, f, rfl⟩ := hchart x
  obtain ⟨l, g, hg⟩ := hchart (specOver (unitPoint t) •
    (specOver f ≫ affineOver (D.isAffineOpen_chart j)))
  obtain ⟨u, hu⟩ := (hp j).coeff_smul (hp l) hg.symm
  have h1 : f (z j (e a)) ≠ 0 := by
    rw [← top_le_preimage_basicOpen_iff (D.isAffineOpen_chart j), ← he]
    exact fun y _ => ⟨hx trivial, (D.isAffineOpen_chart j).range_fromSpec.le ⟨_, rfl⟩⟩
  have h2 : g (z l (e a)) ≠ 0 := by
    refine (hu (e a).1 (e a).2).trans_ne ?_
    exact mul_ne_zero u.ne_zero (mul_ne_zero (Units.ne_zero _) h1)
  rw [← top_le_preimage_basicOpen_iff (D.isAffineOpen_chart l), ← he, hg] at h2
  exact fun y hy => (h2 hy).1

end FurtherTheory.EquivariantSheaf
