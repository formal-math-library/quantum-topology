/-
Functions and one-forms of a pointed curve: the reduction of polar parts.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostVacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.FurtherNotions.Ghost.Residues

/-!
# The reduction of polar parts on a pointed curve

On a pointed curve the holomorphic one-forms with unit periods on a Lagrangian subgroup span all of
them.  As many polar parts are dual to them, and every tuple of Laurent series at the points is a
combination of these up to functions holomorphic off the points and power series.

## Main results

* `FurtherNotions.Ghost.HasUnitPeriods.exists_matrix`: the change of the basis of the subgroup.
* `FurtherNotions.Ghost.HasUnitPeriods.exists_dual_tuples`: the dual polar parts.
* `FurtherNotions.Ghost.HasUnitPeriods.exists_sub_add_mem`: the reduction of tuples.
-/

open Set AlgebraicTopology BordismB FarTopology.ConformalBlocks
open CFT.InsertionData (powerTuples monomialTuples)
open FarTopology.ConformalBlocks.Connection (residueSum)
open scoped Manifold

namespace FurtherNotions.Ghost

/-- The periods over a class of `L` are one combination of those over a basis, for the holomorphic
one-forms of all complex structures. -/
theorem exists_pathIntegral_eq_sum {S : BordismB.ClosedOrientedManifold 2}
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} {n : ℕ}
    {a : Fin n → singularCohomologyB ℤ S.carrier ℤ 1} (ha : Submodule.span ℤ (range a) = L)
    {γ : Fin n → ℝ → S.carrier} (hγ : ∀ i, IsDualLoop S (a i) (γ i))
    {b : singularCohomologyB ℤ S.carrier ℤ 1} (hb : b ∈ L) :
    ∃ z : Fin n → ℤ, ∀ (C : ComplexStructure S) (θ : CovectorField S.carrier),
      (letI := C.chartedSpace; θ ∈ holomorphicForms S.carrier) → ∀ δ, IsDualLoop S b δ →
        pathIntegral θ δ = ∑ i, z i * pathIntegral θ (γ i) := by
  rw [← ha, Submodule.mem_span_range_iff_exists_fun] at hb
  obtain ⟨z, rfl⟩ := hb
  refine ⟨z, fun C θ hθ δ hδ => ?_⟩
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hcl := isClosedField_of_mem_holomorphicForms C.hasRegularCharts C.contMDiffOn_chart hθ
  rw [hcl.pathIntegral_eq_periodMap hδ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hcl.pathIntegral_eq_periodMap (hγ i), zsmul_eq_mul]

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {g : ℕ}
  {θ : Fin g → CovectorField S.surface.carrier}

/-- **One-forms with unit periods span**: a holomorphic one-form is the combination of those with
its periods as coefficients. -/
theorem eq_sum_pathIntegral (hL : S.surface.IsCupLagrangian L)
    (hθ : letI := c.complexStructure.chartedSpace; ∀ j, θ j ∈ holomorphicForms S.surface.carrier)
    {a : Fin g → singularCohomologyB ℤ S.surface.carrier ℤ 1} (ha : Submodule.span ℤ (range a) = L)
    {γ : Fin g → ℝ → S.surface.carrier} (hγ : ∀ i, IsDualLoop S.surface (a i) (γ i))
    (hunit : ∀ i j, pathIntegral (θ j) (γ i) = if i = j then 1 else 0)
    {η : CovectorField S.surface.carrier}
    (hη : letI := c.complexStructure.chartedSpace; η ∈ holomorphicForms S.surface.carrier) :
    η = ∑ j, pathIntegral η (γ j) • θ j := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  have hs := c.complexStructure.contMDiffOn_chart
  have hsum : (∑ j, pathIntegral η (γ j) • θ j) ∈ holomorphicForms S.surface.carrier :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hθ j)
  have hmem : η + (-1 : ℂ) • ∑ j, pathIntegral η (γ j) • θ j ∈ holomorphicForms S.surface.carrier :=
    Submodule.add_mem _ hη (Submodule.smul_mem _ _ hsum)
  have h0 := eq_zero_of_hasZeroPeriods_compl c.complexStructure hL finite_empty hmem
    (hasZeroPeriods_of_span hC hs hmem ha hγ (fun k => ?_) _)
  · refine funext fun y => ContinuousLinearMap.ext fun v => ?_
    have h := congrArg (fun u : CovectorField S.surface.carrier => u y v) h0
    change η y v + (-1 : ℂ) * (∑ j, pathIntegral η (γ j) • θ j) y v = 0 at h
    linear_combination h
  · have hcont : ∀ {θ : CovectorField S.surface.carrier}, θ ∈ holomorphicForms S.surface.carrier →
        Continuous fun t => θ (γ k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ k) t (1 : ℝ)) := fun h =>
      IsHolomorphicFormOn.continuous_velocity hC hs isOpen_univ h (hγ k).1 (subset_univ _)
    have h1 : pathIntegral ((-1 : ℂ) • ∑ j, pathIntegral η (γ j) • θ j) (γ k) =
        -1 * pathIntegral (∑ j, pathIntegral η (γ j) • θ j) (γ k) :=
      intervalIntegral.integral_const_mul (-1 : ℂ) _
    rw [pathIntegral_add (hcont hη) (hcont (Submodule.smul_mem _ _ hsum)), h1,
      pathIntegral_sum _ _ _ fun j _ => hcont (hθ j)]
    simp [hunit]

/-- A holomorphic one-form is a combination of those with unit periods. -/
theorem HasUnitPeriods.exists_eq_sum (h : HasUnitPeriods c L θ) (hL : S.surface.IsCupLagrangian L)
    {η : CovectorField S.surface.carrier}
    (hη : letI := c.complexStructure.chartedSpace; η ∈ holomorphicForms S.surface.carrier) :
    ∃ a : Fin g → ℂ, η = ∑ j, a j • θ j := by
  obtain ⟨hθ, a, γ, -, ha, hγ, hunit⟩ := h
  exact ⟨_, eq_sum_pathIntegral hL hθ ha hγ hunit hη⟩

/-- One-forms with unit periods are linearly independent. -/
theorem HasUnitPeriods.linearIndependent (h : HasUnitPeriods c L θ) : LinearIndependent ℂ θ := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  have hs := c.complexStructure.contMDiffOn_chart
  obtain ⟨hθ, a, γ, -, -, hγ, hunit⟩ := h
  refine Fintype.linearIndependent_iff.2 fun b hb k => ?_
  have h1 : pathIntegral (∑ j, b j • θ j) (γ k) = b k := by
    rw [pathIntegral_sum _ _ _ fun j _ => IsHolomorphicFormOn.continuous_velocity hC hs isOpen_univ
      (hθ j) (hγ k).1 (subset_univ _)]
    simp [hunit]
  rw [← h1, hb]
  exact intervalIntegral.integral_zero

/-- One-forms with unit periods are integral combinations of others on the same subgroup. -/
theorem HasUnitPeriods.exists_int_eq_sum (h : HasUnitPeriods c L θ)
    (hL : S.surface.IsCupLagrangian L) {g' : ℕ} {θ' : Fin g' → CovectorField S.surface.carrier}
    (h' : HasUnitPeriods c L θ') :
    ∃ z : Matrix (Fin g) (Fin g') ℤ, ∀ j, θ' j = ∑ i, (z i j : ℂ) • θ i := by
  obtain ⟨hθ, a, γ, -, ha, hγ, hunit⟩ := h
  obtain ⟨hθ', a', γ', -, ha', hγ', hunit'⟩ := h'
  choose z hz using fun i => exists_pathIntegral_eq_sum ha' hγ'
    (ha ▸ Submodule.subset_span (mem_range_self i) : a i ∈ L)
  refine ⟨z, fun j => ?_⟩
  rw [eq_sum_pathIntegral hL hθ ha hγ hunit (hθ' j)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • θ i) ?_
  rw [hz i c.complexStructure _ (hθ' j) _ (hγ i)]
  simp [hunit']

/-- **Two families of one-forms with unit periods** on one subgroup have the same number and differ
by an integral matrix of determinant `1` or `-1`. -/
theorem HasUnitPeriods.exists_matrix (h : HasUnitPeriods c L θ) (hL : S.surface.IsCupLagrangian L)
    {g' : ℕ} {θ' : Fin g' → CovectorField S.surface.carrier} (h' : HasUnitPeriods c L θ') :
    ∃ (e : g = g') (z : Matrix (Fin g) (Fin g) ℤ), (z.det = 1 ∨ z.det = -1) ∧
      ∀ j, θ' (Fin.cast e j) = ∑ i, (z i j : ℂ) • θ i := by
  obtain rfl : g = g' := by
    obtain ⟨-, a, -, hal, ha, -⟩ := h
    obtain ⟨-, a', -, hal', ha', -⟩ := h'
    have h1 := finrank_span_eq_card hal
    have h2 := finrank_span_eq_card hal'
    rw [ha, Fintype.card_fin] at h1
    rw [ha', Fintype.card_fin] at h2
    exact h1.symm.trans h2
  obtain ⟨z, hz⟩ := h.exists_int_eq_sum hL h'
  obtain ⟨z', hz'⟩ := h'.exists_int_eq_sum hL h
  have hzz : z * z' = 1 := by
    refine Matrix.ext fun k j => ?_
    have h0 : Fintype.linearCombination ℂ θ (fun k => ((∑ i, z k i * z' i j : ℤ) : ℂ)) =
        Fintype.linearCombination ℂ θ (Pi.single j 1) := by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply_single]
      refine Eq.trans ?_ ((hz' j).symm.trans (one_smul ℂ (θ j)).symm)
      simp only [hz, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ((∑ i, z k i * z' i j : ℤ) : ℂ) = ∑ i, (z' i j : ℂ) * z k i by simp [mul_comm]]
      exact Finset.sum_smul
    have h1 := congrFun
      (linearIndependent_iff_injective_fintypeLinearCombination.1 h.linearIndependent h0) k
    rw [Pi.single_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact_mod_cast h1
  exact ⟨rfl, z, Int.isUnit_iff.1 (IsUnit.of_mul_eq_one z'.det (by
    rw [← Matrix.det_mul, hzz, Matrix.det_one])), hz⟩

variable {w : Fin g → PointIndex S m → LaurentSeries ℂ}

/-- **Dual polar parts on a pointed curve** for one-forms with unit periods. -/
theorem HasUnitPeriods.exists_dual_tuples [DecidableEq (PointIndex S m)]
    (h : HasUnitPeriods c L θ) (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i)) :
    ∃ p : Fin g → PointIndex S m → LaurentSeries ℂ, (∀ i, p i ∈ monomialTuples _) ∧
      ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0 := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  exact Ghost.exists_dual_tuples P c.complexStructure.hasRegularCharts c.exists_point_mem h.1
    h.linearIndependent hw

/-- **The reduction of tuples on a pointed curve**: up to a function and power series a tuple is the
combination of the dual polar parts by its residues against the one-forms. -/
theorem HasUnitPeriods.exists_sub_add_mem (h : HasUnitPeriods c L θ)
    (hL : S.surface.IsCupLagrangian L)
    (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i))
    {p : Fin g → PointIndex S m → LaurentSeries ℂ}
    (hp : ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0)
    (y : PointIndex S m → LaurentSeries ℂ) :
    ∃ f ∈ c.insertion.expansions, f - y + ∑ i, residueSum y (w i) • p i ∈ powerTuples _ := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hC := c.complexStructure.hasRegularCharts
  have hmem : y - ∑ i, residueSum y (w i) • p i ∈ P.expansions ⊔ powerTuples _ := by
    refine mem_sup_of_residueSum_eq_zero P hC fun η hη u hu => ?_
    obtain ⟨b, rfl⟩ := h.exists_eq_sum hL hη
    have hub : u = ∑ j, b j • w j := funext fun i => by
      refine (hu i).unique hC (P.2 i).1 (zero_mem_coord_target P i) ?_
      rw [Finset.sum_apply]
      exact IsFormExpansion.sum fun j _ => (hw j i).smul _
    rw [hub, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hp]
  obtain ⟨f, hf, r, hr, he⟩ := Submodule.mem_sup.1 hmem
  refine ⟨f, hf, ?_⟩
  have : f - y + ∑ i, residueSum y (w i) • p i = -r := by
    linear_combination he
  rw [this]
  exact Submodule.neg_mem _ hr

end FurtherNotions.Ghost
