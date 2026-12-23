/-
The ghost vacua of a pointed curve form a line.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearRatio
import Canon.Lemmas.FurtherNotions.Ghost.FormTuples
import Canon.Lemmas.FurtherNotions.Ghost.Frames
import Canon.Lemmas.FurtherNotions.Ghost.Reduction

/-!
# The line of ghost vacua

A ghost vacuum of a pointed curve is determined by its value at the vector of the zero modes, for
one-forms with unit periods on a Lagrangian subgroup.  At another choice of one point on each
component this value is the same up to a sign, so that the preferred frame of a Lagrangian subgroup
is unique up to a sign.

## Main results

* `FurtherNotions.Ghost.HasUnitPeriods.eq_smul_of_mem_vacua`: the ghost vacua form a line.
* `FurtherNotions.Ghost.HasUnitPeriods.apply_zeroModes_eq_or`: the choice of the points.
* `FurtherNotions.Ghost.IsPreferredFrame.eq_or_eq_neg`: the preferred frame is unique up to a sign.
* `FurtherNotions.Ghost.exists_isPreferredFrame`: it exists.
* `FurtherNotions.Ghost.finrank_vacua`: the dimension of the space of ghost vacua.
-/

open Set AlgebraicTopology BordismB FarTopology.ConformalBlocks
open CFT.InsertionData (powerTuples monomialTuples)
open FarTopology.ConformalBlocks.Connection (residueSum monomialAt)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {g : ℕ}
  {θ : Fin g → CovectorField S.surface.carrier} {w p : Fin g → PointIndex S m → LaurentSeries ℂ}

/-- Dual tuples have the determinant one. -/
theorem det_residueSum_eq_one {ι : Type*} [Fintype ι] {p w : Fin g → ι → LaurentSeries ℂ}
    (h : ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0) :
    Matrix.det (fun i j => residueSum (p i) (w j)) = 1 :=
  (congrArg Matrix.det (Matrix.ext fun i j => (h i j).trans Matrix.one_apply.symm)).trans
    Matrix.det_one

/-- **The ghost vacua form a line**: they are the multiples of one whose value at the vector of the
zero modes is one. -/
theorem HasUnitPeriods.eq_smul_of_mem_vacua (h : HasUnitPeriods c L θ)
    (hL : S.surface.IsCupLagrangian L)
    (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i))
    (hp : ∀ i, polarPart (p i) = p i)
    (hpw : ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0) {n : ℕ}
    {q : Fin n → PointIndex S m} (hq : ∀ x, ∃! k, c.point (q k) ∈ connectedComponent x)
    {e e' : Module.Dual ℂ (Fock (PointIndex S m))} (he : e ∈ vacua c) (he' : e' ∈ vacua c)
    (h1 : e (zeroModes p q) = 1) : e' = e' (zeroModes p q) • e := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have H := h.isCurveData hL hw hp hpw hq
  rw [← sub_eq_zero]
  have hmem := (vacua c).sub_mem he' ((vacua c).smul_mem (e' (zeroModes p q)) he)
  refine H.eq_zero (F := formTuples P)
    (fun j => mem_formTuples_of_mem_holomorphicForms P (h.1 j) (hw j)) ?_ hmem.1 ?_ ?_
  · exact formTuples_sup_eq_top P c.complexStructure.hasRegularCharts
      c.complexStructure.contMDiffOn_chart fun x => (hq x).exists
  · rintro u ⟨η, hη, hu⟩ v
    exact hmem.2 η u hη hu v
  · simp [h1]

/-- **The choice of a point on each component** changes the value of a ghost vacuum at the vector of
the zero modes by a sign. -/
theorem HasUnitPeriods.apply_zeroModes_eq_or (h : HasUnitPeriods c L θ)
    (hL : S.surface.IsCupLagrangian L)
    (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i))
    (hp : ∀ i, polarPart (p i) = p i)
    (hpw : ∀ i j, residueSum (p i) (w j) = if i = j then 1 else 0) {n n' : ℕ}
    {q : Fin n → PointIndex S m} (hq : ∀ x, ∃! k, c.point (q k) ∈ connectedComponent x)
    {q' : Fin n' → PointIndex S m} (hq' : ∀ x, ∃! k, c.point (q' k) ∈ connectedComponent x)
    {e : Module.Dual ℂ (Fock (PointIndex S m))} (he : e ∈ vacua c) :
    e (zeroModes p q') = e (zeroModes p q) ∨ e (zeroModes p q') = -e (zeroModes p q) := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have H := h.isCurveData hL hw hp hpw hq
  choose σ hσ hσu using fun k => hq (c.point (q' k))
  have hbij : Function.Bijective σ := by
    refine ⟨fun k l hkl => ?_, fun s => ?_⟩
    · refine (hq' (c.point (q' k))).unique mem_connectedComponent ?_
      have h1 := connectedComponent_eq (hσ k)
      have h2 := connectedComponent_eq (hσ l)
      rw [h1, hkl, ← h2]
      exact mem_connectedComponent
    · obtain ⟨k, hk, -⟩ := hq' (c.point (q s))
      exact ⟨k, (hσu k s (connectedComponent_eq hk ▸ mem_connectedComponent)).symm⟩
  obtain rfl : n' = n := by simpa using Fintype.card_of_bijective hbij
  have h1 : e (wordVector p fun k => monomialAt (q' k) (-1)) =
      e (wordVector p ((fun k => monomialAt (q k) (-1)) ∘ Equiv.ofBijective σ hbij)) :=
    H.apply_wordVector_eq (F := formTuples P)
      (fun j => mem_formTuples_of_mem_holomorphicForms P (h.1 j) (hw j))
      (fun u ⟨η, hη, hu⟩ v => he.2 η u hη hu v) fun k =>
        monomialAt_sub_mem_formTuples_sup P c.complexStructure.hasRegularCharts
          c.complexStructure.contMDiffOn_chart (hσ k)
  rw [wordVector_comp, wordVector_simplePole, wordVector_simplePole] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective σ hbij)) with h2 | h2
  · rw [h1, h2, one_smul]
    exact Or.inl rfl
  · rw [h1, h2, Units.neg_smul, one_smul, map_neg]
    exact Or.inr rfl

/-- **Ghost vacua of one-forms which differ by a matrix** differ by its determinant, up to a
sign. -/
theorem HasUnitPeriods.eq_det_smul_or (h : HasUnitPeriods c L θ) (hL : S.surface.IsCupLagrangian L)
    (hw : ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i))
    {θ' : Fin g → CovectorField S.surface.carrier} {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ j, θ' j = ∑ i, A i j • θ i) {w' : Fin g → PointIndex S m → LaurentSeries ℂ}
    (hw' : ∀ j i, IsFormExpansion (θ' j) (c.insertion.coord i) (w' j i)) {n n' : ℕ}
    {q : Fin n → PointIndex S m} (hq : ∀ x, ∃! k, c.point (q k) ∈ connectedComponent x)
    {q' : Fin n' → PointIndex S m} (hq' : ∀ x, ∃! k, c.point (q' k) ∈ connectedComponent x)
    {e e' : Module.Dual ℂ (Fock (PointIndex S m))} (he : e ∈ vacua c) (he' : e' ∈ vacua c)
    (hv : ∀ f : Fin g → PointIndex S m → LaurentSeries ℂ,
      e (zeroModes f q) = Matrix.det fun i j => residueSum (f i) (w j))
    (hv' : ∀ f : Fin g → PointIndex S m → LaurentSeries ℂ,
      e' (zeroModes f q') = Matrix.det fun i j => residueSum (f i) (w' j)) :
    e' = A.det • e ∨ e' = -A.det • e := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  obtain ⟨p, hpm, hpw⟩ := h.exists_dual_tuples hw
  have hp := fun i => polarPart_of_mem_monomialTuples (hpm i)
  have hww : ∀ j, w' j = ∑ i, A i j • w i := fun j => funext fun k => by
    refine (hw' j k).unique c.complexStructure.hasRegularCharts (P.2 k).1
      (zero_mem_coord_target P k) ?_
    rw [hA, Finset.sum_apply]
    exact IsFormExpansion.sum fun i _ => (hw i k).smul _
  have h1 : e (zeroModes p q) = 1 := (hv p).trans (det_residueSum_eq_one hpw)
  have h2 : e' (zeroModes p q') = A.det := by
    rw [hv']
    exact congrArg _ (Matrix.ext fun i j => by simp [hww, hpw])
  have h3 := h.eq_smul_of_mem_vacua hL hw hp hpw hq he he' h1
  rcases h.apply_zeroModes_eq_or hL hw hp hpw hq hq' he' with h4 | h4
  · rw [← h4, h2] at h3
    exact Or.inl h3
  · rw [← neg_eq_iff_eq_neg.2 h4, h2] at h3
    exact Or.inr h3

/-- **The preferred frame of a Lagrangian subgroup is unique up to a sign.** -/
theorem IsPreferredFrame.eq_or_eq_neg {e e' : Module.Dual ℂ (Fock (PointIndex S m))}
    (he : IsPreferredFrame c L e) (he' : IsPreferredFrame c L e')
    (hL : S.surface.IsCupLagrangian L) : e = e' ∨ e = -e' := by
  obtain ⟨he, g, n, θ, w, q, hθ, hw, hq, hv⟩ := he
  obtain ⟨he', g', n', θ', w', q', hθ', hw', hq', hv'⟩ := he'
  obtain ⟨rfl, z, hz, hzz⟩ := hθ'.exists_matrix hL hθ
  have h := hθ'.eq_det_smul_or (A := fun i j => (z i j : ℂ)) hL hw' hzz hw hq' hq he' he hv' hv
  have hdet : Matrix.det (fun i j => (z i j : ℂ)) = z.det :=
    (Int.cast_det z).symm
  rw [hdet] at h
  rcases hz with hz | hz <;> rw [hz] at h <;> simpa [or_comm] using h

/-- The one-forms with unit periods have expansions at the points. -/
theorem HasUnitPeriods.exists_expansions {n : ℕ} {θ : Fin n → CovectorField S.surface.carrier}
    (h : HasUnitPeriods c L θ) : ∃ w : Fin n → PointIndex S m → LaurentSeries ℂ,
      ∀ j i, IsFormExpansion (θ j) (c.insertion.coord i) (w j i) := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  choose w _ hw using fun j i => exists_isFormExpansion_of_isHolomorphicFormOn P (i := i) (h.1 j)
    isOpen_univ (mem_univ _)
  exact ⟨w, hw⟩

/-- **Preferred frames exist** for each Lagrangian subgroup. -/
theorem exists_isPreferredFrame (c : PointedCurve S m) (hL : S.surface.IsCupLagrangian L) :
    ∃ e, IsPreferredFrame c L e := by
  obtain ⟨n, R, a, b, γ, δ, η, ha, hsa, -, -, hdual, hη, hper⟩ :=
    exists_isPeriodRatio c.complexStructure hL hL
  have h : HasUnitPeriods c L η :=
    ⟨hη, a, γ, ha, hsa, fun i => (hdual i).1, fun i j => (hper i j).1⟩
  obtain ⟨w, hw⟩ := h.exists_expansions
  obtain ⟨k, q, hq⟩ := exists_componentPoints c
  exact (h.exists_isPreferredFrame hL hw hq).imp fun e he => he.1

/-- A preferred frame is one at some vector. -/
theorem IsPreferredFrame.exists_apply_eq_one {e : Module.Dual ℂ (Fock (PointIndex S m))}
    (he : IsPreferredFrame c L e) : ∃ v, e v = 1 := by
  classical
  obtain ⟨-, g, n, θ, w, q, hθ, hw, -, hv⟩ := he
  obtain ⟨p, -, hpw⟩ := hθ.exists_dual_tuples hw
  exact ⟨_, (hv p).trans (det_residueSum_eq_one hpw)⟩

/-- **The preferred frame is a basis of the ghost vacua.** -/
theorem IsPreferredFrame.exists_eq_smul {e e' : Module.Dual ℂ (Fock (PointIndex S m))}
    (he : IsPreferredFrame c L e) (hL : S.surface.IsCupLagrangian L) (he' : e' ∈ vacua c) :
    ∃ a : ℂ, e' = a • e := by
  classical
  obtain ⟨he, g, n, θ, w, q, hθ, hw, hq, hv⟩ := he
  obtain ⟨p, hpm, hpw⟩ := hθ.exists_dual_tuples hw
  exact ⟨_, hθ.eq_smul_of_mem_vacua hL hw (fun i => polarPart_of_mem_monomialTuples (hpm i)) hpw
    hq he he' ((hv p).trans (det_residueSum_eq_one hpw))⟩

/-- **The space of ghost vacua has dimension one.** -/
theorem finrank_vacua (c : PointedCurve S m) : Module.finrank ℂ (vacua c) = 1 := by
  obtain ⟨e, he⟩ := exists_isPreferredFrame c S.isIntegralLagrangian
  obtain ⟨v, hv⟩ := he.exists_apply_eq_one
  refine finrank_eq_one (⟨e, he.1⟩ : vacua c) (fun h => ?_) fun e' => ?_
  · have h1 : e = 0 := congrArg Subtype.val h
    simp [h1] at hv
  · obtain ⟨a, ha⟩ := he.exists_eq_smul S.isIntegralLagrangian e'.2
    exact ⟨a, Subtype.ext ha.symm⟩

end FurtherNotions.Ghost

end
