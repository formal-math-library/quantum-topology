/-
Parallel vacua along families of pointed curves with moving spaces of functions.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Finite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coinvariants
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Vacua
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.MotionOperator

/-!
# Vacua of moving pointed curves

When the functions regular off the points move in families, with finitely many polar parts left
over, and a family of series carries these families to functions as a motion does, the vacua have
the same dimension along an analytic line of parameters, and a vacuum at one time extends to one
and only one parallel family of vacua.

## Main results

* `LevelVacua.exists_isReduction_relations`.
* `LevelVacua.finrank_vacua_eq`: constant dimension.
* `LevelVacua.exists_parallel_vacua`: existence of parallel vacua.
* `LevelVacua.parallel_vacua_unique`: uniqueness of parallel vacua.
-/

noncomputable section

open Function BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Submodule
open scoped TensorProduct ContDiff

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

open FarTopology.ConformalBlocks

namespace LevelVacua

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}
  {ι : Type*} [DecidableEq ι] {X : P → Submodule ℂ (ι → LaurentSeries ℂ)}

variable {D : LevelData} [Fintype ι]

/-- **A reduction of the moving coinvariants of integrable modules.** -/
theorem exists_isReduction_relations (lab : ι → D.Label) (hX : HasFunctionFamilies n J X) :
    ∃ (r : ℕ) (U : Fin r → ⨂[ℂ] i, D.module (lab i))
      (π : P → (⨂[ℂ] i, D.module (lab i)) →ₗ[ℂ] Fin r → ℂ),
      IsReduction n J (relationFamilies (fun i => D.rep (lab i)) n J X) U π := by
  choose V hfg hvV hstab using fun i => D.exists_fg_stable (lab i)
  obtain ⟨r, E, hE, hfam⟩ := hX.exists_polar
  exact exists_isReduction_relationFamilies (fun i => D.isSmoothModule_rep (lab i)) hfg hstab
    (fun i S hVS hS => (D.isIntegrable (lab i)).gen S (hVS (hvV i)) fun u _ hw =>
      apply_mem_of_loop_apply_mem _ hS u hw)
    D.span_nilpotents (fun i _ hx _ u => D.exists_pow_apply_eq_zero (lab i) hx _ u) hE hfam

section Curve

variable {S : MarkedSurface} {m : ℕ} [DecidableEq (PointIndex S m)] {l : S.points → D.Label}

/-- The vacua kill the relations of the expansions of the functions regular off the points. -/
theorem vacua_eq_dualAnnihilator (c : PointedCurve S m) :
    vacua D c l = (tupleRelations (fun i => D.rep (pointWeight D l i))
      c.insertion.expansions).dualAnnihilator := by
  rw [← conformalRelations_eq_tupleRelations, vacua]
  congr!

/-- The dimension of the vacua is that of the coinvariants. -/
theorem finrank_vacua_eq_quotient (c : PointedCurve S m) :
    Module.finrank ℂ (vacua D c l) = Module.finrank ℂ (StateSpace D l m ⧸
      tupleRelations (fun i => D.rep (pointWeight D l i)) c.insertion.expansions) := by
  rw [vacua_eq_dualAnnihilator,
    ← (Submodule.dualQuotEquivDualAnnihilator _).finrank_eq, Subspace.dual_finrank_eq]

/-- **The families of relations of a moving curve are stable** for the connection operators of a
motion series. -/
theorem isStableAlong_relations (hJ : IsOpen J) (hn : n + 1 ≤ n) {e : P}
    {Y : P → Submodule ℂ (PointIndex S m → LaurentSeries ℂ)}
    {ℓ σ : P → PointIndex S m → LaurentSeries ℂ} (hℓ : IsMotionSeries n J e Y ℓ)
    (hσ : ∀ i, IsSeriesFamily n J fun t => σ t i) :
    IsStableAlong n J e (fun t => connectionOperator D l (ℓ t) (σ t))
      (relationFamilies (fun i => D.rep (pointWeight D l i)) n J Y) := by
  refine isStableAlong_relationFamilies (fun i => D.isSmoothModule_rep _) hJ hn
    (connectionOperator_mem_finiteFamilies hℓ.isSeriesFamily hσ)
    (D := fun t i => ℓ t i * HahnSeries.single (-1) 1)
    (fun i => (hℓ.isSeriesFamily i).mul (IsSeriesFamily.const _)) (fun t f x => ?_)
    fun φ hφ φ' hd t ht => ?_
  · simp only [mul_assoc]
    exact connectionOperator_tupleAction_sub (ℓ t) (σ t) f x
  · simpa only [mul_assoc] using hℓ.derivative_mem φ hφ φ' hd t ht

/-- **The vacua have constant dimension** along an analytic line of curves. -/
theorem finrank_vacua_eq {c : ℝ → PointedCurve S m} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hX : HasFunctionFamilies ω I fun t => (c t).insertion.expansions)
    {ℓ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hℓ : IsMotionSeries ω I 1 (fun t => (c t).insertion.expansions) ℓ) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) : Module.finrank ℂ (vacua D (c s) l) = Module.finrank ℂ (vacua D (c t) l) := by
  obtain ⟨r, U, π, h⟩ := exists_isReduction_relations (D := D) (pointWeight D l) hX
  simp only [finrank_vacua_eq_quotient]
  exact h.finrank_quotient_eq (isRelationFamilies_relationFamilies
    (fun i => D.isSmoothModule_rep _) hX.exists_eq)
    (isStableAlong_relations hI (by simp) hℓ (σ := 0) fun _ => IsSeriesFamily.const 0) hI hIc hs ht

/-- **Parallel vacua exist** where the dimension of the vacua is constant. -/
theorem exists_parallel_vacua {c : ℝ → PointedCurve S m} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hn : n + 1 ≤ n)
    (hX : HasFunctionFamilies n I fun t => (c t).insertion.expansions)
    {ℓ σ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hℓ : IsMotionSeries n I 1 (fun t => (c t).insertion.expansions) ℓ)
    (hσ : ∀ i, IsSeriesFamily n I fun t => σ t i)
    (hdim : ∀ s ∈ I, ∀ t ∈ I,
      Module.finrank ℂ (vacua D (c s) l) = Module.finrank ℂ (vacua D (c t) l)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {Φ₀ : Module.Dual ℂ (StateSpace D l m)} (hΦ₀ : Φ₀ ∈ vacua D (c t₀) l) :
    ∃ Φ : ℝ → Module.Dual ℂ (StateSpace D l m), Φ t₀ = Φ₀ ∧ (∀ t ∈ I, Φ t ∈ vacua D (c t) l) ∧
      ∀ t ∈ I, ∀ u, HasDerivAt (fun s => Φ s u)
        (Φ t (connectionOperator D l (ℓ t) (σ t) u)) t := by
  obtain ⟨r, U, π, h⟩ := exists_isReduction_relations (D := D) (pointWeight D l) hX
  simp only [vacua_eq_dualAnnihilator] at hΦ₀ ⊢
  exact h.exists_parallel (isRelationFamilies_relationFamilies
    (fun i => D.isSmoothModule_rep _) hX.exists_eq) (isStableAlong_relations hI hn hℓ hσ)
    hI hIc hn (fun s hs t ht => by
      rw [← finrank_vacua_eq_quotient, ← finrank_vacua_eq_quotient]; exact hdim s hs t ht) ht₀ hΦ₀

/-- **Parallel vacua are unique**, on every interval inside the set of parameters. -/
theorem parallel_vacua_unique {c : ℝ → PointedCurve S m} {I I' : Set ℝ} (hI : IsOpen I)
    (hn : n + 1 ≤ n) (hX : HasFunctionFamilies n I fun t => (c t).insertion.expansions)
    {ℓ σ : ℝ → PointIndex S m → LaurentSeries ℂ}
    (hℓ : IsMotionSeries n I 1 (fun t => (c t).insertion.expansions) ℓ)
    (hσ : ∀ i, IsSeriesFamily n I fun t => σ t i) (hI' : IsOpen I') (hI'c : IsPreconnected I')
    (hsub : I' ⊆ I) {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace D l m)}
    (hΦ : ∀ t ∈ I', Φ t ∈ vacua D (c t) l)
    (hΦd : ∀ t ∈ I', ∀ u, HasDerivAt (fun s => Φ s u)
      (Φ t (connectionOperator D l (ℓ t) (σ t) u)) t) (hΨ : ∀ t ∈ I', Ψ t ∈ vacua D (c t) l)
    (hΨd : ∀ t ∈ I', ∀ u, HasDerivAt (fun s => Ψ s u)
      (Ψ t (connectionOperator D l (ℓ t) (σ t) u)) t) {t₀ : ℝ} (ht₀ : t₀ ∈ I') (h₀ : Φ t₀ = Ψ t₀) :
    ∀ t ∈ I', Φ t = Ψ t := by
  obtain ⟨r, U, π, h⟩ := exists_isReduction_relations (D := D) (pointWeight D l) hX
  simp only [vacua_eq_dualAnnihilator] at hΦ hΨ
  exact h.parallel_unique (isRelationFamilies_relationFamilies
    (fun i => D.isSmoothModule_rep _) hX.exists_eq) (isStableAlong_relations hI hn hℓ hσ)
    hI' hI'c hsub hΦ hΦd hΨ hΨd ht₀ h₀

end Curve

end LevelVacua

end
