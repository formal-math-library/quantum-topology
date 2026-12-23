/-
The identification of theta functions with vacua exists and is unique up to a number.
-/
import Canon.Lemmas.FurtherNotions.ThetaIdentification.GenusTwo
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloRoute.ComparisonFamilies
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniqueness

/-!
# The identification of theta functions with vacua

At every point of Teichmüller space the identifications of theta functions with vacua are the
non-zero multiples of one of them.  In rank and genus two they give the dimension of the vacua, and
an isomorphism that is none of them.

## Main results

* `FurtherNotions.ThetaIdentification.exists_forall_iff`: existence and uniqueness.
* `FurtherNotions.ThetaIdentification.finrank_vacua`: the dimension of the vacua.
* `FurtherNotions.ThetaIdentification.exists_not_isThetaIdentification`
-/

noncomputable section

open scoped ContDiff MatrixGroups Topology
open FurtherTheory.Faithful FlatConnection LaszloRoute Module QuantumRep.SUn
open FurtherProofs.LaszloSection

namespace FurtherNotions.ThetaIdentification

variable {g N : ℕ}

/-- The vacua of a point of Teichmüller space have finite dimension. -/
theorem finiteDimensional_vacua (hg : 2 ≤ g) (hN : 2 ≤ N) (K : ℕ)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    FiniteDimensional ℂ (vacua hN K (mirrorMarking h)) := by
  obtain ⟨U, d, F, ht, hF⟩ := exists_isVacuumFrame hg hN K (c := fun _ : ℝ => h) (t₀ := 0)
    (.of_forall fun _ => hh) (.of_forall fun _ _ _ _ => contDiffAt_const)
  have h1 : FiniteDimensional ℂ (vacuaFibre hN K (mirrorMarking h)) := by
    rw [← hF.span_eq 0 ht]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact h1

/-- **The identification of theta functions with vacua** exists, and the others are its non-zero
multiples. -/
theorem exists_forall_iff (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ e, Q.IsThetaIdentification hN k h hh e ∧ ∀ e', Q.IsThetaIdentification hN k h hh e' ↔
      ∃ a : ℂˣ, e' = e.trans (LinearEquiv.smulOfUnit a) := by
  obtain ⟨W, κ, h0, hκ⟩ := exists_comparisonFamily Q hN (h := fun _ : ℝ => h) (fun _ => hh)
    (fun _ _ _ => contDiff_const) 0
  obtain ⟨e, he, -⟩ :=
    (hκ.isComparison (fun _ _ _ => contDiff_const) h0).exists_isThetaIdentification k
  have := (LaszloCone.hasConeCharts (d := 0) Q.two_le_genus Q.rank_pos).preconnectedSpace
    Q.two_le_genus Q.rank_pos
  have := finiteDimensional_vacua Q.two_le_genus hN k hh
  have := e.symm.finiteDimensional
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  refine ⟨e, he, fun e' => ⟨fun he' => ?_, ?_⟩⟩
  · obtain ⟨a, ha, hae⟩ := exists_smul_eq_of_isThetaIdentification he he' fun ρ =>
      (exists_glues Q.two_le_genus hh ρ.1).imp fun w hw => by rwa [holonomy_of_eq_value]
    exact ⟨Units.mk0 a ha, LinearEquiv.ext hae⟩
  · rintro ⟨a, rfl⟩ ρ w hw p hp s
    refine (he ρ w hw p hp s).trans ?_
    change _ ↔ vacuaForm hN k _ ((a : ℂ) • e s) _ = 0
    simp

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) (k : ℕ+)

include hh in
/-- **The dimension of the vacua** of rank two in genus two: Verlinde's number. -/
theorem finrank_vacua : finrank ℂ (vacua le_rfl k (mirrorMarking h)) = ((k : ℕ) + 3).choose 3 := by
  obtain ⟨Q⟩ := nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨e, -⟩ := exists_forall_iff Q le_rfl k hh
  exact e.finrank_eq.symm.trans (finrank_verlindeFibre Q k hh)

/-- In rank and genus two some isomorphism of theta functions with vacua is no identification. -/
theorem exists_not_isThetaIdentification (Q : QuantumModuli 2 2 0) :
    ∃ e, ¬ Q.IsThetaIdentification le_rfl k h hh e := by
  obtain ⟨e, -, he⟩ := exists_forall_iff Q le_rfl k hh
  obtain ⟨T, -, hT⟩ := exists_linearEquiv_ne_smul (two_le_finrank_verlindeFibre Q k hh) 0
  refine ⟨T.trans e, fun h0 => ?_⟩
  obtain ⟨a, ha⟩ := (he _).1 h0
  obtain ⟨s, hs⟩ := hT a
  exact hs (e.injective ((LinearEquiv.congr_fun ha s).trans (map_smul e (a : ℂ) s).symm))

end FurtherNotions.ThetaIdentification

end
