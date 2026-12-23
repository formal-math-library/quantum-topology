/-
Frames of a flat bundle with central holonomy around a point.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.FunctionField
import Canon.Lemmas.JonesRep.SpecialUnitary
import Canon.Lemmas.FurtherProofs.TwistedModuli.LineFrames
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedBundles
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Covered

/-!
# Frames of a flat bundle with central holonomy around a point

Over the function field of a curve there are no central simple algebras but algebras of matrices.
So a flat bundle with central holonomy around a point of a closed surface has a line in it, and
frames up to scalars off finitely many points.

## Main results

* `TwistedModuli.exists_isScalarFrame`: there are frames at finitely many given points.
-/

noncomputable section

open Filter Topology UpperHalfPlane Matrix CategoryTheory AlgebraicGeometry FlatConnection
open UnitaryBundles CurveField CurveField.Complex LaszloLoops QuantumRep.SUn StackVerlinde.Bridge
open FurtherProofs.LaszloSection FurtherTheory.Faithful
open scoped MatrixGroups

namespace TwistedModuli

variable {g n : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {P : ℂ → Surface (RationalFunctions X)}

/-- The kernel of the extension acts by scalars. -/
theorem exists_toGroup_eq_smul_one (ρ₀ : centralHolonomyVariety g _ ζ)
    {γ : SurfaceGroupExtension g} (hγ : SurfaceGroupExtension.toSurfaceGroup g γ = 1) :
    ∃ t : ℂ, (PresentedGroup.toGroup ρ₀.2.1 γ).1 = t • 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((Marking.ker_toSurfaceGroup g).le hγ)
  have h1 : PresentedGroup.toGroup ρ₀.2.1 (SurfaceGroupExtension.centre g ^ k) ∈
      Subgroup.center (specialUnitaryGroup (Fin n) ℂ) := by
    rw [map_zpow]
    refine zpow_mem ?_ _
    rw [SurfaceGroupExtension.centre, PresentedGroup.toGroup.of, ρ₀.2.2]
    exact ζ.2
  exact JonesRep.eq_smul_one_of_commute_specialUnitary _ fun u hu =>
    congrArg Subtype.val (Subgroup.mem_center_iff.1 h1 ⟨u, hu⟩)

/-- **Frames up to scalars** of a flat bundle, with no poles or zeros at finitely many points. -/
theorem exists_isScalarFrame [NeZero n] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hP : IsUniformisation (mirrorMarking h) P) (ρ₀ : centralHolonomyVariety g _ ζ) {Z : Set ℍ}
    (hZ : Z.Finite) :
    ∃ (S : Set ℍ) (e : {z // z ∉ {z | ∃ γ, mirrorHom h γ • z ∈ S}} → GL (Fin n) ℂ), S.Finite ∧
      (∀ z ∈ Z, ∀ γ, mirrorHom h γ • z ∉ S) ∧ IsScalarFrame (mirrorHom h) ρ₀ e := by
  have hj := isProperCocompact_mirrorHom hg hh
  have hπ := Marking.toSurfaceGroup_surjective g
  have hρ := fun γ => exists_toGroup_eq_smul_one ρ₀ (γ := γ)
  replace hZ := hZ.insert I
  obtain ⟨y₀, hy₀⟩ := (CurveField.Complex.eventually_notMem
    (hZ.image fun z : ℍ => P z).toFinset (P I)).exists
  obtain ⟨C, hC⟩ := exists_twoChartCover_iff_ne y₀
  obtain ⟨U, hU⟩ := exists_isInduced hg hh hP C
  have hZU : ∀ z ∈ insert I Z, z ∉ U.D₀ := fun z hz hzU => by
    rw [hU.mem_iff₀, hC, not_not] at hzU
    exact hy₀ ((Set.Finite.mem_toFinset _).2 ⟨z, hz, hzU⟩)
  have := C.toTwoChartCurve.isCurveField (FractionRing C.toTwoChartCurve.A)
  obtain ⟨k, x, hx, hxρ, hx0, hx1⟩ := exists_section_rank_le_one hg hh U.isChart hπ hρ
  obtain ⟨y, hy⟩ := exists_isFlatLine hj U.isChart hx hxρ hx0 hx1
  obtain ⟨e, he, heZ⟩ := exists_isLineFrame hg hh U.isChart₀ hπ hρ hy hZ hZU
  obtain ⟨S, hS, hD⟩ := he.exists_finite hy hj hπ U.isChart₀ (hZU I (.inl rfl)) (heZ I (.inl rfl))
  have hd (z : ℍ) (hz : z ∉ {z | ∃ γ, mirrorHom h γ • z ∈ S}) : (e z).det ≠ 0 := fun h0 =>
    hz ((hD z).1 (.inr h0))
  refine ⟨S, fun z => .mkOfDetNeZero (e z) (hd z z.2), hS, fun z hz γ hγ =>
    ((hD z).2 ⟨γ, hγ⟩).elim (hZU z (.inr hz)) (heZ z (.inr hz)), fun a b c d => ?_,
    fun x z z' hz => ?_⟩
  · obtain ⟨k, hk⟩ := (he.mono fun z hz => (hD z).1 (.inl hz)).exists_hasPoles hy hj hπ hS
      (fun _ => Iff.rfl) hd a b c d
    refine ⟨k, (congrArg (HasPoles k) (funext fun z => ?_)).mp hk⟩
    rw [coe_units_inv]
    rfl
  · obtain ⟨r, hr⟩ := hy.apply_smul (.of (some x)) z
    have h1 := he.apply_smul _ _ _ hr
    refine ⟨r, ?_⟩
    simpa [SurfaceGroupExtension.toSurfaceGroup, hz] using h1

end TwistedModuli
