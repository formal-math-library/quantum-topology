import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.UnitHomologyAt
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.LanglandsTheory.Grassmannian.ShiftedPerverse
import Canon.Lemmas.LanglandsTheory.PerverseShift
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology

/-!
# Shifts of crystals and the perverse shift of the structure crystal

A shift of crystals moves the vanishing of homology of every value by its amount.  So the
structure crystal of affine `m`-space shifted by `j` is perverse coconnective exactly when
`j ≤ -m`, and the shift by `LanglandsStatement.perverseShift n` exists for `m = n + 1`.

## Main results

* `LanglandsTheory.valueVanishes_iff_of_isShift`
* `LanglandsTheory.mem_perverseCoconnective_shift_structureSheaf_iff`
* `LanglandsTheory.exists_perverseShift_structureSheaf`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory

section Shift

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- A value vanishes exactly when the evaluation at the point has no homology in that degree. -/
theorem valueVanishes_iff_evaluation (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X F y n ↔
      ∀ a, ((tupleOf ((Prestack.underlyingEvaluation X.deRham y).app _ F).1.1).obj
        a).toDGModule.HomologyVanishes n := by
  unfold ValueVanishes
  rw [Prestack.sectionValue_eq_underlyingEvaluation]

/-- Equivalent crystals vanish in the same degrees at every point. -/
theorem valueVanishes_iff_of_iso {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj F ≅ hoObj G) (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X F y n ↔ ValueVanishes X G y n := by
  let e' := (SSet.hoFunctor.map (Prestack.underlyingEvaluation X.deRham y)).toFunctor.mapIso e
  rw [valueVanishes_iff_evaluation, valueVanishes_iff_evaluation]
  exact ⟨forall_homologyVanishes_of_iso e', forall_homologyVanishes_of_iso e'.symm⟩

/-- A suspension of crystals raises the degrees of vanishing by one. -/
theorem valueVanishes_iff_of_isSuspension {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsSuspension _ F G) (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (n : ℤ) :
    ValueVanishes X G y n ↔ ValueVanishes X F y (n - 1) := by
  have hC := Prestack.isStableCategory_qcoh X.deRham
  have := hC.quasicategory
  have hG := Prestack.preservesSmallColimits_underlyingEvaluation X.deRham y
  have hM := isStableCategory_underlying_modProj
    (v := (Prestack.dgPoints.algebra X.deRham).app _ y)
  have := hM.quasicategory
  have hs := InfinityCat.isSuspension_map
    (fun d v hv => (InfinityCat.preservesSmallColimits_iff _).1 hG (Λ[2, 0] : SSet.{u + 1})
      (fun n => inferInstance) d v hv)
    (fun v hv => isZeroVertex_app_of_preservesSmallColimits hG hM.exists_zero hv) h
  rw [valueVanishes_iff_evaluation, valueVanishes_iff_evaluation]
  revert hs
  generalize (Prestack.underlyingEvaluation X.deRham y).app _ F = a
  generalize (Prestack.underlyingEvaluation X.deRham y).app _ G = b
  revert a b
  obtain ⟨R, hR⟩ : ∃ R, (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  rw [hR]
  intro a b hs
  exact (forall_tupleOf_iff b n).trans
    ((homologyVanishes_iff_of_isSuspension hs n).trans (forall_tupleOf_iff a (n - 1)).symm)

/-- An iterated suspension raises the degrees of vanishing by its length. -/
theorem valueVanishes_iff_of_isIteratedSuspension (m : ℕ)
    {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsIteratedSuspension _ m F G)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X G y n ↔ ValueVanishes X F y (n - m) := by
  induction m generalizing F with
  | zero =>
    obtain ⟨e⟩ := h
    rw [Nat.cast_zero, sub_zero]
    exact (valueVanishes_iff_of_iso X e y n).symm
  | succ m ih =>
    obtain ⟨H, hH, hHG⟩ := h
    rw [ih hHG, valueVanishes_iff_of_isSuspension X hH, Nat.cast_succ, sub_sub]

/-- A shift by `j` raises the degrees of vanishing by `j`. -/
theorem valueVanishes_iff_of_isShift (j : ℤ)
    {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsShift _ j F G)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X G y n ↔ ValueVanishes X F y (n - j) := by
  match j, h with
  | .ofNat m, h => exact valueVanishes_iff_of_isIteratedSuspension X m h y n
  | .negSucc m, h =>
    rw [valueVanishes_iff_of_isIteratedSuspension X (m + 1) h y (n - Int.negSucc m),
      show n - Int.negSucc m - ((m + 1 : ℕ) : ℤ) = n by omega]

/-- At a smooth chart the structure crystal shifted by `j` has homology in degree `j` and in no
other. -/
theorem valueVanishes_shift_structureSheaf_iff [IsAlgClosed k] {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y)
    {j : ℤ} {N : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsShift _ j (Prestack.structureSheaf X.deRham) N) (n : ℤ) :
    ValueVanishes X N y n ↔ n ≠ j := by
  have := hy.1.isDomain
  rw [valueVanishes_iff_of_isShift X j h y n]
  unfold ValueVanishes
  rw [Prestack.tupleOf_sectionValue_structureSheaf]
  refine ⟨fun hv hn => ?_, fun hn a => ?_⟩
  · subst hn
    rw [sub_self] at hv
    exact not_unit_homologyVanishes _ (hv (0 : Fin 1))
  · have := hy.1.discrete (n - j) (sub_ne_zero.2 hn)
    exact unit_homologyVanishes _

end Shift

section AffineSpace

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- **The perverse shifts of the structure crystal.**  The structure crystal of affine `m`-space
shifted by `j` is perverse coconnective exactly when `j` is at most `-m`. -/
theorem mem_perverseCoconnective_shift_structureSheaf_iff {m : ℕ} {j : ℤ}
    {N : (Prestack.QCoh (affineSpacePrestack k m).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsShift _ j (Prestack.structureSheaf (affineSpacePrestack k m).deRham) N) :
    N ∈ perverseCoconnective (affineSpacePrestack k m) ↔ j ≤ -(m : ℤ) :=
  mem_perverseCoconnective_iff_of_degree fun _ _ hy =>
    valueVanishes_shift_structureSheaf_iff _ hy h

/-- The shift by `perverseShift n` of the structure crystal of affine space of dimension `n + 1`
exists and is coconnective; the shifts by one more and by the opposite amount are not. -/
theorem exists_perverseShift_structureSheaf (n : ℕ) :
    let O := Prestack.structureSheaf (affineSpacePrestack k (n + 1)).deRham
    let P := perverseCoconnective (affineSpacePrestack k (n + 1))
    (∃ N, IsShift _ (perverseShift n) O N ∧ N ∈ P) ∧
      (∀ N, IsShift _ (perverseShift n + 1) O N → N ∉ P) ∧
      ∀ N, IsShift _ (-perverseShift n) O N → N ∉ P := by
  intro O P
  have hC := Prestack.isStableCategory_qcoh (affineSpacePrestack k (n + 1)).deRham
  have := hC.quasicategory
  let := suspensionHasShift hC
  have hN := (isShift_iff (suspensionShiftIso hC) hC (perverseShift n) O
    ((hoObj O)⟦perverseShift n⟧).as.as).2 ⟨Iso.refl _⟩
  refine ⟨⟨_, hN, (mem_perverseCoconnective_shift_structureSheaf_iff hN).2 ?_⟩,
    fun N h hP => ?_, fun N h hP => ?_⟩
  · simp [perverseShift]
  · have := (mem_perverseCoconnective_shift_structureSheaf_iff h).1 hP
    simp [perverseShift] at this
  · have := (mem_perverseCoconnective_shift_structureSheaf_iff h).1 hP
    simp [perverseShift] at this
    omega

end AffineSpace

end LanglandsTheory

end
