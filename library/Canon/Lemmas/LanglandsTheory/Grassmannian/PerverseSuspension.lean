import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.LanglandsTheory.Grassmannian.ShiftedPerverse
import Canon.Lemmas.LanglandsTheory.Spherical.Values
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# Perversity on the Grassmannian and suspension

A perverse crystal that is a loop of a coconnective one is zero.  So a crystal on the Grassmannian
of one point that is coconnective, and perverse after the shift, has vanishing values.  The delta
crystal at the unit has others.

## Main results

* `LanglandsTheory.Grassmannian.isZeroVertex_of_isPerverse_of_isSuspension`
* `LanglandsTheory.Grassmannian.valueVanishes_of_isShiftedPerverse_of_coconnective`
* `LanglandsTheory.Grassmannian.notMem_perverseCoconnective_of_isDeltaAtUnit`: the delta crystal at
  the unit needs the shift.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry LanglandsStatement
  LanglandsStatement.GrassmannianValueFixtures ClassicalLanglands

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The vanishing of values passes to retracts. -/
theorem valueVanishes_of_retract {Y : ClassicalPrestack k}
    {F G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (SSet.hoObj F) (SSet.hoObj G))
    {y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ} (h : ValueVanishes Y G y n) :
    ValueVanishes Y F y n := by
  unfold ValueVanishes at h ⊢
  rw [Prestack.sectionValue_eq_underlyingEvaluation] at h ⊢
  exact forall_tupleOf_of_retract
    (r.map (SSet.hoFunctor.map (Prestack.underlyingEvaluation Y.deRham y)).toFunctor)
    (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg) h

/-- A crystal on the Grassmannian that is a zero object has vanishing values. -/
theorem valueVanishes_of_isZero {n : ℕ}
    {F : (Prestack.QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsZero (SSet.hoObj F))
    (y : (Prestack.dgPoints (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌) (i : ℤ) :
    ValueVanishes _ F y i := by
  let G := grassmannianRestriction (n := n) (sectionObject H X (zeroModules k) _) rfl
  have hG : IsConstant (zeroModules k) G := by
    refine (Equiv.symm_apply_apply _ _).trans ?_
    change grassmannianParts k H X n ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫
      (zeroModules k).map = _
    rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd_assoc]
  exact valueVanishes_of_retract ⟨hF.to_ (SSet.hoObj G), hF.from_ _, hF.eq_of_src _ _⟩
    (hG.valueVanishes y i)

/-- A perverse crystal that is a loop of a coconnective one is zero. -/
theorem isZeroVertex_of_isPerverse_of_isSuspension [IsAlgClosed k] {Y : ClassicalPrestack k}
    {N c : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (hp : IsPerverse Y N)
    (hs : InfinityCat.IsSuspension _ N c) (hc : c ∈ perverseCoconnective Y) :
    SSet.IsZeroVertex (Prestack.QCoh Y.deRham : SSet.{u + 1}) N := by
  have := Prestack.quasicategory_qcoh Y.deRham
  have hend : Subsingleton (SSet.hoObj N ⟶ SSet.hoObj N) := hp.1 c hc N hs
  obtain ⟨F, hF, h₀₀, h₁₁⟩ := id hs
  obtain ⟨⟨hz₀₁, -⟩, -⟩ := (SSet.vertex_mem_fullSubcomplex_iff_pred _ F).1 hF
  have hzero := isZero_hoObj hz₀₁
  exact isZeroVertex_of_iso (y := N)
    ⟨hzero.to_ _, hzero.from_ _, hzero.eq_of_src _ _, Subsingleton.elim _ _⟩ hz₀₁

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **Coconnective without a shift and perverse after it is zero**: such a crystal on the
Grassmannian of one point has vanishing values. -/
theorem valueVanishes_of_isShiftedPerverse_of_coconnective (hp : IsShiftedPerverse (n := 0) M hM)
    (hc : grassmannianRestriction M hM ∈ perverseCoconnective (grassmannianGerbe k H X 0))
    (y : (Prestack.dgPoints (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes _ (grassmannianRestriction M hM) y n := by
  have := Prestack.quasicategory_qcoh (grassmannianGerbe k H X 0).deRham
  obtain ⟨N, ⟨c, hs, ⟨e⟩⟩, hN⟩ := hp
  have hNz := isZeroVertex_of_isPerverse_of_isSuspension hN hs fun d z hz m hm =>
    valueVanishes_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ (hc d z hz m hm)
  exact valueVanishes_of_isZero
    (isZero_hoObj (isZeroVertex_of_iso e (isZeroVertex_of_isSuspension hNz hs))) y n

/-- A perverse sheaf that is the delta crystal at the unit over a rational point of the curve is not
coconnective before the shift. -/
theorem notMem_perverseCoconnective_of_isDeltaAtUnit {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (hp : IsShiftedPerverse (n := 0) M hM)
    (hd : IsDeltaAtUnit P M hM x) :
    grassmannianRestriction M hM ∉ perverseCoconnective (grassmannianGerbe k H X 0) := by
  intro hc
  obtain ⟨b, hb, -, -, hl⟩ := hd
  obtain ⟨y, hy, he⟩ := exists_point_over _ b (nonempty_iso_of_mem_pointsOver hb)
  have hv := (valueVanishes_fibreRestriction_iff M hM x y 0).2
    (valueVanishes_of_isShiftedPerverse_of_coconnective hp hc _ 0)
  have hcard : (DerivedGeometry.tupleOf
      (Prestack.sectionValue _ (fibreRestriction M hM x) y)).index.card = 1 := by
    obtain ⟨N, hN⟩ := Prestack.exists_valueTuple_eq (fibreRestriction M hM x) hy
    rw [Prestack.sectionValue_eq_underlyingEvaluation]
    exact congrArg (fun t : SemifreeTuple k => t.index.card) hN
  obtain ⟨z, hz, hz', -⟩ := (hl y (isChart_ground _ hy) he).2 ⟨0, hcard.symm ▸ Nat.one_pos⟩
  exact hz' (hv _ hz)

end LanglandsTheory.Grassmannian

end
