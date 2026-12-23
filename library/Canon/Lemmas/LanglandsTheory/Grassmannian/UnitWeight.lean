import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.Grassmannian.OrbitClosures
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder

/-!
# The unit has weight zero

No dominant cocharacter is strictly below zero, so the closure of the orbit of zero is the orbit.
A delta crystal at the unit is supported there and does not vanish there, so it is the simple
crystal of weight zero exactly when it is half-twisted and simple perverse.

## Main results

* `LanglandsTheory.Grassmannian.eq_zero_of_dominanceLE_zero`
* `LanglandsTheory.Grassmannian.orbitClosurePoints_zero`
* `LanglandsTheory.Grassmannian.isSupportedIn_of_isDeltaAtUnit`
* `LanglandsTheory.Grassmannian.isSimpleOfWeightAt_zero_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement
  LanglandsStatement.GrassmannianValueFixtures
open scoped Simplicial

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

omit [Algebra.FiniteType k H] in
/-- **No dominant cocharacter is strictly below zero.** -/
theorem eq_zero_of_dominanceLE_zero (hH : IsReductive k H) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    (h : P.DominanceLE μ 0) : μ = 0 := by
  obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hH h
  have hpos : 0 ≤ μ P.twoRho :=
    finsum_mem_induction (fun α => 0 ≤ μ α) (map_zero μ).ge
      (fun a b ha hb => by rw [map_add]; exact add_nonneg ha hb) fun α hα => hμ α hα
  rw [zero_sub, AddMonoidHom.neg_apply] at hn
  simpa using hn' (by omega)

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [Algebra.FiniteType k H] in
/-- **The closure of the orbit of zero is the orbit.** -/
theorem orbitClosurePoints_zero (hH : IsReductive k H) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    orbitClosurePoints P x 0 = orbitPoints P x 0 := by
  have h : P.DominanceLE 0 0 := by
    change (0 : Λ →+ ℤ) - 0 ∈ AddSubmonoid.closure P.positiveCoroots
    rw [sub_self]
    exact zero_mem _
  have hd : ∀ μ : Λ →+ ℤ, ∀ A ∈ orbitPoints P x μ, P.IsDominant μ := fun μ A hA => hA.2.1
  exact Set.ext fun A => ⟨fun ⟨_, μ, hμ, hA⟩ =>
    eq_zero_of_dominanceLE_zero P hH (hd μ A hA) hμ ▸ hA, fun hA => ⟨hd 0 A hA, 0, h, hA⟩⟩

variable {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- **The support of a delta crystal at the unit** is the Schubert variety of zero. -/
theorem isSupportedIn_of_isDeltaAtUnit (hH : IsReductive k H) (h : IsDeltaAtUnit P M hM x) :
    IsSupportedIn _ (fibreRestriction M hM x) (pointsOver x (orbitClosurePoints P x 0)) ∧
      ¬ IsSupportedIn _ (fibreRestriction M hM x)
        (pointsOver x (orbitClosurePoints P x 0 \ orbitPoints P x 0)) := by
  obtain ⟨b, hb, hd⟩ := h
  have hb' := mem_pointsOver_orbitPoints.1 hb
  refine ⟨fun d y hy hav => ?_, fun h0 => ?_⟩
  · refine hd.2.1 d y hy fun c ⟨j⟩ hk => hav c ?_ hk
    rw [orbitClosurePoints_zero P hH, mem_pointsOver_orbitPoints]
    exact ⟨hb'.1, hasPosition_of_hom P 0 j.hom.hom.hom hk hb'.2⟩
  · obtain ⟨y, hy, he⟩ := exists_point_over _ b (nonempty_iso_of_mem_pointsOver hb)
    have hcard : (DerivedGeometry.tupleOf
        (Prestack.sectionValue _ (fibreRestriction M hM x) y)).index.card = 1 := by
      obtain ⟨N, hN⟩ := Prestack.exists_valueTuple_eq (fibreRestriction M hM x) hy
      rw [Prestack.sectionValue_eq_underlyingEvaluation]
      exact congrArg (fun t : SemifreeTuple k => t.index.card) hN
    obtain ⟨g, hg, hg', -⟩ := (hd.2.2 y (isChart_ground _ hy) he).2 ⟨0, hcard.symm ▸ Nat.one_pos⟩
    refine hg' (h0 0 y (isChart_ground _ hy) (fun c hc _ => absurd hc ?_) 0 _ hg)
    rw [orbitClosurePoints_zero P hH, Set.sdiff_self]
    exact fun ⟨_, h⟩ => h

/-- **A delta crystal at the unit is of weight zero**: it is the simple crystal of the cocharacter
zero exactly when it is half-twisted and simple perverse. -/
theorem isSimpleOfWeightAt_zero_iff (hH : IsReductive k H) (h : IsDeltaAtUnit P M hM x) :
    IsSimpleOfWeightAt P M hM x 0 ↔
      IsHalfTwisted M ∧ IsSimplePerverse _ (fibreRestriction M hM x) :=
  have ⟨hc, hn⟩ := isSupportedIn_of_isDeltaAtUnit P hH h
  ⟨fun h => ⟨h.2.2.2.2, h.2.1⟩, fun ⟨hT, h⟩ => ⟨fun _ _ => le_rfl, h, hc, hn, hT⟩⟩

end LanglandsTheory.Grassmannian

end
