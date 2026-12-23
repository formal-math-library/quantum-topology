/-
Lemmas only: maximal abelian coverings of link exteriors and closed braid words for link
exteriors.
-/
import Canon.Lemmas.Covering.MaximalAbelianLift
import Canon.Lemmas.Kirby.BraidExterior.Closure
import Canon.Lemmas.Kirby.BraidExterior.MeridianClass

/-!
# Coverings of link exteriors

The exterior of a link of the three-sphere has a maximal abelian covering, on which a class given
by its values on the meridians is the translation along the lifts of the meridians.  Every link
exterior is the exterior of the closed braid of a word which is not empty.

## Main results

* `Knot.Tube.exists_isMaximalAbelianCovering_exterior`: the covering.
* `IsMaximalAbelianCovering.eq_class_of_lift`: the translation of a lift of a closed curve.
* `Braid.exists_isClosedBraidFrom_sameExterior`: the word.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology Topology SingularHomology Metric

namespace IsMaximalAbelianCovering

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction (integralH1 X) E]
  {p : C(E, X)}

/-- A lift of a closed curve ends at the translate of its start by the class of the curve. -/
theorem eq_class_of_lift (hp : IsMaximalAbelianCovering p) (γ : C(Circle, X)) {Λ : C(ℝ, E)}
    (hΛ : ∀ x, p (Λ x) = γ (Circle.exp (2 * Real.pi * x))) {c : integralH1 X}
    (hc : Λ 1 = c +ᵥ Λ 0) : c = integralH1.map γ integralH1.circleGenerator := by
  obtain ⟨Λ₀, h₀, h₁⟩ := hp.exists_lift_circle γ
  have hq := hp.1.toMultiplicative
  obtain ⟨k, hk⟩ := RelCWComplex.exists_smul_eq_of_comp_eq hq Λ₀ Λ fun x =>
    (h₀ x).trans (hΛ x).symm
  have h : Multiplicative.ofAdd c • k • Λ₀ 0 =
      Multiplicative.ofAdd (integralH1.map γ integralH1.circleGenerator) • k • Λ₀ 0 := by
    rw [smul_smul _ k, smul_smul _ k, mul_comm (Multiplicative.ofAdd
      (integralH1.map γ integralH1.circleGenerator)) k, ← smul_smul k]
    refine Eq.trans ?_ (congrArg (k • ·) h₁)
    rw [← smul_smul, hk 0, hk 1]
    exact hc.symm
  exact Multiplicative.ofAdd.injective (hq.isCancelSMul.right_cancel' _ _ _ h)

end IsMaximalAbelianCovering

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The exterior of a link of the three-sphere has a maximal abelian covering.** -/
theorem exists_isMaximalAbelianCovering_exterior (T : Tube L) :
    LocallyPathConnectedSpace ↥T.exterior ∧
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction (integralH1 ↥T.exterior) E)
      (p : C(E, ↥T.exterior)), IsMaximalAbelianCovering p := by
  have : PathConnectedSpace ↥L.complement := L.pathConnectedSpace_complement_sphere
  have hL : LocallyPathConnectedSpace ↥L.complement := by
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥T.exterior := by
    have hq : IsQuotientMap T.exteriorRetraction :=
      IsQuotientMap.of_inverse T.exteriorInclusion.continuous T.exteriorRetraction.continuous
        fun y => T.exteriorRetraction_exteriorInclusion y
    exact hq.locallyPathConnectedSpace
  have : PathConnectedSpace ↥T.exterior := Function.Surjective.pathConnectedSpace
    (fun y => ⟨T.exteriorInclusion y, T.exteriorRetraction_exteriorInclusion y⟩)
    T.exteriorRetraction.continuous
  exact ⟨inferInstance, SemilocallySimplyConnected.exists_isMaximalAbelianCovering
    ((ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3))
      ↥L.complement).of_retraction T.exteriorInclusion T.exteriorRetraction
        T.exteriorRetraction_exteriorInclusion)⟩

end Knot.Tube

namespace Braid

/-- **Every link exterior is that of the closed braid of a word which is not empty**, with the
meridians corresponding. -/
theorem exists_isClosedBraidFrom_sameExterior {m : ℕ} [NeZero m]
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (s : ℕ) (w : List (Fin (s + 1 - 1) × Bool)) (f : Fin m → Fin (s + 1))
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T' : Knot.Tube K.toSphere),
      w ≠ [] ∧ IsClosedBraidFrom w f K ∧
        T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.SameExterior T' := by
  obtain ⟨s, w₀, K₀, hK₀, he⟩ := exists_isClosure_toSphere_equivalent L
  obtain ⟨w, K₁, -, ⟨f, hf⟩, hiso⟩ := hK₀
  have hs : 0 < s := (Nat.zero_le _).trans_lt (f 0).isLt
  obtain ⟨K, hK, hiso'⟩ :=
    hf.exists_isotopic_stabilised ⟨s - 1, by omega⟩ (by simp; omega) true
  obtain ⟨T', hT', -⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K.toSphere fun _ => 0
  refine ⟨s, _, _, K, T', by simp, hK, hT',
    Knot.Tube.sameExterior_of_equivalent T T' hT hT' (he.symm.trans ?_)⟩
  exact Knot.Link.equivalent_toSphere_iff.2 ((hiso.symm.trans hiso').equivalent)

end Braid
