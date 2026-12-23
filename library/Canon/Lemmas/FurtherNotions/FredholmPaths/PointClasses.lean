import Canon.KTheory.RepresentableKO
import Canon.Lemmas.KTheory.FredholmIndex
import Canon.Lemmas.FurtherNotions.FredholmPaths.Index

/-!
# Real K-theory of a point

The index identifies the classes of `KO⁰` over a point with the integers.

## Main results

* `FurtherNotions.exists_koClasses_equiv_int`: `KO⁰` of a point is `ℤ`.
-/

open Topology Set Module KTheory unitInterval
open ContinuousLinearMap (IsFredholm)

noncomputable section

universe u

namespace FurtherNotions

/-- The Hilbert space `ℓ²` is infinite-dimensional. -/
theorem not_finiteDimensional_realHilbert : ¬ FiniteDimensional ℝ RealHilbert := fun h => by
  have := (HilbertBasis.ofRepr (.refl ℝ RealHilbert)).orthonormal.linearIndependent
  exact (this.finite).false

/-- Every integer is the index of a Fredholm operator of `ℓ²`. -/
theorem exists_isFredholm_index (n : ℤ) :
    ∃ u : RealHilbert →L[ℝ] RealHilbert, IsFredholm u ∧ u.toLinearMap.index = n := by
  have h (k : ℕ) : ∃ u : RealHilbert →L[ℝ] RealHilbert, IsFredholm u ∧ u.toLinearMap.index = k := by
    induction k with
    | zero => exact ⟨1, FloerAnalysis.isFredholm_equiv (.refl ℝ _), LinearMap.index_id⟩
    | succ k ih =>
      obtain ⟨u, hu, hk⟩ := ih
      obtain ⟨v, hv⟩ := hu.exists_isQuasiInverse
      obtain ⟨w, hw⟩ := isFredholm_leftShift.exists_isQuasiInverse
      have := hu.finite_ker
      have := isFredholm_leftShift.finite_ker
      have : FiniteDimensional ℝ (RealHilbert ⧸ u.range) := hu.finite_coker
      have : FiniteDimensional ℝ (RealHilbert ⧸ leftShift.range) :=
        isFredholm_leftShift.finite_coker
      refine ⟨leftShift ∘L u, .of_isQuasiInverse (v := v ∘L w) (hv.comp hw), ?_⟩
      refine (LinearMap.index_comp _).trans ?_
      rw [hk, show leftShift.toLinearMap.index = 1 from index_leftShift]
      push_cast
      ring
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h k
  · obtain ⟨u, hu, hk⟩ := h k
    obtain ⟨v, hv⟩ := hu.exists_isQuasiInverse
    exact ⟨v, .of_isQuasiInverse hv.symm, by rw [index_quasiInverse hv, hk]⟩

/-- **`KO⁰` of a point is `ℤ`, by the index.** -/
theorem exists_koClasses_equiv_int : ∃ e : KOClasses 0 PUnit.{u + 1} ≃ ℤ,
    ∀ (F : FredholmFamily (koShift 0) PUnit.{u + 1}) z,
      e (Quot.mk _ F) = (F.toMap z).toLinearMap.index := by
  have hs : Subsingleton (EuclideanSpace ℝ (Fin (koShift 0))) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  let c : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift 0))) 1 := ⟨0, by simp⟩
  have hn (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift 0))) 1) :
      ‖(z : EuclideanSpace ℝ (Fin (koShift 0)))‖ ≠ 1 := by
    rw [Subsingleton.elim (z : EuclideanSpace ℝ (Fin (koShift 0))) 0]
    simp
  have hc (z : PUnit.{u + 1} × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift 0))) 1) :
      z = (PUnit.unit, c) := Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _))
  let i : KOClasses 0 PUnit.{u + 1} → ℤ :=
    Quot.lift (fun F => (F.toMap (PUnit.unit, c)).toLinearMap.index) fun _ _ ⟨F, h₀, h₁⟩ => by
      subst h₀ h₁
      exact (FloerAnalysis.isFredholm_index_eq_of_preconnected
        (u := fun t : I => F.toMap ((PUnit.unit, t), c)) (by fun_prop)
        (fun t => ⟨(F.isFredholm _).finite_ker, (F.isFredholm _).isClosed_range⟩)
        (F.isFredholm _) 0).2
  refine ⟨.ofBijective i ⟨?_, fun n => ?_⟩, fun F z => ?_⟩
  · rintro ⟨F₀⟩ ⟨F₁⟩ h
    obtain ⟨γ, hγ⟩ := (joinedIn_isFredholm_iff .id not_finiteDimensional_realHilbert
      (F₀.isFredholm _) (F₁.isFredholm _)).2 h
    refine Quot.sound ⟨⟨⟨fun z => γ z.1.2, by fun_prop⟩, fun z => hγ _, fun z hz => (hn _ hz).elim⟩,
      FredholmFamily.ext (ContinuousMap.ext fun z => ?_),
      FredholmFamily.ext (ContinuousMap.ext fun z => ?_)⟩
    · exact γ.source.trans (congrArg F₀.toMap (hc z).symm)
    · exact γ.target.trans (congrArg F₁.toMap (hc z).symm)
  · obtain ⟨u, hu, hn'⟩ := exists_isFredholm_index n
    exact ⟨Quot.mk _ ⟨.const _ u, fun _ => hu, fun z hz => (hn _ hz).elim⟩, hn'⟩
  · rw [hc z]
    rfl

end FurtherNotions
