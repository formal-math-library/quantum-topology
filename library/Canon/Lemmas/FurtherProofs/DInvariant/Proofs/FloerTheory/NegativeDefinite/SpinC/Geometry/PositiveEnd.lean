import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.Positive
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.EndClass

/-!
# Positivity from the frame of an end

If the starting points of a reading are a framed end, read in coordinates of its frame, and the
field has negative height there, the field and the pushed axes are positive bases.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.OrbitReading.isPositive_of_isEndFrame`:
  the criterion. -/

open Module Set Function FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open FloerAnalysis.LoopSurgery

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
  {e : ∀ y : Y, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
  {A : ∀ y : Y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)} {Y' : Type} [TopologicalSpace Y']
  {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}

/-- The coordinates in the basis of the tube vectors. -/
theorem tubeBasis_repr (v : TubeVector) (i : Fin 4) :
    tubeBasis.repr v i = ![v.1 0, v.1 1, v.1 2, v.2] i := by
  obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := 3) (n := 1)).surjective i
  rw [tubeBasis, Basis.repr_reindex_apply, Equiv.symm_apply_apply]
  rcases k with k | k
  · fin_cases k <;> simp <;> rfl
  · fin_cases k
    simp
    rfl

/-- **A reading is positive if its field has negative height at a framed end of starting
points.** -/
theorem OrbitReading.isPositive_of_isEndFrame (R : OrbitReading X Y' T)
    (hA : IsEndFrame oX oY j e A) (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ)
    (hκ : ∀ k, κ (EuclideanSpace.basisFun (Fin 3) ℝ k) = coordBasis k)
    (hTc : ContinuousOn (fun x => (⟨x, T x⟩ : TangentBundle (𝓡∂ 4) X)) R.domain)
    (hT0 : ∀ x ∈ R.domain, T x ≠ 0)
    (hfeet : ∀ x ∈ R.domain, R.time x = 0 → ∃ y, j y = x)
    (hread : ∀ y u, R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (κ.symm u))) = u)
    (hT : ∀ y, ((A y).inverse (T (j y))).2 < 0) : R.IsPositive oX := by
  refine R.isPositive_of_feet hTc hT0 fun x hx h0 b hb0 hbk => ?_
  obtain ⟨y, rfl⟩ := hfeet x hx h0
  set B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j y)) :=
    tubeBasis.map (LinearEquiv.ofBijective (A y).toLinearMap (hA.reading.bijective y))
  have hB : ∀ i, B i = A y (tubeBasis i) := fun i => Basis.map_apply _ _ i
  have hrepr : ∀ v i, B.repr (A y v) i = ![v.1 0, v.1 1, v.1 2, v.2] i := fun v i => by
    rw [← tubeBasis_repr v i]
    show tubeBasis.repr ((LinearEquiv.ofBijective (A y).toLinearMap
      (hA.reading.bijective y)).symm (A y v)) i = _
    exact congrArg (fun w => tubeBasis.repr w i)
      ((LinearEquiv.ofBijective (A y).toLinearMap (hA.reading.bijective y)).symm_apply_apply v)
  rw [← hA.reading.positive y B hB]
  set v₀ := (A y).inverse (T (j y))
  have hT' : T (j y) = A y v₀ := (hA.reading.apply_inverse y _).symm
  have hk : ∀ k : Fin 3, ∃ c : ℝ, b k.succ =
      A y (EuclideanSpace.basisFun (Fin 3) ℝ k + c • v₀.1, c * v₀.2) := fun k => by
    set w : TangentSpace (𝓡∂ 4) (j y) :=
      mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (EuclideanSpace.basisFun (Fin 3) ℝ k))
    have hw : R.read (j y) w = coordBasis k := by
      rw [← hκ k]
      refine Eq.trans ?_ (hread y _)
      rw [ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨c, hc⟩ := R.exists_eq_add (j y) hx w
    rw [hw, ← hbk] at hc
    refine ⟨-c, ?_⟩
    rw [eq_sub_of_add_eq hc.symm, hT', show w = A y (EuclideanSpace.basisFun (Fin 3) ℝ k, 0) from
      (hA.tangent y _).symm, ← map_smul, ← map_sub]
    refine congrArg (A y) (Prod.ext ?_ ?_) <;> simp [sub_eq_add_neg]
  obtain ⟨c₀, h₀⟩ := hk 0
  obtain ⟨c₁, h₁⟩ := hk 1
  obtain ⟨c₂, h₂⟩ := hk 2
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  refine lt_of_lt_of_eq (neg_pos.2 (hT y)) ?_
  have hdet : B.det b = -v₀.2 := by
    have e0 : b 0 = A y v₀ := hb0.trans hT'
    have e1 : b 1 = _ := h₀
    have e2 : b 2 = _ := h₁
    have e3 : b 3 = _ := h₂
    rw [Basis.det_apply, Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_four, Basis.toMatrix_apply, hrepr, e0, e1, e2, e3, Matrix.det_fin_three,
      Fin.succAbove]
    ring
  rw [← hdet]
  refine congrArg B.det (funext fun i => ?_)
  simp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
