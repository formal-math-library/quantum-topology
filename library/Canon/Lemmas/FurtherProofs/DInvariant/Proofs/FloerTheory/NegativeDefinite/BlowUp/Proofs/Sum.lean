import Canon.Lemmas.Bordism.GluckCriterion.PlaneModel
import Canon.Lemmas.Kirby.ProjectivePlaneCycles
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.Trading.BlowUp.Sum

/-!
# Blowing up an interior point of a bordism

The blow-up of a bordism at the centre of a ball is its sum at that ball with the projective
plane in the opposite of the complex orientation, the second ball being the affine chart about
`[0 : 0 : 1]`.  It has the ends of the bordism, and two positive charts by `ℂ × ℂ` cover what
replaces the point; read in them the first summand is `(z, u z)` and `(s w, w)`.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp`: the blow-up.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.planeMap`, `chartMap`: the plane and
  the charts in it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_isBlowUp`: every ball can be
  blown up.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.chartMap_eq`: the charts
  off the plane.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.preserves_chartMap`: the
  charts are positive. -/

open scoped Manifold ContDiff Topology

open Set Function Filter BordismB FurtherProofs.DInvariant.BordismB Kirby Kirby.ProjectivePlane
  FurtherProofs.DInvariant.Kirby.ProjectivePlane

open FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp (C2 planeChart collapseAt collapseA
  collapseB affineCoord)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The projective plane with the opposite of its complex orientation. -/
@[reducible]
def reversedPlane : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3) :=
  projectivePlaneModel (-ProjectivePlane.orientation)

/-- Its identification with the plane. -/
@[reducible] def toPlane : reversedPlane.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane :=
  projectivePlaneModelDiffeo _

/-- The affine ball about `[0 : 0 : 1]`. -/
def planeBall : R4 → reversedPlane.carrier := toPlane.symm ∘ chartInv 2

/-- The centre of the ball is `[0 : 0 : 1]`. -/
theorem planeBall_zero : planeBall 0 = toPlane.symm origin := rfl

/-- Off `[0 : 0 : 1]` the plane misses the centre of the ball. -/
theorem toPlane_symm_ne {y : ProjectivePlane} (hy : y ≠ origin) :
    toPlane.symm y ≠ planeBall 0 :=
  fun h => hy (toPlane.symm.injective h)

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}

/-- `W'` is the blow-up of `W` at the centre of the ball `i`, with gluing maps `j₁` and `j₂`. -/
@[reducible] def IsBlowUp (W W' : BordismB A B) (i : R4 → W.carrier) (j₁ : W.carrier → W'.carrier)
    (j₂ : reversedPlane.carrier → W'.carrier) : Prop :=
  IsSumData stdOrientation reversedPlane W W' i planeBall j₁ j₂

/-- **Blow-ups exist.** -/
theorem exists_isBlowUp {i : R4 → W.carrier} (hi : W.IsBall i) :
    ∃ (W' : BordismB A B) (j₁ : W.carrier → W'.carrier) (j₂ : reversedPlane.carrier → W'.carrier),
      IsBlowUp W W' i j₁ j₂ := by
  refine exists_isSumData hi.1 hi.2.1
    (fun v => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv 2 v)
      (toPlane.symm.isLocalDiffeomorph _))
    (toPlane.symm.injective.comp (LeftInverse.injective (chartFun_chartInv 2))) hi.2.2 fun v => ?_
  refine Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_neg_neg_iff.2
      (preserves_projectivePlaneModelDiffeo _).diffeomorph_symm _) ?_
    (toPlane.symm.contMDiff.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt (by simp))
  rw [Manifold.Orientation.neg_neg]
  exact preservesAt_chartInv 2 v

/-- The plane less `[0 : 0 : 1]` in a blow-up. -/
def planeMap (j₂ : reversedPlane.carrier → W'.carrier) : ProjectivePlane → W'.carrier :=
  j₂ ∘ toPlane.symm

/-- The chart of index `k` about the exceptional sphere. -/
def chartMap (j₂ : reversedPlane.carrier → W'.carrier) (k : Fin 3) : C2 → W'.carrier :=
  planeMap j₂ ∘ planeChart k

/-- At `(0, 1)` the differential of a collapse is complex linear and one-to-one. -/
theorem exists_hasFDerivAt_collapseAt {k : Fin 3} (hk : k ≠ 2) :
    ∃ L : C2 ≃ₗ[ℂ] C2, HasFDerivAt (collapseAt k)
      (LinearMap.toContinuousLinearMap ((L : C2 →ₗ[ℂ] C2).restrictScalars ℝ)) (0, 1) := by
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp_all) with rfl | rfl
  · refine ⟨LinearEquiv.prodComm ℂ ℂ ℂ, ?_⟩
    have h : HasFDerivAt (collapseAt 0) (fderiv ℝ collapseB ((0, 1) : C2)) ((0, 1) : C2) :=
      (differentiableAt_snd.prodMk (differentiableAt_fst.mul differentiableAt_snd)).hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [HandleCalculus.Wall.BlowUp.fderiv_collapseB]
    simp [Prod.swap]
  · refine ⟨LinearEquiv.refl ℂ C2, ?_⟩
    have h : HasFDerivAt (collapseAt 1) (fderiv ℝ collapseA ((0, 1) : C2)) ((0, 1) : C2) :=
      ((differentiableAt_fst.mul differentiableAt_snd).prodMk differentiableAt_snd).hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [HandleCalculus.Wall.BlowUp.fderiv_collapseA]
    simp

variable {i : R4 → W.carrier} {j₁ : W.carrier → W'.carrier}
  {j₂ : reversedPlane.carrier → W'.carrier}

namespace IsBlowUp

/-- The plane is mapped by a local diffeomorphism off `[0 : 0 : 1]`. -/
theorem isLocalDiffeomorphAt_planeMap (h : IsBlowUp W W' i j₁ j₂) {y : ProjectivePlane}
    (hy : y ≠ origin) : IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ (planeMap j₂) y :=
  IsLocalDiffeomorphAt.comp _ _ (toPlane.symm.isLocalDiffeomorph y)
    (h.smooth₂ ⟨_, toPlane_symm_ne hy⟩)

/-- The plane is mapped one-to-one off `[0 : 0 : 1]`. -/
theorem injOn_planeMap (h : IsBlowUp W W' i j₁ j₂) : InjOn (planeMap j₂) {origin}ᶜ :=
  fun _ hy _ hy' e => toPlane.symm.injective
    (h.injOn₂ (toPlane_symm_ne hy) (toPlane_symm_ne hy') e)

/-- Every point comes from the bordism or from a chart. -/
theorem exists_eq (h : IsBlowUp W W' i j₁ j₂) (p : W'.carrier) :
    (∃ x, x ≠ i 0 ∧ j₁ x = p) ∨ ∃ (k : Fin 3) (q : C2), k ≠ 2 ∧ chartMap j₂ k q = p := by
  rcases h.cover.ge (mem_univ p) with ⟨x, hx, e⟩ | ⟨y, hy, e⟩
  · exact Or.inl ⟨x, hx, e⟩
  · have hy' : toPlane y ≠ chartInv 2 0 := fun e' => hy (by
      rw [mem_singleton_iff, planeBall_zero, origin, ← e', Diffeomorph.symm_apply_apply])
    obtain ⟨q, hq | hq⟩ := HandleCalculus.Wall.BlowUp.exists_planeChart hy'
    · exact Or.inr ⟨1, q, by decide, by simp [chartMap, planeMap, hq, e]⟩
    · exact Or.inr ⟨0, q, by decide, by simp [chartMap, planeMap, hq, e]⟩

/-- The charts are local diffeomorphisms. -/
theorem isLocalDiffeomorph_chartMap (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) :
    IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡∂ 4) ∞ (chartMap j₂ k) := fun q =>
  IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ (affineCoord.isLocalDiffeomorph q)
      (isLocalDiffeomorph_chartInv k _))
    (h.isLocalDiffeomorphAt_planeMap (HandleCalculus.Wall.BlowUp.planeChart_ne hk q))

/-- The charts are one-to-one. -/
theorem injective_chartMap (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) :
    Injective (chartMap j₂ k) := fun q q' e =>
  affineCoord.injective ((LeftInverse.injective (chartFun_chartInv k))
    (h.injOn_planeMap (HandleCalculus.Wall.BlowUp.planeChart_ne hk q)
      (HandleCalculus.Wall.BlowUp.planeChart_ne hk q') e))

/-- **The charts off the exceptional sphere** are the collapses. -/
theorem chartMap_eq (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) {q : C2}
    (hq : q.2 ≠ 0) : chartMap j₂ k q = j₁ (i (toR4 (collapseAt k q))) := by
  obtain ⟨h0, he⟩ := HandleCalculus.Wall.BlowUp.planeChart_eq_inversion hk hq
  simp only [chartMap, planeMap, comp_apply, he, h.glue _ h0, planeBall]

/-- **The charts are positive.** -/
theorem preserves_chartMap (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) :
    (Manifold.Orientation.euclidean 4).Preserves W'.orientation (chartMap j₂ k ∘ toR4.symm) := by
  intro v
  let x₀ : R4 := toR4 (0, 1)
  have hloc : ∀ v, IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ (chartMap j₂ k ∘ toR4.symm) v := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (toR4.symm.toDiffeomorph.isLocalDiffeomorph v)
      (h.isLocalDiffeomorph_chartMap hk _)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun v _ => hloc v) (mem_univ x₀) ?_ (mem_univ v)
  let f : R4 → R4 := fun v => toR4 (collapseAt k (toR4.symm v))
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_collapseAt hk
  let D : R4 →ₗ[ℝ] R4 := toR4.toLinearEquiv.conj ((L : C2 →ₗ[ℂ] C2).restrictScalars ℝ)
  have hf : HasFDerivAt f (LinearMap.toContinuousLinearMap D) x₀ := by
    have h1 : HasFDerivAt (collapseAt k)
        (LinearMap.toContinuousLinearMap ((L : C2 →ₗ[ℂ] C2).restrictScalars ℝ))
        (toR4.symm x₀) := by simpa [x₀] using hL
    refine (toR4.hasFDerivAt.comp x₀ (h1.comp x₀ toR4.symm.hasFDerivAt)).congr_fderiv ?_
    ext v
    rfl
  have hD : 0 < LinearMap.det D := by
    simp only [D, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 (LinearEquiv.isUnit_det' L).ne_zero
  have hfp : (Manifold.Orientation.euclidean 4).PreservesAt
      (Manifold.Orientation.euclidean 4) f x₀ := by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hf.fderiv]
    exact lt_of_lt_of_eq hD (Manifold.Orientation.basisFun_det_apply_single D).symm
  have hx₀ : (toR4.symm x₀).2 ≠ 0 := by simp [x₀]
  have hne : i (f x₀) ≠ i 0 := fun e =>
    (HandleCalculus.Wall.BlowUp.planeChart_eq_inversion hk hx₀).1 (h.left_inj e)
  have hdf : MDifferentiableAt (𝓡 4) (𝓡 4) f x₀ := hf.differentiableAt.mdifferentiableAt
  have hdi : MDifferentiableAt (𝓡 4) (𝓡∂ 4) i (f x₀) :=
    (h.left _).contMDiffAt.mdifferentiableAt (by simp)
  have hif : (Manifold.Orientation.euclidean 4).PreservesAt W.orientation (i ∘ f) x₀ :=
    Manifold.Orientation.PreservesAt.comp (h.preserves _) hfp hdi hdf
  have hjif : (Manifold.Orientation.euclidean 4).PreservesAt W'.orientation (j₁ ∘ (i ∘ f)) x₀ :=
    Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ hne) hif
      ((h.smooth₁ ⟨_, hne⟩).contMDiffAt.mdifferentiableAt (by simp)) (hdi.comp x₀ hdf)
  refine hjif.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_singleton.preimage
    (continuous_snd.comp toR4.symm.continuous)).mem_nhds hx₀] with v hv
  exact (h.chartMap_eq hk hv).symm

end IsBlowUp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
