/-
The sign of an intersection point is the sign of the fibre coordinate of a tube.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Handle
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.EuclideanDeterminant
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.NegativeJacobian
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.TubeIntersection.Count

/-!
# Signs and fibre coordinates

Let `f` and `g` be transverse surfaces in an oriented manifold of dimension four, and let a tube
round `g` preserve the orientations.  The sign of an intersection point is `1` or `-1` according as
the fibre coordinate of the tube, read on `f`, preserves or reverses orientation there.

## Main results

* `TransverseCount.exists_positiveDisc`, `TransverseCount.exists_positiveDisc_mapsTo`: an oriented
  surface has positive discs, in every neighbourhood of a point.
* `TransverseCount.preservesAt_fibre`: the sign.
-/

open Function Filter Metric Module Set
open FloerTheory.NegativeDefinite.TraceSquare (Plane)
open scoped Manifold ContDiff Topology

noncomputable section

namespace TransverseCount

/-- The plane has a linear reflection. -/
theorem exists_reflection : ∃ ρ : Plane ≃L[ℝ] Plane,
    (Manifold.Orientation.euclidean 2).Reverses (Manifold.Orientation.euclidean 2) ρ := by
  let ρ : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ (EuclideanSpace.single 0 1 : Plane))ᗮ.reflection
  refine ⟨ρ.toContinuousLinearEquiv,
    (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 ?_⟩
  refine (Submodule.det_reflection _).trans_lt ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
  norm_num

/-- The scalings of the plane preserve its orientation. -/
theorem preserves_smul {r : ℝ} (hr : r ≠ 0) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      (fun v : Plane => r • v) := by
  refine (Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr))).2 ?_
  have h : ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) : Plane ≃L[ℝ] Plane).toLinearEquiv :
      Plane →ₗ[ℝ] Plane) = r • LinearMap.id := rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  positivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace Plane F] [IsManifold (𝓡 2) ∞ F]

/-- **Positive discs.**  A point of an oriented surface is the centre of an embedded plane with the
orientation of the surface. -/
theorem exists_positiveDisc (o : Manifold.Orientation (𝓡 2) F) (x : F) :
    ∃ d : Plane → F, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧ d 0 = x ∧
      (Manifold.Orientation.euclidean 2).Preserves o d := by
  obtain ⟨d, hd, hdi, hd0⟩ := Manifold.exists_ballChart (E := Plane) x
  rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => hd x) with h | h
  · exact ⟨d, hd, hdi, hd0, fun x => h x trivial⟩
  obtain ⟨ρ, hρ⟩ := exists_reflection
  refine ⟨d ∘ ρ, fun x => (ρ.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hd _),
    hdi.comp ρ.injective, by rw [comp_apply, map_zero, hd0], fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_neg_left_iff.2 (h (ρ x) trivial)) (hρ x)
    ((hd _).mdifferentiableAt (by simp)) ρ.differentiableAt.mdifferentiableAt

/-- A positive disc may be taken in a given neighbourhood of the point. -/
theorem exists_positiveDisc_mapsTo (o : Manifold.Orientation (𝓡 2) F) {x : F} {V : Set F}
    (hV : V ∈ 𝓝 x) : ∃ d : Plane → F, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧ d 0 = x ∧
      (Manifold.Orientation.euclidean 2).Preserves o d ∧ MapsTo d (closedBall 0 1) V := by
  obtain ⟨d, hd, hdi, rfl, hdo⟩ := exists_positiveDisc o x
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1
    (hd.contMDiff.continuous.continuousAt.preimage_mem_nhds hV)
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have hL : ∀ v, L v = r • v := fun v => rfl
  refine ⟨d ∘ L, fun x => (L.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hd _),
    hdi.comp L.injective, congrArg d (map_zero L), fun x => ?_, fun v hv => hrV ?_⟩
  · exact (hdo (L x)).comp (preserves_smul hr.ne' x) ((hd _).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
  · rw [mem_closedBall_zero_iff] at hv ⊢
    rw [hL, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hv

variable {G : Type*} [TopologicalSpace G] [ChartedSpace Plane G] [IsManifold (𝓡 2) ∞ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oG : Manifold.Orientation (𝓡 2) G} {oM : Manifold.Orientation I M} {f : F → M} {g : G → M}
  {T : G × Plane → M} {s : M → G × Plane} {a : F} {b : G}

/-- **The sign of an intersection point**, read off from the fibre coordinate of a tube. -/
theorem preservesAt_fibre (oF : Manifold.Orientation (𝓡 2) F)
    (hab : f a = g b) (hfg : Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) I f g a b))
    (hf : MDifferentiableAt (𝓡 2) I f a) (hTg : g =ᶠ[𝓝 b] fun y => T (y, 0))
    (hs : s (f a) = (b, 0)) (hTs : (fun y => T (s y)) =ᶠ[𝓝 (f a)] id)
    (hT : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) I T (b, 0))
    (hsd : MDifferentiableAt I ((𝓡 2).prod (𝓡 2)) s (f a))
    (hTo : (oG.prod (Manifold.Orientation.euclidean 2)).PreservesAt oM T (b, 0)) :
    Manifold.intersectionSign oF oG oM f g a b = 1 ∧
        oF.PreservesAt (Manifold.Orientation.euclidean 2) (fun y => (s (f y)).2) a ∨
      Manifold.intersectionSign oF oG oM f g a b = -1 ∧
        oF.PreservesAt (-Manifold.Orientation.euclidean 2) (fun y => (s (f y)).2) a := by
  obtain ⟨d, hd, -, rfl, hdo⟩ := exists_positiveDisc oF a
  have h1 := Manifold.intersectionSign_pushoff (oA := oF) (oB := oG) (oN := oM) (ψ := d) (x := 0)
    (hab.trans hTg.eq_of_nhds) hs hTs hT hsd hf rfl ((hd 0).mdifferentiableAt (by simp)) hTo (hdo 0)
  have hpar : (-1 : ℤ) ^ (finrank ℝ Plane * finrank ℝ Plane) = 1 := by simp
  have h2 : Manifold.intersectionSign oF oG oM f g (d 0) b =
      Manifold.intersectionSign oF oG oM f (fun y => T (y, 0)) (d 0) b := by
    rw [Manifold.intersectionSign_swap oG oF, Manifold.intersectionSign_swap oG oF,
      Manifold.intersectionSign_congr_of_eventuallyEq hTg]
  rw [hpar, one_mul, ← h2] at h1
  have hN : MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => (s (f y)).2) (d 0) :=
    mdifferentiableAt_snd.comp (d 0) (hsd.comp (d 0) hf)
  have hdd : MDifferentiableAt (𝓡 2) (𝓡 2) d 0 := (hd 0).mdifferentiableAt (by simp)
  rcases lt_trichotomy (fderiv ℝ (fun z => (s (f (d z))).2) 0).det 0 with h | h | h
  · refine Or.inr ⟨h1.trans (by rw [sign_neg h]; rfl), ?_⟩
    exact (hdo 0).of_comp_right (Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ h) hN hdd
  · refine absurd (h1.trans (by rw [h, sign_zero]; rfl))
      ((Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero oF oG oM (by simp) hab).1 hfg)
  · refine Or.inl ⟨h1.trans (by rw [sign_pos h]; rfl), ?_⟩
    exact (hdo 0).of_comp_right (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ h) hN hdd

end TransverseCount
