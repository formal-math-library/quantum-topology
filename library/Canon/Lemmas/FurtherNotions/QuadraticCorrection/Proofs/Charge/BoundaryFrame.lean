/-
The frame of the ball at the boundary of a 2-handlebody, and positive normals.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorReading
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.BallFrame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SlicePair
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Positive normals in the frame of the ball

Off the tubes the boundary of a 2-handlebody is the sphere.  There the frame of the ball carries the
vectors of `ℝ³` to the images of vectors of the boundary, and the last coordinate of the image of a
positive normal under the almost complex structure is positive.

## Main results

* `FurtherNotions.QuadraticCorrection.ballFrame_one_apply`: the frame of the ball on the boundary.
* `FurtherNotions.QuadraticCorrection.upwards_ballFrame_pos`: positive normals are moved inwards.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function Module FloerAnalysis FloerAnalysis.LoopSurgery FurtherNotions.SpinSurface
  Canon

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W} {F : E3 → sphere (0 : E4) 1}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {j : M → W} {g : sphere (0 : E4) 1 → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The frame of the ball at the boundary.** -/
theorem ballFrame_one_apply (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F) (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hgj : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x) {x : E3}
    (hx : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → T i p ≠ F x)
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) (g ∘ F) x) (y : E3) :
    (ballFrame T b F (1, x) (y, 0) : E4) =
      mfderiv (𝓡 3) (𝓡∂ 4) j (g (F x)) (mfderiv (𝓡 3) (𝓡 3) (g ∘ F) x y) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hFc : ContMDiff (𝓡 3) (𝓡 4) ∞ fun y => (F y : E4) := contMDiff_coe_sphere.comp hF
  have hN : {z : E3 | ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → T i p ≠ F z} ∈ 𝓝 x := by
    have hK : IsClosed (⋃ i, T i '' univ ×ˢ closedBall (0 : ℂ) (3 / 2)) :=
      isClosed_iUnion_of_finite fun i => (T.isCompact_image_closedBall i _).isClosed
    refine mem_of_superset ((hK.isOpen_compl.preimage hF.continuous).mem_nhds fun h => ?_)
      fun z hz i p hp e => hz (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, e⟩)
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
    exact hx i p (mem_closedBall_zero_iff.1 hp.2) e
  have hS : ∀ z : E3, (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → T i p ≠ F z) →
      (F z : E4) ∈ smoothBall T := fun z hz => coe_mem_smoothBall fun h => by
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
    exact hz i p ((mem_closedBall_zero_iff.1 hp.2).trans (by norm_num)) e
  have h1 := mfderiv_comp x ((hjs _).mdifferentiableAt (by simp)) hg
  have h2 : j ∘ (g ∘ F) =ᶠ[𝓝 x] b ∘ fun z => (F z : E4) := by
    filter_upwards [hN] with z hz using hgj _ fun i p hp => hz i p hp.le
  have h3 := mfderivWithin_comp_of_preimage_mem_nhdsWithin x
    ((contMDiffOn_smoothBall hW _ (hS x hx)).mdifferentiableWithinAt one_ne_zero)
    (hFc.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (s := univ) (by
      rw [nhdsWithin_univ]
      exact mem_of_superset hN hS) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_eq_fderiv] at h3
  show (mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) ((1 : ℝ) • (F x : E4)) : E4 →L[ℝ] E4)
    (radialVector F x (y, 0)) = _
  rw [radialVector_apply, zero_smul, sub_zero, one_smul]
  exact congrArg (fun D : E3 →L[ℝ] E4 => D y) (h3.symm.trans (h2.mfderiv_eq.symm.trans h1))

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt {f : E3 → M} {x : E3}
    (hf : (Manifold.Orientation.euclidean 3).PreservesAt o f x)
    (B : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) x))
    (hB : B.orientation = (Manifold.Orientation.euclidean 3).toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) (f x)),
      c.orientation = o.toFun (f x) ∧ ∀ i, mfderiv (𝓡 3) (𝓡 3) f x (B i) = c i := by
  obtain ⟨A, hA, ho⟩ := hf
  have key : ∀ (n : ℕ) (h : n = n) (y : Orientation ℝ (TangentSpace (𝓡 3) (f x)) (Fin n)),
      Orientation.reindex ℝ (TangentSpace (𝓡 3) (f x)) (finCongr h) y = y := fun n h y => by
    rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]
  refine ⟨B.map A, Eq.trans ?_ ho, fun i => ((Basis.map_apply B A i).trans (hA _)).symm⟩
  rw [Basis.orientation_map, hB]
  exact (key (finrank ℝ E3) rfl _).symm

/-- **A positive normal is moved inwards.** -/
theorem upwards_ballFrame_pos (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hFo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) F)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hgj : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x) {x : E3}
    (hx : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → T i p ≠ F x)
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g ∘ F) x)
    (hgo : (Manifold.Orientation.euclidean 3).PreservesAt o (g ∘ F) x)
    {S : AlmostComplexPair oW} (hS : b ((1 : ℝ) • (F x : E4)) ∉ S.punctures)
    {v : ∀ y : M, TangentSpace (𝓡 3) y} (hv : IsPositiveNormal o j S.J v) :
    0 < upwards (ballFrame T b F (1, x)) (S.J (b ((1 : ℝ) • (F x : E4))))
      (pullVector (g ∘ F) v x) := by
  have hmem : (1 : ℝ) • (F x : E4) ∈ smoothBall T := by
    rw [one_smul]
    exact coe_mem_smoothBall fun h => by
      obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
      exact hx i p ((mem_closedBall_zero_iff.1 hp.2).trans (by norm_num)) e
  let z : {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T} := ⟨(1, x), hmem⟩
  have hA := isTubeReading_ballFrame hW hF hFo
  have hJ := S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ hS
  set M₁ : TubeVector →L[ℝ] TubeVector :=
    tubeRead (ballFrame T b F (1, x)) (S.J (b ((1 : ℝ) • (F x : E4)))) with hM₁
  have hsq : ∀ v, M₁ (M₁ v) = -v := hA.tubeRead_sq z hJ.1
  have hpos : IsPositiveTubeMap M₁ := (hA.isPositiveTubeMap_iff z hJ.1).2 hJ.2
  let D : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) (g ∘ F) x
  have hD : Bijective D := bijective_differential hg (by simp)
  let dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡∂ 4) j (g (F x))
  let J : E4 →L[ℝ] E4 := S.J (j (g (F x)))
  set V : E3 := pullVector (g ∘ F) v x with hV
  have hDV : D V = v (g (F x)) := differential_pullVector hg
  -- the structure on the vectors of the boundary
  have hread : ∀ q p : E3, M₁ (q, 0) = (p, 0) ↔ J (dj (D q)) = dj (D p) := fun q p => by
    have hpt : b ((1 : ℝ) • (F x : E4)) = j (g (F x)) := by
      rw [one_smul]
      exact (hgj _ fun i p hp => hx i p hp.le).symm
    let f : W → E4 →L[ℝ] E4 := fun y => S.J y
    have hB : ∀ y : E3, (ballFrame T b F (1, x) (y, 0) : E4) = dj (D y) :=
      ballFrame_one_apply hW hF hjs hgj hx (hg.contMDiffAt.mdifferentiableAt (by simp))
    have hJe : J (dj (D q)) = f (b ((1 : ℝ) • (F x : E4))) (dj (D q)) :=
      congrArg (fun y => f y (dj (D q))) hpt.symm
    rw [hJe, ← hB p, ← hB q]
    exact (hA.bijective z).1.eq_iff.symm.trans (iff_of_eq (congrArg (· = _)
      (hA.apply_tubeRead z _ _)))
  have hx0 : (M₁ (V, 0)).2 ≠ 0 := fun h0 => by
    have h1 := (hread V (M₁ (V, 0)).1).1 (Prod.ext rfl h0)
    rw [hDV] at h1
    exact (hv (g (F x))).1 _ h1
  obtain ⟨q, hq, hq2⟩ := exists_slice_complexLine M₁
  set p := (M₁ (q, 0)).1 with hp
  have hqp : M₁ (q, 0) = (p, 0) := Prod.ext rfl hq2
  let c : Basis (Fin 3) ℝ E3 :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_slice hsq hx0 hq hq2) (by simp)
  have hc : ⇑c = ![V, q, p] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (g (F x))) :=
    c.map (LinearEquiv.ofBijective D.toLinearMap hD)
  have hBi : ∀ i, B i = D (c i) := fun i => rfl
  have hor := (hv (g (F x))).2 B (by rw [hBi, hc]; exact hDV) (by
    rw [hBi, hBi, hc]
    exact (hread q p).1 hqp)
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![V, q, p] := by
    let E : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) (g (F x)) := LinearEquiv.ofBijective D.toLinearMap hD
    obtain ⟨c', hc', he⟩ : ∃ c' : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) (g (F x))),
        c'.orientation = o.toFun (g (F x)) ∧
          ∀ i, D ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
            (finCongr finrank_euclideanSpace_fin.symm) i) = c' i :=
      exists_basis_of_preservesAt hgo _ (Basis.orientation_reindex _ _)
    have hcE : c' = ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map E).reindex
        (finCongr finrank_euclideanSpace_fin.symm) :=
      Basis.eq_of_apply_eq fun i => (he i).symm.trans
        ((congrArg D (Basis.reindex_apply _ _ _)).trans (by
          rw [Basis.reindex_apply, Basis.map_apply]
          rfl))
    rw [← hc', hcE, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex,
      Basis.det_map] at hor
    refine lt_of_lt_of_eq hor (congrArg _ (funext fun i => ?_))
    simp only [comp_apply, Basis.reindex_apply, Equiv.symm_apply_apply, ← hc]
    exact E.symm_apply_apply (c i)
  have key : 0 ≤ (M₁ (V, 0)).2 *
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![V, q, p] := by
    rw [← tubeBasis_det_slice V q p (M₁ (V, 0)).1, ← hqp]
    exact hpos (V, 0) (q, 0)
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left key hdet) hx0.symm

end FurtherNotions.QuadraticCorrection

end
