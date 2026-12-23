/-
Discs of a surface are moved onto circles.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SurfaceDiscPairs
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.CrossingCircles

/-!
# Discs on circles

A disc of a surface off a closed set that does not separate it is moved onto a given circle, such
that the circle crosses it along a diameter. The closed set is at rest.

## Main results

* `FurtherProofs.FloerNaturality.exists_diameter`: the motion.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- A space is squeezed into a neighbourhood of the unit ball, and the ball is at rest. -/
theorem exists_squeeze {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {W : Set E} (hW : IsOpen W) (h : closedBall 0 1 ⊆ W) : ∃ ψ : E → E,
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ ∧ Injective ψ ∧ (∀ v, ψ v ∈ W) ∧
        ∀ v ∈ closedBall 0 1, ψ v = v := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open hW h
  rw [thickening_closedBall hδ zero_le_one] at hsub
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := E) zero_le_one (lt_add_of_pos_left 1 hδ)
  refine ⟨ψ, fun y => ⟨⟨⟨ψ, σ, univ, ball 0 (δ + 1), fun z _ => mem_ball_zero_iff.2 (hψb z),
    fun _ _ => mem_univ _, fun z _ => hσψ z, fun z hz => hψσ z (mem_ball_zero_iff.1 hz)⟩,
      isOpen_univ, isOpen_ball, hψ.contMDiff.contMDiffOn, hσ.contMDiffOn⟩, mem_univ _,
        fun _ _ => rfl⟩, LeftInverse.injective hσψ,
    fun v => hsub (mem_ball_zero_iff.2 (hψb v)), fun v hv => hψ1 v (mem_closedBall_zero_iff.1 hv)⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- A smooth plane of a surface is positive after a reflection in the first axis. -/
private theorem exists_preserves (o : Manifold.Orientation (𝓡 2) F)
    {d : EuclideanSpace ℝ (Fin 2) → F} (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d)
    (hdi : Injective d) : ∃ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ k ∧ Injective k ∧
      (Manifold.Orientation.euclidean 2).Preserves o k ∧ range k = range d ∧
        k '' closedBall 0 1 = d '' closedBall 0 1 ∧
          ∀ x, k (EuclideanSpace.single 0 x) = d (EuclideanSpace.single 0 x) := by
  rcases BordismPresentation.Generation.preserves_or_preserves_comp_reflectPlane o hd with h | h
  · exact ⟨d, hd, hdi, h, rfl, rfl, fun _ => rfl⟩
  · refine ⟨_, fun v => (Cone.reflectPlane.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hd _),
      hdi.comp Cone.reflectPlane.injective, h, Cone.reflectPlane.surjective.range_comp d, ?_,
      fun x => congrArg d ?_⟩
    · rw [image_comp]
      refine congrArg (d '' ·) (Subset.antisymm ?_ fun v hv => ⟨Cone.reflectPlane v, ?_,
        BordismPresentation.Generation.reflectPlane_reflectPlane v⟩)
      · rintro _ ⟨v, hv, rfl⟩
        exact mem_closedBall_zero_iff.2
          ((BordismPresentation.Generation.norm_reflectPlane v).trans_le
            (mem_closedBall_zero_iff.1 hv))
      · rwa [mem_closedBall_zero_iff, BordismPresentation.Generation.norm_reflectPlane,
          ← mem_closedBall_zero_iff]
    · ext i
      fin_cases i <;> simp [Cone.reflectPlane]

/-- **A disc is moved onto a circle** `β` and crossed by it along a diameter. -/
theorem exists_diameter (o : ManifoldOrientation (𝓡 2) F) {S : Set F} (hS : IsClosed S)
    (hc : IsPreconnected Sᶜ) {d : EuclideanSpace ℝ (Fin 2) → F}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdS : ∀ y ∈ closedBall 0 1, d y ∉ S) (β : SimpleClosedCurve (𝓡 2) F) {t₀ : ℝ}
    (ht₀ : β t₀ ∉ S) : ∃ (g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (ε : ℝ), (∀ x ∈ S, g x = x) ∧
      ε ∈ Ioo (0 : ℝ) (1 / 2) ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, g (β (t₀ + ε * x)) = d (EuclideanSpace.single 0 x)) ∧
          ∀ t, g (β t) ∈ d '' closedBall 0 1 →
            ∃ x ∈ Icc (-1 : ℝ) 1, ∃ m : ℤ, t = t₀ + ε * x + m := by
  obtain ⟨e₀, he₀, hcore₀, -⟩ := β.exists_band_subset o isOpen_univ (subset_univ _)
  have he := isAnnularBand_comp_add he₀ t₀
  set e := e₀ ∘ (· + (t₀, 0))
  have hcore : ∀ t, e (t, 0) = β (t₀ + t) := fun t => by
    change e₀ ((t, 0) + (t₀, 0)) = _
    rw [Prod.mk_add_mk, add_zero, hcore₀, add_comm]
  obtain ⟨ψ, hψ, hψi, hψS, hψ1⟩ :=
    exists_squeeze (hS.isOpen_compl.preimage hd.contMDiff.continuous) hdS
  -- a disc on the circle
  obtain ⟨δ, hδ, hN⟩ := Metric.isOpen_iff.1 (hS.isOpen_compl.preimage he.contMDiff.continuous)
    0 (by rwa [mem_preimage, ← Prod.mk_zero_zero, hcore, add_zero])
  set ε := min (1 / 5) (δ / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 5 := min_le_left _ _
  have hε2 : ε ≤ δ / 2 := min_le_right _ _
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne'))
  have hA : ∀ v, A v = (ε * v 0, ε * v 1) := fun v => rfl
  have hA0 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), |v k| ≤ ‖v‖ := fun v k => by
    exact PiLp.norm_apply_le v k
  have hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (e ∘ A) := fun v =>
    (A.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (he.isLocalDiffeomorph _)
  obtain ⟨χ, hχ, hχi, hχS, hχ1⟩ := exists_squeeze
    ((hS.isOpen_compl.preimage hf.contMDiff.continuous).inter (isOpen_ball (x := 0) (ε := 2)))
    fun v hv => by
      refine ⟨hN ?_, closedBall_subset_ball one_lt_two hv⟩
      rw [mem_closedBall_zero_iff] at hv
      have h1 : ∀ k, |ε * v k| < δ := fun k => by
        rw [abs_mul, abs_of_pos hε]
        nlinarith [(hA0 v k).trans hv, abs_nonneg (v k)]
      exact mem_ball_zero_iff.2 (max_lt (h1 0) (h1 1))
  have hfi : InjOn (e ∘ A) (ball 0 2) := fun v hv w hw h => A.injective (by
    obtain ⟨h1, m, h2⟩ := he.injective_mod _ _ h
    rw [mem_ball_zero_iff] at hv hw
    have h3 : |(m : ℝ)| < 1 := by
      rw [show (m : ℝ) = ε * w 0 - ε * v 0 from eq_sub_of_add_eq' h2.symm]
      have h4 := abs_le.1 (hA0 v 0)
      have h5 := abs_le.1 (hA0 w 0)
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    rw [int_eq_zero_of_abs_lt h3, Int.cast_zero, add_zero] at h2
    exact Prod.ext h2.symm h1)
  have hi : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d ∘ ψ) := fun v => (hψ v).comp _ _ (hd _)
  have hj : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ((e ∘ A) ∘ χ) := fun v => (hχ v).comp _ _ (hf _)
  obtain ⟨i, hil, hii, hio, hir, hib, hix⟩ := exists_preserves (.ofOther o) hi (hdi.comp hψi)
  obtain ⟨j, hjl, hji, hjo, hjr, hjb, hjx⟩ := exists_preserves (.ofOther o) hj fun v w h =>
    hχi (hfi (hχS v).2 (hχS w).2 h)
  obtain ⟨g, -, ⟨K, -, hK, hgK⟩, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (.ofOther o) hS.isOpen_compl hc (fun _ _ => BoundarylessManifold.isInteriorPoint) hjl hji hjo
    (fun v => by
      obtain ⟨w, hw⟩ := hjr.le ⟨v, rfl⟩
      exact hw ▸ (hχS w).1) hil hii hio fun v => by
      obtain ⟨w, hw⟩ := hir.le ⟨v, rfl⟩
      exact hw ▸ hψS w
  refine ⟨g, ε, fun x hx => hgK x fun h => hK h hx, ⟨hε, by linarith⟩, fun x hx => ?_,
    fun t ⟨y, hy, ht⟩ => ?_⟩
  · have hv : EuclideanSpace.single 0 x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa using abs_le.2 hx
    have h1 := hg _ hv
    rw [hix, hjx, comp_apply, comp_apply, comp_apply, hψ1 _ hv, hχ1 _ hv, hA] at h1
    rw [← h1, ← hcore]
    simp
  · obtain ⟨v, hv, hvy⟩ := hib.ge ⟨y, hy, congrArg d (hψ1 y hy)⟩
    obtain ⟨w, hw, hwv⟩ := hjb.le ⟨v, hv, rfl⟩
    rw [← hvy, ← hg v hv] at ht
    have h1 := hwv.trans (g.injective ht)
    rw [comp_apply, hχ1 w hw, comp_apply, hA, ← add_sub_cancel t₀ t, ← hcore] at h1
    obtain ⟨-, m, h2⟩ := he.injective_mod _ _ h1
    refine ⟨w 0, abs_le.1 ((hA0 w 0).trans (mem_closedBall_zero_iff.1 hw)), m, ?_⟩
    simp only at h2
    linarith

end FurtherProofs.FloerNaturality

end
