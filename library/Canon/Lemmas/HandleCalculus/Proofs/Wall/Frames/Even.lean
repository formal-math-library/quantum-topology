/-
A simply connected manifold of even form is spin.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Cylinder
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Tube
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.NotTwist
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Mathlib.Analysis.Convex.Contractible

/-!
# Even forms and spin structures

If the frames of a simply connected closed four-manifold had no class which is one on the turns,
an ambient isotopy would carry a tube about a circle in a ball to its twist near the core.  The two
surgeries would then agree, which evenness of the form forbids.

## Main results

* `HandleCalculus.Wall.exists_isotopy_twist`: a tube is carried to its twist if a turn bounds.
* `HandleCalculus.Wall.exists_isotopy_twist_of_not_isSpinOn`: the case of a simply connected set.
* `HandleCalculus.Wall.isSpinOn_univ_of_hasEvenForm`: an even form gives spin.
-/

open Set Function Filter Topology Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {T : CircleModel → Z.carrier}

/-- A tube moved by a map of an ambient isotopy is a tube. -/
theorem IsCircleTube.comp_isotopy (hT : IsCircleTube Z T) {U : Set Z.carrier}
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z U Φ) (t : ℝ) :
    IsCircleTube Z (Φ t ∘ T) :=
  ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hT.isLocalDiffeomorph p) ((Φ t).isLocalDiffeomorph _),
    (Φ t).injective.comp hT.injective, fun p =>
      Manifold.Orientation.PreservesAt.comp (hΦ.preserves t _) (hT.preserves p)
        ((Φ t).mdifferentiable (by simp) _)
        (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩

/-- The image of four-space by a positive embedding is spin. -/
theorem isSpinOn_range {i : EuclideanSpace ℝ (Fin 4) → Z.carrier}
    (hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i) (hinj : Injective i)
    (hp : (Manifold.Orientation.euclidean 4).Preserves Z.orientation i) :
    IsSpinOn Z.orientation (range i) := by
  have hg : invFun i ∘ i = id := invFun_comp hinj
  have hd : ∀ x ∈ range i, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ (invFun i) x := by
    rintro _ ⟨v, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (hi v) (hg ▸
      (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞).isLocalDiffeomorph v)
  refine isSpinOn_euclidean.pull hi.isOpen_range
    (fun x hx => ((hd x hx).contMDiffAt.of_le (by simp)).contMDiffWithinAt) ?_ (mapsTo_univ _ _)
  rintro _ ⟨v, rfl⟩
  exact Manifold.Orientation.PreservesAt.of_comp_right (hp v)
    (hg ▸ Manifold.Orientation.preservesAt_id _ v)
    ((hd _ ⟨v, rfl⟩).contMDiffAt.mdifferentiableAt (by simp))
    ((hi v).contMDiffAt.mdifferentiableAt (by simp))

/-- The image of four-space by an embedding is simply connected. -/
theorem simplyConnectedSpace_range {i : EuclideanSpace ℝ (Fin 4) → Z.carrier}
    (hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i) (hinj : Injective i) :
    SimplyConnectedSpace ↥(range i) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj
    hi.isOpenMap).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- Every point of an open set is the centre of a positive ball in it. -/
theorem exists_positiveBall_subset {O : Set Z.carrier} (hO : IsOpen O) {x : Z.carrier}
    (hx : x ∈ O) : ∃ i : EuclideanSpace ℝ (Fin 4) → Z.carrier,
      IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i ∧ Injective i ∧
        (Manifold.Orientation.euclidean 4).Preserves Z.orientation i ∧ i 0 = x ∧ range i ⊆ O := by
  obtain ⟨j₀, hj₀e, hj₀, hj₀x⟩ := Canon.exists_isLocalDiffeomorph_univBall (n := 4) (I := 𝓡∂ 4) (x := x) BoundarylessManifold.isInteriorPoint
  obtain ⟨j, hj, hji, hjp, hjx⟩ : ∃ j : EuclideanSpace ℝ (Fin 4) → Z.carrier,
      IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ j ∧ Injective j ∧
        (Manifold.Orientation.euclidean 4).Preserves Z.orientation j ∧ j 0 = x := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) Z.orientation
      ((hj₀ 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨j₀, hj₀, hj₀e.injective,
        Manifold.Orientation.preserves_of_connected hj₀ h, hj₀x⟩
    · let r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
        (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
      let D : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) :=
        r.toContinuousLinearEquiv.toDiffeomorph
      have hD0 : D 0 = 0 := map_zero r
      refine ⟨j₀ ∘ D, fun v => IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (hj₀ _),
        hj₀e.injective.comp D.injective, Manifold.Orientation.preserves_of_connected
          (fun v => IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (hj₀ _))
          (x₀ := 0) ?_, by simp [hD0, hj₀x]⟩
      have h₁ : (-Manifold.Orientation.euclidean 4).PreservesAt Z.orientation j₀ (D 0) := by
        rw [hD0, ← Manifold.Orientation.neg_neg Z.orientation]
        exact Manifold.Orientation.preservesAt_neg_neg_iff.2 h
      have h₂ : (Manifold.Orientation.euclidean 4).PreservesAt
          (-Manifold.Orientation.euclidean 4) D 0 := by
        rw [← Manifold.Orientation.neg_neg (Manifold.Orientation.euclidean 4)]
        refine Manifold.Orientation.preservesAt_neg_neg_iff.2 ?_
        rw [Manifold.Orientation.neg_neg]
        exact preservesAt_neg_reflection_four 0
      exact Manifold.Orientation.PreservesAt.comp h₁ h₂
        ((hj₀ _).contMDiffAt.mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1
    ((hO.preimage hj.contMDiff.continuous).mem_nhds (show (0 : EuclideanSpace ℝ (Fin 4)) ∈ j ⁻¹' O by
      rwa [mem_preimage, hjx]))
  have hs := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 4)) hr
  refine ⟨j ∘ squash r, fun v => IsLocalDiffeomorphAt.comp _ _ (hs v) (hj _),
    hji.comp (injective_squash hr), fun v => Manifold.Orientation.PreservesAt.comp (hjp _)
      (preserves_squash hr v) ((hj _).contMDiffAt.mdifferentiableAt (by simp))
      ((hs v).contMDiffAt.mdifferentiableAt (by simp)), by simp [squash_zero, hjx], ?_⟩
  rintro _ ⟨v, rfl⟩
  exact hrO (mem_ball_zero_iff.2 (norm_squash_lt hr v))

/-- **A tube in a ball**: in every nonempty open set a simply connected spin open subset holds some
tube. -/
theorem exists_circleTube_spin {O : Set Z.carrier} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ (T : CircleModel → Z.carrier) (B : Set Z.carrier), IsCircleTube Z T ∧ B ⊆ O ∧ IsOpen B ∧
      SimplyConnectedSpace ↥B ∧ IsSpinOn Z.orientation B ∧ ∀ p, T p ∈ B := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi, hii, hip, -, hiO⟩ := exists_positiveBall_subset hO hx
  let f : CircleModel → EuclideanSpace ℝ (Fin 4) := Manifold.CircleSurgery.torusChart
  have hf : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ f :=
    Manifold.CircleSurgery.isLocalDiffeomorph_torusChart
  have hfi : Injective f := Manifold.CircleSurgery.injective_torusChart
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hmk : ∀ g : CircleModel → EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ g → Injective g →
      modelOrientation.PreservesAt (Manifold.Orientation.euclidean 4) g
        (((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)) : CircleModel) →
      ∃ (T : CircleModel → Z.carrier) (B : Set Z.carrier), IsCircleTube Z T ∧ B ⊆ O ∧ IsOpen B ∧
        SimplyConnectedSpace ↥B ∧ IsSpinOn Z.orientation B ∧ ∀ p, T p ∈ B :=
    fun g hg hgi hgp => ⟨i ∘ g, range i,
      ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hg p) (hi _), hii.comp hgi, fun p =>
        Manifold.Orientation.PreservesAt.comp (hip _)
          (Manifold.Orientation.preserves_of_connected hg hgp p)
          ((hi _).contMDiffAt.mdifferentiableAt (by simp))
          ((hg p).contMDiffAt.mdifferentiableAt (by simp))⟩,
      hiO, hi.isOpen_range, simplyConnectedSpace_range hi hii,
      isSpinOn_range hi hii hip, fun p => mem_range_self _⟩
  rcases Manifold.Orientation.preservesAt_or_neg modelOrientation
    (Manifold.Orientation.euclidean 4)
    ((hf (((0 : EuclideanSpace ℝ (Fin 3)), (1 : Circle)) :
      CircleModel)).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact hmk f hf hfi h
  · let r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
    let D : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) :=
      r.toContinuousLinearEquiv.toDiffeomorph
    refine hmk (D ∘ f) (fun p => IsLocalDiffeomorphAt.comp _ _ (hf p) (D.isLocalDiffeomorph _))
      (D.injective.comp hfi) (Manifold.Orientation.PreservesAt.comp ?_ h
        (D.contMDiff.mdifferentiableAt (by simp)) ((hf _).contMDiffAt.mdifferentiableAt (by simp)))
    exact preservesAt_neg_reflection_four _

/-- **A bounding turn carries a tube to its twist.**  If a turn at a point of a simply connected
spin open set bounds among the frames over a larger open set, a tube whose core lies in the first
set is carried by an ambient isotopy supported in the second one to agree near the core with its
twist. -/
theorem exists_isotopy_twist {O : Set Z.carrier} (hO : IsOpen O) {x : Z.carrier}
    (hturn : TurnBounds O x) (hT : IsCircleTube Z T) {B : Set Z.carrier} (hx : x ∈ B) (hBO : B ⊆ O)
    (hBo : IsOpen B) [SimplyConnectedSpace ↥B] (hsp : IsSpinOn Z.orientation B)
    (hB : ∀ θ, T (0, θ) ∈ B) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsAmbientIsotopy Z O Φ ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (T p) = linearTube T axialTwist p := by
  obtain ⟨u, hu⟩ := hsp
  obtain ⟨hc, hce⟩ := hT.isEmbeddedLoop_coreMap
  obtain ⟨Φ, hΦ, hfix, hflip⟩ := exists_isotopy_flip hO hturn hx hBO hu hc hce hB
  have hT₁ := hT.comp_isotopy hΦ 1
  have hB₁ : ∀ θ, (Φ 1 ∘ T) (0, θ) ∈ B := fun θ => by
    show Φ 1 (T (0, θ)) ∈ B
    rw [show Φ 1 (T (0, θ)) = T (0, θ) from hfix θ]
    exact hB θ
  have hsub : circleCore T ⊆ B := by
    rintro _ ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
    exact hB θ
  obtain ⟨Ψ, ε, hΨ, hΨfix, hε, hend⟩ := hT.exists_isotopy_or_twist hT₁ hfix hBo hsub
  rcases hend with hend | hend
  · exfalso
    have hB₂ : ∀ θ, (Ψ 1 ∘ (Φ 1 ∘ T)) (0, θ) ∈ B := fun θ => hΨ.mapsTo Subset.rfl 1 (hB₁ θ)
    have hgerm : ∀ θ : Circle,
        Ψ 1 ∘ (Φ 1 ∘ T) =ᶠ[𝓝 (((0 : EuclideanSpace ℝ (Fin 3)), θ) : CircleModel)] T := fun θ => by
      filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show ‖((0 : EuclideanSpace ℝ (Fin 3)), θ).1‖ < ε by simpa))] with p hp
      exact hend p (le_of_lt hp)
    have h1 : u (closedCurveClass ((hT₁.comp_isotopy hΨ 1).frameLoop hB₂)) =
        u (closedCurveClass (hT₁.frameLoop hB₁)) :=
      hΨ.apply_moveFrames hBo Subset.rfl u 1 fun θ =>
        (hT₁.pushOn_frameLoop (hT₁.comp_isotopy hΨ 1) hBo (Ψ 1).contMDiff
          (fun x _ => hΨ.preserves 1 x) (hΨ.mapsTo Subset.rfl 1) hB₁ hB₂ rfl θ).symm
    have h2 := hflip (hT.frameLoop hB) (hT₁.frameLoop hB₁) (fun θ => rfl) fun θ i =>
      tangentMap_comp_at _ ((Φ 1).mdifferentiable (by simp) _)
        (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    rw [hT.frameLoop_congr (hT₁.comp_isotopy hΨ 1) hB hB₂ hgerm] at h1
    rw [← h1] at h2
    exact one_ne_zero (add_left_cancel ((add_zero _).trans h2).symm)
  · exact ⟨_, ε, hΦ.trans (hΨ.mono hBO), hε, hend⟩

/-- **Without spin a tube is carried to its twist.**  If a simply connected open set is not spin,
a tube whose core lies in a simply connected spin open subset is carried by an ambient isotopy
supported in the set to agree near the core with its twist. -/
theorem exists_isotopy_twist_of_not_isSpinOn {O : Set Z.carrier} (hO : IsOpen O)
    [SimplyConnectedSpace ↥O] (hns : ¬IsSpinOn Z.orientation O) (hT : IsCircleTube Z T)
    {B : Set Z.carrier} (hBO : B ⊆ O) (hBo : IsOpen B) [SimplyConnectedSpace ↥B]
    (hsp : IsSpinOn Z.orientation B) (hB : ∀ θ, T (0, θ) ∈ B) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsAmbientIsotopy Z O Φ ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (T p) = linearTube T axialTwist p :=
  exists_isotopy_twist hO (turnBounds_of_not_isSpinOn hO hns (hBO (hB 1))) hT (hB 1) hBO hBo hsp hB

/-- **Even forms give spin**: the frames of a simply connected closed four-manifold whose form is
even have a class modulo two which is one on every turn. -/
theorem isSpinOn_univ_of_hasEvenForm [SimplyConnectedSpace Z.carrier] (hev : HasEvenForm Z) :
    IsSpinOn Z.orientation univ := by
  by_contra hns
  obtain ⟨T, B, hT, -, hBo, hBs, hBspin, hB⟩ :=
    exists_circleTube_spin (Z := Z) isOpen_univ univ_nonempty
  have : SimplyConnectedSpace ↥(univ : Set Z.carrier) :=
    (Homeomorph.Set.univ Z.carrier).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨Φ, ε, hΦ, hε, hend⟩ :=
    exists_isotopy_twist_of_not_isSpinOn isOpen_univ hns hT (subset_univ B) hBo hBspin fun θ => hB (0, θ)
  obtain ⟨r, M, F, h, hr, -, e⟩ := hT.exists_exchange
  have hδ : 0 < ε / r := div_pos hε hr
  obtain ⟨F', h', e'⟩ := e.exists_of_eq_near (U := thinCircle r (linearTube T axialTwist)) (Φ 1)
    (hΦ.preserves 1) hδ fun p hp => hend (squash r p.1, p.2) <| by
      rw [norm_squash hr]
      calc r / √(1 + ‖p.1‖ ^ 2) * ‖p.1‖ ≤ r * (ε / r) :=
            mul_le_mul (div_le_self hr.le (Real.one_le_sqrt.2 (by nlinarith [norm_nonneg p.1]))) hp
              (norm_nonneg _) hr.le
        _ = ε := by field_simp
  rw [thinCircle_twist, thinCircle_twist] at e'
  exact not_twist_of_hasEvenForm hev (e.thin hδ) e'

end HandleCalculus.Wall
