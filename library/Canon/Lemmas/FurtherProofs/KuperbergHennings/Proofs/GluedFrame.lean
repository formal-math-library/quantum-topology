/-
Framings of a closed 3-manifold glued along a level surface.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LevelGluing
import Canon.Manifold.Framing

/-!
# Framings of a glued manifold

Let the closed 3-manifold `N` be glued from two pieces of `Y` by a diffeomorphism `Ψ` of a slab.
Two framings `F₁` and `F₂` of `Y` such that `Ψ` carries `F₂` to `F₁` on the slab induce a framing of
`N`.

## Main results

* `FurtherProofs.KuperbergHennings.IsLevelGluing.exists_isFraming`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {Y N : BordismB.ClosedOrientedManifold 3}

/-- A frame field is continuous at the points to which a local diffeomorphism carries a framing. -/
theorem continuousAt_frame
    {F : (y : Y.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hF : Manifold.IsFraming Y.orientation F)
    {G : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}
    {j : Y.carrier → N.carrier} {U : Set Y.carrier} (hU : IsOpen U)
    (hj : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y)
    (hG : ∀ y ∈ U, ∀ v, G (j y) v = mfderiv (𝓡 3) (𝓡 3) j y (F y v)) {y : Y.carrier} (hy : y ∈ U)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ContinuousAt (fun q : N.carrier × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1, G q.1 q.2⟩ : TangentBundle (𝓡 3) N.carrier)) (j y, v) := by
  have hd := hj y hy
  have h1 : hd.localInverse (j y) = y := hd.localInverse_left_inv hd.localInverse_mem_target
  have h2 : ContinuousAt hd.localInverse (j y) := hd.localInverse_contMDiffAt.continuousAt
  have h3 : ContinuousAt (fun q : N.carrier × EuclideanSpace ℝ (Fin 3) => hd.localInverse q.1)
      (j y, v) := ContinuousAt.comp (x := (j y, v)) (f := Prod.fst) h2 continuousAt_fst
  have h4 : ContinuousAt (fun q : N.carrier × EuclideanSpace ℝ (Fin 3) =>
      (⟨hd.localInverse q.1, F (hd.localInverse q.1) q.2⟩ : TangentBundle (𝓡 3) Y.carrier))
      (j y, v) :=
    ContinuousAt.comp (x := (j y, v)) (f := fun q : N.carrier × EuclideanSpace ℝ (Fin 3) =>
      (hd.localInverse q.1, q.2)) hF.1.continuousAt (h3.prodMk continuousAt_snd)
  have h5 : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) j U)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    ContMDiffOn.continuousOn_tangentMapWithin (n := ∞)
      (fun z hz => (hj z hz).contMDiffAt.contMDiffWithinAt) (by simp) hU.uniqueMDiffOn
  have h6 : ContinuousAt (tangentMapWithin (𝓡 3) (𝓡 3) j U)
      (⟨hd.localInverse (j y), F (hd.localInverse (j y)) v⟩ : TangentBundle (𝓡 3) Y.carrier) :=
    h5.continuousAt ((hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds (by
      rw [mem_preimage, h1]; exact hy))
  refine (ContinuousAt.comp (x := (j y, v)) (f := fun q : N.carrier × EuclideanSpace ℝ (Fin 3) =>
      (⟨hd.localInverse q.1, F (hd.localInverse q.1) q.2⟩ : TangentBundle (𝓡 3) Y.carrier))
      h6 h4).congr ?_
  have h7 : ∀ᶠ q in 𝓝 (j y), hd.localInverse q ∈ U := h2.eventually (by
    rw [h1]; exact hU.mem_nhds hy)
  have h8 : ContinuousAt (Prod.fst : N.carrier × EuclideanSpace ℝ (Fin 3) → N.carrier) (j y, v) :=
    continuousAt_fst
  filter_upwards [h8.eventually h7, h8.eventually hd.localInverse_eventuallyEq_right] with q hq hq'
  have key : ∀ z ∈ U, j z = q.1 → tangentMapWithin (𝓡 3) (𝓡 3) j U
      (⟨z, F z q.2⟩ : TangentBundle (𝓡 3) Y.carrier) = ⟨q.1, G q.1 q.2⟩ := by
    obtain ⟨q, w⟩ := q
    rintro z hz rfl
    rw [tangentMapWithin, mfderivWithin_of_isOpen hU hz]
    exact congrArg _ (hG z hz w).symm
  exact key _ hq hq'

/-- A frame field has the right orientation at the points to which a map which preserves the
orientation carries a framing. -/
theorem orientation_frame
    {F : (y : Y.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hF : Manifold.IsFraming Y.orientation F)
    {G : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}
    {j : Y.carrier → N.carrier} {y : Y.carrier} (hj : Y.orientation.PreservesAt N.orientation j y)
    (hG : ∀ v, G (j y) v = mfderiv (𝓡 3) (𝓡 3) j y (F y v)) :
    Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (G (j y))
      ((Manifold.Orientation.euclidean 3).toFun 0) = N.orientation.toFun (j y) := by
  obtain ⟨A, hA, hAo⟩ := hj
  have hGA : G (j y) = (F y).trans A := LinearEquiv.ext fun v => by
    rw [hG, LinearEquiv.trans_apply, hA]
  have h2 := hF.2 y
  rw [hGA]
  refine (Manifold.Orientation.map_trans_apply (F y) A _).trans ?_
  rw [h2]
  exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo

variable {h : Y.carrier → ℝ} {d : ℝ} {Ψ Ψ' : Y.carrier → Y.carrier} {j₁ j₂ : Y.carrier → N.carrier}
  {k : N.carrier → ℝ}

/-- The differential of the inclusion of the second piece on the slab. -/
theorem IsLevelGluing.mfderiv_snd (H : IsLevelGluing Y N h d Ψ j₁ j₂ k) (hΨ : IsSlabMap Y h d Ψ Ψ')
    (hh : Continuous h) {y : Y.carrier} (hy : |h y| < d) (v : TangentSpace (𝓡 3) y) :
    HEq (mfderiv (𝓡 3) (𝓡 3) j₂ y v)
      (mfderiv (𝓡 3) (𝓡 3) j₁ (Ψ y) (mfderiv (𝓡 3) (𝓡 3) Ψ y v)) := by
  have h1 : j₂ =ᶠ[𝓝 y] j₁ ∘ Ψ := by
    filter_upwards [(isOpen_lt hh.abs continuous_const).mem_nhds hy] with z hz using H.snd_eq z hz
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) j₁ (Ψ y) :=
    (H.isLocalDiffeomorphAt_fst _
      (by rw [hΨ.apply_eq y hy]; exact (abs_lt.1 hy).2)).mdifferentiableAt
      (by simp)
  have h3 := mfderiv_comp y h2 ((hΨ.contMDiffAt y hy).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, h3]
  rfl

/-- Two framings which agree on the slab induce a framing of the glued manifold. -/
theorem IsLevelGluing.exists_isFraming (H : IsLevelGluing Y N h d Ψ j₁ j₂ k)
    (hΨ : IsSlabMap Y h d Ψ Ψ') (hh : Continuous h) (hd : 0 < d)
    {F₁ F₂ : (y : Y.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hF₁ : Manifold.IsFraming Y.orientation F₁) (hF₂ : Manifold.IsFraming Y.orientation F₂)
    (hF : ∀ y, |h y| < d → ∀ v, mfderiv (𝓡 3) (𝓡 3) Ψ y (F₂ y v) = F₁ (Ψ y) v) :
    ∃ F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q,
      Manifold.IsFraming N.orientation F ∧
      (∀ y, h y < d → ∀ v, F (j₁ y) v = mfderiv (𝓡 3) (𝓡 3) j₁ y (F₁ y v)) ∧
      ∀ y, -d < h y → ∀ v, F (j₂ y) v = mfderiv (𝓡 3) (𝓡 3) j₂ y (F₂ y v) := by
  have hex : ∀ q : N.carrier, ∃ G : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q,
      (∀ y, h y < d → j₁ y = q → ∀ v, HEq (G v) (mfderiv (𝓡 3) (𝓡 3) j₁ y (F₁ y v))) ∧
      ∀ y, -d < h y → j₂ y = q → ∀ v, HEq (G v) (mfderiv (𝓡 3) (𝓡 3) j₂ y (F₂ y v)) := by
    intro q
    obtain hq | hq := lt_or_ge (k q) d
    · obtain ⟨y₀, hy₀, rfl⟩ := H.exists_fst q hq
      refine ⟨(F₁ y₀).trans ((H.isLocalDiffeomorphAt_fst y₀ hy₀).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv, fun y hy hyq v => ?_, fun y hy hyq v => ?_⟩
      · obtain rfl : y = y₀ := H.injOn_fst hy hy₀ hyq
        exact HEq.rfl
      · have h1 : h y < d := by rwa [← H.apply_snd y hy, hyq]
        have h2 : |h y| < d := abs_lt.2 ⟨hy, h1⟩
        obtain rfl : Ψ y = y₀ := H.injOn_fst (by
          rw [mem_ofPred_eq, hΨ.apply_eq y h2]; exact h1) hy₀ ((H.snd_eq y h2).symm.trans hyq)
        refine HEq.trans ?_ (H.mfderiv_snd hΨ hh h2 _).symm
        rw [hF y h2]
        exact HEq.rfl
    · obtain ⟨y₀, hy₀, rfl⟩ := H.exists_snd q (by linarith)
      refine ⟨(F₂ y₀).trans ((H.isLocalDiffeomorphAt_snd y₀ hy₀).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv, fun y hy hyq v => ?_, fun y hy hyq v => ?_⟩
      · rw [← hyq, H.apply_fst y hy] at hq
        exact absurd hy hq.not_gt
      · obtain rfl : y = y₀ := H.injOn_snd hy hy₀ hyq
        exact HEq.rfl
  choose F hF₁' hF₂' using hex
  have h₁ : ∀ y, h y < d → ∀ v, F (j₁ y) v = mfderiv (𝓡 3) (𝓡 3) j₁ y (F₁ y v) :=
    fun y hy v => eq_of_heq (hF₁' _ y hy rfl v)
  have h₂ : ∀ y, -d < h y → ∀ v, F (j₂ y) v = mfderiv (𝓡 3) (𝓡 3) j₂ y (F₂ y v) :=
    fun y hy v => eq_of_heq (hF₂' _ y hy rfl v)
  refine ⟨F, ⟨continuous_iff_continuousAt.2 fun ⟨q, v⟩ => ?_, fun q => ?_⟩, h₁, h₂⟩
  · obtain hq | hq := lt_or_ge (k q) d
    · obtain ⟨y, hy, rfl⟩ := H.exists_fst q hq
      exact continuousAt_frame hF₁ (isOpen_lt hh continuous_const) H.isLocalDiffeomorphAt_fst h₁
        hy v
    · obtain ⟨y, hy, rfl⟩ := H.exists_snd q (by linarith)
      exact continuousAt_frame hF₂ (isOpen_lt continuous_const hh) H.isLocalDiffeomorphAt_snd h₂
        hy v
  · obtain hq | hq := lt_or_ge (k q) d
    · obtain ⟨y, hy, rfl⟩ := H.exists_fst q hq
      exact orientation_frame hF₁ (H.preservesAt_fst y hy) (h₁ y hy)
    · obtain ⟨y, hy, rfl⟩ := H.exists_snd q (by linarith)
      exact orientation_frame hF₂ (H.preservesAt_snd y hy) (h₂ y hy)

end FurtherProofs.KuperbergHennings
