/-
Graded Lagrangian submanifolds move along with Hamiltonian flows.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.FloerDataExists
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ProperImage
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.GrowingFlow

/-!
# Gradings along Hamiltonian flows

The Hamiltonian flow of a growing function carries closed graded Lagrangian submanifolds of a
regular fibre to such, with gradings that depend continuously on the time.

## Main results

* `SeidelSmith.IsLevelFlow.reverse`: the flow backwards.
* `SeidelSmith.IsLevelFlow.exists_isGradedLagrangian_image`: the images and their gradings.
-/

open EmbeddedKahler Function Module Set Topology
open FurtherTheory.SymplecticKhovanov SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsLevelFlow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {G : E → W} {Y V : Set E} {H : E → ℝ}
  {Φ : ℝ × E → E} {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ : E → ℝ} (hΦ : IsLevelFlow G Y H Φ)
include hΦ

/-- The flow backwards. -/
theorem reverse : IsLevelFlow G Y (fun y => -H y) fun p => Φ (-p.1, p.2) := by
  refine ⟨hΦ.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd), fun y => ?_, fun s t y => ?_,
    fun t y => hΦ.map_eq (-t) y, fun y hy => ?_⟩
  · rw [neg_zero, hΦ.zero]
  · rw [neg_add, hΦ.add]
  · have h1 : HasFDerivAt (fun p : ℝ × E => (-p.1, p.2))
        ((-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)) (0, y) :=
      hasFDerivAt_fst.fun_neg.prodMk hasFDerivAt_snd
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ (0, y)) (-(0 : ℝ), y) := by
      rw [neg_zero]
      exact (hΦ.contDiff.differentiable (by simp) _).hasFDerivAt
    refine (DFunLike.congr_fun (h2.comp (0, y) h1).fderiv (1, 0)).trans ?_
    rw [fderiv_fun_neg, map_neg, ← hΦ.fderiv_apply y hy, ← map_neg]
    simp

/-- **The images of a graded Lagrangian submanifold** and their gradings. -/
theorem exists_isGradedLagrangian_image [FiniteDimensional ℂ W] (h : IsRegularFibre G Y)
    (hd : finrank ℂ E = d + finrank ℂ W) (hH : ContDiff ℝ ∞ H) (hη : IsVolumeFormOn Y η)
    (hV : IsGradedLagrangian Y η V θ) (hVc : IsClosed V) :
    ∃ Θ : E → ℝ → ℝ, ContinuousOn (uncurry Θ) (V ×ˢ Icc 0 1) ∧ (∀ y ∈ V, Θ y 0 = θ y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsGradedLagrangian Y η ((fun y => Φ (t, y)) '' V)
        fun y => Θ (Φ (-t, y)) t := by
  have hs (t : ℝ) : ContDiff ℝ ∞ fun y => Φ (t, y) :=
    hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hinv (t : ℝ) (y : E) : Φ (-t, Φ (t, y)) = y := by
    rw [← hΦ.add, neg_add_cancel, hΦ.zero]
  have hinj (t : ℝ) (y v : E) (hv : fderiv ℝ (fun y => Φ (t, y)) y v = 0) : v = 0 := by
    have h1 := (((hs (-t)).differentiable (by simp) _).hasFDerivAt.comp y
      ((hs t).differentiable (by simp) y).hasFDerivAt).unique
        ((hasFDerivAt_id y).congr_of_eventuallyEq (.of_forall (hinv t)))
    have h2 := DFunLike.congr_fun h1 v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h2
    exact h2.symm
  have himg (t : ℝ) := isSubmanifold_image_of_isCompact_preimage hV.2.1 (hs t)
    (LeftInverse.injective (g := fun y => Φ (-t, y)) (hinv t)).injOn
    (fun y _ v _ => hinj t y v) fun R => by
      have : ProperSpace E := FiniteDimensional.proper ℂ E
      have h1 : (fun y => Φ (t, y)) ⁻¹' Metric.closedBall 0 R =
          (fun y => Φ (-t, y)) '' Metric.closedBall 0 R :=
        (congrFun (image_eq_preimage_of_inverse (f := fun y => Φ (-t, y)) (g := fun y => Φ (t, y))
          (fun y => by simpa using hinv (-t) y) (hinv t)) _).symm
      rw [h1]
      exact ((isCompact_closedBall 0 R).image (hs (-t)).continuous).inter_left hVc
  have hmaps (t : ℝ) : (fun y => Φ (t, y)) '' V ⊆ Y :=
    image_subset_iff.2 fun y hy => hΦ.mem h t (hV.1 hy)
  have hω (t : ℝ) : ∀ y ∈ (fun y => Φ (t, y)) '' V, ∀ v ∈ tangent ((fun y => Φ (t, y)) '' V) y,
      ∀ w ∈ tangent ((fun y => Φ (t, y)) '' V) y, symplecticForm v w = 0 := by
    rintro _ ⟨y, hy, rfl⟩ v hv w hw
    rw [(himg t).2.2.1 y hy] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    have hYV := Submodule.span_mono (R := ℝ) (tangentConeAt_mono (x := y) (𝕜 := ℝ) hV.1)
    exact (hΦ.symplecticForm_eq h hH t (hV.1 hy) (hYV hv) (hYV hw)).trans (hV.2.2.1 y hy v hv w hw)
  have hfd : ContDiff ℝ ∞ fun p : ℝ × E => fderiv ℝ (fun y => Φ (p.1, y)) p.2 :=
    ContDiff.fderiv (f := fun (p : ℝ × E) y => Φ (p.1, y)) (n := ∞)
      (hΦ.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
        (by simp)
  have hvol : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, ∀ v : Fin d → E, LinearIndependent ℝ v →
      (∀ i, v i ∈ tangent ((fun y => Φ (t, y)) '' V) (Φ (t, y))) →
        (Φ (t, y), v) ∈ {p : E × (Fin d → E) | p.1 ∈ Y ∧ ∀ i, p.2 i ∈ tangent Y p.1} ∧
          η (Φ (t, y)) v ≠ 0 := fun t _ y hy v hv hvT => by
    have h1 (i) : v i ∈ tangent Y (Φ (t, y)) :=
      Submodule.span_mono (tangentConeAt_mono (hmaps t)) (hvT i)
    have h2 : Φ (t, y) ∈ Y := hΦ.mem h t (hV.1 hy)
    exact ⟨⟨h2, h1⟩, h.apply_ne_zero hd hη h2 hv h1 fun i j =>
      hω t _ (mem_image_of_mem _ hy) _ (hvT i) _ (hvT j)⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := exists_continued_grading_of_tangent hV.2.1 zero_le_one
    (f := fun t y => Φ (t, y)) (fun t _ y _ v _ => hinj t y v) (fun t _ y hy => (himg t).2.2.1 y hy)
    hΦ.contDiff.continuous.continuousOn hfd.continuous.continuousOn hη.1 hvol hV.2.2.2.2.1 (by
      have h1 : (fun y => Φ (0, y)) = id := funext hΦ.zero
      simpa [h1, hΦ.zero] using hV.2.2.2.2.2)
  obtain ⟨k, hk, hkV⟩ := exists_contDiff_primitive hV hVc
  refine ⟨Θ, hΘ, hΘ0, fun t ht => ⟨hmaps t, (himg t).1, hω t, ?_, ?_, ?_⟩⟩
  · obtain ⟨k', hk', hkV'⟩ := hΦ.exists_primitive_image h hH t hV.1 hk hkV
    exact ⟨univ, k', isOpen_univ, subset_univ _, hk'.contDiffOn, hkV'⟩
  · refine hΘ.comp (f := fun y => (Φ (-t, y), t)) ((hs (-t)).continuous.prodMk
      continuous_const).continuousOn ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_of_eq_of_mem (hinv t y) hy, ht⟩
  · rintro _ ⟨y, hy, rfl⟩
    simp only [hinv]
    exact hΘp y hy t ht

end SeidelSmith.IsLevelFlow
