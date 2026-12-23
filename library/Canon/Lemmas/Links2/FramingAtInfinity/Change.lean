/-
Homotopies relative to infinity as families of changes of a framing.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Published2.FramingAtInfinity

/-!
# Homotopies of framings as families of changes of a framing

A framing of the complement of `∞` that is standard at infinity is any other one composed with a
smooth field `g` of endomorphisms of `ℝ³` of positive determinant that is one near `∞`.  A homotopy
relative to infinity becomes a smooth family of such fields that begins with one.

## Main results

* `Published2.FramingAtInfinity.isHomotopic_iff_exists_change`.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Published2.FramingAtInfinity

open Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M}
  {τ₀ τ₁ τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {r : ℝ}
  {F : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A smooth family of frames reads smoothly in a chart. -/
theorem contMDiffAt_readFrame_family {t₀ : ℝ} {x : M}
    (hF : ∀ v, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun q : ℝ × M => (⟨q.2, F q.1 q.2 v⟩ : TangentBundle (𝓡 3) M)) (t₀, x)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EndThree) ∞
      (fun q : ℝ × M => readFrame (F q.1) x q.2) (t₀, x) := by
  have hcol : ∀ j, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, VecThree) ∞
      (fun q : ℝ × M => readFrame (F q.1) x q.2 (EuclideanSpace.single j 1)) (t₀, x) := fun j =>
    ((Bundle.contMDiffAt_totalSpace).1 (hF (EuclideanSpace.single j 1))).2
  have hsum : (fun q : ℝ × M => readFrame (F q.1) x q.2) =
      fun q => ∑ j, ContinuousLinearMap.smulRightL ℝ VecThree VecThree (EuclideanSpace.proj j)
        (readFrame (F q.1) x q.2 (EuclideanSpace.single j 1)) := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [map_sum]
  rw [hsum]
  exact ContMDiffAt.sum fun j _ => (ContinuousLinearMap.smulRightL ℝ VecThree VecThree
    (EuclideanSpace.proj j)).contDiff.comp_contMDiffAt (hcol j)

/-- The frames of a three-manifold are invertible in every chart. -/
theorem isUnit_readFrame {x y : M} (hy : y ∈ (extChartAt (𝓡 3) x).source) :
    IsUnit (readFrame τ x y) := by
  have hi : Function.Injective (readFrame τ x y) := fun a b hab => by
    have := congrArg (tangentCoordChange (𝓡 3) x y y) hab
    simp only [readFrame, ContinuousLinearMap.comp_apply] at this
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y),
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y)] at this
    exact (τ y).injective this
  exact isUnit_of_bijective
    ⟨hi, LinearMap.surjective_of_injective (f := (readFrame τ x y : VecThree →ₗ[ℝ] VecThree)) hi⟩

/-- The change from a frame to a smooth family of frames is smooth. -/
theorem contMDiff_endRatio_family [T1Space M] (hτ : IsStandardAtInfinity o e r τ)
    (hs : ∀ t, IsStandardAtInfinity o e r (F t))
    (hF : ∀ v, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun q : ℝ × M => (⟨q.2, F q.1 q.2 v⟩ : TangentBundle (𝓡 3) M)) {q | q.2 ≠ e 0}) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EndThree) ∞
      fun q : ℝ × M => endRatio e τ (F q.1) q.2 := by
  rintro ⟨t, x⟩
  rcases eq_or_ne x (e 0) with rfl | hx
  · refine (contMDiffAt_const (c := (1 : EndThree))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd (X := ℝ)).continuousAt.preimage_mem_nhds
      (image_ball_mem_nhds hτ.1 hτ.2.1)] with q ⟨w, hw, hq⟩
    rw [← hq]
    exact endRatio_eq_one hτ (hs q.1) (mem_ball_zero_iff.1 hw)
  · have hn : {q : ℝ × M | q.2 ≠ e 0} ∈ 𝓝 (t, x) :=
      (isOpen_compl_singleton.preimage continuous_snd).mem_nhds hx
    have h0 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EndThree) ∞
        (fun q : ℝ × M => readFrame τ x q.2) (t, x) :=
      (contMDiffAt_readFrame hτ.2.2.2.1 isOpen_compl_singleton hx).comp (t, x) contMDiffAt_snd
    obtain ⟨U, hU⟩ := isUnit_readFrame (τ := τ) (mem_extChartAt_source (I := 𝓡 3) x)
    have hi : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EndThree) ∞
        (fun q : ℝ × M => Ring.inverse (readFrame τ x q.2)) (t, x) :=
      ContDiffAt.comp_contMDiffAt (x := (t, x)) (f := fun q : ℝ × M => readFrame τ x q.2)
        (hU ▸ contDiffAt_ringInverse ℝ U) h0
    refine (hi.clm_comp
      (contMDiffAt_readFrame_family fun v => (hF v).contMDiffAt hn)).congr_of_eventuallyEq ?_
    filter_upwards [hn, continuous_snd.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) x)] with q hq hy
    have hmul : readFrame (F q.1) x q.2 = readFrame τ x q.2 * frameRatio τ (F q.1) q.2 :=
      ContinuousLinearMap.ext fun v => by
        show tangentCoordChange (𝓡 3) q.2 x q.2 (F q.1 q.2 v) =
          tangentCoordChange (𝓡 3) q.2 x q.2 (τ q.2 ((τ q.2).symm (F q.1 q.2 v)))
        rw [LinearEquiv.apply_symm_apply]
    show endRatio e τ (F q.1) q.2 = Ring.inverse (readFrame τ x q.2) * readFrame (F q.1) x q.2
    rw [endRatio_of_ne hq, hmul, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_readFrame hy),
      one_mul]

/-- The value of a framing at infinity plays no part in its being standard there. -/
theorem isStandardAtInfinity_congr (h : IsStandardAtInfinity o e r τ₀)
    (h' : ∀ p, p ≠ e 0 → τ₀ p = τ₁ p) : IsStandardAtInfinity o e r τ₁ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.congr fun _ p hp => by rw [h' p hp],
    fun p hp => (h' p hp) ▸ h.2.2.2.2.1 p hp, fun w hw hwr v => by
      rw [← h' _ (ne_zero_of_standard h.1 h.2.2.1 hw hwr)]
      exact h.2.2.2.2.2 w hw hwr v⟩

/-- **A homotopy relative to infinity is a smooth family of changes** of the first framing that are
one near infinity and begin with one. -/
theorem isHomotopic_iff_exists_change [T1Space M] :
    IsHomotopic o e τ₀ τ₁ ↔ ∃ r, IsStandardAtInfinity o e r τ₀ ∧ ∃ g : ℝ → M → EndThree,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EndThree) ∞ (fun q : ℝ × M => g q.1 q.2) ∧
      (∀ t x, 0 < (g t x).det) ∧ (∀ t w, ‖w‖ < r → g t (e w) = 1) ∧ (∀ x, g 0 x = 1) ∧
      ∀ p, p ≠ e 0 → frameMul τ₀ (g 1) p = τ₁ p := by
  constructor
  · rintro ⟨r, F, hs, hF, hend⟩
    have h0 := isStandardAtInfinity_congr (hs 0) fun p hp => (hend p hp).1
    refine ⟨r, h0, fun t => endRatio e τ₀ (F t), contMDiff_endRatio_family h0 hs hF,
      fun t => det_endRatio_pos h0 (hs t), fun t w => endRatio_eq_one h0 (hs t), fun x => ?_,
      fun p hp => (frameMul_endRatio hp).trans (hend p hp).2⟩
    rcases eq_or_ne x (e 0) with rfl | hx
    · exact if_pos rfl
    · refine (endRatio_of_ne hx).trans (ContinuousLinearMap.ext fun v => ?_)
      rw [frameRatio_apply, (hend x hx).1, LinearEquiv.symm_apply_apply]
      rfl
  · rintro ⟨r, h0, g, hg, hdet, h1, hg0, hend⟩
    have hgt : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (g t) := fun t =>
      hg.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨r, fun t => frameMul τ₀ (g t), fun t => isStandardAtInfinity_frameMul h0 (hgt t)
      (hdet t) (h1 t), fun v => ?_, fun p hp => ⟨frameMul_eq_self (hg0 p), hend p hp⟩⟩
    rintro ⟨t, x⟩ hx
    refine ((Bundle.contMDiffAt_totalSpace).2 ⟨contMDiffAt_snd, ?_⟩).contMDiffWithinAt
    have hr : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EndThree) ∞
        (fun q : ℝ × M => readFrame τ₀ x q.2) (t, x) :=
      (contMDiffAt_readFrame h0.2.2.2.1 isOpen_compl_singleton hx).comp (t, x) contMDiffAt_snd
    have hv := (hg (t, x)).clm_apply (contMDiffAt_const (c := v))
    refine (hr.clm_apply hv).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show tangentCoordChange (𝓡 3) q.2 x q.2 (frameMul τ₀ (g q.1) q.2 v) =
      tangentCoordChange (𝓡 3) q.2 x q.2 (τ₀ q.2 (g q.1 q.2 v))
    rw [frameMul_apply τ₀ _ (bijective_of_det_pos (hdet q.1 q.2))]

end Published2.FramingAtInfinity
