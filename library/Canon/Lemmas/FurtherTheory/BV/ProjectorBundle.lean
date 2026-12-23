/-
Bundles of fields as graded vector bundles.
-/
import Canon.Lemmas.FurtherTheory.BV.BundleFields
import Mathlib.LinearAlgebra.Trace

/-!
# Bundles of fields are graded vector bundles

The images of a smooth field of projectors of constant rank are the fibres of a smooth vector
bundle.  So the fibres of a bundle of fields over a connected manifold are a graded smooth vector
bundle.

## Main results

* `FurtherTheory.exists_vectorBundleCore`: the bundle of the images.
* `FurtherTheory.exists_isRealisation`: bundles of fields are graded vector bundles.
-/

open Set Bundle Module
open scoped Manifold ContDiff Topology Matrix
open BVTheory

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section Projectors

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : M → W →L[ℝ] W}

/-- The rank of a continuous field of projectors on a connected space is constant. -/
theorem exists_finrank_range_eq [PreconnectedSpace M] (hQ : Continuous Q)
    (h2 : ∀ x, IsIdempotentElem (Q x)) : ∃ r, ∀ x, finrank ℝ (Q x).range = r := by
  have htr : ∀ x, LinearMap.trace ℝ W (Q x) = finrank ℝ (Q x).range := fun x =>
    (LinearMap.IsIdempotentElem.isProj_range (Q x : W →ₗ[ℝ] W)
      (congrArg ContinuousLinearMap.toLinearMap (h2 x))).trace
  have hc : Continuous fun x => finrank ℝ (Q x).range := by
    refine Nat.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have h := ((LinearMap.trace ℝ W ∘ₗ
      ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional).comp hQ
    exact h.congr htr
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  · exact ⟨_, fun x => PreconnectedSpace.constant inferInstance hc (y := x₀)⟩

/-- A vector in the image of a projector `q` is found from its coordinates in the frame `q ∘ B`. -/
theorem frame_inverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {q : W →L[ℝ] W} {B : F →L[ℝ] W} {L : W →L[ℝ] F}
    (hF : finrank ℝ q.range = finrank ℝ F) (hu : IsUnit (L ∘L q ∘L B)) {w : W} (hw : q w = w) :
    q (B (Ring.inverse (L ∘L q ∘L B) (L w))) = w := by
  have hinv : ∀ v, Ring.inverse (L ∘L q ∘L B) (L (q (B v))) = v := fun v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) v
  let f : F →ₗ[ℝ] q.range := (q ∘L B : F →ₗ[ℝ] W).codRestrict _ fun v => ⟨B v, rfl⟩
  have hf : Function.Injective f := fun v v' h => by
    have h1 : q (B v) = q (B v') := congrArg Subtype.val h
    rw [← hinv v, h1, hinv]
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hF.symm).1 hf
    ⟨w, w, hw⟩
  have hv' : q (B v) = w := congrArg Subtype.val hv
  rw [← hv', hinv]

/-- **The images of a smooth field of projectors are the fibres of a smooth vector bundle.** -/
theorem exists_vectorBundleCore {r : ℕ} (hQ : ContMDiff (𝓡 n) 𝓘(ℝ, W →L[ℝ] W) ∞ Q)
    (h2 : ∀ x, IsIdempotentElem (Q x)) (hr : ∀ x, finrank ℝ (Q x).range = r) :
    ∃ (Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin r)) M) (Φ : ∀ x, Z.Fiber x →ₗ[ℝ] W),
      Z.IsContMDiff (𝓡 n) ∞ ∧ IsSmoothFibreMap (F := EuclideanSpace ℝ (Fin r)) n Φ ∧
        (∀ x, Function.Injective (Φ x)) ∧ ∀ x w, w ∈ range (Φ x) ↔ Q x w = w := by
  let F := EuclideanSpace ℝ (Fin r)
  have hF : ∀ x, finrank ℝ (Q x).range = finrank ℝ F := fun x => by
    rw [hr, finrank_euclideanSpace_fin]
  have hQQ : ∀ x w, Q x (Q x w) = Q x w := fun x w => DFunLike.congr_fun (h2 x) w
  -- frames of the images at the points themselves
  have h : ∀ i, ∃ (B : F →L[ℝ] W) (L : W →L[ℝ] F), L ∘L Q i ∘L B = 1 := fun i => by
    let e : (Q i).range ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ (hF i)
    refine ⟨((Q i).range.subtype ∘ₗ e.symm.toLinearMap).toContinuousLinearMap,
      (e.toLinearMap ∘ₗ (Q i : W →ₗ[ℝ] W).rangeRestrict).toContinuousLinearMap, ?_⟩
    ext1 v
    have h1 : Q i (e.symm v : W) = e.symm v := by
      obtain ⟨w, hw⟩ := (e.symm v).2
      rw [← hw]
      exact hQQ i w
    have h2 : (Q i : W →ₗ[ℝ] W).rangeRestrict (Q i (e.symm v)) = e.symm v :=
      Subtype.ext ((congrArg (Q i) h1).trans h1)
    exact (congrArg e h2).trans (e.apply_symm_apply v)
  choose B L hBL using h
  let G : M → M → F →L[ℝ] F := fun i x => L i ∘L Q x ∘L B i
  have hG : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, F →L[ℝ] F) ∞ (G i) := fun i =>
    contMDiff_const.clm_comp (hQ.clm_comp contMDiff_const)
  have hinv : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun x => Ring.inverse (G i x))
      {x | IsUnit (G i x)} := fun i x hx => by
    obtain ⟨u, hu⟩ : IsUnit (G i x) := hx
    have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at h1
    exact (h1.comp_contMDiffAt (hG i x)).contMDiffWithinAt
  have hA : ∀ i j, ContMDiffOn (𝓡 n) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun x => Ring.inverse (G j x) ∘L L j ∘L Q x ∘L B i) {x | IsUnit (G j x)} := fun i j =>
    (hinv j).clm_comp (contMDiff_const.clm_comp (hQ.clm_comp contMDiff_const)).contMDiffOn
  have key : ∀ j x, IsUnit (G j x) → ∀ w, Q x w = w →
      Q x (B j (Ring.inverse (G j x) (L j w))) = w := fun j x hu w hw =>
    frame_inverse (hF x) hu hw
  have hself : ∀ i x, IsUnit (G i x) → ∀ v, Ring.inverse (G i x) (L i (Q x (B i v))) = v :=
    fun i x hu v => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) v
  have hone : ∀ x, IsUnit (G x x) := fun x => (congrArg IsUnit (hBL x)).mpr isUnit_one
  let Z : VectorBundleCore ℝ M F M :=
    { baseSet i := {x | IsUnit (G i x)}
      isOpen_baseSet i := Units.isOpen.preimage (hG i).continuous
      indexAt := id
      mem_baseSet_at := hone
      coordChange i j x := Ring.inverse (G j x) ∘L L j ∘L Q x ∘L B i
      coordChange_self i x hx v := hself i x hx v
      continuousOn_coordChange i j := (hA i j).continuousOn.mono inter_subset_right
      coordChange_comp i j k x hx v :=
        congrArg (fun w => Ring.inverse (G k x) (L k w)) (key j x hx.1.2 _ (hQQ x (B i v))) }
  have hZ : Z.IsContMDiff (𝓡 n) ∞ := ⟨fun i j => (hA i j).mono inter_subset_right⟩
  refine ⟨Z, fun x => (Q x ∘L B x : F →ₗ[ℝ] W), hZ, fun p => ?_, fun x v v' h => ?_,
    fun x w => ⟨?_, fun hw => ⟨_, key x x (hone x) w hw⟩⟩⟩
  · have : MemTrivializationAtlas (Z.localTriv p.proj) := ⟨p.proj, rfl⟩
    have h1 := ((Trivialization.contMDiffOn (IB := 𝓡 n) (n := ∞) (Z.localTriv p.proj)).contMDiffAt
      ((Z.localTriv p.proj).open_source.mem_nhds
        ((Z.localTriv p.proj).mem_source.2 (hone p.proj)))).snd
    refine (((hQ.comp (contMDiff_proj Z.Fiber)).contMDiffAt (x := p)).clm_apply
      ((contMDiffAt_const (c := B p.proj)).clm_apply h1)).congr_of_eventuallyEq ?_
    filter_upwards [((FiberBundle.continuous_proj F Z.Fiber).tendsto p).eventually
      ((Z.isOpen_baseSet p.proj).mem_nhds (hone p.proj))] with q hq
    exact (key p.proj q.proj hq _ (hQQ q.proj (B q.proj q.2))).symm
  · exact (hself x x (hone x) v).symm.trans
      ((congrArg (fun w => Ring.inverse (G x x) (L x w)) h).trans (hself x x (hone x) v'))
  · rintro ⟨v, rfl⟩
    exact hQQ x (B x v)

end Projectors

/-- **Bundles of fields are graded vector bundles.**  Over a connected manifold the fibres of a
bundle of fields are the fibres of a graded smooth vector bundle. -/
theorem exists_isRealisation [PreconnectedSpace M] (E : FieldBundle n M) :
    ∃ (r : range E.degree → ℕ)
      (Z : ∀ d, VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin (r d))) M)
      (Φ : ∀ d x, (Z d).Fiber x →ₗ[ℝ] Fin E.size → ℝ), (∀ d, (Z d).IsContMDiff (𝓡 n) ∞) ∧
        IsRealisation (ι := range E.degree) (F := fun d => EuclideanSpace ℝ (Fin (r d)))
          Subtype.val E Φ := by
  let P : ℤ → M → Fin E.size → Fin E.size → ℝ := fun d x a b =>
    if E.degree a = d then E.proj x a b else 0
  let L : (Fin E.size → Fin E.size → ℝ) →ₗ[ℝ] (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap ∘ₗ
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hL : ∀ d x w a, L (P d x) w a = if E.degree a = d then (E.proj x *ᵥ w) a else 0 := by
    intro d x w a
    show ∑ b, P d x a b * w b = _
    by_cases h : E.degree a = d
    · simp only [P, if_pos h]
      rfl
    · simp [P, h]
  have hsmooth : ∀ d, ContMDiff (𝓡 n) 𝓘(ℝ, (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ)) ∞
      fun x => L (P d x) := fun d => by
    refine L.toContinuousLinearMap.contMDiff.comp
      (contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b => ?_)
    by_cases h : E.degree a = d
    · simpa only [P, if_pos h] using E.contMDiff_proj a b
    · simpa only [P, if_neg h] using contMDiff_const
  -- the projector takes each degree to itself
  have hdeg : ∀ x w w' a, (∀ b, E.degree b = E.degree a → w b = w' b) →
      (E.proj x *ᵥ w) a = (E.proj x *ᵥ w') a := fun x w w' a h => by
    show ∑ b, E.proj x a b * w b = ∑ b, E.proj x a b * w' b
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : E.degree a = E.degree b
    · rw [h b hb.symm]
    · simp [E.proj_eq_zero x a b hb]
  have hfix : ∀ d x w, L (P d x) w = w ↔ E.proj x *ᵥ w = w ∧ ∀ a, E.degree a ≠ d → w a = 0 := by
    refine fun d x w => ⟨fun h => ?_, fun h => funext fun a => ?_⟩
    · have h0 : ∀ a, E.degree a ≠ d → w a = 0 := fun a ha => by
        rw [← h, hL, if_neg ha]
      refine ⟨funext fun a => ?_, h0⟩
      by_cases ha : E.degree a = d
      · conv_rhs => rw [← h, hL, if_pos ha]
      · rw [h0 a ha, hdeg x w 0 a fun b hb => h0 b (hb ▸ ha), Matrix.mulVec_zero, Pi.zero_apply]
    · rw [hL, h.1]
      split_ifs with ha
      exacts [rfl, (h.2 a ha).symm]
  have hidem : ∀ d x, IsIdempotentElem (L (P d x)) := fun d x => by
    refine ContinuousLinearMap.ext fun w => funext fun a => ?_
    show L (P d x) (L (P d x) w) a = _
    rw [hL, hL]
    refine ite_congr rfl (fun ha => ?_) fun _ => rfl
    rw [hdeg x _ (E.proj x *ᵥ w) a fun b hb => by rw [hL, if_pos (hb.trans ha)],
      Matrix.mulVec_mulVec, E.proj_mul_proj]
  choose r hr using fun d => exists_finrank_range_eq (hsmooth d).continuous (hidem d)
  choose Z Φ hZ hΦ hinj hrange using fun d => exists_vectorBundleCore (hsmooth d) (hidem d) (hr d)
  exact ⟨fun d => r d, fun d => Z d, fun d => Φ d, fun d => hZ d,
    { smooth := fun d => hΦ d
      injective := fun d => hinj d
      mem_range_iff := fun d x w => (hrange d x w).trans (hfix d x w)
      exists_degree := fun a => ⟨⟨_, a, rfl⟩, rfl⟩ }⟩

end FurtherTheory
