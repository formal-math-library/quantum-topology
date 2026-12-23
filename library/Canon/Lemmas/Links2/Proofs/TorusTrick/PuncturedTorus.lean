import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Immersion

/-!
# The immersion of the three-torus without a cube

The torus trick needs an immersion of the three-torus without a cube in three-space. One proof of
the library writes such a map by a formula in three angles, `Canon.Smoothing.immersion ε`. Here it
is shown to be what its name says, in the sense of Mathlib: the formula does not change under whole
turns of the angles, and for every small `ε` the map which it gives on the three-torus `ℝ³ / ℤ³`
without a cube `[δ, 1 - δ]³` is an immersion of manifolds, `Manifold.IsImmersion`.
-/

open Set Real Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.TorusTrick

/-- The three-torus without the closed cube `[δ, 1 - δ]³`, an open part of it. -/
def cubeComplement (δ : ℝ) : TopologicalSpace.Opens (FlatTorus 3) where
  carrier := (FlatTorus.proj '' {x | ∀ i, x i ∈ Icc δ (1 - δ)})ᶜ
  is_open' := by
    have h : IsCompact {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Icc δ (1 - δ)} := by
      convert (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
        (isCompact_univ_pi fun _ : Fin 3 => (isCompact_Icc : IsCompact (Icc δ (1 - δ)))) using 1
      ext x
      exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
    exact (h.image FlatTorus.continuous_proj).isClosed.isOpen_compl

/-- The map of the three-torus by the formula of the proof. -/
def torusMap (ε : ℝ) (q : FlatTorus 3) : Fin 3 → ℝ :=
  Canon.Smoothing.immersion ε fun i => 2 * π * FlatTorus.lift q i

/-- The map of the torus, read on the space of angles, is the formula itself. -/
theorem torusMap_proj (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    torusMap ε (FlatTorus.proj x) = Canon.Smoothing.immersion ε fun i => 2 * π * x i := by
  have h := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (FlatTorus.proj x)).symm
  choose k hk using h
  rw [torusMap, ← Canon.Smoothing.immersion_add_period ε (fun i => 2 * π * x i) k]
  congr 1
  funext i
  simp only [Pi.add_apply, ← hk i]
  ring

/-- A point outside the cube has a coordinate whose cosine is large. -/
theorem exists_lt_cos {δ : ℝ} (h1 : δ ≤ 1 / 2) {q : FlatTorus 3} (hq : q ∈ cubeComplement δ) :
    ∃ i, cos (2 * π * δ) < cos (2 * π * FlatTorus.lift q i) := by
  by_contra! h
  refine hq ⟨FlatTorus.lift q, fun i => ?_, FlatTorus.proj_lift _⟩
  have hI : FlatTorus.lift q i ∈ Ico (0 : ℝ) 1 :=
    have h := (AddCircle.equivIco (1 : ℝ) 0 (q i)).2
    ⟨h.1, h.2.trans_eq (zero_add 1)⟩
  have hπ := pi_pos
  constructor
  · by_contra! hlt
    exact (h i).not_gt (cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [hI.1]) (by nlinarith)
      (by nlinarith))
  · by_contra! hlt
    refine (h i).not_gt ?_
    rw [show cos (2 * π * FlatTorus.lift q i) = cos (2 * π * (1 - FlatTorus.lift q i)) by
      rw [mul_sub, mul_one, cos_two_pi_sub]]
    exact cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [hI.2]) (by nlinarith) (by nlinarith)

/-- The formula as a map of Euclidean space. -/
theorem hasFDerivAt_immersion {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : ContDiffAt ℝ ∞ (Canon.Smoothing.immersion ε) (fun i => 2 * π * x i))
    (hd : 0 < (fderiv ℝ (Canon.Smoothing.immersion ε) (fun i => 2 * π * x i)).det) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) =>
        Canon.Smoothing.immersion ε fun i => 2 * π * y i) x ∧
      Function.Injective (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        Canon.Smoothing.immersion ε fun i => 2 * π * y i) x) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    (2 * π) • (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))
  have hL : Function.Injective L := fun y z h => by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).injective ?_
    exact smul_right_injective _ (mul_pos two_pos pi_pos).ne' h
  refine ⟨ContDiffAt.comp (g := Canon.Smoothing.immersion ε) x h L.contDiff.contDiffAt, ?_⟩
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      Canon.Smoothing.immersion ε fun i => 2 * π * y i)
      ((fderiv ℝ (Canon.Smoothing.immersion ε) (L x)).comp L) x :=
    HasFDerivAt.comp (g := Canon.Smoothing.immersion ε) x
      (h.differentiableAt (by simp)).hasFDerivAt L.hasFDerivAt
  rw [hc.fderiv]
  have hu : IsUnit (LinearMap.det (fderiv ℝ (Canon.Smoothing.immersion ε) (L x)).toLinearMap) :=
    isUnit_iff_ne_zero.2 (ne_of_gt hd)
  exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hu)).1.comp hL

/-- Where the formula is regular, its map of the torus is smooth with an injective differential. -/
theorem contMDiffAt_torusMap {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : ContDiffAt ℝ ∞ (Canon.Smoothing.immersion ε) (fun i => 2 * π * x i))
    (hd : 0 < (fderiv ℝ (Canon.Smoothing.immersion ε) (fun i => 2 * π * x i)).det) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (torusMap ε) (FlatTorus.proj x) ∧
      Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (torusMap ε) (FlatTorus.proj x)) := by
  obtain ⟨hg, hinj⟩ := hasFDerivAt_immersion h hd
  rw [← funext (torusMap_proj ε)] at hg hinj
  have hp := FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞ x
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (torusMap ε) (FlatTorus.proj x) := by
    have hx : hp.localInverse (FlatTorus.proj x) = x :=
      hp.localInverse_left_inv hp.localInverse_mem_target
    refine (ContMDiffAt.comp (g := torusMap ε ∘ FlatTorus.proj) (FlatTorus.proj x)
      (by rw [hx]; exact hg.contMDiffAt) hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hp.localInverse_eventuallyEq_right] with q hq
    exact congrArg (torusMap ε) hq.symm
  refine ⟨hs, ?_⟩
  have hm := mfderiv_comp x (hs.mdifferentiableAt (by simp))
    ((FlatTorus.contMDiff_proj 1 x).mdifferentiableAt one_ne_zero)
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at hm
  exact fun v w hvw => hinj (by
    have hv := DFunLike.congr_fun hm v
    have hw := DFunLike.congr_fun hm w
    exact hv.trans (hvw.trans hw.symm))

/-- For every small `ε` there is a cube such that the formula of the proof is an immersion of the
three-torus without that cube in three-space, in the sense of Mathlib. -/
theorem exists_isImmersion_torusMap : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      IsImmersion (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : cubeComplement δ => torusMap ε q := by
  obtain ⟨e, he, hJ⟩ := Canon.Smoothing.exists_planeJacobian_pos
  refine ⟨e / 2, half_pos he, fun ε hε hlt => ?_⟩
  have h2 : ∀ c s C W : ℝ, c ^ 2 + s ^ 2 = 1 → C ^ 2 + W ^ 2 = 1 →
      (1 - c) * (1 - C) < 2 * ε → 0 < Canon.Smoothing.planeJacobian c s C W :=
    fun c s C W h H hm => hJ c s C W h H (by linarith)
  obtain ⟨r, hr, hrπ, hthick⟩ := Canon.Smoothing.exists_det_fderiv_thicken_pos hε h2
  have hcos : 0 < ε * (1 - cos r) := mul_pos hε (by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hrπ.le hr
    rw [cos_zero] at this
    linarith)
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (1 - cos (2 * π * δ)) * 4 < ε * (1 - cos r) := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - cos (2 * π * δ)) * 4 < ε * (1 - cos r) := by
      refine nhdsWithin_le_nhds ((continuous_const.sub (by fun_prop)).mul
        continuous_const |>.continuousAt.eventually_lt continuousAt_const ?_)
      simpa using hcos
    obtain ⟨δ, hδ, hI⟩ := (h.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨δ, hI.1, hI.2, hδ⟩
  have key : ∀ q ∈ cubeComplement δ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (torusMap ε) q ∧
        Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (torusMap ε) q) := fun q hq => by
    obtain ⟨i, hi⟩ := exists_lt_cos hδ1.le hq
    have hb : ∀ j, 0 ≤ 1 - cos (2 * π * FlatTorus.lift q j) ∧
        1 - cos (2 * π * FlatTorus.lift q j) ≤ 2 := fun j =>
      ⟨by linarith [cos_le_one (2 * π * FlatTorus.lift q j)],
        by linarith [neg_one_le_cos (2 * π * FlatTorus.lift q j)]⟩
    have hlt : (1 - cos (2 * π * FlatTorus.lift q 0)) * (1 - cos (2 * π * FlatTorus.lift q 1)) *
        (1 - cos (2 * π * FlatTorus.lift q 2)) < ε * (1 - cos r) := by
      have h4 : ∀ a b c : ℝ, 0 ≤ a → a < 1 - cos (2 * π * δ) → 0 ≤ b ∧ b ≤ 2 → 0 ≤ c ∧ c ≤ 2 →
          a * b * c < ε * (1 - cos r) := fun a b c ha ha' hb hc => by
        refine lt_of_le_of_lt ?_ hδ
        rw [mul_assoc]
        exact mul_le_mul ha'.le (by nlinarith [hb.1, hb.2, hc.1, hc.2]) (mul_nonneg hb.1 hc.1)
          (ha.trans ha'.le)
      have hi' := sub_lt_sub_left hi 1
      fin_cases i
      · exact h4 _ _ _ (hb 0).1 hi' (hb 1) (hb 2)
      · rw [mul_comm (1 - cos (2 * π * FlatTorus.lift q 0))]
        exact h4 _ _ _ (hb 1).1 hi' (hb 0) (hb 2)
      · rw [mul_comm, ← mul_assoc]
        exact h4 _ _ _ (hb 2).1 hi' (hb 0) (hb 1)
    have h := Canon.Smoothing.immersion_regular hε h2 hr hrπ hthick
      (x := fun i => 2 * π * FlatTorus.lift q i) hlt
    exact FlatTorus.proj_lift q ▸ contMDiffAt_torusMap h.1 h.2
  refine ⟨δ, hδ0, hδ1, isImmersion_of_injective_mfderiv (E := EuclideanSpace ℝ (Fin 3))
    (E'' := Fin 3 → ℝ) (M := cubeComplement δ) (N := Fin 3 → ℝ) (n := ∞) (by simp)
    (fun q => ?_) fun q => ?_⟩
  · exact (key q q.2).1.comp q contMDiff_subtype_val.contMDiffAt
  · have hm := mfderiv_comp q ((key q q.2).1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 3) (n := 1)
        (U := cubeComplement δ)).contMDiffAt.mdifferentiableAt one_ne_zero)
    have hi := ((IsImmersion.of_opens (I := 𝓡 3) (n := ∞) (cubeComplement δ)).injective_mfderiv
      (by simp) q)
    exact hm ▸ (key q q.2).2.comp hi

end Published2.Links.TorusTrick
