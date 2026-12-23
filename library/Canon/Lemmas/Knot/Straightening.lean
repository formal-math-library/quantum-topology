/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# A knot is locally straight

Near each of its points a knot of three-space is a coordinate line: there is a smooth open
embedding of `ℝ² × ℝ`, whose image contains the point, under which the knot is the line `0 × ℝ`.

## Main results

* `Knot.Link.eventually_exists_parameter`: near a point a knot consists of one small arc.
* `MicrolocalSheaf.exists_isSmoothOpenEmbedding`: the inverse function theorem, with whole spaces
  in place of small balls.
* `MicrolocalSheaf.exists_straightening_knot`: the coordinates that straighten a knot.
-/

open Set Metric OpenPartialHomeomorph KnotContact
open scoped Manifold Topology

/-- Near the point with parameter `t`, a knot consists of the points with parameters near `t`. -/
theorem Knot.Link.eventually_exists_parameter {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (K : Knot.Link I M 1) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (K 0 t), x ∈ K.carrier → ∃ s, |s| < δ ∧ K 0 (t + s) = x := by
  have := K.t2Space
  have hπ := Real.two_pi_pos
  have hA : IsClosed (K 0 '' Icc (t + δ / 2) (t - δ / 2 + 2 * Real.pi)) :=
    (isCompact_Icc.image (K.contMDiff 0).continuous).isClosed
  have ht : K 0 t ∉ K 0 '' Icc (t + δ / 2) (t - δ / 2 + 2 * Real.pi) := by
    rintro ⟨s, ⟨h₁, h₂⟩, hs⟩
    obtain ⟨-, k, hk⟩ := K.injective hs
    have h₃ : 0 < (k : ℝ) := pos_of_mul_pos_left (b := 2 * Real.pi) (by linarith) hπ.le
    have h₄ : (k : ℝ) < 1 := by nlinarith
    norm_cast at h₃ h₄
    omega
  filter_upwards [hA.isOpen_compl.mem_nhds ht] with x hx hxK
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxK
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨h₁, h₂⟩ := toIcoMod_mem_Ico hπ (t - δ / 2) u
  have hu : K 0 (toIcoMod hπ (t - δ / 2) u) = K 0 u := (K.periodic 0).sub_zsmul_eq _
  have h₃ : toIcoMod hπ (t - δ / 2) u < t + δ / 2 := by
    by_contra! h
    exact hx ⟨_, ⟨h, h₂.le⟩, hu⟩
  exact ⟨toIcoMod hπ (t - δ / 2) u - t, abs_lt.2 ⟨by linarith, by linarith⟩, by simpa using hu⟩

namespace MicrolocalSheaf

/-- A `C¹` map with invertible differential at the origin, restricted to a small product of balls,
is a smooth open embedding once the balls are identified with the whole spaces. -/
theorem exists_isSmoothOpenEmbedding {V W Z : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : V × W → Z}
    (hf : ContDiff ℝ 1 f) {L : (V × W) ≃L[ℝ] Z} (hL : HasFDerivAt f (L : V × W →L[ℝ] Z) 0)
    {U : Set (V × W)} (hU : U ∈ 𝓝 0) :
    ∃ δ > 0, (∀ v w, (univBall (0 : V) δ v, univBall (0 : W) δ w) ∈ U) ∧
      IsSmoothOpenEmbedding (𝓘(ℝ, V).prod 𝓘(ℝ, W)) 𝓘(ℝ, Z)
        fun p : V × W ↦ f (univBall (0 : V) δ p.1, univBall (0 : W) δ p.2) := by
  let φ := hf.contDiffAt.toOpenPartialHomeomorph f hL one_ne_zero
  have hφ : ⇑φ = f := hf.contDiffAt.toOpenPartialHomeomorph_coe hL one_ne_zero
  have hφ0 : φ.source ∈ 𝓝 0 := φ.open_source.mem_nhds
    (hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL one_ne_zero)
  have h' : ∀ᶠ p in 𝓝 (0 : V × W), ContDiffAt ℝ 1 φ.symm (f p) :=
    hf.continuous.continuousAt.eventually
      ((hf.contDiffAt.to_localInverse hL one_ne_zero).eventually (by simp))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h'.and hφ0).and hU)
  have hV : ∀ v, univBall (0 : V) δ v ∈ ball 0 δ := fun v ↦
    univBall_target (0 : V) hδ ▸ map_source _ (by simp)
  have hW : ∀ w, univBall (0 : W) δ w ∈ ball 0 δ := fun w ↦
    univBall_target (0 : W) hδ ▸ map_source _ (by simp)
  replace h : ∀ v w, _ := fun v w ↦ h (univBall (0 : V) δ v, univBall (0 : W) δ w) (by
    rw [← Prod.mk_zero_zero, ← ball_prod_same]
    exact ⟨hV v, hW w⟩)
  refine ⟨δ, hδ, fun v w ↦ (h v w).2, ?_, ?_, fun _ ↦ ⟨fun x ↦
    ((univBall (0 : V) δ).symm (φ.symm x).1, (univBall (0 : W) δ).symm (φ.symm x).2), ?_, ?_⟩⟩
  · have h₁ := (((univBall (0 : V) δ).prod (univBall (0 : W) δ)).trans φ).isOpenEmbedding
      (eq_univ_of_forall fun p ↦ ⟨by simp, (h p.1 p.2).1.2⟩)
    rwa [coe_trans, hφ] at h₁
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hf.comp ((contDiff_univBall.comp contDiff_fst).prodMk
      (contDiff_univBall.comp contDiff_snd))).contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    rintro _ ⟨⟨v, w⟩, rfl⟩
    have h₁ : φ.symm (f (univBall (0 : V) δ v, univBall (0 : W) δ w)) = _ :=
      hφ ▸ φ.left_inv (h v w).1.2
    refine (ContDiffAt.prodMk (ContDiffAt.comp _ ?_ (contDiffAt_fst.comp _ (h v w).1.1))
      (ContDiffAt.comp _ ?_ (contDiffAt_snd.comp _ (h v w).1.1))).contMDiffAt.contMDiffWithinAt
    · rw [Function.comp_apply, h₁]
      exact contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds (hV v))
    · rw [Function.comp_apply, h₁]
      exact contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds (hW w))
  · rintro ⟨v, w⟩
    simp only [← hφ, φ.left_inv (h v w).1.2]
    exact Prod.ext (left_inv _ (by simp)) (left_inv _ (by simp))

/-- Near each of its points a knot is straight in suitable coordinates. -/
theorem exists_straightening_knot (K : SpaceKnot) (t : ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin 2) × ℝ → Space,
      IsSmoothOpenEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g ∧
        K 0 t ∈ range g ∧ (∀ p, g p ∈ K.carrier ↔ p.1 = 0) ∧
          ∀ s : ℝ, ∃ t' c : ℝ, c ≠ 0 ∧ g (0, s) = K 0 t' ∧
            (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g (0, s) :
              EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] Space) (0, 1) = c • deriv (K 0) t' := by
  have hK : ContDiff ℝ 1 (K 0) := (K.contMDiff 0).contDiff.of_le (by simp)
  have hv : deriv (K 0) t ≠ 0 := fun h ↦ K.mfderiv_ne_zero 0 t <| by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring h
  -- linear coordinates in which the tangent is a coordinate axis
  obtain ⟨L, hL⟩ : ∃ L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] Space,
      L (0, 1) = deriv (K 0) t := by
    let L₀ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] Space := .ofFinrankEq (by simp)
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := L₀ (0, 1)) (y := deriv (K 0) t) (by simp) hv
    exact ⟨L₀.trans A, hA⟩
  let f : EuclideanSpace ℝ (Fin 2) × ℝ → Space := fun p ↦ K 0 (t + p.2) + L (p.1, 0)
  have hf : ContDiff ℝ 1 f := (hK.comp (contDiff_const.add contDiff_snd)).add
    (L.contDiff.comp (contDiff_fst.prodMk contDiff_const))
  have hf0 : f 0 = K 0 t := by simp [f]
  have hfL : HasFDerivAt f (L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] Space) 0 := by
    have h : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ t + p.2) (.snd ℝ _ _) 0 :=
      hasFDerivAt_snd.const_add t
    refine (((hK.differentiable one_ne_zero _).hasDerivAt.hasFDerivAt.comp 0 h).add
      (L.hasFDerivAt.comp 0 (hasFDerivAt_fst.prodMk (hasFDerivAt_const 0 _)))).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [← hL, ← map_smul, ← map_add]
  -- near the origin only the points of the axis lie on the knot
  have hU : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2) × ℝ), f p ∈ K.carrier → p.1 = 0 := by
    let φ := hf.contDiffAt.toOpenPartialHomeomorph f hfL one_ne_zero
    have hφ0 : φ.source ∈ 𝓝 0 := φ.open_source.mem_nhds
      (hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfL one_ne_zero)
    obtain ⟨ε, hε, hεφ⟩ := Metric.mem_nhds_iff.1 hφ0
    have h := K.eventually_exists_parameter t hε
    rw [← hf0] at h
    filter_upwards [hf.continuous.continuousAt.eventually h, hφ0] with p hp hpφ hpK
    obtain ⟨s, hs, hsp⟩ := hp hpK
    have hq : ((0, s) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ φ.source :=
      hεφ (by simpa [← ball_prod_same, hε] using hs)
    rw [φ.injOn hpφ hq (by simp [φ, f, ← hsp])]
  obtain ⟨δ, hδ, hδU, hg⟩ := exists_isSmoothOpenEmbedding hf hfL hU
  have h0 : univBall (0 : EuclideanSpace ℝ (Fin 2)) δ 0 = 0 := univBall_apply_zero _ _
  have hb : Differentiable ℝ (univBall (0 : ℝ) δ) := contDiff_univBall.differentiable one_ne_zero
  have hgK : ∀ s, f (univBall (0 : EuclideanSpace ℝ (Fin 2)) δ 0, univBall (0 : ℝ) δ s) =
      K 0 (t + univBall (0 : ℝ) δ s) := fun s ↦ by simp [f, h0]
  refine ⟨_, hg, ⟨0, (hgK 0).trans (by simp)⟩, fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩,
    fun s ↦ ⟨t + univBall (0 : ℝ) δ s, deriv (univBall (0 : ℝ) δ) s, fun h ↦ ?_, hgK s, ?_⟩⟩
  · exact (univBall _ δ).injOn (by simp) (by simp) ((hδU _ _ hp).trans h0.symm)
  · exact mem_iUnion.2 ⟨0, t + univBall (0 : ℝ) δ p.2, by rw [← hgK, ← hp]⟩
  · have hs : univBall (0 : ℝ) δ s ∈ ball 0 δ := univBall_target (0 : ℝ) hδ ▸ map_source _ (by simp)
    have h₂ := (((contDiffOn_univBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt.comp s (hb s).hasDerivAt
    rw [h, mul_zero] at h₂
    exact zero_ne_one (h₂.unique ((hasDerivAt_id s).congr_of_eventuallyEq
      (.of_forall fun x ↦ left_inv _ (by simp))))
  · have hg' := hg.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hg' ⊢
    rw [mfderiv_eq_fderiv]
    exact HasDerivAt.unique (F := Space) ((hg'.contDiff.differentiable one_ne_zero
      (0, s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s 0).prodMk (hasDerivAt_id s)))
      (((hK.differentiable one_ne_zero _).hasDerivAt.scomp s
        ((hb s).hasDerivAt.const_add t)).congr_of_eventuallyEq (.of_forall hgK))

end MicrolocalSheaf
