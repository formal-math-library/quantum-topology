/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRaise
import Canon.Lemmas.FurtherNotions.KirbySlide.StandardGerm

/-!
# Straightening a vertex of a web over the half-space

A vertex above the bottom part is brought by an isotopy to a given place in such a way that its
edges are straight and leave it upwards, and that the web does not meet the vertical line below it.

## Main definitions and results

* `FurtherTheorems.SLnInjective.HasFanAt`: the edges at a point are straight and go upwards.
* `FurtherTheorems.SLnInjective.HasBottom.exists_fan`: a vertex can be brought into this form.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space}
  {w : Fin 3 → List Bool} {v : List Bool} {c : ℝ}

/-- Near `q` the framed points `A` are `n` straight edges that leave `q` upwards, with the
orientation `b`. -/
def HasFanAt (n : ℕ) (b : Bool) (A : Set (TangentPair (𝓡 3) Space)) (q : Space) (r : ℝ) : Prop :=
  0 < r ∧ A ∩ pairsOver (Metric.ball q r) =
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fun y => y + q) ''
      (oriented b (linearFan n) ∩ pairsOver (Metric.ball 0 r))

/-- A diffeomorphism which turns coordinates at a vertex into a translation makes the edges
straight. -/
theorem hasFanAt_image {b : Bool} {f Φ : Space → Space} {r : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ Metric.ball (0 : Space) r, DifferentiableAt ℝ f y)
    (hinj : InjOn f (Metric.ball 0 r))
    (hA : A ∩ pairsOver (f '' Metric.ball 0 r) = tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) f ''
      (oriented b (linearFan n) ∩ pairsOver (Metric.ball 0 r)))
    (hΦ : Differentiable ℝ Φ) (hΦi : Injective Φ) {q : Space}
    (h : ∀ᶠ y in 𝓝 (0 : Space), Φ (f y) = y + q) :
    ∃ r' ≤ r, HasFanAt n b (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) Φ '' A) q r' := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hs1 : Metric.ball (0 : Space) (min r δ) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hs2 : Metric.ball (0 : Space) (min r δ) ⊆ Metric.ball 0 δ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hA' : A ∩ pairsOver (f '' Metric.ball 0 (min r δ)) =
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) f ''
        (oriented b (linearFan n) ∩ pairsOver (Metric.ball 0 (min r δ))) := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, hyx⟩
      obtain ⟨z, ⟨hz, hzr⟩, rfl⟩ := hA.subset ⟨hx, y, hs1 hy, hyx⟩
      exact ⟨z, ⟨hz, show z.1 ∈ _ from hinj (hs1 hy) hzr hyx ▸ hy⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzr⟩, rfl⟩
      exact ⟨(hA.symm.subset ⟨z, ⟨hz, hs1 hzr⟩, rfl⟩).1, z.1, hzr, rfl⟩
  have hb : Metric.ball q (min r δ) = Φ '' (f '' Metric.ball 0 (min r δ)) := by
    rw [← image_comp]
    ext y
    constructor
    · intro hy
      have hy' : y - q ∈ Metric.ball (0 : Space) (min r δ) := by
        simpa [dist_eq_norm] using hy
      exact ⟨y - q, hy', by simp [hball _ (hs2 hy')]⟩
    · rintro ⟨z, hz, rfl⟩
      rw [comp_apply, hball _ (hs2 hz)]
      simpa [dist_eq_norm] using hz
  refine ⟨min r δ, min_le_left _ _, lt_min hr hδ, ?_⟩
  rw [hb, image_inter_pairsOver hΦi, hA', ← image_comp]
  refine image_congr fun x hx => ?_
  rw [comp_apply, ← tangentPairMap_comp (hΦ _) (hf _ (hs1 hx.2))]
  exact tangentPairMap_congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx.2)
    fun y hy => hball y (hs2 hy))

/-- Isotopies above the bottom part do not change it. -/
theorem HasBottom.image (h : HasBottom n w v c A V) {c' : ℝ} (hc' : c' < c)
    (hc0 : 1 / 8 < c') {Θ : ℝ → Space → Space} (hΘ : IsSupportedFamily {p : Space | c' < p 0} Θ) :
    HasBottom n w v c' (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) '' A) (Θ 1 '' V) := by
  have key : ∀ p : Space, Θ 1 p 0 < c' → p 0 < c' ∧ Θ 1 p = p := fun p hp => by
    have h1 : p ∉ {p : Space | c' < p 0} := fun h => lt_asymm ((hΘ.mem_iff 1 p).2 h) hp
    have h2 := hΘ.eq_of_notMem 1 h1
    exact ⟨h2 ▸ hp, h2⟩
  have hid : ∀ x : TangentPair (𝓡 3) Space, x.1 0 < c' →
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) x = x := fun x hx =>
    tangentPairMap_of_notMem hΘ 1 fun h => lt_asymm h hx
  refine ⟨?_, ?_, by linarith, .inr hc0⟩
  · ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hx1⟩
      have h1 := (key x.1 hx1).1
      rw [hid x h1]
      have := h.frames.subset ⟨hx, h1.trans hc'⟩
      exact ⟨this.1, this.2.1, h1⟩
    · rintro ⟨hx, hx0, hx1⟩
      exact ⟨⟨x, (h.frames.symm.subset ⟨hx, hx0, hx1.trans hc'⟩).1, hid x hx1⟩, hx1⟩
  · rw [← h.vertices]
    ext p
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hp1⟩
      obtain ⟨h1, h2⟩ := key p hp1
      rw [h2]
      exact ⟨hp, h1.trans hc'⟩
    · rintro ⟨hp, hp1⟩
      have h1 : p 0 < c' := by
        obtain ⟨i, -, rfl⟩ := h.vertices.subset ⟨hp, hp1⟩
        show (!₂[1 / 16, vertexPlace i, 0] : Space) 0 < c'
        simp only [Matrix.cons_val_zero]
        linarith
      exact ⟨⟨p, hp, hΘ.eq_of_notMem 1 fun h => lt_asymm h h1⟩, h1⟩

/-- Near every vertical line there is one which does not meet a given set of dimension one. -/
theorem exists_notMem_projection {C : Set Space} (hC : dimH C ≤ 1) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ∃ h k : ℝ, |h| < ε ∧ |k| < ε ∧ ∀ x : ℝ, (!₂[x, a + h, b + k] : Space) ∉ C := by
  let π : Space → ℝ × ℝ := fun p => (p 1, p 2)
  have hπ : ContDiff ℝ 1 π := (contDiff_euclidean.1 contDiff_id 1).prodMk
    (contDiff_euclidean.1 contDiff_id 2)
  have hd : dimH (π '' C) < Module.finrank ℝ (ℝ × ℝ) := by
    refine ((hπ.contDiffOn.dimH_image_le convex_univ (subset_univ C)).trans hC).trans_lt ?_
    simp
  obtain ⟨q, hq, hqC⟩ := (_root_.dense_compl_of_dimH_lt_finrank hd).exists_mem_open
    ((isOpen_Ioo (a := a - ε) (b := a + ε)).prod (isOpen_Ioo (a := b - ε) (b := b + ε)))
    ⟨(a, b), by constructor <;> constructor <;> simp [hε]⟩
  refine ⟨q.1 - a, q.2 - b, abs_lt.2 ⟨by linarith [hqC.1.1], by linarith [hqC.1.2]⟩,
    abs_lt.2 ⟨by linarith [hqC.2.1], by linarith [hqC.2.2]⟩, fun x hx => hq ⟨_, hx, ?_⟩⟩
  simp [π]

/-- The edges of a fan are above its vertex. -/
theorem nonneg_of_mem_linearFan {b : Bool} {x : TangentPair (𝓡 3) Space}
    (hx : x ∈ oriented b (linearFan n)) : 0 ≤ x.1 0 := by
  rw [oriented_linearFan] at hx
  obtain ⟨j, hx⟩ := mem_iUnion.1 hx
  obtain ⟨t, hx⟩ := mem_iUnion.1 hx
  rw [fst_of_mem_upRay hx]
  exact t.2

/-- The shifted ball. -/
theorem image_add_ball (q : Space) (r : ℝ) :
    (fun y => y + q) '' Metric.ball 0 r = Metric.ball q r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [dist_eq_norm] using hz
  · intro hy
    exact ⟨y - q, by simpa [dist_eq_norm] using hy, by simp⟩

/-- A fan may be moved sideways a little, so that the web does not meet the vertical line below
it. -/
theorem exists_shift {b : Bool} {a r : ℝ} (hA : IsHalfWeb n A V) (hq : !₂[2, a, 0] ∈ V)
    (h : HasFanAt n b A !₂[2, a, 0] r) : ∃ Θ, IsSupportedFamily {p : Space | 1 / 2 < p 0} Θ ∧
      ∃ y z r, |y - a| < 1 / 8 ∧ |z| < 1 / 8 ∧ !₂[2, y, z] ∈ Θ 1 '' V ∧
        HasFanAt n b (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) '' A) !₂[2, y, z] r ∧
          ∀ x < 2, !₂[x, y, z] ∉ Θ 1 '' (Sigma.fst '' A) := by
  obtain ⟨hr, hfan⟩ := h
  obtain ⟨k, l, hk, hl, hC⟩ := exists_notMem_projection hA.dimH_le
    (show 0 < min (1 / 8) (min r 1 / 2) by positivity) a 0
  set q : Space := !₂[2, a, 0] with hqdef
  let η : Space := !₂[0, k, l]
  have hη : ‖η‖ < min r 1 := by
    have h1 : ‖η‖ ≤ |k| + |l| := by
      have : η = EuclideanSpace.single 1 k + EuclideanSpace.single 2 l := by
        ext i
        fin_cases i <;> simp [η]
      rw [this]
      refine (norm_add_le _ _).trans ?_
      simp
    have h2 := hk.trans_le (min_le_right _ _)
    have h3 := hl.trans_le (min_le_right _ _)
    linarith
  have hO : Metric.ball q (min r 1) ⊆ {p : Space | 1 / 2 < p 0} := fun p hp => by
    have h1 := (PiLp.norm_apply_le (p - q) 0).trans_lt
      ((mem_ball_iff_norm.1 hp).trans_le (min_le_right _ _))
    have h2 : (p - q) 0 = p 0 - 2 := by simp [hqdef]
    rw [h2, Real.norm_eq_abs, abs_lt] at h1
    exact show (1 / 2 : ℝ) < p 0 by linarith
  have hf : ContDiff ℝ ∞ (uncurry fun (s : ℝ) (y : Space) => y + s • η) :=
    contDiff_snd.add (contDiff_fst.smul contDiff_const)
  obtain ⟨Θ, τ, hΘ, hkeep, -, -, hτ1, -, hτ⟩ := exists_supportedFamily_extending
    (isCompact_singleton (x := q)) isOpen_univ (subset_univ _) hf.contDiffOn (fun y _ => by simp)
    (Metric.isOpen_ball (x := q) (ε := min r 1)) isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ => injOn_singleton _ _) (fun s _ y _ => by
      have : fderiv ℝ (fun y : Space => y + s • η) y = ContinuousLinearMap.id ℝ Space := by
        rw [fderiv_add_const, fderiv_fun_id]
      rw [this]
      exact bijective_id) (fun s hs y hy => by
      rw [mem_singleton_iff.1 hy]
      refine .inl ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hη)
  have hq' : q + η = !₂[2, a + k, l] := by
    ext i
    fin_cases i <;> simp [hqdef, η]
  have hτ' : ∀ᶠ y in 𝓝 q, Θ 1 y = y + η := by
    rw [nhdsSet_singleton] at hτ
    filter_upwards [hτ] with y hy
    rw [hy 1, hτ1, one_smul]
  have hk8 := hk.trans_le (min_le_left _ _)
  have hl8 := hl.trans_le (min_le_left _ _)
  obtain ⟨r', -, hr'⟩ := hasFanAt_image (A := A) (b := b) (n := n) (f := fun y => y + q) (Φ := Θ 1)
    (q := q + η) hr (fun y _ => by fun_prop) (add_left_injective q).injOn
    (by rw [image_add_ball]; exact hfan) ((hΘ.contDiff 1).differentiable (by simp))
    (hΘ.bijective 1).1 (by
      have h1 : Filter.Tendsto (fun y : Space => y + q) (𝓝 0) (𝓝 q) := by
        have : Continuous fun y : Space => y + q := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [h1.eventually hτ'] with y hy
      rw [hy, add_assoc])
  refine ⟨Θ, hΘ.mono hO, a + k, l, r', by simpa using hk8, hl8, ⟨q, hq, ?_⟩, hq' ▸ hr', ?_⟩
  · rw [hτ'.self_of_nhds, hq']
  · rintro x hx2 ⟨y, hy, hyx⟩
    by_cases hyb : y ∈ Metric.ball q (min r 1)
    · have h1 : 2 ≤ y 0 := by
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨u, hu, rfl⟩ := hfan.subset
          ⟨hz, show z.1 ∈ _ from Metric.ball_subset_ball (min_le_left _ _) hyb⟩
        have := nonneg_of_mem_linearFan hu.1
        show (2 : ℝ) ≤ (u.1 + q) 0
        have h2 : (u.1 + q) 0 = u.1 0 + 2 := by simp [hqdef]
        rw [h2]
        linarith
      have h2 := hkeep (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ) 2
        (EuclideanSpace.single 0 1) (by simp) (by
          rw [PiLp.norm_single, norm_one, mul_one]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            simpa using PiLp.norm_apply_le x 0) (fun s _ y _ => by simp [η]) 1 y
      rw [hyx] at h2
      have h3 : (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)
          (!₂[x, a + k, l] : Space) - 2 < 0 := by
        simpa using hx2
      rw [sign_neg h3, eq_comm, sign_eq_neg_one_iff] at h2
      have h4 : y 0 - 2 < 0 := h2
      linarith
    · rw [hΘ.eq_of_notMem 1 hyb] at hyx
      subst hyx
      exact hC x (by simpa using hy)

/-- **A vertex above the bottom part can be brought into standard position**: its edges leave it
upwards, and the web does not meet the vertical line below it, which is close to the line at the
place `a`. -/
theorem HasBottom.exists_fan (hA : IsHalfWeb n A V) (h : HasBottom n w v 1 A V) {p : Space}
    (hp : p ∈ V) (hp1 : 1 ≤ p 0) (a : ℝ) : ∃ A' V', IsMoved A V A' V' ∧
      HasBottom n w v (1 / 2) A' V' ∧ ∃ b y z r, |y - a| < 1 / 8 ∧ |z| < 1 / 8 ∧
        !₂[2, y, z] ∈ V' ∧ HasFanAt n b A' !₂[2, y, z] r ∧
          ∀ x < 2, !₂[x, y, z] ∉ Sigma.fst '' A' := by
  have hc0 : Continuous fun p : Space => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous
  have hO : IsOpen {p : Space | 3 / 4 < p 0} := isOpen_lt continuous_const hc0
  obtain ⟨b, f, r, hr, hf, hinj, hdet, rfl, hfA⟩ := hA.isLinearNear p hp
  let q : Space := !₂[2, a, 0]
  have hq : q ∈ {p : Space | 3 / 4 < p 0} := by
    show (3 / 4 : ℝ) < (!₂[2, a, 0] : Space) 0
    simp only [Matrix.cons_val_zero]
    norm_num
  -- bring the vertex to `q`
  obtain ⟨Θ, hΘ, hΘp⟩ := exists_isSupportedFamily_apply_eq hO (convex_halfSpace_gt
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).isLinear _).isPreconnected
    (show f 0 ∈ {p : Space | 3 / 4 < p 0} from lt_of_lt_of_le (by norm_num) hp1) hq
  -- straighten the edges
  have hball : ∀ᶠ y in 𝓝 q, y - q ∈ Metric.ball (0 : Space) r := by
    filter_upwards [Metric.ball_mem_nhds q hr] with y hy
    simpa [dist_eq_norm] using hy
  have hfat : ∀ y ∈ Metric.ball (0 : Space) r, ContDiffAt ℝ ∞ f y := fun y hy =>
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hsub : ContDiff ℝ ∞ fun y : Space => y - q := contDiff_id.sub contDiff_const
  obtain ⟨Θ₂, hΘ₂, hgerm⟩ := FurtherNotions.KirbySlide.exists_isSupportedFamily_germ (z₀ := q)
    (B := fun y => Θ 1 (f (y - q)))
    (by rw [sub_self, hΘp]) (by
      filter_upwards [hball] with y hy
      exact (hΘ.contDiff 1).contDiffAt.comp y ((hfat _ hy).comp y hsub.contDiffAt)) (by
      have h0 : q - q ∈ Metric.ball (0 : Space) r := by simpa using hr
      have h1 : HasFDerivAt (fun y : Space => Θ 1 (f (y - q))) ((fderiv ℝ (Θ 1) (f (q - q))).comp
          (fderiv ℝ f (q - q))) q := by
        refine HasFDerivAt.comp (g := Θ 1) (f := fun y => f (y - q)) q
          ((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt ?_
        exact HasFDerivAt.comp (g := f) (f := fun y => y - q) q
          ((hfat _ h0).differentiableAt (by simp)).hasFDerivAt ((hasFDerivAt_id q).sub_const q)
      rw [h1.fderiv]
      show 0 < LinearMap.det ((fderiv ℝ (Θ 1) (f (q - q)) : Space →ₗ[ℝ] Space) ∘ₗ
        (fderiv ℝ f (q - q) : Space →ₗ[ℝ] Space))
      rw [LinearMap.det_comp]
      exact mul_pos (hΘ.det_fderiv_pos 1 _) (hdet _ h0)) hO hq
  obtain ⟨Θ₃, hΘ₃, hinv⟩ := hΘ₂.exists_inverse
  have hΨ : IsSupportedFamily {p : Space | 3 / 4 < p 0} fun t x => Θ₃ t (Θ t x) := hΘ₃.comp hΘ
  have hΨq : Θ₃ 1 (Θ 1 (f 0)) = q := by
    rw [hΘp]
    have h1 : Θ₂ 1 q = Θ 1 (f (q - q)) := hgerm.self_of_nhds
    rw [sub_self, hΘp] at h1
    conv_lhs => rw [← h1]
    exact (hinv 1 q).1
  obtain ⟨r', -, hr'⟩ := hasFanAt_image (Φ := fun x => Θ₃ 1 (Θ 1 x)) (q := q) hr
    (fun y hy => (hfat y hy).differentiableAt (by simp)) hinj hfA
    ((hΨ.contDiff 1).differentiable (by simp)) (hΨ.bijective 1).1 (by
      have h1 : Filter.Tendsto (fun y : Space => y + q) (𝓝 0) (𝓝 q) := by
        have : Continuous fun y : Space => y + q := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [h1.eventually hgerm] with y hy
      rw [add_sub_cancel_right] at hy
      rw [← hy]
      exact (hinv 1 _).1)
  have hpos : {p : Space | 3 / 4 < p 0} ⊆ {p : Space | 0 < p 0} := fun p hp =>
    lt_trans (by norm_num) (show (3 / 4 : ℝ) < p 0 from hp)
  have hA₁ := hA.image (hΨ.mono hpos) 1
  have hB₁ := h.image (show (3 / 4 : ℝ) < 1 by norm_num) (by norm_num) hΨ
  obtain ⟨Θ₄, hΘ₄, y, z, r₄, hy, hz, hyz, hfan, hcol⟩ := exists_shift hA₁ ⟨_, hp, hΨq⟩ hr'
  refine ⟨_, _, IsMoved.trans ⟨_, hΨ.mono hpos, rfl, rfl⟩ ⟨Θ₄, hΘ₄.mono fun p hp =>
    lt_trans (by norm_num) (show (1 / 2 : ℝ) < p 0 from hp), rfl, rfl⟩,
    hB₁.image (by norm_num) (by norm_num) hΘ₄, b, y, z, r₄, hy, hz, hyz, hfan, fun x hx hxA => ?_⟩
  refine hcol x hx ?_
  obtain ⟨_, ⟨u, hu, rfl⟩, h2⟩ := hxA
  exact ⟨_, mem_image_of_mem _ hu, h2⟩

end FurtherTheorems.SLnInjective
