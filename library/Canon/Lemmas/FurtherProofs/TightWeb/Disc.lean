/-
A disc round a vertex of a tight web does not separate the points of the web.
-/
import Canon.Lemmas.Port.Manifold.Chartwise.LevelCompression
import Canon.Lemmas.Port.Manifold.InjectiveLocalDiffeomorph
import Canon.Lemmas.Port.Manifold.ThreeSurface.CompressionBand
import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Canon.Lemmas.FurtherProofs.TightWeb.CompressedSphere
import Canon.Lemmas.FurtherProofs.TightWeb.Crossing

/-!
# Discs on the spheres round the vertices

Let a smooth disc outside the sphere round a vertex of a tight web meet the sphere in its rim and
miss the web.  If the rim separated the three points of the web on the sphere, the sphere cut along
the disc would give a sphere that crosses the web once.

## Main results

* `FurtherProofs.TightWeb.IsTight.joinedIn_of_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace FurtherProofs.TightWeb

open Port

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]

/-- The sphere round a vertex is the zero set of a function that is smooth off the vertex, positive
outside the sphere and regular on it. -/
theorem IsConeChart.exists_height {K V : Set N} {b : Space → N} (hb : IsConeChart K V b) {r : ℝ}
    (hr : 0 < r) :
    ∃ H : N → ℝ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H {b 0}ᶜ ∧ (∀ x, H x = 0 ↔ x ∈ b '' sphere 0 r) ∧
      (∀ x, 0 ≤ H x ↔ x ∉ b '' ball 0 r) ∧ ∀ p ∈ sphere (0 : Space) r, ∃ a ≠ (0 : ℝ),
        ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (b p) (mfderiv (𝓡 3) (𝓡 3) b p v) = a * ⟪p, v⟫ := by
  classical
  have hi := hb.isOpenEmbedding.injective
  set k : ℝ := centreHeight / r ^ 2
  have hk : 0 < k := div_pos centreHeight.pos (by positivity)
  have hkr : k * r ^ 2 = centreHeight := div_mul_cancel₀ _ (by positivity)
  let H : N → ℝ := fun x =>
    if x ∈ range b then compressionProfile (k * ‖invFun b x‖ ^ 2) else 1
  have hHb : ∀ p, H (b p) = compressionProfile (k * ‖p‖ ^ 2) := fun p => by
    simp only [H, mem_range_self, if_true]
    rw [leftInverse_invFun hi p]
  have hpos : ∀ p : Space, 0 ≤ k * ‖p‖ ^ 2 := fun p => by positivity
  have hlt : ∀ p : Space, 0 < H (b p) ↔ r < ‖p‖ := fun p => by
    rw [hHb, centreHeight.compressionProfile_pos_iff, abs_of_nonneg (hpos p), ← hkr,
      mul_lt_mul_iff_right₀ hk, sq_lt_sq₀ hr.le (norm_nonneg p)]
  have hzero : ∀ p : Space, H (b p) = 0 ↔ ‖p‖ = r := fun p => by
    rw [hHb]
    constructor
    · intro h
      have h34 : k * ‖p‖ ^ 2 < 3 / 4 := not_le.1 fun h' => by
        rw [compressionProfile.eq_one (by rwa [abs_of_nonneg (hpos p)])] at h
        exact one_ne_zero h
      have := compressionProfile.strictMonoOn.injOn ⟨hpos p, h34.le⟩
        ⟨centreHeight.pos.le, centreHeight.lt.le⟩ (h.trans centreHeight.compressionProfile_eq.symm)
      rw [← hkr] at this
      exact (sq_eq_sq₀ (norm_nonneg p) hr.le).1 (mul_left_cancel₀ hk.ne' this)
    · intro h
      rw [h, hkr, centreHeight.compressionProfile_eq]
  have hH1 : ∀ x ∉ range b, H x = 1 := fun x hx => if_neg hx
  have hsm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H {b 0}ᶜ := by
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hxb : x ∈ range b
    · obtain ⟨p, rfl⟩ := hxb
      have hp : p ∈ ({0}ᶜ : Set Space) := fun h => hx (congrArg b h)
      let e := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn' hb.isLocalDiffeomorphOn hi.injOn
        isOpen_compl_singleton
      have het : b p ∈ e.target := mem_image_of_mem b hp
      have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
          (fun y => compressionProfile (k * ‖e.invFun y‖ ^ 2)) (b p) :=
        ((compressionProfile.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).contMDiff
          (n := ∞)).contMDiffAt.comp (b p)
          (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds het))
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds het] with y hy
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hHb]
      exact congrArg (fun z => compressionProfile (k * ‖z‖ ^ 2)) (e.left_inv hq).symm
    · -- far from the vertex the function is constant
      set ρ : ℝ := k⁻¹ + 1
      have hρ : 0 < ρ := by positivity
      have hkρ : 3 / 4 ≤ k * ρ ^ 2 := by
        have : k * ρ ^ 2 = k⁻¹ + 2 + k := by
          simp only [ρ]
          field_simp
          ring
        rw [this]
        linarith [inv_pos.2 hk]
      have hcl : IsClosed (b '' closedBall 0 ρ) :=
        ((isCompact_closedBall _ _).image hb.isOpenEmbedding.continuous).isClosed
      refine contMDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hxb (image_subset_range _ _ h)] with y hy
      by_cases hyb : y ∈ range b
      · obtain ⟨q, rfl⟩ := hyb
        have hq : ρ < ‖q‖ := not_le.1 fun h => hy ⟨q, mem_closedBall_zero_iff.2 h, rfl⟩
        rw [hHb, compressionProfile.eq_one]
        rw [abs_of_nonneg (hpos q)]
        refine hkρ.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
        exact pow_le_pow_left₀ hρ.le hq.le 2
      · exact hH1 y hyb
  refine ⟨H, hsm, fun x => ?_, fun x => ?_, fun p hp => ?_⟩
  · by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      rw [hzero, hi.mem_set_image, mem_sphere_zero_iff_norm]
    · rw [hH1 x hx]
      exact iff_of_false one_ne_zero fun h => hx (image_subset_range _ _ h)
  · by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      rw [hi.mem_set_image, mem_ball_zero_iff, not_lt, le_iff_lt_or_eq, hlt, eq_comm, hzero,
        le_iff_lt_or_eq, eq_comm (a := r)]
    · rw [hH1 x hx]
      exact iff_of_true zero_le_one fun h => hx (image_subset_range _ _ h)
  · have hpr : ‖p‖ = r := mem_sphere_zero_iff_norm.1 hp
    have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hpr ▸ hr.ne')
    have hd := compressionProfile.deriv_ne_zero (t := centreHeight)
      (by rw [abs_of_pos centreHeight.pos]; exact centreHeight.lt) centreHeight.pos.ne'
    refine ⟨deriv compressionProfile centreHeight * (k * 2),
      mul_ne_zero hd (mul_ne_zero hk.ne' two_ne_zero), fun v => ?_⟩
    have h1 : HasFDerivAt (H ∘ b)
        (deriv compressionProfile centreHeight • k • 2 • innerSL ℝ p) p := by
      have h2 := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul k)
      have h3 := (compressionProfile.contDiff.differentiable (by simp) (k * ‖p‖ ^ 2)).hasDerivAt
      rw [hpr, hkr] at h3
      have := (show HasDerivAt compressionProfile _ (k * ‖p‖ ^ 2) by rw [hpr, hkr]; exact h3
        ).comp_hasFDerivAt p h2
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hHb)
    rw [← mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℝ)) p
      ((hsm.contMDiffAt (isOpen_compl_singleton.mem_nhds fun h => hp0 (hi h))).mdifferentiableAt
        (by simp)) ((hb.isLocalDiffeomorphOn ⟨p, hp0⟩).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, h1.fderiv]
    have h4 : ∀ v : Space, (deriv compressionProfile centreHeight • k • 2 • innerSL ℝ p) v =
        deriv compressionProfile centreHeight * (k * 2) * ⟪p, v⟫ := fun v => by simp [mul_assoc]
    exact h4 v

/-- The rim of a disc off a tight web, on the sphere round a vertex and outside it, does not
separate the points of the web on that sphere. -/
theorem IsTight.joinedIn_of_disc [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] {K V : Set N}
    (h : IsTight K V) (hK : IsClosed K) {b : Space → N} (hb : IsConeChart K V b) {r : ℝ}
    (hr : 0 < r) {O : Set N} (hO : IsOpen O) {G : N → ℝ} (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O)
    {φ : Port.planeDisc → N} (hφ : IsEmbedding φ)
    (hφr : range φ = {x | x ∈ O ∧ G x = 0 ∧ x ∉ b '' ball 0 r}) (hφK : Disjoint (range φ) K)
    (hrim : ∀ p, φ p ∈ b '' sphere 0 r ↔ ‖p.1‖ = 1)
    (hdG : ∀ x ∈ range φ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    (hind : ∀ p ∈ sphere (0 : Space) r, b p ∈ range φ → ∃ v, ⟪v, p⟫ = 0 ∧
      fderiv ℝ (G ∘ b) p v ≠ 0) {u v : Space} (hu : u ∈ tripod ∩ sphere 0 r)
    (hv : v ∈ tripod ∩ sphere 0 r) : JoinedIn (sphere 0 r \ b ⁻¹' range φ) u v := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior N = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  have hi := hb.isOpenEmbedding.injective
  obtain ⟨H, hH, hH0, hHs, hHd⟩ := hb.exists_height hr
  have h0K : b 0 ∈ K := by
    change (0 : Space) ∈ b ⁻¹' K
    rw [hb.preimage_web]
    exact ⟨rfl, 0, 0, le_rfl, by simp, by simp⟩
  set W : Set N := {b 0}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  set O' : Set N := O ∩ Kᶜ
  have hO' : IsOpen O' := hO.inter hK.isOpen_compl
  have hO'W : O' ⊆ W := fun x hx h => hx.2 (h ▸ h0K)
  have hbW : ∀ p ∈ sphere (0 : Space) r, b p ∈ W := fun p hp h => by
    rw [hi h, mem_sphere_zero_iff_norm, norm_zero] at hp
    exact hr.ne hp
  have hSr : {x | x ∈ W ∧ H x = 0} = b '' sphere 0 r := by
    ext x
    refine ⟨fun hx => (hH0 x).1 hx.2, fun hx => ⟨?_, (hH0 x).2 hx⟩⟩
    obtain ⟨p, hp, rfl⟩ := hx
    exact hbW p hp
  have hdH : ∀ x ∈ W, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := fun x _ hx => by
    obtain ⟨p, hp, rfl⟩ := (hH0 x).1 hx
    obtain ⟨a, ha, hd⟩ := hHd p hp
    refine ⟨mfderiv (𝓡 3) (𝓡 3) b p p, fun h0 => ?_⟩
    have h1 := (hd p).symm.trans h0
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hp] at h1
    exact mul_ne_zero ha (by positivity) h1
  have hG' := hG.mono (inter_subset_left (t := Kᶜ))
  have hφO : ∀ y ∈ range φ, y ∈ O' := fun y hy => ⟨(hφr.subset hy).1, disjoint_left.1 hφK hy⟩
  obtain ⟨c, f, hc, hf, hcφ, hcH, hcO⟩ :=
    exists_compressionChart_of_levelDisc (S := {x | x ∈ W ∧ H x = 0}) (φ₀ := φ) hO'
      (hint ▸ subset_univ _) (contMDiffOn_spaceHalfCharts hG')
      (contMDiffOn_spaceHalfCharts (hH.mono hO'W))
      (fun x hx => ⟨fun hs => hs.2, fun h0 => ⟨hO'W hx, h0⟩⟩) hφ.continuous hφ.injective
      (by
        ext x
        refine ⟨fun hx => ⟨hφO x hx, (hφr.subset hx).2.1, (hHs x).2 (hφr.subset hx).2.2⟩,
          fun hx => hφr.superset ⟨hx.1.1, hx.2.1, (hHs x).1 hx.2.2⟩⟩)
      (fun p => (hH0 _).trans (hrim p))
      (fun y hy => by
        obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ) := by
          by_contra! hall
          exact hdG y hy (ContinuousLinearMap.ext hall)
        exact ⟨_, fun h0 => hv ((mfderiv_spaceHalfCharts_apply hO' hG' (hφO y hy) v).trans h0)⟩)
      (fun y hy h0 => by
        obtain ⟨v, hv⟩ := hdH y (hO'W (hφO y hy)) h0
        exact ⟨_, fun h1 => hv
          ((mfderiv_spaceHalfCharts_apply hW hH (hO'W (hφO y hy)) v).trans h1)⟩)
      (fun y hy h0 => by
        obtain ⟨p, hp, rfl⟩ := (hH0 y).1 h0
        obtain ⟨v, hv0, hv⟩ := hind p hp hy
        obtain ⟨a, -, hd⟩ := hHd p hp
        have hp0 : p ∈ ({0}ᶜ : Set Space) := fun h => hbW p hp (congrArg b h)
        have hv1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (b p) (mfderiv (𝓡 3) (𝓡 3) b p v) = (0 : ℝ) := by
          refine (hd v).trans ?_
          rw [real_inner_comm, hv0, mul_zero]
        have hd' : ∀ w : TangentSpace (𝓡 3) p, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (b p)
            (mfderiv (𝓡 3) (𝓡 3) b p w) = fderiv ℝ (G ∘ b) p w := fun w => by
          rw [← mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℝ)) p
            ((hG'.contMDiffAt (hO'.mem_nhds (hφO _ hy))).mdifferentiableAt (by simp))
            ((hb.isLocalDiffeomorphOn ⟨p, hp0⟩).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
          rfl
        exact ⟨_, (mfderiv_spaceHalfCharts_apply hW hH (hO'W (hφO _ hy)) _).symm.trans hv1,
          fun h1 => hv ((hd' v).symm.trans
            ((mfderiv_spaceHalfCharts_apply hO' hG' (hφO _ hy) _).trans h1))⟩)
  obtain ⟨H', -, -, -, -, hH', hreg', hzero, -⟩ := hc.exists_compressed_function hW hH
    (fun x hx h0 hd => by
      obtain ⟨v, hv⟩ := hdH x hx h0
      exact hv (by rw [hd]; rfl)) hf (hcO.trans hO'W) hcH
  rw [hSr] at hc hzero
  have hS : Nonempty ((b '' sphere 0 r : Set N) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have hr' := smul_sphere' hr.ne' (0 : Space) 1
    rw [smul_zero, Real.norm_of_nonneg hr.le, mul_one] at hr'
    rw [← hr', ← image_smul, ← image_comp]
    exact ⟨((hb.isOpenEmbedding.isEmbedding.comp
      (Homeomorph.smulOfNeZero r hr.ne').isEmbedding).homeomorphImage _).symm⟩
  obtain ⟨A, Q, hA, hdisj, hcov⟩ :=
    exists_halves hS hc.source_eq hc.mem_iff hW hH' hreg' hzero
  -- the points of the web on the sphere, each in one of the halves
  let P : Fin 3 → Space := fun k => !₂[r * rayCos k, r * raySin k, 0]
  have hP : ∀ y, y ∈ tripod ∩ sphere 0 r ↔ ∃ k, y = P k := fun y =>
    mem_tripod_inter_sphere_iff hr.le
  have hPK : ∀ k, b (P k) ∈ K := fun k => by
    change P k ∈ b ⁻¹' K
    rw [hb.preimage_web]
    exact ((hP _).2 ⟨k, rfl⟩).1
  have hKt : ∀ x ∈ K, x ∉ c.target := fun x hx hxt => (hcO hxt).2 hx
  have hex : ∀ k, ∃ s, b (P k) ∈ A s := fun k => by
    rcases hcov (mem_image_of_mem b ((hP _).2 ⟨k, rfl⟩).2) with (h | h) | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
    · exact absurd h (hKt _ (hPK k))
  choose χ hχ using hex
  have hχu : ∀ k s, b (P k) ∈ A s → χ k = s := fun k s hs => by
    by_contra hne
    have hk := hχ k
    rw [(Bool.eq_not.2 hne : χ k = !s)] at hk
    cases s
    · exact disjoint_left.1 hdisj hs hk
    · exact disjoint_left.1 hdisj hk hs
  -- no half has a single point
  have hone : ∀ s k, ¬ ∀ j, χ j = s ↔ j = k := by
    intro s k hj
    obtain ⟨hAS, -, -, ⟨V', hV', hV'A, hV'S⟩, hQc, hQt, hZ⟩ := hA s
    have hk : b (P k) ∈ A s := (hj k).2 rfl ▸ hχ k
    have hkQ : b (P k) ∉ Q s := fun h => hKt _ (hPK k) (hQt h)
    refine h.not_crossesAt _ hZ (b (P k)) (fun hV => ?_) ?_ (hb.crossesAt hr ((hP _).2 ⟨k, rfl⟩)
      (hV'.inter hQc.isOpen_compl) ⟨hV'A ⟨hk, hKt _ (hPK k)⟩, hkQ⟩ fun x hx => ?_)
    · have h0 : P k ∈ b ⁻¹' V := hV
      rw [hb.preimage_vertices, mem_singleton_iff] at h0
      exact hbW (P k) ((hP _).2 ⟨k, rfl⟩).2 (congrArg b h0)
    · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨Or.inl hk, hPK k⟩)
      rintro x ⟨hx | hx, hxK⟩
      · obtain ⟨y, hy, rfl⟩ := hAS hx
        have hyt : y ∈ b ⁻¹' K := hxK
        rw [hb.preimage_web] at hyt
        obtain ⟨j, rfl⟩ := (hP y).1 ⟨hyt, hy⟩
        rw [(hj j).1 (hχu j s hx)]
        rfl
      · exact absurd (hQt hx) (hKt x hxK)
    · exact ⟨fun h => hAS (h.resolve_right hx.2), fun h => Or.inl (hV'S ⟨h, hx.1⟩)⟩
  have hall : ∀ χ : Fin 3 → Bool, (∀ s k, ¬ ∀ j, χ j = s ↔ j = k) → ∀ i j, χ i = χ j := by decide
  obtain ⟨i, rfl⟩ := (hP u).1 hu
  obtain ⟨j, rfl⟩ := (hP v).1 hv
  obtain ⟨hAS, hAp, hA0, -⟩ := hA (χ i)
  have hjoin := hAp.joinedIn _ (hχ i) _ (hall χ hone i j ▸ hχ j)
  let β := hb.isOpenEmbedding.toOpenPartialHomeomorph b
  have hβ : ∀ p, β.symm (b p) = p := fun p => β.left_inv (mem_univ p)
  have hβc : ContinuousOn β.symm (A (χ i)) := β.continuousOn_symm.mono fun x hx => by
    obtain ⟨p, -, rfl⟩ := hAS hx
    exact β.map_source (mem_univ p)
  have hj := hjoin.map_continuousOn hβc
  rw [hβ, hβ] at hj
  refine hj.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hAS hx
  rw [hβ]
  refine ⟨hp, fun ⟨q, hq⟩ => ?_⟩
  have hq1 : ‖q.1‖ = 1 := (hrim q).1 (hq ▸ mem_image_of_mem b hp)
  refine hA0 (q.1, 0) (hc.mem_source (by rw [hq1]; exact one_lt_two) (by simp)) ?_ rfl
  rw [hcφ, hq]
  exact hx

end FurtherProofs.TightWeb
