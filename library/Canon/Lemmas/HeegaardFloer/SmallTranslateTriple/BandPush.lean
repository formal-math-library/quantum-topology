/-
Pushing a surface along the fibres of disjoint bands.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.HeegaardFloer.Degree

/-!
# Pushes along the fibres of bands

A change of height `t ↦ f (s, t)` of the strip that is periodic in the angle, increasing in the
height and the identity near the edges moves each point of a band along its fibre.  Continued by
the identity it is an orientation preserving diffeomorphism of the surface that keeps every
radius of the bands.

## Main results

* `FloerAnalysis.SmallTranslate.IsPush.exists_inverse`: the inverse change of height.
* `FloerAnalysis.SmallTranslate.exists_pushDiffeomorph`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBand IsBandFamily bandDeriv)

/-- A change of height of the strip: smooth, periodic in the angle, increasing in the height and
the identity from `|t| = δ` on. -/
structure IsPush (δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  lt_one : δ < 1
  contDiff : ContDiff ℝ ∞ f
  periodic : ∀ s t, f (s + 2 * π, t) = f (s, t)
  eq_self : ∀ s t, δ ≤ |t| → f (s, t) = t
  deriv_pos : ∀ s t, 0 < deriv (fun u => f (s, u)) t

namespace IsPush

variable {δ : ℝ} {f : ℝ × ℝ → ℝ} (hf : IsPush δ f)

include hf

/-- The derivative along a fibre. -/
theorem hasDerivAt (s t : ℝ) :
    HasDerivAt (fun u => f (s, u)) (deriv (fun u => f (s, u)) t) t :=
  ((hf.contDiff.differentiable (by simp)).comp
    ((differentiable_const s).prodMk differentiable_id) t).hasDerivAt

/-- The change of height is increasing along every fibre. -/
theorem strictMono (s : ℝ) : StrictMono fun u => f (s, u) :=
  strictMono_of_deriv_pos (hf.deriv_pos s)

/-- The change of height does not see whole periods. -/
theorem periodic_int (k : ℤ) (s t : ℝ) : f (s + k * (2 * π), t) = f (s, t) :=
  (show Periodic (fun u => f (u, t)) (2 * π) from fun u => hf.periodic u t).int_mul k s

/-- The strip is kept. -/
theorem abs_lt_one {p : ℝ × ℝ} (hp : |p.2| < 1) : |f p| < 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hp
  have hδ := hf.lt_one
  have e₁ := hf.eq_self p.1 (-1) (by simpa using hδ.le)
  have e₂ := hf.eq_self p.1 1 (by simpa using hδ.le)
  have := hf.strictMono p.1 h₁
  have := hf.strictMono p.1 h₂
  simp only [e₁, e₂] at *
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Every height is taken. -/
theorem surjective (s : ℝ) : Surjective fun u => f (s, u) := by
  refine Continuous.surjective (hf.contDiff.continuous.comp (by fun_prop)) ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop |δ|] with t ht
    exact (hf.eq_self s t (le_trans (le_abs_self δ) (ht.trans (le_abs_self t)))).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (-|δ|)] with t ht
    exact (hf.eq_self s t (le_trans (le_abs_self δ) (by
      rw [← neg_neg |δ|]; exact (neg_le_neg ht).trans (neg_le_abs t)))).symm

/-- The inverse change of height. -/
theorem exists_inverse :
    ∃ g, IsPush δ g ∧ (∀ p : ℝ × ℝ, g (p.1, f p) = p.2) ∧ ∀ p : ℝ × ℝ, f (p.1, g p) = p.2 := by
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, f p) with hF
  have hFd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf.contDiff
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F := by
    intro p
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hFd.contMDiff y) ?_
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt f (fderiv ℝ f p) p :=
      (hf.contDiff.differentiable (by simp) p).hasFDerivAt
    rw [show fderiv ℝ F p = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p) from
      (hasFDerivAt_fst.prodMk hd).fderiv]
    have h01 : fderiv ℝ f p (0, 1) = deriv (fun u => f (p.1, u)) p.2 :=
      (hd.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).unique (hf.hasDerivAt _ _)
    have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)) := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => ?_
      obtain rfl : a = 0 := by simpa using congrArg Prod.fst hab
      have h2 : b * deriv (fun u => f (p.1, u)) p.2 = 0 := by
        rw [← h01, ← smul_eq_mul, ← map_smul]
        simpa using congrArg Prod.snd hab
      rw [(mul_eq_zero.1 h2).resolve_right (hf.deriv_pos _ _).ne']
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)).toLinearMap)).1 hinj⟩
  have hbij : Bijective F := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨s, t⟩ := p
      obtain ⟨s', t'⟩ := q
      simp only [hF, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext rfl ((hf.strictMono s).injective h)
    · obtain ⟨t, ht⟩ := hf.surjective q.1 q.2
      exact ⟨(q.1, t), Prod.ext rfl ht⟩
  set Φ := hloc.diffeomorphOfBijective hbij with hΦ
  set g : ℝ × ℝ → ℝ := fun q => (Φ.symm q).2 with hg
  have hΦ' : ∀ p, Φ p = F p := fun p => rfl
  have hfg : ∀ q : ℝ × ℝ, f (q.1, g q) = q.2 := by
    intro q
    have h := Φ.apply_symm_apply q
    rw [hΦ'] at h
    simp only [hF] at h
    have h1 : (Φ.symm q).1 = q.1 := by simpa using congrArg Prod.fst h
    have h2 : f (Φ.symm q) = q.2 := by simpa using congrArg Prod.snd h
    rw [show (q.1, g q) = Φ.symm q from Prod.ext h1.symm rfl, h2]
  have hgf : ∀ p : ℝ × ℝ, g (p.1, f p) = p.2 := fun p =>
    (hf.strictMono p.1).injective (by simpa using hfg (p.1, f p))
  have hgd : ContDiff ℝ ∞ g := contDiff_snd.comp Φ.symm.contMDiff.contDiff
  refine ⟨g, ⟨hf.lt_one, hgd, fun s t => ?_, fun s t ht => ?_, fun s t => ?_⟩, hgf, hfg⟩
  · refine (hf.strictMono s).injective ?_
    show f (s, g (s + 2 * π, t)) = f (s, g (s, t))
    rw [hfg (s, t), ← hf.periodic s]
    exact hfg (s + 2 * π, t)
  · simpa [hf.eq_self s t ht] using hgf (s, t)
  · have h : HasDerivAt (fun u => f (s, g (s, u)))
        (deriv (fun u => f (s, u)) (g (s, t)) * deriv (fun u => g (s, u)) t) t :=
      HasDerivAt.comp (h₂ := fun u => f (s, u)) (h := fun u => g (s, u)) t (hf.hasDerivAt s _)
        (((hgd.differentiable (by simp)).comp
          ((differentiable_const s).prodMk differentiable_id) t).hasDerivAt)
    have e := h.unique ((hasDerivAt_id t).congr_of_eventuallyEq
      (Eventually.of_forall fun u => hfg (s, u)))
    exact (pos_iff_pos_of_mul_pos (by rw [e]; exact one_pos)).1 (hf.deriv_pos s _)

end IsPush

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  [Finite n] {G : n → ℝ × ℝ → S} {K : Set S} {δ : ℝ} {f : ℝ × ℝ → ℝ}

open scoped Classical in
/-- The push in the bands: on the bands `G i (s, t) ↦ G i (s, f (s, t))`, and the identity off
them. -/
def bandPush (G : n → ℝ × ℝ → S) (f : ℝ × ℝ → ℝ) (x : S) : S :=
  if hx : ∃ q : n × (ℝ × ℝ), |q.2.2| < 1 ∧ G q.1 q.2 = x then
    G hx.choose.1 (hx.choose.2.1, f hx.choose.2)
  else x

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Finite n] in
/-- The push fixes the points off the bands. -/
theorem bandPush_of_notMem {x : S} (hx : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) :
    bandPush G f x = x :=
  dif_neg fun ⟨q, hq, hqx⟩ => hx q.1 q.2 hq hqx

omit [RiemannSurface S] [Finite n] in
/-- The push in band coordinates. -/
theorem bandPush_apply (hG : IsBandFamily K G) (hf : IsPush δ f) (i : n) {p : ℝ × ℝ}
    (hp : |p.2| < 1) : bandPush G f (G i p) = G i (p.1, f p) := by
  have hx : ∃ q : n × (ℝ × ℝ), |q.2.2| < 1 ∧ G q.1 q.2 = G i p := ⟨(i, p), hp, rfl⟩
  rw [bandPush, dif_pos hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  have hi := hG.eq_of_apply_eq _ _ _ p h1 hp h2
  rw [hi] at h2 ⊢
  obtain ⟨ht, k, hk⟩ := (hG.isBand i).injective _ p h1 hp h2
  have hs : hx.choose.2.1 = p.1 + k * (2 * π) := by linarith
  rw [show f hx.choose.2 = f p by
    rw [show hx.choose.2 = (p.1 + k * (2 * π), p.2) from Prod.ext hs ht, hf.periodic_int], hs,
    (hG.isBand i).periodic_int]

omit [RiemannSurface S] [Finite n] in
/-- The push fixes the points outside the middles of the bands. -/
theorem bandPush_eq_self (hG : IsBandFamily K G) (hf : IsPush δ f) {x : S}
    (hx : ∀ i (p : ℝ × ℝ), |p.2| < δ → G i p ≠ x) : bandPush G f x = x := by
  by_cases hb : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x
  · exact bandPush_of_notMem hb
  push Not at hb
  obtain ⟨i, p, hp, rfl⟩ := hb
  rw [bandPush_apply hG hf i hp, hf.eq_self _ _ (not_lt.1 fun h => hx i p h rfl)]

/-- The closed middles of the bands form a closed set. -/
theorem isClosed_middles (hG : IsBandFamily K G) :
    IsClosed (⋃ i, G i '' (univ ×ˢ Icc (-δ) δ)) :=
  isClosed_iUnion_of_finite fun i => (hG.isBand i).isClosed_image_middle

/-- The push is smooth. -/
theorem contMDiff_bandPush (hG : IsBandFamily K G) (hf : IsPush δ f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (bandPush G f) := by
  intro x
  by_cases hx : x ∈ ⋃ i, G i '' (univ ×ˢ Icc (-δ) δ)
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hf.lt_one
    have hd := (hG.isBand i).isLocalDiffeomorphAt p hp1
    set V := hd.localInverse.source ∩ hd.localInverse ⁻¹' (univ ×ˢ Ioo (-1 : ℝ) 1)
    have hVo : IsOpen V := hd.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hd.localInverse_open_source (isOpen_univ.prod isOpen_Ioo)
    have hpV : G i p ∈ V := by
      refine ⟨hd.localInverse_mem_source, ?_⟩
      rw [mem_preimage, show hd.localInverse (G i p) = p from
        hd.localInverse_eqOn_left hd.localInverse_mem_target]
      exact ⟨mem_univ _, abs_lt.1 hp1⟩
    have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, f q) :=
      (contDiff_fst.prodMk hf.contDiff).contMDiff
    refine ((((hG.isBand i).contMDiff.comp hF).comp_contMDiffOn
      (hd.contmdiffOn_localInverse.mono inter_subset_left)).congr fun y hy => ?_).contMDiffAt
      (hVo.mem_nhds hpV)
    conv_lhs => rw [← hd.localInverse_right_inv hy.1]
    exact bandPush_apply hG hf i (abs_lt.2 hy.2.2)
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_middles hG).isOpen_compl.mem_nhds hx] with y hy
    exact bandPush_eq_self hG hf fun i q hq hqy =>
      hy (mem_iUnion.2 ⟨i, q, ⟨mem_univ _, abs_le.1 hq.le⟩, hqy⟩)

/-- A real linear map of the plane multiplies signed areas by its determinant. -/
theorem signedArea_map_eq_det (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    signedArea (L u) (L v) = L.det * signedArea u v := by
  have hL : ∀ w : ℂ, L w = w.re • L 1 + w.im • L Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [show L.det = signedArea (L 1) (L Complex.I) by
      rw [HeegaardFloer.ModelDisk.clm_det]
      simp [HeegaardFloer.ModelDisk.clmHol, HeegaardFloer.ModelDisk.clmAnti, signedArea, Complex.normSq_apply]
      ring, hL u, hL v]
  simp [signedArea]
  ring

/-- The push keeps the orientation. -/
theorem det_mfderiv_bandPush_pos (hG : IsBandFamily K G) (hf : IsPush δ f) (x : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (bandPush G f) x : ℂ →L[ℝ] ℂ).det := by
  by_cases hx : x ∈ ⋃ i, G i '' (univ ×ˢ Icc (-δ) δ)
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hf.lt_one
    set q : ℝ × ℝ := (p.1, f p)
    have hq1 : |q.2| < 1 := hf.abs_lt_one hp1
    have hd : HasFDerivAt f (fderiv ℝ f p) p :=
      (hf.contDiff.differentiable (by simp) p).hasFDerivAt
    set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)
    have hA : HasFDerivAt (fun r : ℝ × ℝ => (r.1, f r)) A p := hasFDerivAt_fst.prodMk hd
    have h01 : fderiv ℝ f p (0, 1) = deriv (fun u => f (p.1, u)) p.2 :=
      (hd.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).unique (hf.hasDerivAt _ _)
    have hev : bandPush G f ∘ G i =ᶠ[𝓝 p] G i ∘ fun r : ℝ × ℝ => (r.1, f r) := by
      filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp1] with r hr
      exact bandPush_apply hG hf i hr
    have hc := mfderiv_comp p ((contMDiff_bandPush hG hf).mdifferentiableAt (by simp))
      ((hG.isBand i).contMDiff.mdifferentiableAt (x := p) (by simp))
    rw [hev.mfderiv_eq, mfderiv_comp p ((hG.isBand i).contMDiff.mdifferentiableAt (by simp))
      hA.hasMFDerivAt.mdifferentiableAt, hA.hasMFDerivAt.mfderiv] at hc
    set Dp : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (bandPush G f) (G i p)
    have happ : ∀ w : ℝ × ℝ, Dp (bandDeriv (G i) p w) = bandDeriv (G i) q (A w) := fun w =>
      (DFunLike.congr_fun hc w).symm
    show 0 < Dp.det
    have harea := congrArg₂ signedArea (happ (1, 0)) (happ (0, 1))
    rw [signedArea_map_eq_det] at harea
    rw [Isotopy.signedArea_map (bandDeriv (G i) q) (A (1, 0)) (A (0, 1))] at harea
    have hAd : (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 =
        deriv (fun u => f (p.1, u)) p.2 := by
      simp [A, h01]
    rw [hAd] at harea
    rcases Surgery.forall_pos_or_forall_neg (hG.isBand i) with h | h
    · exact (pos_iff_pos_of_mul_pos (by rw [harea]; exact mul_pos (hf.deriv_pos _ _) (h q hq1))).2
        (h p hp1)
    · by_contra hle
      have h1 := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hle) (h p hp1).le
      rw [harea] at h1
      exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (hf.deriv_pos _ _) (h q hq1)))
  · have hev : bandPush G f =ᶠ[𝓝 x] id := by
      filter_upwards [(isClosed_middles hG).isOpen_compl.mem_nhds hx] with y hy
      exact bandPush_eq_self hG hf fun i q hq hqy =>
        hy (mem_iUnion.2 ⟨i, q, ⟨mem_univ _, abs_le.1 hq.le⟩, hqy⟩)
    rw [hev.mfderiv_eq, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]

/-- **The push is a diffeomorphism** that keeps the orientation, moves the points of the bands
along their fibres by the change of height and fixes the others. -/
theorem exists_pushDiffeomorph (hG : IsBandFamily K G) (hf : IsPush δ f) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → e (G i p) = G i (p.1, f p)) ∧
      (∀ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) → e x = x) ∧
      ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨g, hg, hgf, hfg⟩ := hf.exists_inverse
  have key : ∀ (f g : ℝ × ℝ → ℝ), IsPush δ f → IsPush δ g →
      (∀ p : ℝ × ℝ, g (p.1, f p) = p.2) → ∀ x, bandPush G g (bandPush G f x) = x := by
    intro f g hf hg hgf x
    by_cases hx : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x
    · rw [bandPush_of_notMem hx, bandPush_of_notMem hx]
    push Not at hx
    obtain ⟨i, p, hp, rfl⟩ := hx
    rw [bandPush_apply hG hf i hp, bandPush_apply hG hg i (hf.abs_lt_one hp), hgf]
  refine ⟨⟨⟨bandPush G f, bandPush G g, key f g hf hg hgf,
    fun x => key g f hg hf (fun p => by simpa using hfg p) x⟩, contMDiff_bandPush hG hf,
    contMDiff_bandPush hG hg⟩, fun i p hp => bandPush_apply hG hf i hp,
    fun x hx => bandPush_of_notMem hx, det_mfderiv_bandPush_pos hG hf⟩

end FloerAnalysis.SmallTranslate

end
