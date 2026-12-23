/-
Dotted surfaces of the annulus moved along the rays.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Relations

/-!
# Moving along the rays

The points of the thickened annulus move along the rays from the axis: on each level the distance
from the axis changes by an increasing function.  Any two such motions are related by an isotopy,
through convex combinations, so the class of the surface that arises depends only on the motion near
its ends.  Hence a change of the radii of a curve gives an isomorphism in the Bar-Natan category of
the annulus, and these isomorphisms are natural and compatible with composition.

## Main definitions

* `FurtherNotions.AnnularCobordism.stretch f`: the motion.
* `FurtherNotions.AnnularCobordism.IsLevelMap U f`: on `U` the change `f` of the radii is smooth and
  increasing.
* `FurtherNotions.AnnularCobordism.DottedSurface.IsStretch f W V`: the surface `V` arises from `W`.
* `FurtherNotions.AnnularCobordism.stretchIso`: the isomorphism of curves.

## Main results

* `FurtherNotions.AnnularCobordism.DottedSurface.IsStretch.cls_eq`: uniqueness.
* `FurtherNotions.AnnularCobordism.DottedSurface.exists_isStretch`,
  `FurtherNotions.AnnularCobordism.Curve.exists_isStretch`: existence.
* `FurtherNotions.AnnularCobordism.stretchMor_comp_cls`, `FurtherNotions.AnnularCobordism.stretchMor_comp`:
  naturality and composition.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

/-- The points of space move along the rays from the axis: the point `(z, t)` to the distance
`f t ‖z‖`. -/
def stretch (f : ℝ → ℝ → ℝ) (q : ℂ × ℝ) : ℂ × ℝ := ((f q.2 ‖q.1‖ / ‖q.1‖) • q.1, q.2)

/-- Moving along the rays keeps the level. -/
@[simp]
theorem stretch_snd (f : ℝ → ℝ → ℝ) (q : ℂ × ℝ) : (stretch f q).2 = q.2 := rfl

/-- The points of space whose level and distance from the axis lie in `U`. -/
def space (U : Set (ℝ × ℝ)) : Set (ℂ × ℝ) := {q | (q.2, ‖q.1‖) ∈ U}

/-- On the open set `U` of levels and radii, the change `f` of the radius is smooth, and on each
level it is increasing. -/
structure IsLevelMap (U : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ (uncurry f) U
  radius_pos : ∀ t r, (t, r) ∈ U → 0 < r
  pos : ∀ t r, (t, r) ∈ U → 0 < f t r
  lt : ∀ t r s, (t, r) ∈ U → (t, s) ∈ U → r < s → f t r < f t s
  deriv_pos : ∀ t r, (t, r) ∈ U → 0 < deriv (f t) r

/-- The new distance from the axis. -/
theorem norm_stretch {f : ℝ → ℝ → ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hf : 0 ≤ f q.2 ‖q.1‖) :
    ‖(stretch f q).1‖ = f q.2 ‖q.1‖ := by
  show ‖(f q.2 ‖q.1‖ / ‖q.1‖) • q.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hf (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq)]

/-- The new place of a point depends only on its new distance from the axis. -/
theorem stretch_congr {f g : ℝ → ℝ → ℝ} {q : ℂ × ℝ} (h : f q.2 ‖q.1‖ = g q.2 ‖q.1‖) :
    stretch f q = stretch g q := by
  simp only [stretch, h]

/-- A point stays where it is if its distance from the axis does not change. -/
theorem stretch_eq_self {f : ℝ → ℝ → ℝ} {q : ℂ × ℝ} (h : f q.2 ‖q.1‖ = ‖q.1‖) :
    stretch f q = q := by
  refine Prod.ext ?_ rfl
  show (f q.2 ‖q.1‖ / ‖q.1‖) • q.1 = q.1
  rw [h]
  rcases eq_or_ne q.1 0 with h0 | h0
  · rw [h0, smul_zero]
  · rw [div_self (norm_ne_zero_iff.2 h0), one_smul]

/-- Two motions after each other. -/
theorem stretch_stretch {f g : ℝ → ℝ → ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hf : 0 < f q.2 ‖q.1‖) :
    stretch g (stretch f q) = stretch (fun t r => g t (f t r)) q := by
  refine Prod.ext ?_ rfl
  show (g q.2 ‖(stretch f q).1‖ / ‖(stretch f q).1‖) • (f q.2 ‖q.1‖ / ‖q.1‖) • q.1 = _
  rw [norm_stretch hq hf.le, smul_smul, div_mul_div_cancel₀ hf.ne']
  rfl

namespace IsLevelMap

variable {U V : Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ}

/-- A level map on `U` is one on the open subsets of `U`. -/
theorem mono (h : IsLevelMap U f) (hV : IsOpen V) (hVU : V ⊆ U) : IsLevelMap V f :=
  ⟨hV, h.contDiffOn.mono hVU, fun t r hp => h.radius_pos t r (hVU hp),
    fun t r hp => h.pos t r (hVU hp), fun t r s hp hq => h.lt t r s (hVU hp) (hVU hq),
    fun t r hp => h.deriv_pos t r (hVU hp)⟩

/-- A level map is differentiable in the radius. -/
theorem differentiableAt (h : IsLevelMap U f) {t r : ℝ} (hp : (t, r) ∈ U) :
    DifferentiableAt ℝ (f t) r :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp)).comp r
    ((differentiableAt_const t).prodMk differentiableAt_id)

/-- The identity changes no radius. -/
theorem id (hU : IsOpen U) (h : ∀ t r, (t, r) ∈ U → 0 < r) : IsLevelMap U fun _ r => r :=
  ⟨hU, contDiff_snd.contDiffOn, h, h, fun _ _ _ _ _ hrs => hrs, fun t r _ => by
    rw [deriv_id'']
    exact one_pos⟩

/-- Compositions of level maps are level maps. -/
theorem comp (hg : IsLevelMap V g) (hf : IsLevelMap U f) (h : ∀ t r, (t, r) ∈ U → (t, f t r) ∈ V) :
    IsLevelMap U fun t r => g t (f t r) where
  isOpen := hf.isOpen
  contDiffOn := hg.contDiffOn.comp (contDiff_fst.contDiffOn.prodMk hf.contDiffOn)
    fun p hp => h p.1 p.2 hp
  radius_pos := hf.radius_pos
  pos t r hp := hg.pos t _ (h t r hp)
  lt t r s hr hs hrs := hg.lt t _ _ (h t r hr) (h t s hs) (hf.lt t r s hr hs hrs)
  deriv_pos t r hp := by
    have := deriv_comp r (hg.differentiableAt (h t r hp)) (hf.differentiableAt hp)
    rw [comp_def] at this
    rw [this]
    exact mul_pos (hg.deriv_pos t _ (h t r hp)) (hf.deriv_pos t r hp)

/-- The level maps are convex. -/
theorem lerp (hf : IsLevelMap U f) (hg : IsLevelMap U g) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) :
    IsLevelMap U fun t r => (1 - χ t) * f t r + χ t * g t r := by
  have key : ∀ t {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - χ t) * a + χ t * b := fun t a b ha hb => by
    rcases (hχ1 t).1.eq_or_lt with h | h
    · rw [← h]
      simpa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ1 t).2) ha.le) (mul_pos h hb)
  refine ⟨hf.isOpen, ?_, hf.radius_pos, fun t r hp => key t (hf.pos t r hp) (hg.pos t r hp),
    fun t r s hr hs hrs => ?_, fun t r hp => ?_⟩
  · exact ((contDiff_const.sub (hχ.comp contDiff_fst)).contDiffOn.mul hf.contDiffOn).add
      ((hχ.comp contDiff_fst).contDiffOn.mul hg.contDiffOn)
  · have := key t (sub_pos.2 (hf.lt t r s hr hs hrs)) (sub_pos.2 (hg.lt t r s hr hs hrs))
    linarith
  · have := (((hf.differentiableAt hp).hasDerivAt.const_mul (1 - χ t)).add
      ((hg.differentiableAt hp).hasDerivAt.const_mul (χ t))).deriv
    have h2 : deriv (fun r => (1 - χ t) * f t r + χ t * g t r) r = _ := this
    rw [h2]
    exact key t (hf.deriv_pos t r hp) (hg.deriv_pos t r hp)

/-- The points over an open set of levels and radii form an open set. -/
theorem isOpen_space (h : IsLevelMap U f) : IsOpen (space U) :=
  h.isOpen.preimage (continuous_snd.prodMk (continuous_norm.comp continuous_fst))

/-- A level map stays off the axis. -/
theorem ne_zero (h : IsLevelMap U f) {q : ℂ × ℝ} (hq : q ∈ space U) : q.1 ≠ 0 :=
  norm_pos_iff.1 (h.radius_pos _ _ hq)

/-- The new distance from the axis. -/
theorem norm_stretch (h : IsLevelMap U f) {q : ℂ × ℝ} (hq : q ∈ space U) :
    ‖(stretch f q).1‖ = f q.2 ‖q.1‖ :=
  AnnularCobordism.norm_stretch (h.ne_zero hq) (h.pos _ _ hq).le

/-- The images under two motions after each other. -/
theorem image_image (h : IsLevelMap U f) {X : Set (ℂ × ℝ)} (hX : X ⊆ space U) :
    stretch g '' (stretch f '' X) = stretch (fun t r => g t (f t r)) '' X := by
  rw [Set.image_image]
  exact image_congr fun q hq => stretch_stretch (h.ne_zero (hX hq)) (h.pos _ _ (hX hq))

/-- The motion along the rays is smooth. -/
theorem contDiffOn_stretch (h : IsLevelMap U f) : ContDiffOn ℝ ∞ (stretch f) (space U) := by
  intro q hq
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q := contDiffAt_fst.norm ℝ (h.ne_zero hq)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => f q.2 ‖q.1‖) q :=
    ContDiffAt.comp (g := uncurry f) q (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq))
      (contDiffAt_snd.prodMk h1)
  exact (((h2.div h1 (norm_ne_zero_iff.2 (h.ne_zero hq))).smul contDiffAt_fst).prodMk
    contDiffAt_snd).contDiffWithinAt

/-- The motion along the rays is injective. -/
theorem injOn_stretch (h : IsLevelMap U f) : InjOn (stretch f) (space U) := by
  intro p hp q hq hpq
  have h2 : (stretch f p).2 = (stretch f q).2 := congrArg Prod.snd hpq
  rw [stretch_snd, stretch_snd] at h2
  have h1 : ‖p.1‖ = ‖q.1‖ := by
    have e : f p.2 ‖p.1‖ = f p.2 ‖q.1‖ := by
      have := congrArg (fun x => ‖x.1‖) hpq
      simp only [h.norm_stretch hp, h.norm_stretch hq, ← h2] at this
      exact this
    have hp' : (p.2, ‖p.1‖) ∈ U := hp
    have hq' : (p.2, ‖q.1‖) ∈ U := h2 ▸ hq
    rcases lt_trichotomy ‖p.1‖ ‖q.1‖ with h3 | h3 | h3
    · exact absurd e (h.lt _ _ _ hp' hq' h3).ne
    · exact h3
    · exact absurd e (h.lt _ _ _ hq' hp' h3).ne'
  refine Prod.ext ?_ h2
  have e : (f p.2 ‖p.1‖ / ‖p.1‖) • p.1 = (f p.2 ‖p.1‖ / ‖p.1‖) • q.1 := by
    have := congrArg Prod.fst hpq
    simp only [stretch, ← h1, ← h2] at this
    exact this
  exact smul_right_injective ℂ (div_pos (h.pos _ _ hp) (h.radius_pos _ _ hp)).ne' e

/-- The motion along the rays has bijective differentials. -/
theorem bijective_fderiv_stretch (h : IsLevelMap U f) {q : ℂ × ℝ} (hq : q ∈ space U) :
    Bijective (fderiv ℝ (stretch f) q) := by
  have hd : DifferentiableAt ℝ (stretch f) q :=
    (h.contDiffOn_stretch.contDiffAt (h.isOpen_space.mem_nhds hq)).differentiableAt (by simp)
  set L := fderiv ℝ (stretch f) q with hL
  have hq0 := h.ne_zero hq
  have hr := h.radius_pos _ _ hq
  -- the derivative along the ray
  have hray : L (q.1, 0) = (deriv (f q.2) ‖q.1‖ • q.1, 0) := by
    have h1 : HasDerivAt (fun s : ℝ => (q.1 + s • q.1, q.2)) (q.1, (0 : ℝ)) 0 := by
      have : HasDerivAt (fun s : ℝ => q.1 + s • q.1) ((1 : ℝ) • q.1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const q.1).const_add q.1
      rw [one_smul] at this
      exact this.prodMk (hasDerivAt_const 0 q.2)
    have h2 : HasDerivAt (fun s : ℝ => stretch f (q.1 + s • q.1, q.2)) (L (q.1, 0)) 0 := by
      have e : (q.1 + (0 : ℝ) • q.1, q.2) = q := by simp
      have hd' : HasFDerivAt (stretch f) L (q.1 + (0 : ℝ) • q.1, q.2) := by
        rw [e]
        exact hd.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) h1
    have h3 : (fun s : ℝ => stretch f (q.1 + s • q.1, q.2)) =ᶠ[𝓝 0] fun s =>
        ((f q.2 ((1 + s) * ‖q.1‖) / ‖q.1‖) • q.1, q.2) := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      have hs : 0 < 1 + s := by
        have : -1 < s := hs
        linarith
      have e : q.1 + s • q.1 = (1 + s) • q.1 := by rw [add_smul, one_smul]
      refine Prod.ext ?_ rfl
      show (f q.2 ‖q.1 + s • q.1‖ / ‖q.1 + s • q.1‖) • (q.1 + s • q.1) = _
      rw [e, norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
      congr 1
      field_simp
    have h4 : HasDerivAt (fun s : ℝ => ((f q.2 ((1 + s) * ‖q.1‖) / ‖q.1‖) • q.1, q.2))
        (deriv (f q.2) ‖q.1‖ • q.1, (0 : ℝ)) 0 := by
      have h5 : HasDerivAt (fun s : ℝ => (1 + s) * ‖q.1‖) (1 * ‖q.1‖) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const _
      have h6 : HasDerivAt (f q.2) (deriv (f q.2) ‖q.1‖) ((1 + 0) * ‖q.1‖) := by
        rw [add_zero, one_mul]
        exact (h.differentiableAt hq).hasDerivAt
      have h7 := ((h6.comp (0 : ℝ) h5).div_const ‖q.1‖).smul_const q.1
      have e : deriv (f q.2) ‖q.1‖ * (1 * ‖q.1‖) / ‖q.1‖ = deriv (f q.2) ‖q.1‖ := by
        field_simp
      rw [e] at h7
      exact h7.prodMk (hasDerivAt_const 0 q.2)
    exact (h2.congr_of_eventuallyEq h3.symm).unique h4
  have hsnd : ∀ v, (L v).2 = v.2 := fun v => by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := stretch f q)).comp q hd.hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℂ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
      hasFDerivAt_snd
    exact DFunLike.congr_fun (h1.unique h2) v
  have hfst : ∃ l : ℂ × ℝ →L[ℝ] ℝ, ∀ v, (L v).1 = (f q.2 ‖q.1‖ / ‖q.1‖) • v.1 + l v • q.1 := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q := contDiffAt_fst.norm ℝ (h.ne_zero hq)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => f q.2 ‖q.1‖) q :=
      ContDiffAt.comp (g := uncurry f) q (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq))
        (contDiffAt_snd.prodMk h1)
    have h3 : DifferentiableAt ℝ (fun q : ℂ × ℝ => f q.2 ‖q.1‖ / ‖q.1‖) q :=
      (h2.div h1 (norm_ne_zero_iff.2 (h.ne_zero hq))).differentiableAt (by simp)
    have h4 := h3.hasFDerivAt.smul (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    have h5 := (hasFDerivAt_fst (𝕜 := ℝ) (p := stretch f q)).comp q hd.hasFDerivAt
    exact ⟨_, fun v => DFunLike.congr_fun (h5.unique h4) v⟩
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨l, hl⟩ := hfst
    have hc : 0 < f q.2 ‖q.1‖ / ‖q.1‖ := div_pos (h.pos _ _ hq) hr
    have hv2 : v.2 = 0 := by rw [← hsnd, hv]; rfl
    have hv1 : v.1 = (-(l v) / (f q.2 ‖q.1‖ / ‖q.1‖)) • q.1 := by
      have := hl v
      rw [hv, Prod.fst_zero] at this
      rw [neg_div, neg_smul, eq_neg_iff_add_eq_zero, div_eq_inv_mul, mul_smul]
      apply smul_right_injective ℂ hc.ne'
      simp only [smul_add, smul_inv_smul₀ hc.ne', smul_zero]
      exact this.symm
    set c := -(l v) / (f q.2 ‖q.1‖ / ‖q.1‖)
    have e : v = c • (q.1, (0 : ℝ)) := Prod.ext hv1 (by simp [hv2])
    have h1 : c • (deriv (f q.2) ‖q.1‖ • q.1, (0 : ℝ)) = 0 := by
      rw [← hray, ← map_smul, ← e, hv]
    have h2 : c • deriv (f q.2) ‖q.1‖ • q.1 = 0 := congrArg Prod.fst h1
    rw [smul_eq_zero, smul_eq_zero] at h2
    have h3 : c = 0 := h2.resolve_right (not_or.2 ⟨(h.deriv_pos _ _ hq).ne', hq0⟩)
    rw [e, h3, zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (L : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 hinj⟩

/-- **Isotopies along the rays.**  Two level maps that agree near and below the level `0` and near
and above the level `1` are related by an isotopy of the thickened annulus. -/
theorem exists_isSupportedFamily_of_eq (hf : IsLevelMap U f) (hg : IsLevelMap U g) {ε : ℝ}
    (hε : 0 < ε) (hfg : ∀ t r, (t, r) ∈ U → t < ε ∨ 1 - ε < t → f t r = g t r) {A : Set (ℂ × ℝ)}
    (hA : IsClosed A) {K : Set ℂ} (hK : IsCompact K) (hAK : A ⊆ K ×ˢ univ) (hAU : A ⊆ space U) :
    ∃ Θ, IsSupportedFamily (slab annulus) Θ ∧ ∀ q ∈ A, Θ 1 (stretch f q) = stretch g q := by
  let B : Set (ℂ × ℝ) := A ∩ K ×ˢ Icc 0 1
  have hB : IsCompact B := (hK.prod isCompact_Icc).inter_left hA
  have hBU : B ⊆ space U := inter_subset_left.trans hAU
  obtain ⟨hopen, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hf.isOpen_space
    hf.contDiffOn_stretch hf.injOn_stretch fun q hq => hf.bijective_fderiv_stretch hq
  set ψ := invFunOn (stretch f) (space U)
  have hψf : ∀ q ∈ space U, ψ (stretch f q) = q := fun q hq =>
    hf.injOn_stretch (invFunOn_mem (mem_image_of_mem _ hq)) hq
      (invFunOn_eq (mem_image_of_mem _ hq))
  let h : ℝ → ℝ → ℝ → ℝ := fun s t r => (1 - s) * f t r + s * g t r
  have hh : ∀ s ∈ Icc (0 : ℝ) 1, IsLevelMap U (h s) := fun s hs =>
    hf.lerp hg (χ := fun _ => s) contDiff_const fun _ => hs
  let F : ℝ → ℂ × ℝ → ℂ × ℝ := fun s x => stretch (h s) (ψ x)
  have hFf : ∀ s, ∀ q ∈ space U, F s (stretch f q) = stretch (h s) q := fun s q hq => by
    simp only [F, hψf q hq]
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ (stretch f '' space U)) := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    have hx' : ψ x ∈ space U := invFunOn_mem hx
    have h0 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => ψ p.2) (s, x) :=
      ContDiffAt.comp (g := ψ) (s, x) (hψ.contDiffAt (hopen.mem_nhds hx)) contDiffAt_snd
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => ‖(ψ p.2).1‖) (s, x) :=
      (contDiffAt_fst.comp (s, x) h0).norm ℝ (hf.ne_zero hx')
    have h2 : ∀ {e : ℝ → ℝ → ℝ}, IsLevelMap U e →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => e (ψ p.2).2 ‖(ψ p.2).1‖) (s, x) := fun {e} he =>
      ContDiffAt.comp (g := uncurry e) (s, x) (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx'))
        ((contDiffAt_snd.comp (s, x) h0).prodMk h1)
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => h p.1 (ψ p.2).2 ‖(ψ p.2).1‖) (s, x) :=
      ((contDiffAt_const.sub contDiffAt_fst).mul (h2 hf)).add (contDiffAt_fst.mul (h2 hg))
    exact (((h3.div h1 (norm_ne_zero_iff.2 (hf.ne_zero hx'))).smul
      (contDiffAt_fst.comp (s, x) h0)).prodMk (contDiffAt_snd.comp (s, x) h0)).contDiffWithinAt
  let V₀ : Set (ℂ × ℝ) := {x | x.2 < ε ∨ 1 - ε < x.2}
  have hV₀ : IsOpen V₀ := (isOpen_lt continuous_snd continuous_const).union
    (isOpen_lt continuous_const continuous_snd)
  have hsame : ∀ s, ∀ q ∈ space U, q.2 < ε ∨ 1 - ε < q.2 → stretch (h s) q = stretch f q :=
    fun s q hq hqε => stretch_congr (by
      show (1 - s) * f q.2 ‖q.1‖ + s * g q.2 ‖q.1‖ = _
      rw [← hfg _ _ hq hqε]
      ring)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := exists_supportedFamily_extending
    (hB.image_of_continuousOn (hf.contDiffOn_stretch.continuousOn.mono hBU)) hopen
    (image_mono hBU) hF (by
      rintro _ ⟨q, hq, rfl⟩
      rw [hFf 0 q hq]
      exact stretch_congr (by simp [h])) (isOpen_slab annulus) hV₀ (by
      rintro s _ ⟨hx, q, hq, rfl⟩
      rw [hFf s q hq]
      exact hsame s q hq hx) (by
      rintro s hs _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      rw [hFf s p (hBU hp), hFf s q (hBU hq)] at hpq
      rw [(hh s hs).injOn_stretch (hBU hp) (hBU hq) hpq]) (by
      rintro s hs _ ⟨q, hq, rfl⟩
      have hq' := hBU hq
      have h1 : DifferentiableAt ℝ (stretch f) q :=
        (hf.contDiffOn_stretch.contDiffAt (hf.isOpen_space.mem_nhds hq')).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (F s) (stretch f q) :=
        ((hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
          ⟨mem_univ s, hy⟩ : ContDiffOn ℝ ∞ (F s) (stretch f '' space U)).contDiffAt
          (hopen.mem_nhds (mem_image_of_mem _ hq'))).differentiableAt (by simp)
      have h3 : F s ∘ stretch f =ᶠ[𝓝 q] stretch (h s) := by
        filter_upwards [hf.isOpen_space.mem_nhds hq'] with x hx using hFf s x hx
      have h4 := h3.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp q h2 h1] at h4
      have h5 := (hh s hs).bijective_fderiv_stretch hq'
      rw [← h4] at h5
      exact (Bijective.of_comp_iff _ (hf.bijective_fderiv_stretch hq')).1 h5) (by
      rintro s hs _ ⟨q, hq, rfl⟩
      rw [hFf s q (hBU hq)]
      by_cases h1 : q.2 < ε ∨ 1 - ε < q.2
      · exact Or.inr h1
      · rw [not_or, not_lt, not_lt] at h1
        refine Or.inl ⟨norm_pos_iff.1 ?_, hε.trans_le h1.1, h1.2.trans_lt (by linarith)⟩
        rw [(hh s hs).norm_stretch (hBU hq)]
        exact (hh s hs).pos _ _ (hBU hq))
  refine ⟨Θ, hΘ, fun q hq => ?_⟩
  by_cases hq1 : q.2 ∈ Icc (0 : ℝ) 1
  · have hqB : q ∈ B := ⟨hq, (hAK hq).1, hq1⟩
    rw [hag.self_of_nhdsSet _ (mem_image_of_mem _ hqB) 1, hτ1, hFf 1 q (hAU hq)]
    exact stretch_congr (by simp [h])
  · rw [hΘ.eq_of_notMem 1 (x := stretch f q) fun hs => hq1 ⟨hs.2.1.le, hs.2.2.le⟩]
    refine stretch_congr (hfg _ _ (hAU hq) ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at hq1
    exact hq1.imp (fun h1 => h1.trans hε) fun h1 => by linarith

/-- **Isotopies along the rays**, for level maps that agree near the ends on the given set only. -/
theorem exists_isSupportedFamily (hf : IsLevelMap U f) (hg : IsLevelMap U g) {ε : ℝ} (hε : 0 < ε)
    {A : Set (ℂ × ℝ)} (hA : IsClosed A) {K : Set ℂ} (hK : IsCompact K) (hAK : A ⊆ K ×ˢ univ)
    (hAU : A ⊆ space U)
    (hfg : ∀ q ∈ A, q.2 < ε ∨ 1 - ε < q.2 → f q.2 ‖q.1‖ = g q.2 ‖q.1‖) :
    ∃ Θ, IsSupportedFamily (slab annulus) Θ ∧ ∀ q ∈ A, Θ 1 (stretch f q) = stretch g q := by
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (3 / ε * t - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ0 : ∀ t < ε / 3, σ t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 3 / ε * t ≤ 3 / ε * (ε / 3) := by gcongr
    rw [div_mul_div_cancel₀ hε.ne', div_self three_ne_zero] at this
    linarith
  have hσ1 : ∀ t, ε ≤ t → σ t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : 3 / ε * ε ≤ 3 / ε * t := by gcongr
    rw [div_mul_cancel₀ _ hε.ne'] at this
    linarith
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hg' := hf.lerp hg (χ := fun t => σ t * σ (1 - t))
    (hσ.mul (hσ.comp (contDiff_const.sub contDiff_id))) fun t =>
      ⟨mul_nonneg (hσI _).1 (hσI _).1, mul_le_one₀ (hσI _).2 (hσI _).1 (hσI _).2⟩
  obtain ⟨Θ, hΘ, h⟩ := hf.exists_isSupportedFamily_of_eq hg' (ε := ε / 3) (by linarith)
    (fun t r _ ht => by
      have : σ t * σ (1 - t) = 0 := by
        rcases ht with ht | ht
        · rw [hσ0 t ht, zero_mul]
        · rw [hσ0 (1 - t) (by linarith), mul_zero]
      simp only [this, sub_zero, one_mul, zero_mul, add_zero]) hA hK hAK hAU
  refine ⟨Θ, hΘ, fun q hq => (h q hq).trans (stretch_congr ?_)⟩
  by_cases hq' : q.2 < ε ∨ 1 - ε < q.2
  · show (1 - _) * f q.2 ‖q.1‖ + _ * g q.2 ‖q.1‖ = _
    rw [hfg q hq hq']
    ring
  · rw [not_or, not_lt, not_lt] at hq'
    show (1 - σ q.2 * σ (1 - q.2)) * f q.2 ‖q.1‖ + σ q.2 * σ (1 - q.2) * g q.2 ‖q.1‖ = _
    rw [hσ1 _ hq'.1, hσ1 _ (by linarith)]
    ring

end IsLevelMap

/-! ### Surfaces -/

variable {C D C' D' : Curve annulus} {k : Type*} [CommRing k] {f g : ℝ → ℝ → ℝ}

/-- The surface `V` arises from the surface `W` by a change `f` of the radii, which is smooth near
`W` and increasing on each level. -/
structure DottedSurface.IsStretch (f : ℝ → ℝ → ℝ) (W : DottedSurface C D)
    (V : DottedSurface C' D') : Prop where
  exists_isLevelMap : ∃ U, IsLevelMap U f ∧ W.carrier ⊆ space U
  carrier_eq : stretch f '' W.carrier = V.carrier
  dots_eq : stretch f '' W.dots = V.dots

/-- **Uniqueness.**  Two surfaces that arise from one by changes of the radii which agree near its
ends have the same class. -/
theorem DottedSurface.IsStretch.cls_eq {W : DottedSurface C D} {V V' : DottedSurface C' D'}
    (h : W.IsStretch f V) (h' : W.IsStretch g V') {ε : ℝ} (hε : 0 < ε)
    (hfg : ∀ q ∈ W.carrier, q.2 < ε ∨ 1 - ε < q.2 → f q.2 ‖q.1‖ = g q.2 ‖q.1‖) :
    cls k V = cls k V' := by
  obtain ⟨U, hU, hWU⟩ := h.exists_isLevelMap
  obtain ⟨U', hU', hWU'⟩ := h'.exists_isLevelMap
  obtain ⟨K, hK, -, hWK⟩ := W.exists_isCompact
  have ho := hU.isOpen.inter hU'.isOpen
  obtain ⟨Θ, hΘ, hΘ1⟩ := (hU.mono ho inter_subset_left).exists_isSupportedFamily
    (hU'.mono ho inter_subset_right) hε W.isClosed hK hWK (fun q hq => ⟨hWU hq, hWU' hq⟩) hfg
  refine cls_eq_of_isotopy hΘ ?_ ?_
  · rw [← h.carrier_eq, ← h'.carrier_eq, image_image]
    exact image_congr hΘ1
  · rw [← h.dots_eq, ← h'.dots_eq, image_image]
    exact image_congr fun q hq => hΘ1 q (W.dots_subset hq).1

/-- The curve `D` arises from the curve `C` by a change `φ` of the radii, which is smooth near `C`
and increasing. -/
abbrev Curve.IsStretch (φ : ℝ → ℝ) (C D : Curve annulus) : Prop :=
  (cylinder C).IsStretch (fun _ => φ) (cylinder D)

/-- The images of two sets at a level depend only on the sets and the changes of the radii at this
level. -/
theorem mem_stretch_congr {A B : Set (ℂ × ℝ)} {t : ℝ} (h : ∀ z, (z, t) ∈ A ↔ (z, t) ∈ B)
    (hfg : ∀ z, (z, t) ∈ A → f t ‖z‖ = g t ‖z‖) (z : ℂ) :
    (z, t) ∈ stretch f '' A ↔ (z, t) ∈ stretch g '' B := by
  constructor
  · rintro ⟨⟨w, s⟩, hq, hqz⟩
    obtain rfl : s = t := congrArg Prod.snd hqz
    exact ⟨(w, s), (h w).1 hq, hqz ▸ (stretch_congr (hfg w hq)).symm⟩
  · rintro ⟨⟨w, s⟩, hq, hqz⟩
    obtain rfl : s = t := congrArg Prod.snd hqz
    exact ⟨(w, s), (h w).2 hq, hqz ▸ stretch_congr (hfg w ((h w).2 hq))⟩

/-- A map that keeps the levels and is continuous on a closed set over a compact one has a closed
image. -/
theorem isClosed_image_of_snd {A : Set (ℂ × ℝ)} (hA : IsClosed A) {K : Set ℂ} (hK : IsCompact K)
    (hAK : A ⊆ K ×ˢ univ) {F : ℂ × ℝ → ℂ × ℝ} (hF : ContinuousOn F A)
    (hsnd : ∀ q ∈ A, (F q).2 = q.2) : IsClosed (F '' A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hB : IsCompact (A ∩ K ×ˢ Icc (x.2 - 1) (x.2 + 1)) := (hK.prod isCompact_Icc).inter_left hA
  have hc := (hB.image_of_continuousOn (hF.mono inter_subset_left)).isClosed.isOpen_compl
  filter_upwards [hc.mem_nhds fun h => hx (image_mono inter_subset_left h),
    (isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show x ∈ Prod.snd ⁻¹' Ioo (x.2 - 1) (x.2 + 1) from ⟨by linarith, by linarith⟩)]
  rintro _ h1 h2 ⟨q, hq, rfl⟩
  have h2 : (F q).2 ∈ Ioo (x.2 - 1) (x.2 + 1) := h2
  rw [hsnd q hq] at h2
  exact h1 (mem_image_of_mem _ ⟨hq, (hAK hq).1, h2.1.le, h2.2.le⟩)

/-- The image of a smooth surface under a level map is a smooth surface. -/
theorem IsLevelMap.isSurfaceAt {U : Set (ℝ × ℝ)} (hU : IsLevelMap U f) {W : Set (ℂ × ℝ)}
    (hWU : W ⊆ space U) {p : ℂ × ℝ} (hp : p ∈ W) (h : IsSurfaceAt W p) :
    IsSurfaceAt (stretch f '' W) (stretch f p) := by
  obtain ⟨hopen, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hU.isOpen_space
    hU.contDiffOn_stretch hU.injOn_stretch fun q hq => hU.bijective_fderiv_stretch hq
  set ψ := invFunOn (stretch f) (space U)
  have hψf : ∀ q ∈ space U, ψ (stretch f q) = q := fun q hq =>
    hU.injOn_stretch (invFunOn_mem (mem_image_of_mem _ hq)) hq
      (invFunOn_eq (mem_image_of_mem _ hq))
  have hpU := hWU hp
  have hfp := mem_image_of_mem (stretch f) hpU
  refine (IsSurfaceAt.preimage (φ := ψ) (by rwa [hψf p hpU]) hopen hfp hψ ?_).congr hopen hfp ?_
  · have h1 : DifferentiableAt ℝ (stretch f) p :=
      (hU.contDiffOn_stretch.contDiffAt (hU.isOpen_space.mem_nhds hpU)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ ψ (stretch f p) :=
      (hψ.contDiffAt (hopen.mem_nhds hfp)).differentiableAt (by simp)
    have h3 : ψ ∘ stretch f =ᶠ[𝓝 p] _root_.id := by
      filter_upwards [hU.isOpen_space.mem_nhds hpU] with x hx using hψf x hx
    have h4 := h3.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p h2 h1, fderiv_id] at h4
    exact fun v => ⟨fderiv ℝ (stretch f) p v, DFunLike.congr_fun h4 v⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [hU.injOn_stretch.mem_image_iff hWU hq, mem_preimage, hψf q hq]

/-- **Existence.**  A change of the radii which is smooth near a surface and increasing on each
level, and which near the ends of the surface is one of curves, gives a surface. -/
theorem DottedSurface.exists_isStretch {W : DottedSurface C D} {φ ψ : ℝ → ℝ} (hφ : C.IsStretch φ C')
    (hψ : D.IsStretch ψ D') (hf : ∃ U, IsLevelMap U f ∧ W.carrier ⊆ space U) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ q ∈ W.carrier, q.2 < ε → f q.2 ‖q.1‖ = φ ‖q.1‖)
    (h1 : ∀ q ∈ W.carrier, 1 - ε < q.2 → f q.2 ‖q.1‖ = ψ ‖q.1‖) :
    ∃ V : DottedSurface C' D', W.IsStretch f V := by
  obtain ⟨U, hU, hWU⟩ := hf
  obtain ⟨δ, hδ, hW⟩ := W.exists_collar
  obtain ⟨K, hK, -, hWK⟩ := W.exists_isCompact
  have hcont : ContinuousOn (stretch f) W.carrier := hU.contDiffOn_stretch.continuousOn.mono hWU
  -- the ends of the image
  have key : ∀ {E E' : Curve annulus} {χ : ℝ → ℝ} {t : ℝ}, E.IsStretch χ E' →
      (∀ z, (z, t) ∈ W.carrier ↔ z ∈ E.carrier) →
      (∀ z, (z, t) ∈ W.carrier → f t ‖z‖ = χ ‖z‖) →
      ∀ z, (z, t) ∈ stretch f '' W.carrier ↔ z ∈ E'.carrier := fun {E E' χ t} hχ hE hfχ z => by
    rw [mem_stretch_congr (B := (cylinder E).carrier) (g := fun _ => χ)
      (fun z => (hE z).trans (by simp [cylinder])) hfχ, hχ.carrier_eq]
    simp [cylinder]
  have hcol : ∀ (z : ℂ) (t : ℝ),
      (t < min δ ε → ((z, t) ∈ stretch f '' W.carrier ↔ z ∈ C'.carrier)) ∧
        (1 - min δ ε < t → ((z, t) ∈ stretch f '' W.carrier ↔ z ∈ D'.carrier)) := fun z t =>
    ⟨fun ht => key hφ (fun z => (hW z t).1 (ht.trans_le (min_le_left _ _)))
        (fun z hz => h0 _ hz (ht.trans_le (min_le_right _ _))) z,
      fun ht => key hψ (fun z => (hW z t).2 (by linarith [min_le_left δ ε]))
        (fun z hz => h1 _ hz (by show _ < t; linarith [min_le_right δ ε])) z⟩
  have hm : 0 < min δ ε := lt_min hδ hε
  refine ⟨⟨stretch f '' W.carrier, stretch f '' W.dots, isClosed_image_of_snd W.isClosed hK hWK
    hcont fun q _ => rfl, ?_, ?_, ⟨min δ ε, hm, hcol⟩, W.finite_dots.image _, ?_⟩, ⟨U, hU, hWU⟩,
    rfl, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hU.isSurfaceAt hWU hp (W.isSurfaceAt p hp)
  · have hB : IsCompact (W.carrier ∩ K ×ˢ Icc (0 : ℝ) 1) :=
      (hK.prod isCompact_Icc).inter_left W.isClosed
    refine ⟨C'.carrier ∪ D'.carrier ∪
        Prod.fst '' (stretch f '' (W.carrier ∩ K ×ˢ Icc (0 : ℝ) 1)),
      (C'.isCompact.union D'.isCompact).union
        ((hB.image_of_continuousOn (hcont.mono inter_subset_left)).image continuous_fst),
      union_subset (union_subset C'.subset D'.subset) ?_, ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine norm_pos_iff.1 ?_
      rw [hU.norm_stretch (hWU hq.1)]
      exact hU.pos _ _ (hWU hq.1)
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨?_, mem_univ _⟩
      have hq' := mem_image_of_mem (stretch f) hq
      rcases lt_or_ge q.2 0 with h | h
      · exact Or.inl (Or.inl (((hcol (stretch f q).1 q.2).1 (h.trans hm)).1 hq'))
      rcases lt_or_ge 1 q.2 with h' | h'
      · exact Or.inl (Or.inr (((hcol (stretch f q).1 q.2).2 (by linarith)).1 hq'))
      · exact Or.inr ⟨_, mem_image_of_mem _ ⟨hq, (hWK hq).1, h, h'⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨mem_image_of_mem _ (W.dots_subset hq).1, mem_univ _, (W.dots_subset hq).2.2⟩

/-- A curve over which the cylinder is a smooth surface is smooth. -/
theorem isCurveAt_of_isSurfaceAt {X : Set ℂ} {p : ℂ × ℝ} (hp : p.1 ∈ X)
    (h : IsSurfaceAt (X ×ˢ univ) p) : PlaneCurve.IsCurveAt X p.1 := by
  obtain ⟨U, f, hU, hpU, hf, hX, hd⟩ := h
  have hi : ContDiff ℝ ∞ fun z : ℂ => (z, p.2) := contDiff_id.prodMk contDiff_const
  have hmem : ∀ z t, (z, t) ∈ U → (z ∈ X ↔ f (z, t) = 0) := fun z t hz => by
    rw [← hX (z, t) hz]
    simp
  refine ⟨{z | (z, p.2) ∈ U}, fun z => f (z, p.2), hU.preimage hi.continuous, hpU,
    hf.comp hi.contDiffOn fun z hz => hz, fun h0 => hd ?_, ?_⟩
  · have hfp := ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have h1 : (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) = 0 := by
      have h2 : HasFDerivAt (fun z : ℂ => (z, p.2)) (ContinuousLinearMap.inl ℝ ℂ ℝ) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      exact (HasFDerivAt.comp (g := f) p.1 hfp h2).fderiv.symm.trans h0
    have h3 : (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℂ ℝ) = 0 := by
      have h2 : HasFDerivAt (fun t : ℝ => (p.1, t)) (ContinuousLinearMap.inr ℝ ℂ ℝ) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have h4 : (fun t : ℝ => f (p.1, t)) =ᶠ[𝓝 p.2] fun _ => 0 := by
        have hc : Continuous fun t : ℝ => (p.1, t) := by fun_prop
        filter_upwards [(hU.preimage hc).mem_nhds hpU] with t ht using (hmem _ t ht).1 hp
      exact (HasFDerivAt.comp (g := f) p.2 hfp h2).unique
        ((hasFDerivAt_const 0 p.2).congr_of_eventuallyEq h4)
    refine ContinuousLinearMap.ext fun v => ?_
    have h5 := DFunLike.congr_fun h1 v.1
    have h6 := DFunLike.congr_fun h3 v.2
    have e : v = (v.1, 0) + (0, v.2) := by simp
    rw [e, map_add]
    exact (congrArg₂ (· + ·) h5 h6).trans (add_zero 0)
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
    exact hmem z p.2

/-- A change of the radii which is smooth near a curve and increasing gives a curve. -/
theorem Curve.exists_isStretch {φ : ℝ → ℝ}
    (h : ∃ U, IsLevelMap U (fun _ => φ) ∧ (cylinder C).carrier ⊆ space U) :
    ∃ D : Curve annulus, C.IsStretch φ D := by
  obtain ⟨U, hU, hCU⟩ := h
  have hinv : {z | (z, (0 : ℝ)) ∈ stretch (fun _ => φ) '' (cylinder C).carrier} ×ˢ univ =
      stretch (fun _ => φ) '' (cylinder C).carrier := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨q, hq, hqz⟩, -⟩
      exact ⟨(q.1, t), ⟨hq.1, mem_univ _⟩, Prod.ext (congrArg Prod.fst hqz :) rfl⟩
    · rintro ⟨q, hq, hqz⟩
      exact ⟨⟨(q.1, 0), ⟨hq.1, mem_univ _⟩, Prod.ext (congrArg Prod.fst hqz :) rfl⟩, mem_univ _⟩
  refine ⟨⟨{z | (z, (0 : ℝ)) ∈ stretch (fun _ => φ) '' (cylinder C).carrier}, ?_, ?_, ?_⟩,
    ⟨U, hU, hCU⟩, hinv.symm, image_empty _⟩
  · have e : {z | (z, (0 : ℝ)) ∈ stretch (fun _ => φ) '' (cylinder C).carrier} =
        Prod.fst '' (stretch (fun _ => φ) '' (C.carrier ×ˢ {0})) := by
      ext z
      constructor
      · rintro ⟨q, hq, hqz⟩
        exact ⟨_, mem_image_of_mem _ ⟨hq.1, (congrArg Prod.snd hqz :)⟩, congrArg Prod.fst hqz⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, ⟨hq.1, mem_univ _⟩, Prod.ext rfl hq.2⟩
    rw [e]
    exact ((C.isCompact.prod isCompact_singleton).image_of_continuousOn
      (hU.contDiffOn_stretch.continuousOn.mono fun q hq => hCU ⟨hq.1, mem_univ _⟩)).image
      continuous_fst
  · rintro z ⟨q, hq, hqz⟩
    refine norm_pos_iff.1 ?_
    rw [← show (stretch (fun _ => φ) q).1 = z from congrArg Prod.fst hqz, hU.norm_stretch (hCU hq)]
    exact hU.pos _ _ (hCU hq)
  · intro z hz
    refine isCurveAt_of_isSurfaceAt (p := (z, 0)) hz ?_
    rw [hinv]
    obtain ⟨q, hq, hqz⟩ := hz
    rw [← hqz]
    exact hU.isSurfaceAt hCU hq ((cylinder C).isSurfaceAt q hq)

/-! ### Morphisms -/

variable {φ ψ : ℝ → ℝ}

/-- A smooth function with values between `0` and `1` that is `0` up to `a` and `1` from `b` on. -/
theorem exists_transition {a b : ℝ} (hab : a < b) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ a, χ t = 0) ∧ ∀ t, b ≤ t → χ t = 1 := by
  have hab' := sub_pos.2 hab
  refine ⟨fun t => Real.smoothTransition ((t - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun t =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht)
        hab'.le), fun t ht => Real.smoothTransition.one_of_one_le ?_⟩
  rw [le_div_iff₀ hab', one_mul]
  linarith

/-- A curve arises from itself. -/
theorem Curve.isStretch_id (C : Curve annulus) : C.IsStretch (fun r => r) C := by
  refine ⟨⟨univ ×ˢ Ioi 0, .id (isOpen_univ.prod isOpen_Ioi) fun t r h => h.2, fun q hq =>
    ⟨mem_univ _, norm_pos_iff.2 (C.subset hq.1)⟩⟩, ?_, image_empty _⟩
  exact (image_congr fun q _ => stretch_eq_self rfl).trans (image_id _)

/-- The surface on which the radii change in the course of the levels. -/
theorem DottedSurface.exists_isStretch_lerp {W : DottedSurface C D} {V : DottedSurface C' D'}
    (h : W.IsStretch f V) (h₁ : D.IsStretch ψ D') {ε : ℝ} (hε : 0 < ε)
    (hf1 : ∀ q ∈ W.carrier, 1 - ε < q.2 → f q.2 ‖q.1‖ = ψ ‖q.1‖) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (h0 : ∀ t < ε, χ t = 0)
    (h1 : ∀ t, 1 - ε < t → χ t = 1) :
    ∃ X : DottedSurface C D', W.IsStretch (fun t r => (1 - χ t) * r + χ t * f t r) X := by
  obtain ⟨U, hU, hWU⟩ := h.exists_isLevelMap
  refine exists_isStretch C.isStretch_id h₁ ⟨U, (IsLevelMap.id hU.isOpen hU.radius_pos).lerp hU hχ
    hχI, hWU⟩ hε (fun q _ ht => ?_) fun q hq ht => ?_
  · simp only [h0 _ ht, sub_zero, one_mul, zero_mul, add_zero]
  · simp only [h1 _ ht, sub_self, zero_mul, one_mul, zero_add, hf1 q hq ht]

/-- The interpolation from the identity to a change `φ` of the radii. -/
def ramp (φ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (3 * t - 1)) * r + Real.smoothTransition (3 * t - 1) * φ r

/-- The surface over which the radii of a curve change. -/
theorem exists_isStretch_ramp (h : C.IsStretch φ D) :
    ∃ V : DottedSurface C D, (cylinder C).IsStretch (ramp φ) V :=
  exists_isStretch_lerp h h (ε := 1 / 3) (by norm_num) (fun _ _ _ => rfl)
    (χ := fun t => Real.smoothTransition (3 * t - 1))
    (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    fun t ht => Real.smoothTransition.one_of_one_le (by linarith)

/-- The morphism from a curve to the one that arises from it by a change of the radii. -/
def stretchMor (k : Type*) [CommRing k] (h : C.IsStretch φ D) : Mor k C D :=
  cls k (exists_isStretch_ramp h).choose

/-- The morphism does not depend on the way in which the radii change in the course of the
levels. -/
theorem stretchMor_eq (h : C.IsStretch φ D) {V : DottedSurface C D}
    (hV : (cylinder C).IsStretch f V) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ z ∈ C.carrier, ∀ t < ε, f t ‖z‖ = ‖z‖)
    (h1 : ∀ z ∈ C.carrier, ∀ t, 1 - ε < t → f t ‖z‖ = φ ‖z‖) : stretchMor k h = cls k V := by
  refine (exists_isStretch_ramp h).choose_spec.cls_eq hV (lt_min hε (show (0 : ℝ) < 1 / 3 by
    norm_num)) fun q hq ht => ?_
  rcases ht with ht | ht
  · rw [h0 _ hq.1 _ (ht.trans_le (min_le_left _ _)), ramp, Real.smoothTransition.zero_of_nonpos
      (by linarith [min_le_right ε (1 / 3)])]
    ring
  · rw [h1 _ hq.1 _ (by linarith [min_le_left ε (1 / 3)]), ramp, Real.smoothTransition.one_of_one_le
      (by linarith [min_le_right ε (1 / 3)])]
    ring

/-- A dotted surface is a cylinder without dots near its ends. -/
theorem DottedSurface.exists_dot_collar {M : Opens ℂ} {C D : Curve M} (W : DottedSurface C D)
    {a : ℝ} (ha : 0 < a) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ (∀ (z : ℂ) (t : ℝ),
      (t < ε → ((z, t) ∈ W.carrier ↔ z ∈ C.carrier)) ∧
        (1 - ε < t → ((z, t) ∈ W.carrier ↔ z ∈ D.carrier))) ∧
      ∀ p ∈ W.dots, ε ≤ p.2 ∧ p.2 ≤ 1 - ε := by
  obtain ⟨δ, hδ, hcol⟩ := W.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have h1 := (W.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ))
    (p := fun p ε => ε < p.2 ∧ ε < 1 - p.2)).2 fun p hp =>
      (small (W.dots_subset hp).2.2.1).and (small (sub_pos.2 (W.dots_subset hp).2.2.2))
  obtain ⟨ε, ⟨h2, h3, h4⟩, hε⟩ := ((h1.and ((small ha).and (small hδ))).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)).exists
  exact ⟨ε, hε, h3.le, fun z t => ⟨fun ht => (hcol z t).1 (ht.trans h4),
    fun ht => (hcol z t).2 (by linarith)⟩, fun p hp => ⟨(h2 p hp).1.le, by linarith [(h2 p hp).2]⟩⟩

/-- **Naturality.**  If the radii of a surface change, then it makes no difference whether one
changes first the radii of its lower end and passes along the new surface, or passes along the
surface and changes the radii of its upper end. -/
theorem stretchMor_comp_cls {W : DottedSurface C D} {V : DottedSurface C' D'} (h : W.IsStretch f V)
    (h₀ : C.IsStretch φ C') (h₁ : D.IsStretch ψ D') {a : ℝ} (ha : 0 < a)
    (hf0 : ∀ q ∈ W.carrier, q.2 < a → f q.2 ‖q.1‖ = φ ‖q.1‖)
    (hf1 : ∀ q ∈ W.carrier, 1 - a < q.2 → f q.2 ‖q.1‖ = ψ ‖q.1‖) :
    comp _ _ _ (stretchMor k h₀) (cls k V) = comp _ _ _ (cls k W) (stretchMor k h₁) := by
  obtain ⟨ε, hε, hεa, hcol, hdots⟩ := W.exists_dot_collar (lt_min ha (show (0 : ℝ) < 1 / 2 by
    norm_num))
  have hε1 := hεa.trans (min_le_right _ _)
  replace hεa := hεa.trans (min_le_left _ _)
  -- the radii change below the surface
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_transition (a := ε / 8) (b := ε / 4) (by linarith)
  obtain ⟨X, hX⟩ := exists_isStretch_lerp h h₁ (ε := ε / 8) (by linarith)
    (fun q hq ht => hf1 q hq (by linarith)) hχ hχI (fun t ht => hχ0 t ht.le)
    fun t ht => hχ1 t (by linarith)
  obtain ⟨S, hS⟩ := exists_isStretch_lerp h₀ h₀ (ε := ε / 8) (by linarith) (fun q hq ht => rfl) hχ
    hχI (fun t ht => hχ0 t ht.le) fun t ht => hχ1 t (by linarith)
  have e₀ : cls k (S.stack V) = cls k X := by
    refine cls_stack_eq (c := ε / 2) (δ := ε / 4) (by linarith) (by linarith) (by linarith)
      (fun z t ht => ?_) (fun z t ht => ?_) (fun z t ht => ?_) (fun z t ht => ?_) ?_ ?_ ?_
    · rw [← hS.carrier_eq, ← hX.carrier_eq]
      refine mem_stretch_congr (fun z => ?_) (fun z hz => ?_) z
      · rw [(hcol z t).1 (by linarith)]
        simp [cylinder]
      · rw [hf0 (z, t) (((hcol z t).1 (by linarith)).2 hz.1) (by show t < a; linarith)]
    · have e : z ∈ C'.carrier ↔ (z, t) ∈ (cylinder C').carrier := by simp [cylinder]
      rw [e, ← hS.carrier_eq, ← h₀.carrier_eq]
      refine mem_stretch_congr (fun z => Iff.rfl) (fun z hz => ?_) z
      simp [hχ1 t (by linarith)]
    · rw [← h.carrier_eq, ← hX.carrier_eq]
      refine mem_stretch_congr (fun z => Iff.rfl) (fun z hz => ?_) z
      simp [hχ1 t (by linarith)]
    · have e : z ∈ C'.carrier ↔ (z, t) ∈ (cylinder C').carrier := by simp [cylinder]
      rw [e, ← h.carrier_eq, ← h₀.carrier_eq]
      refine mem_stretch_congr (fun z => ?_) (fun z hz => ?_) z
      · rw [(hcol z t).1 (by linarith)]
        simp [cylinder]
      · exact hf0 (z, t) hz (by show t < a; linarith)
    · rw [← hX.dots_eq, ← hS.dots_eq, ← h.dots_eq]
      show _ = _ '' ∅ ∪ _
      rw [image_empty, empty_union]
      refine image_congr fun q hq => stretch_congr ?_
      simp [hχ1 q.2 (by linarith [(hdots q hq).1])]
    · rw [← hS.dots_eq]
      show ∀ p ∈ _ '' ∅, _
      simp
    · rw [← h.dots_eq]
      rintro _ ⟨q, hq, rfl⟩
      show _ < q.2
      linarith [(hdots q hq).1]
  -- the radii change above the surface
  obtain ⟨χ', hχ', hχI', hχ0', hχ1'⟩ := exists_transition (a := 1 - ε / 4) (b := 1 - ε / 8)
    (by linarith)
  obtain ⟨X', hX'⟩ := exists_isStretch_lerp h h₁ (ε := ε / 8) (by linarith)
    (fun q hq ht => hf1 q hq (by linarith)) hχ' hχI' (fun t ht => hχ0' t (by linarith))
    fun t ht => hχ1' t ht.le
  obtain ⟨S', hS'⟩ := exists_isStretch_lerp h₁ h₁ (ε := ε / 8) (by linarith) (fun q hq ht => rfl)
    hχ' hχI' (fun t ht => hχ0' t (by linarith)) fun t ht => hχ1' t ht.le
  have e₁ : cls k (W.stack S') = cls k X' := by
    refine cls_stack_eq (c := 1 - ε / 2) (δ := ε / 4) (by linarith) (by linarith) (by linarith)
      (fun z t ht => ?_) (fun z t ht => ?_) (fun z t ht => ?_) (fun z t ht => ?_) ?_ ?_ ?_
    · have e : (z, t) ∈ W.carrier ↔ (z, t) ∈ stretch (fun _ r => r) '' W.carrier := by
        rw [image_congr fun q _ => stretch_eq_self (q := q) (f := fun _ r => r) rfl, image_id']
      rw [e, ← hX'.carrier_eq]
      refine mem_stretch_congr (fun z => Iff.rfl) (fun z hz => ?_) z
      simp [hχ0' t (by linarith)]
    · exact (hcol z t).2 (by linarith)
    · rw [← hS'.carrier_eq, ← hX'.carrier_eq]
      refine mem_stretch_congr (fun z => ?_) (fun z hz => ?_) z
      · rw [(hcol z t).2 (by linarith)]
        simp [cylinder]
      · rw [hf1 (z, t) (((hcol z t).2 (by linarith)).2 hz.1) (by show _ < t; linarith)]
    · have e : z ∈ D.carrier ↔ (z, t) ∈ stretch (fun _ r => r) '' (cylinder D).carrier := by
        rw [image_congr fun q _ => stretch_eq_self (q := q) (f := fun _ r => r) rfl, image_id']
        simp [cylinder]
      rw [e, ← hS'.carrier_eq]
      refine mem_stretch_congr (fun z => Iff.rfl) (fun z hz => ?_) z
      simp [hχ0' t (by linarith)]
    · rw [← hX'.dots_eq, ← hS'.dots_eq]
      show _ = _ ∪ _ '' ∅
      rw [image_empty, union_empty]
      refine (image_congr fun q hq => stretch_eq_self ?_).trans (image_id' _)
      simp [hχ0' q.2 (by linarith [(hdots q hq).2])]
    · intro q hq
      linarith [(hdots q hq).2]
    · rw [← hS'.dots_eq]
      show ∀ p ∈ _ '' ∅, _
      simp
  rw [stretchMor_eq h₀ hS (ε := ε / 8) (by linarith) (fun z _ t ht => by simp [hχ0 t ht.le])
    (fun z _ t ht => by simp [hχ1 t (by linarith)]),
    stretchMor_eq h₁ hS' (ε := ε / 8) (by linarith) (fun z _ t ht => by simp [hχ0' t (by linarith)])
    (fun z _ t ht => by simp [hχ1' t ht.le]), comp_cls, comp_cls, e₀, e₁]
  refine hX.cls_eq hX' (ε := ε / 8) (by linarith) fun q hq ht => ?_
  rcases ht with ht | ht
  · simp [hχ0 _ ht.le, hχ0' q.2 (by linarith)]
  · simp [hχ1 q.2 (by linarith), hχ1' _ ht.le]

/-! ### Compositions -/

/-- The radii change twice. -/
theorem DottedSurface.IsStretch.comp {C'' D'' : Curve annulus} {W : DottedSurface C D}
    {V : DottedSurface C' D'} {X : DottedSurface C'' D''} (h' : V.IsStretch g X)
    (h : W.IsStretch f V) : W.IsStretch (fun t r => g t (f t r)) X := by
  obtain ⟨U, hU, hWU⟩ := h.exists_isLevelMap
  obtain ⟨U', hU', hVU'⟩ := h'.exists_isLevelMap
  have hF : ContinuousOn (fun p : ℝ × ℝ => (p.1, f p.1 p.2)) U :=
    continuous_fst.continuousOn.prodMk hU.contDiffOn.continuousOn
  have hopen := hF.isOpen_inter_preimage hU.isOpen hU'.isOpen
  refine ⟨⟨U ∩ (fun p : ℝ × ℝ => (p.1, f p.1 p.2)) ⁻¹' U',
    hU'.comp (hU.mono hopen inter_subset_left) fun t r hp => hp.2, fun q hq => ⟨hWU hq, ?_⟩⟩, ?_,
    ?_⟩
  · have h1 : stretch f q ∈ space U' := hVU' (h.carrier_eq ▸ mem_image_of_mem _ hq)
    have h2 : ((stretch f q).2, ‖(stretch f q).1‖) ∈ U' := h1
    rwa [hU.norm_stretch (hWU hq)] at h2
  · rw [← hU.image_image hWU, h.carrier_eq, h'.carrier_eq]
  · rw [← hU.image_image fun q hq => hWU (W.dots_subset hq).1, h.dots_eq, h'.dots_eq]

variable {E : Curve annulus}

/-- A change of the radii that fixes those of the curve gives the identity. -/
theorem stretchMor_eq_cylinder (h : C.IsStretch φ C) (hφ : ∀ z ∈ C.carrier, φ ‖z‖ = ‖z‖) :
    stretchMor k h = cls k (cylinder C) :=
  stretchMor_eq h C.isStretch_id one_pos (fun _ _ _ _ => rfl) fun z hz _ _ => (hφ z hz).symm

/-- **Composition** of two changes of the radii. -/
theorem stretchMor_comp (h : C.IsStretch φ D) (h' : D.IsStretch ψ E) :
    AnnularCobordism.comp _ _ _ (stretchMor k h) (stretchMor k h') =
      stretchMor k (h'.comp h : C.IsStretch (fun r => ψ (φ r)) E) := by
  have hV := (exists_isStretch_ramp h').choose_spec
  refine (stretchMor_comp_cls (k := k) (hV.comp h) h (h'.comp h : C.IsStretch (fun r => ψ (φ r)) E)
    (a := 1 / 3) (by norm_num) (fun q _ ht => ?_) fun q hq ht => ?_).trans
    (CategoryTheory.Category.id_comp (X := (⟨C⟩ : BarNatan k annulus)) (Y := ⟨E⟩) _)
  · rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [ramp, Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- The isomorphism depends only on the change of the radii of the curve. -/
theorem stretchMor_congr (h : C.IsStretch φ D) (h' : C.IsStretch ψ D)
    (hφ : ∀ z ∈ C.carrier, φ ‖z‖ = ψ ‖z‖) : stretchMor k h = stretchMor k h' := by
  refine stretchMor_eq h (exists_isStretch_ramp h').choose_spec (ε := 1 / 3) (by norm_num)
    (fun z _ t ht => ?_) fun z hz t ht => ?_
  · rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [ramp, Real.smoothTransition.one_of_one_le (by linarith), hφ z hz]
    ring

/-- A change of the radii can be undone. -/
theorem Curve.IsStretch.exists_symm (h : C.IsStretch φ D) :
    ∃ ψ : ℝ → ℝ, D.IsStretch ψ C ∧ (∀ z ∈ C.carrier, ψ (φ ‖z‖) = ‖z‖) ∧
      ∀ z ∈ D.carrier, φ (ψ ‖z‖) = ‖z‖ := by
  obtain ⟨U, hU, hCU⟩ := h.exists_isLevelMap
  let U₀ : Set ℝ := {r | ((0 : ℝ), r) ∈ U}
  have hU₀ : IsOpen U₀ := hU.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hφ : ContDiffOn ℝ ∞ φ U₀ := hU.contDiffOn.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun r hr => hr
  have hmono : StrictMonoOn φ U₀ := fun r hr s hs => hU.lt 0 r s hr hs
  obtain ⟨hopen, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hU₀ hφ hmono.injOn fun r hr => by
    have hd := hU.deriv_pos 0 r hr
    have e : ∀ v, fderiv ℝ φ r v = v * deriv φ r := fun v => by
      rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    refine ⟨fun v w hvw => ?_, fun w => ⟨w / deriv φ r, ?_⟩⟩
    · rw [e, e] at hvw
      exact mul_right_cancel₀ hd.ne' hvw
    · rw [e, div_mul_cancel₀ _ hd.ne']
  set ψ := invFunOn φ U₀
  have hψφ : ∀ r ∈ U₀, ψ (φ r) = r := fun r hr =>
    hmono.injOn (invFunOn_mem (mem_image_of_mem _ hr)) hr (invFunOn_eq (mem_image_of_mem _ hr))
  have hC : ∀ z ∈ C.carrier, ‖z‖ ∈ U₀ := fun z hz => hCU (a := (z, 0)) ⟨hz, mem_univ _⟩
  have hlevel : IsLevelMap (univ ×ˢ (φ '' U₀)) fun _ => ψ := by
    refine ⟨isOpen_univ.prod hopen, hψ.comp contDiff_snd.contDiffOn fun p hp => hp.2, ?_, ?_, ?_,
      ?_⟩
    · rintro t _ ⟨-, r, hr, rfl⟩
      exact hU.pos 0 r hr
    · rintro t _ ⟨-, r, hr, rfl⟩
      rw [hψφ r hr]
      exact hU.radius_pos 0 r hr
    · rintro t _ _ ⟨-, r, hr, rfl⟩ ⟨-, s, hs, rfl⟩ hrs
      rw [hψφ r hr, hψφ s hs]
      exact (hmono.lt_iff_lt hr hs).1 hrs
    · rintro t _ ⟨-, r, hr, rfl⟩
      have h1 : DifferentiableAt ℝ ψ (φ r) :=
        (hψ.contDiffAt (hopen.mem_nhds (mem_image_of_mem _ hr))).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ φ r :=
        (hφ.contDiffAt (hU₀.mem_nhds hr)).differentiableAt (by simp)
      have h3 : ψ ∘ φ =ᶠ[𝓝 r] _root_.id := by
        filter_upwards [hU₀.mem_nhds hr] with s hs using hψφ s hs
      have h4 := h3.deriv_eq
      rw [deriv_comp r h1 h2, deriv_id] at h4
      exact pos_of_mul_pos_left (h4 ▸ one_pos) (hU.deriv_pos 0 r hr).le
  refine ⟨ψ, ⟨⟨_, hlevel, ?_⟩, ?_, image_empty _⟩, fun z hz => hψφ _ (hC z hz), fun z hz => ?_⟩
  · rw [← h.carrier_eq]
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨mem_univ _, ‖q.1‖, hC _ hq.1, ?_⟩
    exact (hU.norm_stretch (hCU hq)).symm
  · rw [← h.carrier_eq, image_image]
    refine (image_congr fun q hq => ?_).trans (image_id _)
    rw [stretch_stretch (hU.ne_zero (hCU hq)) (hU.pos _ _ (hCU hq))]
    exact stretch_eq_self (hψφ _ (hC _ hq.1))
  · have hz' : (z, (0 : ℝ)) ∈ (cylinder D).carrier := ⟨hz, mem_univ _⟩
    rw [← h.carrier_eq] at hz'
    obtain ⟨q, hq, hqz⟩ := hz'
    have e : ‖z‖ = φ ‖q.1‖ := by
      rw [← show (stretch (fun _ => φ) q).1 = z from congrArg Prod.fst hqz,
        hU.norm_stretch (hCU hq)]
    rw [e, hψφ _ (hC _ hq.1)]

/-- The isomorphism from a curve to the one that arises from it by a change of the radii. -/
def stretchIso (k : Type*) [CommRing k] (h : C.IsStretch φ D) :
    (⟨C⟩ : BarNatan k annulus) ≅ ⟨D⟩ where
  hom := stretchMor k h
  inv := stretchMor k h.exists_symm.choose_spec.1
  hom_inv_id := (stretchMor_comp h h.exists_symm.choose_spec.1).trans
    (stretchMor_eq_cylinder _ h.exists_symm.choose_spec.2.1)
  inv_hom_id := (stretchMor_comp h.exists_symm.choose_spec.1 h).trans
    (stretchMor_eq_cylinder _ h.exists_symm.choose_spec.2.2)

end FurtherNotions.AnnularCobordism
