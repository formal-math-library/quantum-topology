/-
Families of coordinates in which radial data along a straight seam are standard.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamFrames

/-!
# Families of coordinates along a straight seam

Radial data along a straight seam which depend smoothly on a parameter are standard in coordinates
which depend smoothly on it, too: the fields are linearised together, as one field with parameters.

## Main definitions

* `FoamBifolds.IsRadialFamilyAt`: families of radial data.
* `FoamBifolds.IsFrameFamily`: families of coordinates in which they are standard.

## Main result

* `FoamBifolds.exists_isFrameFamily`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

/-- Partial derivatives. -/
theorem fderiv_apply_zero_left {P Y W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : P × Y → W} {q : P × Y} (h : DifferentiableAt ℝ f q) (v : Y) :
    fderiv ℝ f q (0, v) = fderiv ℝ (fun y => f (q.1, y)) q.2 v :=
  (DFunLike.congr_fun (HasFDerivAt.comp (f := fun y => (q.1, y)) q.2 h.hasFDerivAt
    (hasFDerivAt_prodMk_right q.1 q.2)).fderiv v).symm

/-- A form on space-time which is positive on the normal vectors of the line only sees these. -/
theorem apply_eq_of_nonneg {B : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hp : ∀ v, 0 ≤ B v v) (h0 : ∀ v, v.2 = 0 → B v v = 0) (v w : SpaceTime) :
    B v w = B (0, v.2) (0, w.2) := by
  have h1 (u w) (hu : u.2 = 0) : B u w = 0 := by
    by_contra h
    have h1 := hp (w - ((B w w + 1) / (2 * B u w)) • u)
    have h2 : (B w w + 1) / (2 * B u w) * B u w = (B w w + 1) / 2 := by field_simp
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h0 u hu, hs w u, h2] at h1
    linarith
  have h2 (v : SpaceTime) : v = (v.1, 0) + (0, v.2) := by simp
  rw [h2 v, h2 w]
  simp only [map_add, add_apply]
  rw [h1 (v.1, 0) _ rfl, h1 (v.1, 0) _ rfl, hs (0, v.2) (w.1, 0), h1 (w.1, 0) _ rfl]
  simp

/-- Injective linear maps of space have inverses, which depend smoothly on them. -/
theorem contDiffAt_inverse_of_injective {T : Space →L[ℝ] Space} (h : Function.Injective T) :
    ContDiffAt ℝ ∞ ContinuousLinearMap.inverse T ∧ (∀ v, T.inverse (T v) = v) ∧
      ∀ v, T (T.inverse v) = v := by
  obtain ⟨e, rfl⟩ : ∃ e : Space ≃L[ℝ] Space, (e : Space →L[ℝ] Space) = T :=
    ⟨(LinearEquiv.ofInjectiveEndo T.toLinearMap h).toContinuousLinearEquiv, by ext v; rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact ⟨contDiffAt_map_inverse e, e.symm_apply_apply, e.apply_symm_apply⟩

/-- Near the point `z` the radial data `E t`, `G t` depend smoothly on the parameter `t`. -/
def IsRadialFamilyAt (S Z : Set SpaceTime) (E : ℝ → SpaceTime → SpaceTime)
    (G : ℝ → SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (z : SpaceTime) : Prop :=
  ∀ᶠ x in 𝓝 z, ∀ t, IsRadialData S Z (E t) (G t) x ∧
    ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => E q.1 q.2) (t, x) ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => G q.1 q.2) (t, x)

/-- The vector fields `E t` as one vector field on the space of all `t`, `s` and `y`. -/
def totalField (E : ℝ → SpaceTime → SpaceTime) (q : (ℝ × ℝ) × Space) : (ℝ × ℝ) × Space :=
  ((0, (E q.1.1 (q.1.2, q.2)).1), (E q.1.1 (q.1.2, q.2)).2)

variable {S Z : Set SpaceTime} {E : ℝ → SpaceTime → SpaceTime}
  {G : ℝ → SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {p : ℝ × ℝ}

theorem IsRadialFamilyAt.eventually (h : IsRadialFamilyAt S Z E G (p.2, 0)) :
    ∀ᶠ q : (ℝ × ℝ) × Space in 𝓝 (p, 0), IsRadialData S Z (E q.1.1) (G q.1.1) (q.1.2, q.2) ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => E q.1 q.2) (q.1.1, q.1.2, q.2) ∧
        ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => G q.1 q.2) (q.1.1, q.1.2, q.2) := by
  have h1 : Continuous fun q : (ℝ × ℝ) × Space => (q.1.2, q.2) := by fun_prop
  exact ((h1.tendsto (p, 0)).eventually h).mono fun q hq => hq q.1.1

theorem IsRadialFamilyAt.isRadialAt (hZ : Z = {q | q.2 = 0})
    (h : IsRadialFamilyAt S Z E G (p.2, 0)) : IsRadialAt (totalField E) p := by
  subst hZ
  have h1 : ∀ᶠ q in 𝓝 (p, (0 : Space)), ContDiffAt ℝ ∞ (totalField E) q := by
    filter_upwards [h.eventually] with q hq
    have h2 := hq.2.1.comp (f := fun q : (ℝ × ℝ) × Space => (q.1.1, q.1.2, q.2)) q (by fun_prop)
    exact (contDiffAt_const.prodMk h2.fst).prodMk h2.snd
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun p : ℝ × ℝ => (p, (0 : Space))) (𝓝 p) (𝓝 (p, 0)) :=
    (Continuous.prodMk_left (0 : Space)).tendsto p
  filter_upwards [h2.eventually h1, h2.eventually h.eventually] with r hr hr'
  obtain ⟨h3, h4⟩ := hr'.1.eq_zero.self_of_nhds rfl
  refine ⟨by simp [totalField, h3], fun y => ?_⟩
  have h5 := hr'.1.smooth.self_of_nhds.1.differentiableAt (by simp)
  have h6 := HasFDerivAt.comp (f := fun y : Space => (r, y)) 0
    (hr.differentiableAt (by simp)).hasFDerivAt.snd (hasFDerivAt_prodMk_right r 0)
  have h7 := HasFDerivAt.comp (f := fun y : Space => (r.2, y)) 0 h5.hasFDerivAt.snd
    (hasFDerivAt_prodMk_right r.2 0)
  exact (DFunLike.congr_fun (h6.unique h7) y).trans
    (sub_eq_zero.1 ((isTangentAt_line_iff rfl).1 (h4 (0, y))))

/-- On the line the forms are pulled back from the standard inner product of space by linear maps
which depend smoothly on the point and the parameter. -/
theorem exists_root (hZ : Z = {q | q.2 = 0}) : ∃ T : ℝ × ℝ → Space →L[ℝ] Space,
    ∀ p : ℝ × ℝ, IsRadialFamilyAt S Z E G (p.2, 0) → ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ T r ∧
      Function.Injective (T r) ∧ ∀ v w, G r.1 (r.2, 0) v w = ⟪T r v.2, T r w.2⟫ := by
  subst hZ
  obtain ⟨F, hF⟩ := exists_smooth_root
  let P : (SpaceTime →L[ℝ] ℝ) →L[ℝ] Space →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ Space SpaceTime ℝ).flip (.inr ℝ ℝ Space)
  let Γ (r : ℝ × ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ := P ∘L G r.1 (r.2, 0) ∘L .inr ℝ ℝ Space
  refine ⟨fun r => F (Γ r), fun p h => ?_⟩
  have h1 : Tendsto (fun r : ℝ × ℝ => (r, (0 : Space))) (𝓝 p) (𝓝 (p, 0)) :=
    (Continuous.prodMk_left (0 : Space)).tendsto p
  filter_upwards [h1.eventually h.eventually] with r hr
  obtain ⟨h2, h3⟩ := hr.1.inner.self_of_nhds rfl
  have h4 (v : SpaceTime) (hv : v.2 = 0) : G r.1 (r.2, 0) v v = 0 :=
    (h3 v).2.2 ((isTangentAt_line_iff rfl).2 hv)
  obtain ⟨h5, h6⟩ := hF (Γ r) (fun v w => h2 _ _) fun v hv => (h3 (0, v)).1.lt_of_ne fun h =>
    hv ((isTangentAt_line_iff rfl).1 ((h3 (0, v)).2.1 h.symm))
  have h7 (v w) : G r.1 (r.2, 0) v w = ⟪F (Γ r) v.2, F (Γ r) w.2⟫ :=
    (apply_eq_of_nonneg h2 (fun v => (h3 v).1) h4 v w).trans (h6 _ _).symm
  refine ⟨h5.comp r ?_, (injective_iff_map_eq_zero _).2 fun v hv => ?_, h7⟩
  · exact contDiffAt_const.clm_comp ((hr.2.2.comp (f := fun r : ℝ × ℝ => (r.1, r.2, (0 : Space))) r
      (by fun_prop)).clm_comp contDiffAt_const)
  · have h8 := h7 (0, v) (0, v)
    rw [hv, inner_zero_left] at h8
    exact (isTangentAt_line_iff rfl).1 ((h3 (0, v)).2.1 h8)

/-- Linearisations keep the parameter. -/
theorem IsLinearisationAt.eventually_fst_fst {e : (ℝ × ℝ) × Space → (ℝ × ℝ) × Space}
    (h : IsLinearisationAt (totalField E) e p) : ∀ᶠ q in 𝓝 (p, (0 : Space)), (e q).1.1 = q.1.1 := by
  filter_upwards [eventually_forall_smul h.1,
    (continuous_fst.tendsto (p, (0 : Space))).eventually h.2] with q hq hq0
  have h1 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun u : ℝ => (e (q.1, u • q.2)).1.1)
      (fderiv ℝ e (q.1, u • q.2) (0, q.2)).1.1 u := by
    have h2 := ((hq u ⟨hu.1, by linarith [hu.2]⟩).1.differentiableAt (by simp)).hasFDerivAt.fst.fst
    refine (h2.comp_hasDerivAt u ((hasDerivAt_const u q.1).prodMk
      ((hasDerivAt_id u).smul_const q.2))).congr_deriv ?_
    simp
  obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope _ _ one_pos
    (fun u hu => (h1 u hu).continuousAt.continuousWithinAt)
    fun u hu => h1 u (Ioo_subset_Icc_self hu)
  have h3 : (fderiv ℝ e (q.1, c • q.2) (0, q.2)).1.1 = 0 := by
    have h4 := congrArg (fun v => v.1.1) (hq c ⟨hc.1.le, by linarith [hc.2]⟩).2
    have h5 : ((0 : ℝ × ℝ), c • q.2) = c • (0, q.2) := by simp
    simp only [h5, map_smul, Prod.smul_fst, totalField, smul_eq_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left hc.1.ne'
  rw [h3] at h2
  simpa [hq0.1, sub_eq_zero] using h2.symm

/-- Linearisations keep the half-planes. -/
theorem IsLinearisationAt.eventually_mem_rays_iff {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hZ : Z = {q | q.2 = 0})
    (h : IsRadialFamilyAt {q | q.2 ∈ rays d} Z E G (p.2, 0))
    {e : (ℝ × ℝ) × Space → (ℝ × ℝ) × Space} (he : IsLinearisationAt (totalField E) e p) :
    ∀ᶠ q in 𝓝 (p, (0 : Space)),
      ((e q).2 ∈ rays d ↔ q.2 ∈ rays d) ∧ ((e q).2 = 0 ↔ q.2 = 0) := by
  have h0 (x : Space) : (∀ i, ∃ c : ℝ, 0 ≤ c ∧ x = c • d i) ↔ x = 0 := by
    refine ⟨fun h1 => by_contra fun hx => ?_, fun h1 i => ⟨0, le_rfl, by simp [h1]⟩⟩
    have h2 (i : Fin 3) : SameRay ℝ x (d i) := by
      obtain ⟨c, hc, h3⟩ := h1 i
      exact h3 ▸ SameRay.sameRay_nonneg_smul_left _ hc
    exact hr 0 1 (by simp) ((h2 0).symm.trans (h2 1) fun h => (hx h).elim)
  refine (eventually_all.2 fun i => he.eventually_mem_ray_iff (h.isRadialAt hZ) (hd i) ?_).mono
    fun q hq => ⟨exists_congr hq, (h0 _).symm.trans ((forall_congr' hq).trans (h0 _))⟩
  subst hZ
  filter_upwards [h.eventually] with q hq
  rintro ⟨c, hc, hqc⟩
  obtain rfl | hc := hc.eq_or_lt
  · have h1 := (hq.1.eq_zero.self_of_nhds (by simpa using hqc)).1
    exact ⟨0, by simp [totalField, h1]⟩
  · exact exists_eq_smul_of_isTangentAt hd hr hc (q := (q.1.2, q.2)) hqc
      (hq.1.isTangentAt.self_of_nhds ⟨i, c, hc.le, hqc⟩)

/-- At the point `q` the maps `Ψ` are coordinates in which the field is radial, the form is the
standard one, and `S` consists of the rays in the directions `m`. -/
structure IsFrameFamily (S : Set SpaceTime) (E : ℝ → SpaceTime → SpaceTime)
    (G : ℝ → SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (Ψ : (ℝ × ℝ) × Space → SpaceTime)
    (m : ℝ × ℝ → Fin 3 → Space) (q : (ℝ × ℝ) × Space) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ Ψ q
  radial : fderiv ℝ Ψ q (0, q.2) = E q.1.1 (Ψ q)
  mem_iff : (Ψ q ∈ S ↔ q.2 ∈ rays (m q.1)) ∧ ((Ψ q).2 = 0 ↔ q.2 = 0)
  injective : ∀ v : Space, (fderiv ℝ Ψ (q.1, 0) (0, v)).2 = 0 → v = 0
  fixed : Ψ (q.1, 0) = (q.1.2, 0)
  contDiffAt_directions : ContDiffAt ℝ ∞ m q.1
  norm_eq_one : ∀ i, ‖m q.1 i‖ = 1
  ne : ∀ i j, i ≠ j → m q.1 i ≠ m q.1 j
  inner : ∀ v w : Space, G q.1.1 (q.1.2, 0) (fderiv ℝ Ψ (q.1, 0) (0, v))
    (fderiv ℝ Ψ (q.1, 0) (0, w)) = ⟪v, w⟫

/-- **Families of radial data along a straight seam are standard in families of coordinates.** -/
theorem exists_isFrameFamily {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) (hS : S = {q | q.2 ∈ rays d})
    (hZ : Z = {q | q.2 = 0}) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h : ∀ p ∈ K, IsRadialFamilyAt S Z E G (p.2, 0)) :
    ∃ Ψ m, ∀ p ∈ K, ∀ᶠ q in 𝓝 (p, (0 : Space)), IsFrameFamily S E G Ψ m q := by
  obtain ⟨e, he⟩ := exists_isLinearisationAt hK fun p hp => (h p hp).isRadialAt hZ
  obtain ⟨T, hT⟩ := exists_root (S := S) (E := E) (G := G) hZ
  let π : (ℝ × ℝ) × Space →L[ℝ] SpaceTime :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L .fst ℝ (ℝ × ℝ) Space).prod (.snd ℝ (ℝ × ℝ) Space)
  let B (q : (ℝ × ℝ) × Space) : (ℝ × ℝ) × Space := (q.1, (T q.1).inverse q.2)
  refine ⟨π ∘ e ∘ B, fun r i => ‖T r (d i)‖⁻¹ • T r (d i), fun p hp => ?_⟩
  have h1 : ∀ᶠ q in 𝓝 (p, (0 : Space)), ContDiffAt ℝ ∞ B q := by
    filter_upwards [(continuous_fst.tendsto (p, (0 : Space))).eventually (hT p (h p hp))] with q hq
    exact contDiffAt_fst.prodMk ((((contDiffAt_inverse_of_injective hq.2.1).1.comp q.1 hq.1).comp q
      contDiffAt_fst).clm_apply contDiffAt_snd)
  have hB0 (r : ℝ × ℝ) : B (r, 0) = (r, 0) := by simp [B]
  have hB : Tendsto B (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h2 := h1.self_of_nhds.continuousAt.tendsto
    rwa [hB0] at h2
  have h2 : ∀ᶠ q in 𝓝 (p, (0 : Space)), ContDiffAt ℝ ∞ (π ∘ e ∘ B) q ∧
      ∀ v, fderiv ℝ (π ∘ e ∘ B) q (0, v) = π (fderiv ℝ e (B q) (0, (T q.1).inverse v)) := by
    filter_upwards [h1, hB.eventually (he p hp).1] with q hq hq'
    have h3 : ContDiffAt ℝ ∞ (π ∘ e ∘ B) q := π.contDiff.contDiffAt.comp q (hq'.1.comp q hq)
    refine ⟨h3, fun v => (fderiv_apply_zero_left (h3.differentiableAt (by simp)) v).trans ?_⟩
    have h4 := HasFDerivAt.comp (f := fun y => B (q.1, y)) q.2 (π.hasFDerivAt.comp _
      (hq'.1.differentiableAt (by simp)).hasFDerivAt) ((hasFDerivAt_prodMk_right q.1 _).comp q.2
        (T q.1).inverse.hasFDerivAt)
    exact DFunLike.congr_fun h4.fderiv v
  have h3 : Tendsto (fun q : (ℝ × ℝ) × Space => (q.1, (0 : Space))) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
    Continuous.tendsto (by fun_prop) (p, (0 : Space))
  have h4 := continuous_fst.tendsto (p, (0 : Space))
  filter_upwards [h2, h3.eventually h2, hB.eventually (he p hp).1, h4.eventually (he p hp).2,
    hB.eventually (he p hp).eventually_fst_fst, h4.eventually (hT p (h p hp)),
    hB.eventually ((he p hp).eventually_mem_rays_iff hd hr hZ (hS ▸ h p hp))]
    with q h5 h6 h7 h8 h9 h10 h11
  have h12 := contDiffAt_inverse_of_injective h10.2.1
  have hTd (i : Fin 3) : T q.1 (d i) ≠ 0 := fun h => hd i (h10.2.1 (h.trans (map_zero _).symm))
  have h13 (v : Space) : (fderiv ℝ (π ∘ e ∘ B) (q.1, 0) (0, v)).2 = (T q.1).inverse v := by
    rw [h6.2, hB0]
    exact h8.2 _
  refine ⟨h5.1, ?_, ⟨?_, ?_⟩, fun v hv => ?_, ?_, ?_, fun i => ?_, ?_, fun v w => ?_⟩
  · rw [h5.2, h7.2]
    change E (e (B q)).1.1 (π (e (B q))) = E q.1.1 (π (e (B q)))
    rw [h9]
  · subst hS
    refine h11.1.trans (exists_congr fun i => ⟨?_, ?_⟩)
    · rintro ⟨c, hc, h13 : (T q.1).inverse q.2 = c • d i⟩
      refine ⟨c * ‖T q.1 (d i)‖, by positivity, ?_⟩
      rw [← h12.2.2 q.2, h13, map_smul, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (hTd i)), mul_one]
    · rintro ⟨c, hc, h13⟩
      refine ⟨c * ‖T q.1 (d i)‖⁻¹, by positivity, ?_⟩
      change (T q.1).inverse q.2 = _
      rw [h13, smul_smul, map_smul, h12.2.1]
  · refine h11.2.trans ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h12.2.2 q.2, show (T q.1).inverse q.2 = 0 from h, map_zero]
    · simp [B, h]
  · rw [← h12.2.2 v, ← h13, hv, map_zero]
  · simp [hB0, h8.1, π]
  · exact contDiffAt_pi.2 fun i => (((h10.1.clm_apply contDiffAt_const).norm ℝ (hTd i)).inv
      (norm_ne_zero_iff.2 (hTd i))).smul (h10.1.clm_apply contDiffAt_const)
  · simp [norm_smul, hTd i]
  · intro i j hij h13
    simp only [← map_smul] at h13
    exact hr i j hij (.inr (.inr ⟨_, _, inv_pos.2 (norm_pos_iff.2 (hTd i)),
      inv_pos.2 (norm_pos_iff.2 (hTd j)), h10.2.1 h13⟩))
  · rw [h10.2.2, h13, h13, h12.2.2, h12.2.2]

end FoamBifolds
