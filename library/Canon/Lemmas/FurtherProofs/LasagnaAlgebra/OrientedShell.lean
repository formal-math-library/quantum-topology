/-
Shells whose surface carries the orientation of their cobordism.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PairDet
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.AgreeAlong
import Canon.Lemmas.Lasagna.GlTwo.Reading.Links
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellValue

/-!
# Oriented shells

A shell over a cobordism fixes the surface as a set.  When the frames of the surface are, moreover,
the negative frames of the cobordism put in the shell, the reading of the shell has the levels and
the co-orientation of the cobordism, so the slab through it is the cobordism without any sign.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.OrientsOver`: the condition on the frames.
* `FurtherProofs.LasagnaAlgebra.pathMap_eq_map`: the slab through such a shell, or through a
  shell over a product, is the cobordism.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric Knot Lasagna Lasagna.GlTwo FloerLinks.Ball

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

open CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight contDiff_slabHeight
  deriv_slabHeight)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The point of the shell of inner radius `r` for a point of space at a time. -/
def shellPlace (r : ℝ) (z : R3 × ℝ) : E4 := ((1 - z.2) * r + z.2) • (skyPoint z.1 : E4)

/-- The frames of the surface over points of the cobordism are its negative frames. -/
def OrientsOver {K T : SphereLink} (E : Lasagna.Diagram (fun _ : Unit => K) T) (r : ℝ)
    {L M : SpaceLink} (S : LinkCobordism L.2 M.2) : Prop :=
  ∀ q ∈ S.surface, ∀ p ∈ E.surface.frames, p.1.proj = shellPlace r q → ∀ u v : R3 × ℝ,
    fderiv ℝ (shellPlace r) q u = vec p.1 → fderiv ℝ (shellPlace r) q v = vec p.2 →
      0 < wedge (S.coframe q) v u

theorem contDiff_shellPlace (r : ℝ) : ContDiff ℝ ∞ (shellPlace r) :=
  (((contDiff_const.sub contDiff_snd).mul contDiff_const).add contDiff_snd).smul
    (contDiff_coe_skyPoint.comp contDiff_fst)

theorem fderiv_shellPlace (r : ℝ) (z v : R3 × ℝ) :
    fderiv ℝ (shellPlace r) z v = v.2 • (1 - r) • (skyPoint z.1 : E4) +
      ((1 - z.2) * r + z.2) • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) z.1 v.1 := by
  have hw : HasFDerivAt (fun y : R3 × ℝ => (1 - y.2) * r + y.2)
      ((1 - r) • ContinuousLinearMap.snd ℝ R3 ℝ) z :=
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_sub 1).mul_const r).add
      hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun y => by simp; ring)
  have h : HasFDerivAt (shellPlace r) _ z := hw.smul
    ((contDiff_coe_skyPoint.differentiable (by simp) _).hasFDerivAt.comp z hasFDerivAt_fst)
  rw [h.fderiv]
  simp [smul_smul, add_comm, mul_comm]

/-- Putting in the shell keeps the orientation of space-time. -/
theorem exists_frameDet_shellPlace {r : ℝ} (hr : r < 1) (z : R3 × ℝ)
    (hz : 0 < (1 - z.2) * r + z.2) :
    (∀ y, ∃ v, fderiv ℝ (shellPlace r) z v = y) ∧ ∃ c : ℝ, 0 < c ∧ ∀ u w a b : R3 × ℝ,
      frameDet (spaceTime (fderiv ℝ (shellPlace r) z u)) (spaceTime (fderiv ℝ (shellPlace r) z w))
        (spaceTime (fderiv ℝ (shellPlace r) z a)) (spaceTime (fderiv ℝ (shellPlace r) z b)) =
          c * frameDet u w a b := by
  set N : E4 := (skyPoint z.1 : E4)
  set D := fderiv ℝ (fun u : R3 => (skyPoint u : E4)) z.1
  set ρ := (1 - z.2) * r + z.2
  obtain ⟨B, hdet, hB⟩ := exists_seenMap ((1 - r) • N) (ρ • D)
  have e : ∀ v : R3 × ℝ, fderiv ℝ (shellPlace r) z v = B (spaceTime.symm v) := fun v => by
    rw [fderiv_shellPlace, hB, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨J, hJ, hsky⟩ := frameDet_skyPoint z.1
  have hN : ‖N‖ = 1 := mem_sphere_zero_iff_norm.1 (skyPoint z.1).2
  have hc : LinearMap.det (B : E4 →ₗ[ℝ] E4) = J * (1 - r) * ρ ^ 3 := by
    have h := hsky ((1 - r) • N) (ρ • EuclideanSpace.single 0 1) (ρ • EuclideanSpace.single 2 1)
      (ρ • EuclideanSpace.single 1 1)
    simp only [map_smul] at h
    simp only [hdet, smul_apply, map_smul]
    rw [h]
    simp [planeDet, inner_smul_right, hN, N]
    ring_nf
    simp
  have hpos : 0 < LinearMap.det (B : E4 →ₗ[ℝ] E4) := by
    rw [hc]
    exact mul_pos (mul_pos hJ (sub_pos.2 hr)) (pow_pos hz 3)
  refine ⟨fun y => ?_, _, hpos, fun u w a b => ?_⟩
  · obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero (B : E4 →ₗ[ℝ] E4) hpos.ne').surjective y
    exact ⟨spaceTime x, by rw [e, ContinuousLinearEquiv.symm_apply_apply]; exact hx⟩
  · simp only [e, frameDet_spaceTime_map, ContinuousLinearEquiv.apply_symm_apply]

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : LinkCobordism L.2 M.2}

/-- Inside the shell the equations of the surface co-orient the cobordism as its own do. -/
theorem pairDet_pos_of_orientsOver (h : IsShellOver E r S) (ho : OrientsOver E r S)
    {q : R3 × ℝ} (hq : q ∈ S.carrier) (ht : q.2 ∈ Ioo (0 : ℝ) 1) {W : Set (ℝ × R3)}
    {f : ℝ × R3 → ℝ × ℝ} (hf : (LevelFamily.ofCobordism S).IsEquation W f)
    (hW : pathPoint id q ∈ W) {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation E.surface (diagramRegion E) U g) (hU : shellPlace r q ∈ U)
    {a b : R3 × ℝ} (ha : fderiv ℝ (f ∘ pathPoint id) q a = (1, 0))
    (hb : fderiv ℝ (f ∘ pathPoint id) q b = (0, 1)) :
    0 < pairDet (fderiv ℝ g (shellPlace r q) (fderiv ℝ (shellPlace r) q a)).swap
      (fderiv ℝ g (shellPlace r q) (fderiv ℝ (shellPlace r) q b)).swap := by
  have hcar : shellPlace r q ∈ E.surface.carrier :=
    (h.smul_skyPoint_mem_iff (Ioo_subset_Icc_self ht) q.1).2 hq
  obtain ⟨hsur, c, hc, hdet⟩ :=
    exists_frameDet_shellPlace h.radius_lt q (h.weight_pos (Ioo_subset_Icc_self ht))
  obtain ⟨V, φ, hφ, s, hs, rfl⟩ := S.exists_chart' q hq
  set y := shellPlace r (φ s)
  set G : R3 × ℝ →L[ℝ] ℝ × ℝ :=
    (fderiv ℝ g y).comp (fderiv ℝ (shellPlace r) (φ s))
  have hgd : DifferentiableAt ℝ g y :=
    (hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hU)).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ (shellPlace r) (φ s) :=
    (contDiff_shellPlace r).differentiable (by simp) _
  have hφd := hφ.differentiableAt hs
  have hev : (g ∘ shellPlace r ∘ φ) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hφ.isOpen.mem_nhds hs,
      (continuous_snd.continuousAt.comp hφd.continuousAt).eventually_mem
        (Ioo_mem_nhds ht.1 ht.2),
      ((contDiff_shellPlace r).continuous.continuousAt.comp hφd.continuousAt).eventually_mem
        (hg.isOpen.mem_nhds hU)] with x hx hxt hxU
    have hxc : shellPlace r (φ x) ∈ E.surface.carrier :=
      (h.smul_skyPoint_mem_iff (Ioo_subset_Icc_self hxt) _).2 (hφ.mapsTo hx)
    exact (hg.mem_iff _ ⟨hxU, carrier_subset_diagramRegion E hxc⟩).1 hxc
  have hker : ∀ v, G (fderiv ℝ φ s v) = 0 := fun v => by
    have e := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp s hgd (hψd.comp s hφd), fderiv_comp s hψd hφd, fderiv_fun_const] at e
    exact DFunLike.congr_fun e v
  have hli := LevelFamily.chart_independent hφ hs
  have hGs : ∀ z, ∃ v, G v = z := fun z => by
    obtain ⟨w, hw⟩ := hg.surjective _ hU hcar z
    obtain ⟨v, rfl⟩ := hsur w
    exact ⟨v, hw⟩
  obtain ⟨α, hα⟩ := hGs (1, 0)
  obtain ⟨β, hβ⟩ := hGs (0, 1)
  obtain ⟨p, hp, hpy, -⟩ := exists_frame_at E.surface hcar
  obtain ⟨u, hu⟩ := hsur (vec p.1)
  obtain ⟨v, hv⟩ := hsur (vec p.2)
  have hw := ho (φ s) ⟨hq, Ioo_subset_Icc_self ht⟩ p hp hpy u v hu hv
  obtain ⟨t₁, t₂⟩ := hg.tangent p hp (hpy ▸ hU)
  rw [hpy] at t₁ t₂
  have hGu : G u = 0 := by simpa [G, hu] using t₁
  have hGv : G v = 0 := by simpa [G, hv] using t₂
  obtain ⟨x₁, y₁, rfl⟩ := exists_eq_of_mem_ker (hker _) (hker _) hli hα hβ hGu
  obtain ⟨x₂, y₂, rfl⟩ := exists_eq_of_mem_ker (hker _) (hker _) hli hα hβ hGv
  have hneg : x₁ * y₂ - y₁ * x₂ < 0 := by
    have he := hφ.wedge_pos hs
    simp only [wedge, map_add, map_smul, smul_eq_mul] at hw he
    nlinarith
  have hpos := hg.positive p hp (hpy ▸ hU) (fderiv ℝ (shellPlace r) (φ s) α)
    (fderiv ℝ (shellPlace r) (φ s) β) (by rw [hpy]; exact hα) (by rw [hpy]; exact hβ)
  rw [← hu, ← hv, hdet, frameDet_change_left] at hpos
  have hflip : 0 < frameDet (fderiv ℝ φ s (1, 0)) (fderiv ℝ φ s (0, 1)) β α := by
    rw [frameDet_swap_right]
    nlinarith [(mul_pos_iff_of_pos_left hc).1 hpos]
  set G' : R3 × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.comp G
  exact pairDet_pos_of_frameDet_pos (D := G') (by simp [G', hker]) (by simp [G', hker]) hli
    (n₁ := β) (n₂ := α) (by simp [G', hβ]) (by simp [G', hα]) hflip
    (hf.2.2.2.2 V φ hφ s hs hW a b ha hb)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Along the slab the reading is the cobordism put in the shell. -/
theorem reading_slab_eq (h : IsShellOver E r S) (p : P) {τ : ℝ} (hle : (-3 / 4 : ℝ) ≤ τ)
    (z : R3 × ℝ) :
    (h.reading P).toFun (Reading.spacePoint (pathPoint (slabPath p (-3 / 4) τ) z)) =
      shellPlace r (z.1, shellTime (slabHeight (-3 / 4) τ z.2)) := by
  have hσ : shellScale (slabHeight (-3 / 4) τ z.2) = 1 := shellScale_of_ge
    (le_add_of_nonneg_right (mul_nonneg (restProfile_mem_Icc z.2).1 (sub_nonneg.2 hle)))
  simp only [pathPoint, Reading.spacePoint_apply, congrFun (slabPath_eq p (-3 / 4) τ) z.2]
  show shellMap r (z.1, slabHeight (-3 / 4) τ z.2) = _
  simp [shellMap, shellPlace, hσ]

/-- **The reading agrees with the cobordism along the slab.** -/
theorem agreeAlong_slab (h : IsShellOver E r S) (ho : OrientsOver E r S) (hK : IsSkyImage K L)
    (hT : IsSkyImage T M) (p : P) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2))
    (hL : (LevelFamily.ofCobordism S).IsLevelLink 0 L)
    (hM : (LevelFamily.ofCobordism S).IsLevelLink 1 M) :
    LevelFamily.AgreeAlong (LevelFamily.ofCobordism S)
      (fun u => shellTime (slabHeight (-3 / 4) τ u)) ((h.system P).family ∅)
      (slabPath p (-3 / 4) τ) := by
  have hle : (-3 / 4 : ℝ) ≤ τ := by linarith [hτ.1]
  have hge : ∀ u, (-3 / 4 : ℝ) ≤ slabHeight (-3 / 4) τ u := fun u =>
    le_add_of_nonneg_right (mul_nonneg (restProfile_mem_Icc u).1 (sub_nonneg.2 hle))
  set θ : ℝ → ℝ := fun u => shellTime (slabHeight (-3 / 4) τ u)
  have hθs : ContDiff ℝ ∞ θ := contDiff_shellTime.comp (contDiff_slabHeight _ _)
  refine ⟨fun z => ?_, fun z hz W f U' g' hf hg' hW hU' a b ha hb => ?_⟩
  · show (slabPath p (-3 / 4) τ z.2, z.1) ∈ _ ↔ (z.1, θ z.2) ∈ S.carrier
    rw [congrFun (slabPath_eq p (-3 / 4) τ) z.2, h.mem_family_empty_iff, h.shellMap_mem_iff,
      shellScale_of_ge (hge z.2), inv_one, one_smul]
    exact and_iff_right (show -1 < slabHeight (-3 / 4) τ z.2 by linarith [hge z.2])
  obtain ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩ := id hg'
  have hγe : slabPath p (-3 / 4) τ = fun u => (p, slabHeight (-3 / 4) τ u) :=
    slabPath_eq p (-3 / 4) τ
  have hγs : ContDiff ℝ ∞ (slabPath p (-3 / 4) τ) :=
    hγe ▸ contDiff_const.prodMk (contDiff_slabHeight _ _)
  set Θ : R3 × ℝ → R3 × ℝ := fun y => (y.1, θ y.2)
  set A := (ContinuousLinearMap.fst ℝ R3 ℝ).prod
    (deriv θ z.2 • ContinuousLinearMap.snd ℝ R3 ℝ)
  have hΘ : HasFDerivAt Θ A z := hasFDerivAt_fst.prodMk
    ((hθs.differentiable (by simp) z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd)
  have hU0 : shellPlace r (Θ z) ∈ U := reading_slab_eq h p hle z ▸ hU'.1.1.2
  have hg0 : DifferentiableAt ℝ g (shellPlace r (Θ z)) :=
    (hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hU0)).differentiableAt (by simp)
  have hG : ∀ w, fderiv ℝ ((h.reading P).pulled g ∘ pathPoint (slabPath p (-3 / 4) τ)) z w =
      (fderiv ℝ g (shellPlace r (Θ z)) (fderiv ℝ (shellPlace r) (Θ z) (A w))).swap := by
    intro w
    rw [show ((h.reading P).pulled g ∘ pathPoint (slabPath p (-3 / 4) τ)) =
        fun y => (g (shellPlace r (Θ y))).swap from
      funext fun y => congrArg (fun x => (g x).swap) (reading_slab_eq h p hle y)]
    exact DFunLike.congr_fun ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp z
      (hg0.hasFDerivAt.comp z
        (((contDiff_shellPlace r).differentiable (by simp) _).hasFDerivAt.comp z hΘ))).fderiv w
  by_cases hd : deriv θ z.2 = 0
  · -- at a rest both have the level link
    have hrest : slabHeight (-3 / 4) τ z.2 ≤ -21 / 32 ∨ -3 / 32 ≤ slabHeight (-3 / 4) τ z.2 := by
      rcases deriv_shellTime_ne_or (slabHeight (-3 / 4) τ z.2) with hne | hh
      swap
      · exact hh
      have hθd : deriv θ z.2 = deriv shellTime (slabHeight (-3 / 4) τ z.2) *
          deriv (slabHeight (-3 / 4) τ) z.2 :=
        ((contDiff_shellTime.differentiable (by simp) _).hasDerivAt.comp z.2
          ((contDiff_slabHeight _ _).differentiable (by simp) z.2).hasDerivAt).deriv
      have e := (mul_eq_zero.1 (hθd.symm.trans hd)).resolve_left hne
      rw [deriv_slabHeight] at e
      have h' : deriv restProfile z.2 = 0 :=
        (mul_eq_zero.1 e).resolve_right (by linarith [hτ.1] : τ - -3 / 4 ≠ 0)
      rcases le_or_gt z.2 (1 / 8) with h1 | h1
      · exact Or.inl (by simp [slabHeight, restProfile_of_le h1]; norm_num)
      rcases le_or_gt (7 / 8) z.2 with h2 | h2
      · exact Or.inr (by simp [slabHeight, restProfile_of_ge h2]; linarith [hτ.1])
      exact absurd h' (deriv_restProfile_pos h1 h2).ne'
    obtain ⟨N, hN, hN'⟩ : ∃ N : SpaceLink,
        (LevelFamily.ofCobordism S).IsLevelLink (θ z.2) N ∧
          ((h.system P).family ∅).IsLevelLink (slabPath p (-3 / 4) τ z.2) N := by
      rw [congrFun hγe z.2]
      rcases hrest with hh | hh
      · exact ⟨L, (show θ z.2 = 0 from shellTime_of_le hh).symm ▸ hL,
          h.isLevelLink_inner hK p ⟨hge z.2, hh⟩⟩
      · exact ⟨M, (show θ z.2 = 1 from shellTime_of_ge hh).symm ▸ hM,
          h.isLevelLink_outer hT p hh⟩
    have hreg : ((h.system P).family ∅).IsRegular (slabPath p (-3 / 4) τ z.2) := by
      rw [congrFun hγe z.2]
      exact (h.isLevel_rest p (by linarith [hge z.2]) hrest).isRegular
    have hkill : ∀ w : R3 × ℝ,
        fderiv ℝ ((h.reading P).pulled g ∘ pathPoint (slabPath p (-3 / 4) τ)) z w =
          fderiv ℝ ((h.reading P).pulled g) (pathPoint (slabPath p (-3 / 4) τ) z) (0, w.1) := by
      intro w
      rw [hG, show A w = A (w.1, 0) by simp [A, hd], ← hG,
        LevelFamily.fderiv_comp_pathPoint hγs hg' hU', zero_smul]
    rw [LevelFamily.fderiv_comp_pathPoint hθs hf hW, hd, smul_zero] at ha hb
    rw [hkill, hkill]
    exact pairDet_pos_of_isLevelLink hreg hN hN' hf hg' hz hW hU' ha hb
  · -- inside the shell the orientation decides
    have ht : θ z.2 ∈ Ioo (0 : ℝ) 1 := by
      have hI : ∀ u, θ u ∈ Icc (0 : ℝ) 1 := fun u => shellTime_mem_Icc _
      refine ⟨(hI z.2).1.lt_of_ne fun e => hd ?_, (hI z.2).2.lt_of_ne fun e => hd ?_⟩
      · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => e ▸ (hI t).1)
      · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => e.symm ▸ (hI t).2)
    have hF : ∀ w, fderiv ℝ (f ∘ pathPoint θ) z w =
        fderiv ℝ (f ∘ pathPoint id) (Θ z) (A w) := by
      intro w
      rw [LevelFamily.fderiv_comp_pathPoint hθs hf hW,
        LevelFamily.fderiv_comp_pathPoint contDiff_id hf (z := Θ z) hW]
      simp [A, Θ, pathPoint, mul_comm]
    rw [hG, hG]
    exact pairDet_pos_of_orientsOver h ho (q := Θ z) hz ht hf hW hg hU0
      ((hF a).symm.trans ha) ((hF b).symm.trans hb)

end FurtherProofs.LasagnaAlgebra

end
