/-
Two disjoint level discs of the infinite cylinder are straightened together.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.PlaneFlatten
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Flattening discs of the infinite cylinder

A properly embedded disc of the infinite cylinder that is horizontal near the side is, in
coordinates carrying the open cylinder onto space, a plane standard outside a disc, so it is the
image of a horizontal disc under a diffeomorphism supported in a compact part of the open
cylinder.  Doing this once more above a level straightens two disjoint discs together: the layer
between them is the product of the disc and an interval.

## Main results

* `FloerLinks.GrigsbyNi.IsLevelDisc`: a proper disc horizontal near the side.
* `FloerLinks.GrigsbyNi.IsLevelDisc.exists_diffeomorph`: one disc.
* `FloerLinks.GrigsbyNi.exists_diffeomorph_layer`: two disjoint discs.
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- A disc of the infinite cylinder, embedded over the open disc, that is horizontal at height `h`
near the side. -/
structure IsLevelDisc (h : ℝ) (D : ℂ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ D
  injOn : InjOn D (ball 0 1)
  immersed : ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ D z)
  mapsTo : ∀ z ∈ ball (0 : ℂ) 1, ‖(D z).1‖ < 1
  wall : ∃ r < (1 : ℝ), ∀ z, r ≤ ‖z‖ → D z = (z, h)

/-- A compactly supported diffeomorphism of space read in coordinates `e` of an open set `U`
extends by the identity. -/
theorem exists_diffeomorph_transport {e e' : ℂ × ℝ → ℂ × ℝ} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (he : ContDiff ℝ ∞ e) (he' : ContDiffOn ℝ ∞ e' U) (hmem : ∀ y, e y ∈ U)
    (hl : ∀ y, e' (e y) = y) (hr : ∀ p ∈ U, e (e' p) = p) (G₀ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hfix : ∀ y ∉ K, G₀ y = y) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ y, G (e y) = e (G₀ y)) ∧ ∀ p ∉ e '' K, G p = p := by
  classical
  have hfix' : ∀ y ∉ K, G₀.symm y = y := fun y hy => by
    conv_lhs => rw [← hfix y hy]
    exact G₀.symm_apply_apply y
  let part : ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) → ℂ × ℝ → ℂ × ℝ := fun F p =>
    if p ∈ U then e (F (e' p)) else p
  have hout : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ y ∉ K, F y = y) → ∀ p ∉ e '' K, part F p = p :=
    fun F hF p hp => by
      by_cases h : p ∈ U
      · simp only [part, if_pos h]
        rw [hF _ fun hy => hp ⟨_, hy, hr p h⟩, hr p h]
      · simp only [part, if_neg h]
  have hsm : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ y ∉ K, F y = y) → ContDiff ℝ ∞ (part F) := by
    intro F hF
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases h : p ∈ U
    · refine ((he.comp F.contDiff).contDiffAt.comp p (he'.contDiffAt (hU.mem_nhds h))
        ).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds h] with q hq
      simp [part, hq, comp_apply]
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      have hpK : p ∉ e '' K := fun ⟨y, _, hy⟩ => h (hy ▸ hmem y)
      filter_upwards [(hK.image he.continuous).isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact hout F hF q hq
  have hinv : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ p, part F.symm (part F p) = p := fun F p => by
    by_cases h : p ∈ U
    · simp only [part, if_pos h, if_pos (hmem _), hl, F.symm_apply_apply, hr p h]
    · simp only [part, if_neg h]
  refine ⟨⟨⟨part G₀, part G₀.symm, hinv G₀, fun p => ?_⟩, (hsm G₀ hfix).contMDiff,
    (hsm G₀.symm hfix').contMDiff⟩, fun y => ?_, hout G₀ hfix⟩
  · exact hinv G₀.symm p
  · show part G₀ (e y) = e (G₀ y)
    simp only [part, if_pos (hmem y), hl]

/-- The map onto the open unit disc. -/
def discMap : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall

/-- Its inverse on the open unit disc. -/
def discMapInv : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall.symm

/-- The inverse is a left inverse. -/
theorem discMapInv_discMap (w : ℂ) : discMapInv (discMap w) = w :=
  OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ w)

/-- The inverse is a right inverse on the open disc. -/
theorem discMap_discMapInv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : discMap (discMapInv z) = z :=
  OpenPartialHomeomorph.univUnitBall.right_inv hz

/-- The map lands in the open disc. -/
theorem discMap_mem (w : ℂ) : discMap w ∈ ball (0 : ℂ) 1 :=
  OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w)

/-- The map is smooth. -/
theorem contDiff_discMap : ContDiff ℝ ∞ discMap :=
  OpenPartialHomeomorph.contDiff_univUnitBall

/-- The inverse is smooth on the open disc. -/
theorem contDiffOn_discMapInv : ContDiffOn ℝ ∞ discMapInv (ball (0 : ℂ) 1) :=
  OpenPartialHomeomorph.contDiffOn_univUnitBall_symm

/-- **A disc in coordinates.**  A disc horizontal near the side, contained in an open set with
coordinates that carry the plane at height zero onto its level, is the image of its level disc. -/
theorem IsLevelDisc.exists_diffeomorph_of_coordinates {h : ℝ} {D : ℂ → ℂ × ℝ}
    (hD : IsLevelDisc h D) {U : Set (ℂ × ℝ)} (hU : IsOpen U) {τ τ' : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => τ' p.2) U)
    (hUmem : ∀ w t, (discMap w, τ t) ∈ U) (hU1 : ∀ p ∈ U, p.1 ∈ ball (0 : ℂ) 1)
    (hτl : ∀ t, τ' (τ t) = t) (hτr : ∀ p ∈ U, τ (τ' p.2) = p.2) (hτ0 : τ 0 = h)
    (hDU : ∀ z ∈ ball (0 : ℂ) 1, D z ∈ U) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (closedBall 0 1 ×ˢ {h}) = D '' closedBall 0 1 ∧
      ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ p ∉ K, G p = p := by
  set e : ℂ × ℝ → ℂ × ℝ := fun y => (discMap y.1, τ y.2)
  set e' : ℂ × ℝ → ℂ × ℝ := fun p => (discMapInv p.1, τ' p.2)
  have he : ContDiff ℝ ∞ e :=
    (contDiff_discMap.comp contDiff_fst).prodMk (hτ.comp contDiff_snd)
  have he' : ContDiffOn ℝ ∞ e' U :=
    (contDiffOn_discMapInv.comp contDiff_fst.contDiffOn fun p hp => hU1 p hp).prodMk hτ'
  have hl : ∀ y, e' (e y) = y := fun y => by simp [e, e', discMapInv_discMap, hτl]
  have hr : ∀ p ∈ U, e (e' p) = p := fun p hp => by
    simp [e, e', discMap_discMapInv (hU1 p hp), hτr p hp]
  set c : ℂ → ℂ × ℝ := fun w => e' (D (discMap w)) with hc
  have hec : ∀ w, e (c w) = D (discMap w) := fun w => hr _ (hDU _ (discMap_mem w))
  have hDi : InjOn D (ball 0 1) := hD.injOn
  obtain ⟨r, hr1, hwall⟩ := hD.wall
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) (max r 0)).image_of_continuousOn
    (contDiffOn_discMapInv.continuousOn.mono
      (closedBall_subset_ball (max_lt hr1 one_pos)))).isBounded.exists_norm_le
  have hcs : ContDiff ℝ ∞ c := he'.comp_contDiff
    (hD.contDiff.comp contDiff_discMap) fun w => hDU _ (discMap_mem w)
  have hci : Injective c := fun w w' hw => by
    have h1 := congrArg e hw
    rw [hec, hec] at h1
    have h2 := congrArg discMapInv (hDi (discMap_mem w) (discMap_mem w') h1)
    rwa [discMapInv_discMap, discMapInv_discMap] at h2
  have hcd : ∀ w, Injective (fderiv ℝ c w) := fun w => by
    have hu : Injective (fderiv ℝ discMap w) := by
      have h1 := (((contDiffOn_discMapInv.contDiffAt (isOpen_ball.mem_nhds
        (discMap_mem w))).differentiableAt (by simp)).hasFDerivAt.comp w
        (contDiff_discMap.differentiable (by simp) w).hasFDerivAt)
      rw [show discMapInv ∘ discMap = id from funext discMapInv_discMap] at h1
      exact LeftInverse.injective fun v => DFunLike.congr_fun (h1.unique (hasFDerivAt_id w)) v
    have h2 : HasFDerivAt (D ∘ discMap) ((fderiv ℝ D (discMap w)).comp (fderiv ℝ discMap w)) w :=
      (hD.contDiff.differentiable (by simp) _).hasFDerivAt.comp w
        (contDiff_discMap.differentiable (by simp) w).hasFDerivAt
    have h3 : HasFDerivAt (e ∘ c) ((fderiv ℝ e (c w)).comp (fderiv ℝ c w)) w :=
      (he.differentiable (by simp) _).hasFDerivAt.comp w
        (hcs.differentiable (by simp) w).hasFDerivAt
    rw [show e ∘ c = D ∘ discMap from funext hec] at h3
    refine Injective.of_comp (f := fderiv ℝ e (c w)) ?_
    rw [← ContinuousLinearMap.coe_comp, h3.unique h2, ContinuousLinearMap.coe_comp]
    exact (hD.immersed _ (discMap_mem w)).comp hu
  have hcR : ∀ w, R + 1 ≤ ‖w‖ → c w = (w, 0) := fun w hw => by
    have hr' : r ≤ ‖discMap w‖ := by
      by_contra hlt
      have := hR w ⟨discMap w, mem_closedBall_zero_iff.2
        ((not_le.1 hlt).le.trans (le_max_left _ _)), discMapInv_discMap w⟩
      linarith
    simp [c, e', hwall _ hr', discMapInv_discMap, ← hτ0, hτl]
  obtain ⟨G₀, hG₀, K, hK, hfix⟩ := exists_diffeomorph_image_plane hcs hci hcd hcR
  obtain ⟨G, hG, hGfix⟩ := exists_diffeomorph_transport hU he he'
    (fun y => hUmem y.1 y.2) hl hr G₀ hK hfix
  refine ⟨G, ?_, e '' K, hK.image he.continuous, fun p ⟨y, _, hy⟩ => hy ▸ hUmem y.1 y.2, hGfix⟩
  -- the open disc through the coordinates, the rim by the identity
  have hrim : ∀ z : ℂ, 1 ≤ ‖z‖ → D z = (z, h) ∧ G (z, h) = (z, h) := fun z hz => by
    refine ⟨hwall z (hr1.le.trans hz), hGfix _ fun ⟨y, _, hy⟩ => ?_⟩
    have hd := mem_ball_zero_iff.1 (discMap_mem y.1)
    rw [show discMap y.1 = z from congrArg Prod.fst hy] at hd
    exact hd.not_ge hz
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, t⟩, ⟨hz, ht : t = h⟩, rfl⟩
    subst ht
    rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
    · obtain ⟨w, hw⟩ := hG₀.subset (mem_image_of_mem G₀
        (show ((discMapInv z, (0 : ℝ)) : ℂ × ℝ) ∈ univ ×ˢ {(0 : ℝ)} from ⟨mem_univ _, rfl⟩))
      refine ⟨discMap w, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (discMap_mem w)).le, ?_⟩
      rw [← hec, hw, ← hG]
      simp [e, discMap_discMapInv (mem_ball_zero_iff.2 hz1), hτ0]
    · exact ⟨z, hz, by rw [(hrim z hz1).1, (hrim z hz1).2]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
    · obtain ⟨⟨w, t⟩, ⟨-, ht : t = 0⟩, hw⟩ := hG₀.superset ⟨discMapInv z, rfl⟩
      subst ht
      refine ⟨(discMap w, h), ⟨mem_closedBall_zero_iff.2
        (mem_ball_zero_iff.1 (discMap_mem w)).le, rfl⟩, ?_⟩
      have he0 : e (w, 0) = (discMap w, h) := by simp [e, hτ0]
      rw [← he0, hG, hw, hec, discMap_discMapInv (mem_ball_zero_iff.2 hz1)]
    · exact ⟨(z, h), ⟨hz, rfl⟩, by rw [(hrim z hz1).1, (hrim z hz1).2]⟩

/-- **One disc**: it is the image of its level under a diffeomorphism supported in a compact part
of the open infinite cylinder. -/
theorem IsLevelDisc.exists_diffeomorph {h : ℝ} {D : ℂ → ℂ × ℝ} (hD : IsLevelDisc h D) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (closedBall 0 1 ×ˢ {h}) = D '' closedBall 0 1 ∧
      ∃ K, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ×ˢ univ ∧ ∀ p ∉ K, G p = p :=
  hD.exists_diffeomorph_of_coordinates (isOpen_ball.prod isOpen_univ)
    (τ := fun t => t + h) (τ' := fun t => t - h) (contDiff_id.add contDiff_const)
    (contDiff_snd.sub contDiff_const).contDiffOn (fun w _ => ⟨discMap_mem w, mem_univ _⟩)
    (fun _ hp => hp.1) (fun t => by simp) (fun p _ => by simp) (by simp)
    fun z hz => ⟨mem_ball_zero_iff.2 (hD.mapsTo z hz), mem_univ _⟩

/-- **One disc above a level**: the diffeomorphism fixes everything below the level. -/
theorem IsLevelDisc.exists_diffeomorph_above {a h : ℝ} (hah : a < h) {D : ℂ → ℂ × ℝ}
    (hD : IsLevelDisc h D) (habove : ∀ z ∈ ball (0 : ℂ) 1, a < (D z).2) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (closedBall 0 1 ×ˢ {h}) = D '' closedBall 0 1 ∧
      ∃ K, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ×ˢ Ioi a ∧ ∀ p ∉ K, G p = p :=
  hD.exists_diffeomorph_of_coordinates (isOpen_ball.prod isOpen_Ioi)
    (τ := fun t => a + (h - a) * Real.exp t) (τ' := fun t => Real.log ((t - a) / (h - a)))
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))
    (ContDiffOn.log ((contDiff_snd.sub contDiff_const).div_const _).contDiffOn fun p hp =>
      (div_pos (sub_pos.2 hp.2) (sub_pos.2 hah)).ne')
    (fun w t => ⟨discMap_mem w, show a < a + (h - a) * Real.exp t by
      linarith [mul_pos (sub_pos.2 hah) (Real.exp_pos t)]⟩)
    (fun _ hp => hp.1)
    (fun t => by simp [mul_div_cancel_left₀ _ (sub_pos.2 hah).ne'])
    (fun p hp => by
      simp [Real.exp_log (div_pos (sub_pos.2 (show a < p.2 from hp.2)) (sub_pos.2 hah)),
        mul_div_cancel₀ _ (sub_pos.2 hah).ne'])
    (by simp) fun z hz => ⟨mem_ball_zero_iff.2 (hD.mapsTo z hz), habove z hz⟩

/-- A diffeomorphism of space supported in the open infinite cylinder keeps it. -/
theorem norm_fst_lt_one_of_support {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {K : Set (ℂ × ℝ)}
    (hK : K ⊆ ball (0 : ℂ) 1 ×ˢ univ) (hG : ∀ p ∉ K, G p = p) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    ‖(G p).1‖ < 1 := by
  by_contra hc
  have hnot : G p ∉ K := fun h => hc (mem_ball_zero_iff.1 (hK h).1)
  have he : G p = p := G.injective (hG _ hnot)
  exact hc (he.symm ▸ hp)

/-- A diffeomorphism of space supported in the open infinite cylinder carries a disc horizontal
near the side to another one. -/
theorem IsLevelDisc.comp_diffeomorph {h : ℝ} {D : ℂ → ℂ × ℝ} (hD : IsLevelDisc h D)
    {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : ℂ) 1 ×ˢ univ) (hG : ∀ p ∉ K, G p = p) :
    IsLevelDisc h fun z => G (D z) := by
  obtain ⟨r, hr1, hwall⟩ := hD.wall
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ < (1 : ℝ), ∀ p ∈ K, ‖p.1‖ ≤ ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, fun p hp => hp.elim⟩
    obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne (continuous_norm.comp continuous_fst).continuousOn
    exact ⟨‖q.1‖, mem_ball_zero_iff.1 (hKU hq).1, fun p hp => hmax hp⟩
  refine ⟨G.contDiff.comp hD.contDiff, G.injective.comp_injOn hD.injOn, fun z hz => ?_,
    fun z hz => norm_fst_lt_one_of_support hKU hG (hD.mapsTo z hz),
    max r (ρ + (1 - ρ) / 2), max_lt hr1 (by linarith), fun z hz => ?_⟩
  · have hGd : Injective (fderiv ℝ G (D z)) := by
      have h1 := ((G.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp (D z)
        (G.contDiff.differentiable (by simp) (D z)).hasFDerivAt)
      rw [show ⇑G.symm ∘ ⇑G = id from funext G.symm_apply_apply] at h1
      exact LeftInverse.injective fun v => DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
    rw [show (fun z => G (D z)) = G ∘ D from rfl,
      ((G.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
        (hD.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact hGd.comp (hD.immersed z hz)
  · rw [hwall z ((le_max_left _ _).trans hz)]
    exact hG _ fun hp => by
      have := (hρ _ hp).trans_lt' (lt_of_lt_of_le (by linarith : ρ < ρ + (1 - ρ) / 2)
        ((le_max_right _ _).trans hz))
      exact lt_irrefl _ this

/-- **A layer.**  Two disjoint discs horizontal near the side, at heights `a < b`, are the images
of their levels under one diffeomorphism supported in a compact part of the open infinite
cylinder. -/
theorem exists_diffeomorph_layer {a b : ℝ} (hab : a < b) {D₀ D₁ : ℂ → ℂ × ℝ}
    (h₀ : IsLevelDisc a D₀) (h₁ : IsLevelDisc b D₁)
    (hdisj : Disjoint (D₀ '' ball 0 1) (D₁ '' ball 0 1)) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (closedBall 0 1 ×ˢ {a}) = D₀ '' closedBall 0 1 ∧
      G '' (closedBall 0 1 ×ˢ {b}) = D₁ '' closedBall 0 1 ∧
      ∃ K, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ×ˢ univ ∧ ∀ p ∉ K, G p = p := by
  obtain ⟨G₀, hG₀, K₀, hK₀, hKU₀, hfix₀⟩ := h₀.exists_diffeomorph
  have hfix₀' : ∀ p ∉ K₀, G₀.symm p = p := fun p hp => by
    conv_lhs => rw [← hfix₀ p hp]
    exact G₀.symm_apply_apply p
  set D := fun z => G₀.symm (D₁ z) with hD
  have hlev : IsLevelDisc b D := h₁.comp_diffeomorph hK₀ hKU₀ hfix₀'
  have hne : ∀ z ∈ ball (0 : ℂ) 1, (D z).2 ≠ a := fun z hz he => by
    obtain ⟨w, hw, hwe⟩ := hG₀.subset (mem_image_of_mem G₀
      (show D z ∈ closedBall (0 : ℂ) 1 ×ˢ {a} from
        ⟨mem_closedBall_zero_iff.2 (hlev.mapsTo z hz).le, he⟩))
    simp only [hD, G₀.apply_symm_apply] at hwe
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw1 | hw1
    · exact disjoint_left.1 hdisj ⟨w, mem_ball_zero_iff.2 hw1, rfl⟩ ⟨z, hz, hwe.symm⟩
    · obtain ⟨r, hr1, hwall⟩ := h₀.wall
      rw [hwall w (hr1.le.trans hw1.ge)] at hwe
      have := h₁.mapsTo z hz
      rw [← hwe, hw1] at this
      exact lt_irrefl _ this
  have habove : ∀ z ∈ ball (0 : ℂ) 1, a < (D z).2 := by
    obtain ⟨r, hr1, hwall⟩ := hlev.wall
    obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z₁ ∈ ball (0 : ℂ) 1, a < (D z₁).2 := by
      have hn : ‖(((1 + max r 0) / 2 : ℝ) : ℂ)‖ = (1 + max r 0) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right r 0])]
      refine ⟨((1 + max r 0) / 2 : ℝ), mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [hn]
        linarith [max_lt hr1 one_pos]
      · rw [hwall _ (by rw [hn]; linarith [le_max_left r 0, max_lt hr1 one_pos])]
        exact hab
    intro z hz
    by_contra hle
    obtain ⟨y, hy, hye⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz hz₁
      (continuous_snd.comp hlev.contDiff.continuous).continuousOn ⟨not_lt.1 hle, hz₁'.le⟩
    exact hne y hy hye
  obtain ⟨G₁, hG₁, K₁, hK₁, hKU₁, hfix₁⟩ := hlev.exists_diffeomorph_above hab habove
  refine ⟨G₁.trans G₀, ?_, ?_, K₀ ∪ K₁, hK₀.union hK₁,
    union_subset hKU₀ (hKU₁.trans (prod_mono_right (subset_univ _))), fun p hp => ?_⟩
  · show (fun p => G₀ (G₁ p)) '' _ = _
    rw [image_congr (g := G₀) fun p (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ {a}) => ?_, hG₀]
    rw [hfix₁ _ fun h => (show a < p.2 from (hKU₁ h).2).ne' hp.2]
  · show (fun p => G₀ (G₁ p)) '' _ = _
    rw [← image_image (g := G₀) (f := G₁), hG₁, image_image]
    exact image_congr fun z _ => G₀.apply_symm_apply (D₁ z)
  · show G₀ (G₁ p) = p
    rw [hfix₁ p fun h => hp (Or.inr h), hfix₀ p fun h => hp (Or.inl h)]

end GrigsbyNi

end FloerLinks
