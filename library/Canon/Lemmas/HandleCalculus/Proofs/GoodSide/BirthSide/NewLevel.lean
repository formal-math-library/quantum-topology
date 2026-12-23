/-
Critical points of the last coordinate and of its shift in the new level of a birth.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Graph
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Level
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Oval

/-!
# The last coordinate on the new level

In a copy of the new level of a birth of indices one and two a function which is near a point an
affine function of the last coordinate is critical there only at the saddles, and one which is near
a point of the lower side such a function of the shifted coordinate is critical there only in the
window over the oval or at a low point.

## Main results

* `HandleCalculus.BirthSide.eq_saddle_of_isCriticalPoint`: the saddles;
* `HandleCalculus.BirthSide.upper_critical`: the upper saddle is not low;
* `HandleCalculus.BirthSide.lower_critical`: the critical points of the lower side.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.BirthSide

open HandleCalculus.BirthModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G G' : M → ℝ} {a a₀ c₀ : ℝ} {ψ : OpenPartialHomeomorph M (Space 3)}
  {Y : M → EuclideanSpace ℝ (Fin 4)} {h' : M → ℝ} {N' : ClosedOrientedManifold 3}
  {κ' : N'.carrier → M} (hb : IsBirth G G' 1 a₀ c₀ ψ) (ha : a ≠ 0)
  (hheight : ∀ x ∈ ψ.source, h' x = a * height (morseSign 1) 0 (ψ x))
  (hκ' : Trisect.IsLevelCopy κ' h') (hh' : IsFlowCut Y h')
include hb hheight hκ' hh'

/-- The graphs parametrise parts of the copy. -/
theorem sideParam_spec [Nonempty N'.carrier] {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (levelParam κ' ψ (sideLift σ)) sideDomain ∧
      InjOn (levelParam κ' ψ (sideLift σ)) sideDomain ∧
      (∀ z ∈ sideDomain,
        Bijective (mfderiv (𝓡 3) (𝓡 3) (levelParam κ' ψ (sideLift σ)) z)) ∧
      ∀ z ∈ sideDomain, κ' (levelParam κ' ψ (sideLift σ) z) ∈ ψ.source ∧
        ψ (κ' (levelParam κ' ψ (sideLift σ) z)) = sideLift σ z := by
  have hmem : ∀ z ∈ sideDomain, sideLift σ z ∈ ψ.target ∧ h' (ψ.symm (sideLift σ z)) = 0 :=
    fun z hz => by
      have ht : sideLift σ z ∈ ψ.target := hb.closedBall_subset (mem_closedBall_zero_iff.2 (by
        have h1 := norm_sq_sideLift hσ hz.1.le
        nlinarith [hz.2, norm_nonneg (sideLift σ z)]))
      exact ⟨ht, by rw [hheight _ (ψ.map_target ht), ψ.right_inv ht, height_sideLift hσ hz,
        mul_zero]⟩
  obtain ⟨h1, h2, h3, h4⟩ := levelParam_spec hκ' hh' hb.mem_atlas isOpen_sideDomain
    (contDiffOn_sideLift σ) (fun z _ z' _ e => by
      rw [← baseCoord_sideLift σ z, e, baseCoord_sideLift])
    (fun z hz => injective_fderiv_sideLift σ hz) hmem
  exact ⟨h1, h2, h3, fun z hz => h4 z hz ▸ ⟨ψ.map_target (hmem z hz).1, ψ.right_inv (hmem z hz).1⟩⟩

omit hh' hb [IsManifold (𝓡 4) ∞ M] in
include ha in
/-- A point of the copy in the ball is on the level of the model. -/
theorem height_eq_zero {q : N'.carrier} (hq : κ' q ∈ ψ.source) :
    height (morseSign 1) 0 (ψ (κ' q)) = 0 := by
  have h := hheight _ hq
  rw [hκ'.apply_eq_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left ha

include ha in
/-- A point off the plane in the ball is on a graph. -/
theorem exists_sideParam_eq [Nonempty N'.carrier] {σ : ℝ} (hσ : σ ^ 2 = 1) {q : N'.carrier}
    (hq : κ' q ∈ ψ.source) (hn : ‖ψ (κ' q)‖ ^ 2 < 1024) (hp : 0 < σ * ψ (κ' q) 3) :
    baseCoord (ψ (κ' q)) ∈ sideDomain ∧
      levelParam κ' ψ (sideLift σ) (baseCoord (ψ (κ' q))) = q ∧
      sideLift σ (baseCoord (ψ (κ' q))) = ψ (κ' q) := by
  obtain ⟨h1, h2⟩ := eq_sideLift hn (height_eq_zero ha hheight hκ' hq) hσ hp
  obtain ⟨-, -, -, h4⟩ := sideParam_spec hb hheight hκ' hh' hσ
  obtain ⟨h5, h6⟩ := h4 _ h1
  exact ⟨h1, hκ'.injective (ψ.injOn h5 hq (h6.trans h2)), h2⟩

omit [IsManifold (𝓡 4) ∞ M] in
include ha in
/-- A function which is near a point affine in the last coordinate is critical there only at the
saddles. -/
theorem eq_saddle_of_isCriticalPoint {u : N'.carrier → ℝ} {q : N'.carrier}
    (hq : κ' q ∈ ψ.source) {b C : ℝ} (hb0 : b ≠ 0)
    (hev : u =ᶠ[𝓝 q] fun z => b * ψ (κ' z) 3 + C) (hc : IsCriticalPoint (𝓡 3) u q) :
    ψ (κ' q) 0 = 1 ∧ ψ (κ' q) 1 = 0 ∧ ψ (κ' q) 2 = 0 ∧ ψ (κ' q) 3 ^ 2 = 2 / 3 := by
  have hκd : MDifferentiableAt (𝓡 3) (𝓡 4) κ' q := hκ'.contMDiff.mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt (𝓡 4) (𝓡 4) ψ (κ' q) :=
    (contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hq).mdifferentiableAt (by simp)
  set p := ψ (κ' q) with hp
  let D : E3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 4) (ψ ∘ κ') q
  have hF : HasMFDerivAt (𝓡 3) (𝓡 4) (ψ ∘ κ') q D := (hψd.comp q hκd).hasMFDerivAt
  have hψb : Bijective (mfderiv (𝓡 4) (𝓡 4) ψ (κ' q)) :=
    OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨(contMDiffOn_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp)⟩ hq
  have hinj : Injective D := fun v w e => hκ'.mfderiv_injective q (hψb.1 (by
    have h := mfderiv_comp q hψd hκd
    exact (DFunLike.congr_fun h v).symm.trans (e.trans (DFunLike.congr_fun h w))))
  set L := fderiv ℝ (height (morseSign 1) 0) p
  have hH := ((contDiff_height (morseSign (n := 3) 1) 0).differentiable (by simp) p).hasFDerivAt
  have hsrc : ∀ᶠ z in 𝓝 q, κ' z ∈ ψ.source :=
    hκ'.contMDiff.continuous.continuousAt.eventually (ψ.open_source.mem_nhds hq)
  have hL : ∀ v, L (D v) = 0 := fun v => by
    have h1 := hH.hasMFDerivAt.comp q hF
    have h2 : (height (morseSign 1) 0 ∘ ψ ∘ κ') =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      hsrc.mono fun z hz => height_eq_zero ha hheight hκ' hz
    have h3 := h1.mfderiv.symm.trans (h2.mfderiv_eq.trans mfderiv_const)
    exact DFunLike.congr_fun h3 v
  have hP : ∀ v, D v 3 = 0 := fun v => by
    have h0 : HasFDerivAt (fun y : Space 3 => b * y 3 + C)
        (b • (EuclideanSpace.proj 3 : Space 3 →L[ℝ] ℝ)) p :=
      (((EuclideanSpace.proj 3 : Space 3 →L[ℝ] ℝ).hasFDerivAt).const_mul b).add_const C
    have h1 := h0.hasMFDerivAt.comp q hF
    have h2 := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev).mfderiv.symm.trans hc.2) v
    exact (mul_eq_zero.1 (show b * D v 3 = 0 from h2)).resolve_left hb0
  have hL0 : L ≠ 0 := fun h0 => by
    have h1 : h' =ᶠ[𝓝 (κ' q)] fun x => a * height (morseSign 1) 0 (ψ x) :=
      eventually_of_mem (ψ.open_source.mem_nhds hq) hheight
    have h2 := ((hH.const_mul a).hasMFDerivAt.comp (κ' q) hψd.hasMFDerivAt).congr_of_eventuallyEq h1
    have hpos := hh'.pos (κ' q) (hκ'.apply_eq_zero q)
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) h' (κ' q) = _ from h2.mfderiv] at hpos
    change 0 < a * L _ at hpos
    rw [h0] at hpos
    exact hpos.ne' (mul_zero a)
  -- the image of the differential is the kernel of the derivative of the height
  have hker : LinearMap.range D.toLinearMap = LinearMap.ker L.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le (fun w ⟨v, hv⟩ => hv ▸ hL v) ?_
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj]
    have hne : L.toLinearMap ≠ 0 := fun e => hL0 (ContinuousLinearMap.coe_injective e)
    have h1 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top,
      Module.finrank_self] at h1
    simp at h1 ⊢
    omega
  exact eq_saddle (height_eq_zero ha hheight hκ' hq) fun v hv => by
    obtain ⟨w, rfl⟩ : v ∈ LinearMap.range D.toLinearMap := hker ▸ hv
    exact hP w

include ha in
/-- The upper saddle is non-degenerate and not low. -/
theorem upper_critical [Nonempty N'.carrier] {u : N'.carrier → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {q : N'.carrier} (hq : κ' q ∈ ψ.source) {b C : ℝ}
    (hb0 : 0 < b) (hev : u =ᶠ[𝓝 q] fun z => b * ψ (κ' z) 3 + C)
    (hc : IsCriticalPoint (𝓡 3) u q) (hp : 0 ≤ ψ (κ' q) 3) :
    IsNondegenerateCriticalPoint (𝓡 3) u q ∧ ¬IsLowCritical u q ∧ 4 / 5 < ψ (κ' q) 3 := by
  obtain ⟨e0, e1, e2, e3⟩ := eq_saddle_of_isCriticalPoint hb ha hheight hκ' hh' hq hb0.ne' hev hc
  have h3 : 4 / 5 < ψ (κ' q) 3 := by nlinarith
  have hn : ‖ψ (κ' q)‖ ^ 2 < 1024 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, e0, e1, e2, e3]
    norm_num
  obtain ⟨hy, hyq, -⟩ := exists_sideParam_eq hb ha hheight hκ' hh' (σ := 1) (by norm_num) hq hn
    (by linarith)
  obtain ⟨h1, h2, h3', h4⟩ := sideParam_spec hb hheight hκ' hh' (σ := 1) (by norm_num)
  have hy0 : baseCoord (ψ (κ' q)) = !₂[1, 0, 0] := by
    ext i
    fin_cases i <;> simp [baseCoord_apply, e0, e1, e2]
  rw [hy0] at hy hyq
  obtain ⟨-, hd0, hd2⟩ := coreHeight_saddle
  obtain ⟨hiff, hsec⟩ :=
    fderiv_sqrt_neg contDiff_coreHeight (b := b) (C := C) hb0.ne' hy.1
  set y : E3 := !₂[1, 0, 0]
  set t := -(b / (2 * √(-coreHeight y)))
  have ht : t < 0 := by
    have : 0 < √(-coreHeight y) := Real.sqrt_pos.2 (by linarith [hy.1])
    simp only [t, Left.neg_neg_iff]
    positivity
  have hev' : u ∘ levelParam κ' ψ (sideLift 1) =ᶠ[𝓝 y]
      fun z => b * √(-coreHeight z) + C := by
    have hc' : ContinuousAt (levelParam κ' ψ (sideLift 1)) y :=
      (h1.contMDiffAt (isOpen_sideDomain.mem_nhds hy)).continuousAt
    filter_upwards [hc'.eventually (show ∀ᶠ z in 𝓝 (levelParam κ' ψ (sideLift 1) y),
      u z = b * ψ (κ' z) 3 + C by rw [hyq]; exact hev), isOpen_sideDomain.mem_nhds hy] with z hz hzW
    rw [comp_apply, hz, (h4 z hzW).2, (sideLift_apply 1 z).2.2.2, one_mul]
  obtain ⟨hnd, hlow⟩ := isNondegenerate_isLow_iff_of_param isOpen_sideDomain h1 h2 h3' hu hy hev'
    (hiff.2 hd0) (d := fun l => t * (![2, -2, 2] : Fin 3 → ℝ) l)
    (fun l => mul_ne_zero ht.ne (by fin_cases l <;> norm_num)) fun v w => by
      rw [hsec hd0, hd2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  rw [hyq] at hnd hlow
  refine ⟨hnd, fun hl => ?_, h3⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hlow.1 hl
  have key : ∀ l : Fin 3, 0 < t * (![2, -2, 2] : Fin 3 → ℝ) l → l = 1 := fun l hl => by
    fin_cases l <;> simp at hl ⊢ <;> linarith
  exact hij ((key i hi).trans (key j hj).symm)

include ha in
/-- On the lower side a function which is near a point affine in the shifted coordinate is
critical there only in the window over the oval or at a low point. -/
theorem lower_critical [Nonempty N'.carrier] {κ : ℝ} (hκ : 0 ≤ κ)
    (hpit : ∀ y : E3, coreHeight y < 0 → fderiv ℝ (pitHeight κ) y = 0 →
      y 2 = 0 ∧ ((y 0 < 1 / 2 ∧ |planeHeight y + 1 / 25| < 1 / 500) ∨
        ∃ d : Fin 3 → ℝ, d 0 ≠ 0 ∧ 0 < d 1 ∧ 0 < d 2 ∧
          ∀ u v, fderiv ℝ (fderiv ℝ (pitHeight κ)) y u v = ∑ l, d l * u l * v l))
    {u : N'.carrier → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {q : N'.carrier}
    (hq : κ' q ∈ ψ.source) (hn : ‖ψ (κ' q)‖ ^ 2 < 1024) (hp : ψ (κ' q) 3 < 0) {b C : ℝ}
    (hb0 : 0 < b)
    (hev : u =ᶠ[𝓝 q] fun z => b * (ψ (κ' z) 3 + pitShift κ (ψ (κ' z))) + C)
    (hc : IsCriticalPoint (𝓡 3) u q) :
    (∃ s w, ‖w‖ < 1 ∧ ψ (κ' q) = sideLift (-1) (ovalTube (s, ovalWindow w))) ∨
      IsNondegenerateCriticalPoint (𝓡 3) u q ∧ IsLowCritical u q := by
  obtain ⟨hy, hyq, hlift⟩ := exists_sideParam_eq hb ha hheight hκ' hh' (σ := -1) (by norm_num) hq hn
    (by linarith)
  obtain ⟨h1, h2, h3, h4⟩ := sideParam_spec hb hheight hκ' hh' (σ := -1) (by norm_num)
  set y := baseCoord (ψ (κ' q))
  have hneg : pitHeight κ y < 0 := by
    have := pitChange_nonpos hκ y
    rw [pitHeight]
    linarith [hy.1]
  have hev' : u ∘ levelParam κ' ψ (sideLift (-1)) =ᶠ[𝓝 y]
      fun z => -b * √(-pitHeight κ z) + C := by
    have hc' : ContinuousAt (levelParam κ' ψ (sideLift (-1))) y :=
      (h1.contMDiffAt (isOpen_sideDomain.mem_nhds hy)).continuousAt
    filter_upwards [hc'.eventually (show ∀ᶠ z in 𝓝 (levelParam κ' ψ (sideLift (-1)) y),
      u z = b * (ψ (κ' z) 3 + pitShift κ (ψ (κ' z))) + C by rw [hyq]; exact hev),
      isOpen_sideDomain.mem_nhds hy] with z hz hzW
    rw [comp_apply, hz, (h4 z hzW).2, pitShift_sideLift]
    ring
  obtain ⟨hiff, hsec⟩ := fderiv_sqrt_neg (contDiff_pitHeight κ) (b := -b) (C := C)
    (neg_ne_zero.2 hb0.ne') hneg
  rw [← hyq] at hc
  have h0 := (isCriticalPoint_iff_of_param isOpen_sideDomain h1 h2 h3 hu hy).1 hc
  rw [hev'.fderiv_eq, hiff] at h0
  obtain ⟨ht, ⟨hu0, hn'⟩ | ⟨d, d0, d1, d2, hd⟩⟩ := hpit y hy.1 h0
  · obtain ⟨s, w, hw, hs⟩ := exists_ovalTube_eq_of_near hu0 ht hn'
    exact .inl ⟨s, w, hw, by rw [hs, hlift]⟩
  · right
    set t := -(-b / (2 * √(-pitHeight κ y)))
    have ht0 : 0 < t := by
      have : 0 < √(-pitHeight κ y) := Real.sqrt_pos.2 (by linarith)
      simp only [t, neg_div, neg_neg]
      positivity
    have h5 := isNondegenerate_isLow_of_param isOpen_sideDomain h1 h2 h3 hu hy hev' (hiff.2 h0)
      (d := fun l => t * d l) (fun l => mul_ne_zero ht0.ne' (by
        fin_cases l
        exacts [d0, d1.ne', d2.ne']))
      (fun v w => by
        rw [hsec h0, hd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring)
      ⟨1, 2, by decide, mul_pos ht0 d1, mul_pos ht0 d2⟩
    rwa [hyq] at h5

end HandleCalculus.BirthSide

end
