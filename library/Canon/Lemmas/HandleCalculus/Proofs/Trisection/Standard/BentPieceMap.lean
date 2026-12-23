/-
A piece map of the middle piece carried to the middle piece bent along a regular level.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocalReplace
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Standard.Closing
import Canon.Lemmas.HandleCalculus.Trisection.CornerForms
import Canon.Lemmas.Topology.ChartSupportedHomeomorph

/-!
# The bent piece map

In the turned chart of a surface point the middle piece is the block `[4π/3, 2π]`.  Putting the
blocks of a function `G`, equal to the third coordinate outside a ball, in the place of the sector
blocks gives a triple whose middle piece has a piece map with the same parameter; on the boundary
of the model the side of the first piece becomes the negative side of `G` in a changed coordinate.

## Main results

* `HandleCalculus.bentBlock_iff_of_le_norm`: far out the bent blocks are the sector blocks.
* `HandleCalculus.IsPieceMap.exists_bentPieceMap`: the piece map.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Where the second coordinate dominates, the sectors do not see the first. -/
theorem mem_sector_congr {g g' t : ℝ} (ht : t ≠ 0) (hg : 2 * |g| ≤ |t|) (hg' : 2 * |g'| ≤ |t|)
    (c : Fin 3) : (!₂[g, t] : E2) ∈ Trisection.sector c ↔ !₂[g', t] ∈ Trisection.sector c := by
  rw [mem_sector_iff, mem_sector_iff]
  obtain ⟨a0, a1, a2⟩ := sectorForm_eq !₂[g, t]
  obtain ⟨b0, b1, b2⟩ := sectorForm_eq !₂[g', t]
  have h3 : (0 : ℝ) < √3 := by positivity
  have h2 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨u, rfl⟩ : ∃ u, t = √3 * u := ⟨t / √3, by field_simp⟩
  have e : √3 * u / √3 = u := by field_simp
  have key : ∀ x : ℝ, 2 * |x| ≤ |√3 * u| → |x| < |u| := fun x hx => by
    rw [abs_mul, abs_of_pos h3] at hx
    have hu : 0 < |u| := abs_pos.2 fun h => ht (by simp [h])
    nlinarith
  have k1 := key g hg
  have k2 := key g' hg'
  fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, b0, b1, b2, pairEquiv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e, mul_div_assoc] <;>
    rcases le_or_gt 0 u with hu | hu <;>
    simp only [abs_of_nonneg, abs_of_neg, hu, abs_lt] at k1 k2 <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- Far out the bent blocks are the sector blocks. -/
theorem bentBlock_iff_of_le_norm {G : E3 → ℝ} (hG : Continuous G) {R : ℝ}
    (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) : ∃ R₁, ∀ x : E4, R₁ ≤ ‖x‖ → ∀ c,
      x ∈ bentBlock G c ↔ x ∈ sectorBlock (c + 1) := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨|R| + 2 * (|A| + |R|) + 1, fun x hx c => ?_⟩
  rw [← bentBlock_proj c]
  show levelCoord G x ∈ Trisection.sector (c + 1) ↔
    levelCoord (fun q => q 2) x ∈ Trisection.sector (c + 1)
  rcases le_or_gt R ‖(spaceSplit x).1‖ with hq | hq
  · rw [levelCoord, hout _ hq]
    rfl
  have h3 : 2 * (|A| + |R|) + 1 ≤ |x 3| := by
    linarith [norm_le_spaceSplit x, le_abs_self R]
  have h1 : |G (spaceSplit x).1| ≤ |A| :=
    ((Real.norm_eq_abs _).ge.trans (hA _ (mem_closedBall_zero_iff.2 hq.le))).trans (le_abs_self A)
  have h2 : |(spaceSplit x).1 2| ≤ |R| :=
    ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le _ 2)).trans (hq.le.trans (le_abs_self R))
  exact mem_sector_congr (abs_pos.1 (by linarith [abs_nonneg A, abs_nonneg R]))
    (by linarith [abs_nonneg R]) (by linarith [abs_nonneg A]) _

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]

/-- **The bent piece map.** -/
theorem IsPieceMap.exists_bentPieceMap {T : Fin 3 → Set M} {k : ℕ} {f : E4 → M}
    (hf : IsPieceMap T 1 k f) {a : E4 → E4} (ha : IsOpenEmbedding a)
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hapre : a ⁻¹' Trisection.model k = {x : E4 | 0 ≤ x 3}) {φ : E4 → M}
    (hφ : IsTrisectionChart T φ) (hfa : ∀ x : E4, 0 ≤ x 3 → f (a x) = φ (cornerMap 1 x))
    {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ} (hout : ∀ q, R ≤ ‖q‖ → G q = q 2)
    (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) (R₀ : ℝ) :
    ∃ (f' : E4 → M) (E : ℝ) (lam : ℝ → ℝ), R₀ < E ∧ R < E ∧
      IsPieceMap (localReplace T (φ ∘ thirdTurn.symm) (bentBlock G)) 1 k f' ∧
      ContDiff ℝ ∞ lam ∧ (∀ u, |u| < E → deriv lam u ≠ 0) ∧
      (∀ u, |u| < E → (lam u ≤ 0 ↔ 0 ≤ u) ∧ |u| / 2 ≤ |lam u| ∧ |lam u| ≤ |u|) ∧
      (∀ y : E4, ‖y‖ < E → y 3 = 0 → (f (a y) ∈ T 0 ↔ lam (y 2) ≤ 0) ∧
        (f' (a y) ∈ localReplace T (φ ∘ thirdTurn.symm) (bentBlock G) 0 ↔
          G !₂[y 0, y 1, lam (y 2)] ≤ 0)) ∧
      ∀ x ∈ Trisection.model k, x ∉ a '' ball 0 E →
        (f' x ∈ localReplace T (φ ∘ thirdTurn.symm) (bentBlock G) 0 ↔ f x ∈ T 0) := by
  obtain ⟨R₁, hR₁⟩ := bentBlock_iff_of_le_norm hG.continuous hout
  obtain ⟨A, ρ, h, lam, hρR₀, hρR, hρ0, hρA, hrest, himage, hoff, hcor, hlam, hlamd, hlams,
    hbound, hside⟩ := exists_bentHomeomorph hG hout hreg (max R₀ R₁)
  set φ' := φ ∘ thirdTurn.symm with hφ'def
  have hφe : IsOpenEmbedding φ' :=
    hφ.1.comp thirdTurn.symm.toHomeomorph.isOpenEmbedding
  have hφl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ' := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 4) M (thirdTurn.symm.toDiffeomorph.isLocalDiffeomorph x) (hφ.2.1 _)
  have hφT : ∀ d, φ' ⁻¹' T d = sectorBlock (d + 1) := fun d => by
    rw [hφ'def, preimage_comp, hφ.2.2, ← thirdTurn_preimage_sectorBlock d, ← preimage_comp]
    simp
  have hfa' : ∀ x : E4, 0 ≤ x 3 → f (a x) = φ' (cornerMap 2 x) := fun x hx => by
    rw [hfa x hx, show (2 : Fin 3) = 1 + 1 from rfl, ← thirdTurn_cornerMap, hφ'def, comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hclose : ∀ y : E4, 0 ≤ y 3 → ‖y‖ ≤ Real.exp A → f (a y) = φ' (closeBlock A y) :=
    fun y h3 hy => by rw [hfa' y h3, closeBlock_eq_cornerMap hy h3]
  have hmodel : ∀ y : E4, a y ∈ Trisection.model k ↔ 0 ≤ y 3 := fun y => Set.ext_iff.1 hapre y
  -- the radius of the closing
  set Rc := (ρ + (Real.exp A - 1)) / 2
  obtain ⟨hRc₁, hRc₂⟩ : ρ < Rc ∧ Rc + 1 < Real.exp A := by
    constructor <;> simp only [Rc] <;> linarith
  obtain ⟨f₁, hf₁, heq, hclosed⟩ := hf.exists_closingExtension ha hal hapre hφe hφl hφT hfa'
    (R := Rc) (A := A) (hρ0.trans_lt hRc₁) hRc₂.le
  -- the homeomorphism of `M`
  obtain ⟨Ψ, -, hΨin, hΨout⟩ :=
    (hφe.toOpenPartialHomeomorph φ').symm.exists_homeomorph_homotopic_id
      (isCompact_closedBall 0 ρ) (convex_closedBall 0 ρ) (by simp) h fun p hp =>
        hrest p (not_le.1 fun hle => hp (mem_closedBall_zero_iff.2 hle)).le
  have hΨφ : ∀ z, Ψ (φ' z) = φ' (h z) := fun z => by
    obtain ⟨hs, e⟩ := hΨin (φ' z) (by simp)
    have hr : Ψ (φ' z) ∈ range φ' := by simpa using hs
    obtain ⟨w, hw⟩ := hr
    rw [← hw] at e ⊢
    rw [hφe.toOpenPartialHomeomorph_left_inv, hφe.toOpenPartialHomeomorph_left_inv] at e
    rw [e]
  set K := φ' '' closedBall 0 ρ
  have hKc : IsClosed K := ((isCompact_closedBall 0 ρ).image hφe.continuous).isClosed
  set T' := localReplace T φ' (bentBlock G) with hT'
  have hsame : ∀ p, p ∉ φ' '' ball 0 ρ → Ψ p = p ∧ ∀ c, (p ∈ T' c ↔ p ∈ T c) := fun p hp => by
    by_cases hpr : p ∈ range φ'
    swap
    · exact ⟨hΨout p (by simpa using hpr), fun c => mem_localReplace_iff_of_notMem hpr⟩
    obtain ⟨z, rfl⟩ := hpr
    have hz : ρ ≤ ‖z‖ := not_lt.1 fun hlt => hp ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
    refine ⟨by rw [hΨφ, hrest z hz], fun c => ?_⟩
    rw [apply_mem_localReplace_iff hφe.injective, hR₁ z (by linarith [le_max_right R₀ R₁]),
      ← hφT c, mem_preimage]
  -- the points of the model over the ball
  have hback : ∀ x ∈ Trisection.model k, ∀ z, ‖z‖ ≤ Real.exp A → f x = φ' z →
      ∃ y : E4, 0 ≤ y 3 ∧ ‖y‖ = ‖z‖ ∧ x = a y := fun x hx z hz hxz => by
    have hband := isBand_translation (Real.exp (A + 1))
    set κ := hband.bandHomeomorph fun w hw => bendPlane_closeFamily_eq_self A hw
    set y := κ.symm z
    have hzy : closeBlock A y = z := by
      rw [closeBlock_eq_bandMap]; exact κ.apply_symm_apply z
    have hn : ‖y‖ = ‖z‖ := by rw [← hzy, norm_closeBlock]
    have h3 : 0 ≤ y 3 := by
      have hmem : z ∈ sectorBlock 2 := by
        rw [show (2 : Fin 3) = 1 + 1 from rfl, ← hφT, mem_preimage, ← hxz, ← hf.image_eq]
        exact mem_image_of_mem f hx
      rw [← hzy, mem_sectorBlock_iff, closeBlock, ContinuousLinearEquiv.apply_symm_apply,
        bendPlane_closeFamily_mem_iff
          ((norm_splitPlane_snd_le y).trans (hn.trans_le hz))] at hmem
      exact hmem
    refine ⟨y, h3, hn, hf.injOn hx ((hmodel y).2 h3) ?_⟩
    rw [hclose y h3 (hn.trans_le hz), hzy, hxz]
  have hfar : ∀ x ∈ Trisection.model k, x ∉ a '' ball 0 Rc → f x ∉ K := fun x hx hxb => by
    rintro ⟨z, hz, hzx⟩
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨y, -, hy, rfl⟩ := hback x hx z (by linarith) hzx.symm
    exact hxb (mem_image_of_mem a (mem_ball_zero_iff.2 (by linarith)))
  have hin : ∀ y : E4, 0 ≤ y 3 → ‖y‖ < Real.exp A → Ψ (f₁ (a y)) = φ' (h (closeBlock A y)) :=
    fun y h3 hy => by rw [heq ((hmodel y).2 h3), hclose y h3 hy.le, hΨφ]
  have hsurf : ∀ x, φ' (h x) ∈ ⋂ c, T' c ↔ levelCoord G (h x) = 0 := fun x => by
    simp only [mem_iInter, hT', apply_mem_localReplace_iff hφe.injective]
    rw [← Trisection.SphereTrisection.mem_sector_inter_iff]
    show (∀ c, levelCoord G (h x) ∈ Trisection.sector (c + 1)) ↔ _
    exact ⟨fun H => ⟨H 2, H 0, H 1⟩, fun H c => by
      fin_cases c
      exacts [H.2.1, H.2.2, H.1]⟩
  refine ⟨Ψ ∘ f₁, Real.exp A, lam, by linarith [le_max_left R₀ R₁], by linarith,
    ⟨Ψ.continuous.comp_continuousOn hf₁.continuousOn, Ψ.injective.comp_injOn hf₁.injOn, ?_, ?_,
      fun x hx hxs => ?_⟩, hlam, hlamd,
    fun u hu => ⟨(hlams u hu).2, hbound u hu⟩, fun y hy h3 => ⟨?_, ?_⟩, fun x hx hxE => ?_⟩
  · -- the image
    rw [image_comp, hf₁.image_eq]
    ext p
    obtain ⟨p, rfl⟩ := Ψ.surjective p
    rw [Ψ.injective.mem_set_image]
    by_cases hp : p ∈ range φ'
    · obtain ⟨z, rfl⟩ := hp
      rw [hΨφ, apply_mem_localReplace_iff hφe.injective, himage, show (2 : Fin 3) = 1 + 1 from rfl,
        ← hφT, mem_preimage]
    · rw [hΨout p (by simpa using hp), mem_localReplace_iff_of_notMem hp]
  · -- off the surface
    rintro ⟨x, hx, hxs⟩
    by_cases hxb : x ∈ a '' ball 0 Rc
    · obtain ⟨y, hy, rfl⟩ := hxb
      rw [mem_ball_zero_iff] at hy
      have h3 := (hmodel y).1 hx
      rw [mem_preimage, comp_apply, hin y h3 (by linarith), hsurf] at hxs
      show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (Ψ ∘ f₁) (a y)
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hal y)
        (IsLocalDiffeomorphAt.comp (𝓡 4) M (hoff y hxs) (hφl _)) ?_
      filter_upwards [(continuous_norm.tendsto y).eventually (eventually_le_nhds hy)] with z hz
      rw [comp_apply, hclosed z hz, hΨφ]
      rfl
    · have hK := hfar x hx hxb
      rw [← heq hx] at hK
      obtain ⟨hΨx, hTx⟩ := hsame (f₁ x) fun hh => hK (image_mono ball_subset_closedBall hh)
      have hxs' : f₁ x ∉ ⋂ c, T c := fun hh => hxs <| by
        rw [mem_preimage, comp_apply, hΨx, mem_iInter]
        exact fun c => (hTx c).2 (mem_iInter.1 hh c)
      have hd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f₁ x := hf₁.isLocalDiffeomorphOn ⟨x, hx, hxs'⟩
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd ?_
      filter_upwards [hd.contMDiffAt.continuousAt.eventually (hKc.isOpen_compl.eventually_mem hK)]
        with z hz
      exact (hsame _ fun hh => hz (image_mono ball_subset_closedBall hh)).1.symm
  · -- along the surface
    by_cases hxb : x ∈ a '' ball 0 Rc
    · obtain ⟨y, hy, rfl⟩ := hxb
      have hy' := mem_ball_zero_iff.1 hy
      have h3 := (hmodel y).1 hx
      rw [comp_apply, hin y h3 (by linarith), hsurf] at hxs
      obtain ⟨b, φb, hb, hbl, hb0, hbO, hbH, hφb, hφbl, hφbG, hbx⟩ :=
        hcor y (by linarith) hxs _ (isOpen_ball.mem_nhds hy)
      refine ⟨a ∘ b, φ' ∘ φb, ha.comp hb,
        fun z => IsLocalDiffeomorphAt.comp (𝓡 4) E4 (hbl z) (hal _),
        congrArg a hb0, by rw [preimage_comp, hapre, hbH], ⟨hφe.comp hφb,
          fun z => IsLocalDiffeomorphAt.comp (𝓡 4) M (hφbl z) (hφl _), fun c => ?_⟩, fun z hz => ?_⟩
      · rw [← hφbG c]
        ext z
        exact apply_mem_localReplace_iff hφe.injective (φb z)
      · have hb3 : 0 ≤ (b z) 3 := (Set.ext_iff.1 hbH z).2 hz
        have hbn := mem_ball_zero_iff.1 (hbO (mem_range_self z))
        show Ψ (f₁ (a (b z))) = φ' (φb (cornerMap 1 z))
        rw [hin _ hb3 (by linarith), hbx z hz]
    · have hK := hfar x hx hxb
      rw [← heq hx] at hK
      obtain ⟨hΨx, hTx⟩ := hsame (f₁ x) fun hh => hK (image_mono ball_subset_closedBall hh)
      rw [comp_apply, hΨx] at hxs
      obtain ⟨a₁, φ₁, ha₁, ha₁l, ha₁0, ha₁H, hφ₁, hfa₁⟩ := hf₁.corner x hx
        (mem_iInter.2 fun c => (hTx c).1 (mem_iInter.1 hxs c))
      have h0 : φ₁ 0 ∉ K := by
        rwa [← cornerMap_zero 1, ← hfa₁ 0 (by simp), ha₁0]
      obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1
        ((hφ₁.1.continuous.continuousAt).preimage_mem_nhds (hKc.isOpen_compl.mem_nhds h0))
      have hoffK : ∀ z, Ψ (φ₁ (shrink r z)) = φ₁ (shrink r z) ∧
          ∀ c, (φ₁ (shrink r z) ∈ T' c ↔ φ₁ (shrink r z) ∈ T c) := fun z =>
        hsame _ fun hh => hrK (mem_ball_zero_iff.2 (norm_shrink_lt hr z))
          (image_mono ball_subset_closedBall hh)
      have hfac : ∀ z : E4, 0 < r * (√(1 + ‖z‖ ^ 2))⁻¹ := fun z => by positivity
      refine ⟨a₁ ∘ shrink r, φ₁ ∘ shrink r, ha₁.comp (isOpenEmbedding_shrink hr),
        fun z => IsLocalDiffeomorphAt.comp (𝓡 4) E4 (isLocalDiffeomorph_shrink hr z) (ha₁l _),
        by simp [shrink, ha₁0], ?_, ⟨hφ₁.1.comp (isOpenEmbedding_shrink hr),
          fun z => IsLocalDiffeomorphAt.comp (𝓡 4) M (isLocalDiffeomorph_shrink hr z) (hφ₁.2.1 _),
          fun c => ?_⟩, fun z hz => ?_⟩
      · rw [preimage_comp, ha₁H]
        ext z
        simp [shrink, mul_nonneg_iff_of_pos_left (hfac z)]
      · ext z
        rw [mem_preimage, comp_apply, (hoffK z).2 c, ← mem_preimage, hφ₁.2.2, shrink,
          smul_mem_sectorBlock_iff (hfac z)]
      · have hz' : 0 ≤ (shrink r z) 3 := by
          simpa [shrink, mul_nonneg_iff_of_pos_left (hfac z)] using hz
        have e : cornerMap 1 (shrink r z) = shrink r (cornerMap 1 z) := by
          rw [shrink, shrink, norm_cornerMap, cornerMap_smul (hfac z).le]
        show Ψ (f₁ (a₁ (shrink r z))) = φ₁ (shrink r (cornerMap 1 z))
        rw [hfa₁ _ hz', e, (hoffK _).1]
  · -- the old side
    rw [hclose y h3.ge hy.le, ← mem_preimage, hφT, (hlams _ ?_).2,
      show (0 : Fin 3) + 1 = 1 from rfl, mem_sectorBlock_iff, closeBlock,
      ContinuousLinearEquiv.apply_symm_apply]
    swap
    · exact ((Real.norm_eq_abs (y 2)).ge.trans (PiLp.norm_apply_le y 2)).trans_lt hy
    rw [show (splitPlane y).2 = !₂[y 2, 0] by ext i; fin_cases i <;> simp [splitPlane, h3]]
    exact bendPlane_closeFamily_line
      (((Real.norm_eq_abs (y 2)).ge.trans (PiLp.norm_apply_le y 2)).trans hy.le)
  · -- the new side
    rw [comp_apply, hin y h3.ge hy, apply_mem_localReplace_iff hφe.injective]
    exact hside y hy h3
  · -- far from the bend nothing changes
    have hK := hfar x hx fun hh => hxE (image_mono (ball_subset_ball (by linarith)) hh)
    obtain ⟨hΨx, hTx⟩ := hsame (f x) fun hh => hK (image_mono ball_subset_closedBall hh)
    rw [comp_apply, heq hx, hΨx]
    exact hTx 0

end HandleCalculus

end
