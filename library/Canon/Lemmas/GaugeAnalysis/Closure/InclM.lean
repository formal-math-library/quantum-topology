/-
The map of the sutured manifold into its closed manifold.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Seam
import Canon.Sutured.Closure

/-!
# The map of `M` into a closure

The product piece reaches the closed manifold on all of `[0, π]`, its ends on the seam.  A point
of `M` inside goes to the middle, a point of `R±` to the seam and a point of an annulus to the
edge of the product piece.  In the collar coordinates of depth and boundary point this map is
smooth off the corners and continuous at them.

## Main definitions

* `GaugeAnalysis.Closure.Seam.cap`: the product piece with its two ends.
* `GaugeAnalysis.Closure.Seam.inclM`: the map of `M`.

## Main results

* `GaugeAnalysis.Closure.Seam.continuous_inclM`: it is continuous.
* `GaugeAnalysis.Closure.Seam.contMDiffAt_inclM`, `GaugeAnalysis.Closure.Seam.preservesAt_inclM`: off
  the corners it is smooth and preserves orientation.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Manifold (halfLineCoord halfLineMk)
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}

omit [CompactSpace M] [T2Space M] in
/-- A map of `M` read in the collar coordinates by a local diffeomorphism is smooth at the boundary
point, with bijective differential if the reading has one. -/
theorem BoundaryCollar.contMDiffAt_of_lift_eq (K : BoundaryCollar M) {EN HN : Type}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    {f : M → Z} {Φ : N → ℝ × (𝓡∂ 3).boundary M} {G : N → Z} {w : N}
    {y : (𝓡∂ 3).boundary M} (hΦ : IsLocalDiffeomorphAt IN (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Φ w)
    (hw : Φ w = (0, y)) (hG : IsLocalDiffeomorphAt IN (𝓡 3) ∞ G w)
    (h : ∀ᶠ v in 𝓝 w, 0 ≤ (Φ v).1 → f (K.lift (Φ v)) = G v) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ f (y : M) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) f (y : M)) := by
  let q₀ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := (halfLineMk 0, y)
  have hq₀ : depth q₀ = (0, y) := Prod.ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl) rfl
  have hdq : Φ w = depth q₀ := hw.trans hq₀.symm
  have hΨw : hΦ.localInverse (depth q₀) = w := by
    rw [← hdq]
    exact hΦ.localInverse_left_inv hΦ.localInverse_mem_target
  have hcd : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (depth (B := (𝓡∂ 3).boundary M)) q₀ := contMDiff_depth q₀
  have hcΨ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) IN ∞ hΦ.localInverse (depth q₀) := by
    rw [← hdq]
    exact hΦ.localInverse_contMDiffAt
  let R : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → Z := G ∘ hΦ.localInverse ∘ depth
  have hread : f ∘ K.toFun =ᶠ[𝓝 q₀] R := by
    have h1 : ∀ᶠ q in 𝓝 q₀, depth q ∈ hΦ.localInverse.source :=
      hcd.continuousAt.eventually (hΦ.localInverse.open_source.mem_nhds
        (hdq ▸ hΦ.localInverse_mem_source))
    have hcont : ContinuousAt (fun q => hΦ.localInverse (depth q)) q₀ :=
      hcΨ.continuousAt.comp hcd.continuousAt
    have h2 := hcont.eventually (p := fun v => 0 ≤ (Φ v).1 → f (K.lift (Φ v)) = G v)
      (by simp only [hΨw]; exact h)
    filter_upwards [h1, h2] with q hq hq'
    have hr : Φ (hΦ.localInverse (depth q)) = depth q := hΦ.localInverse_right_inv hq
    show f (K.toFun q) = G (hΦ.localInverse (depth q))
    rw [← hq' (by rw [hr]; exact Manifold.halfLineCoord_nonneg q.1), hr, K.lift_depth]
  have hcG : ContMDiffAt IN (𝓡 3) ∞ G (hΦ.localInverse (depth q₀)) := by
    rw [hΨw]
    exact hG.contMDiffAt
  have hR : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) ∞ R q₀ :=
    hcG.comp q₀ (hcΨ.comp q₀ hcd)
  have hRb : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) R q₀) := by
    have hbΨ : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) IN hΦ.localInverse (depth q₀)) := by
      rw [← hdq]
      exact hΦ.localInverse_isLocalDiffeomorphAt.bijective_mfderiv (by simp)
    have hbG : Bijective (mfderiv IN (𝓡 3) G (hΦ.localInverse (depth q₀))) := by
      rw [hΨw]
      exact hG.bijective_mfderiv (by simp)
    rw [show R = G ∘ (hΦ.localInverse ∘ depth) from rfl,
      mfderiv_comp q₀ (hcG.mdifferentiableAt (by simp)) ((hcΨ.comp q₀ hcd).mdifferentiableAt
        (by simp)), mfderiv_comp q₀ (hcΨ.mdifferentiableAt (by simp))
        (hcd.mdifferentiableAt (by simp))]
    exact hbG.comp (hbΨ.comp (bijective_mfderiv_depth q₀))
  have hK : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ K.toFun q₀ := K.isLocalDiffeomorph _
  have hKy : K.toFun q₀ = y := K.apply_zero y
  have hKinv : hK.localInverse (y : M) = q₀ := by
    rw [← hKy]
    exact hK.localInverse_left_inv hK.localInverse_mem_target
  have hcK : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ hK.localInverse (y : M) := by
    rw [← hKy]
    exact hK.localInverse_contMDiffAt
  have hfy : f =ᶠ[𝓝 (y : M)] R ∘ hK.localInverse := by
    have h1 : ∀ᶠ x in 𝓝 (y : M), x ∈ hK.localInverse.source :=
      hK.localInverse.open_source.mem_nhds (hKy ▸ hK.localInverse_mem_source)
    have h2 := hcK.continuousAt.eventually (p := fun q => (f ∘ K.toFun) q = R q)
      (by rw [hKinv]; exact hread)
    filter_upwards [h1, h2] with x hx hx'
    rw [comp_apply, ← hx', comp_apply, hK.localInverse_right_inv hx]
  have hR' : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) ∞ R (hK.localInverse (y : M)) := by
    rw [hKinv]
    exact hR
  refine ⟨(hR'.comp _ hcK).congr_of_eventuallyEq hfy, ?_⟩
  rw [hfy.mfderiv_eq, mfderiv_comp _ (hR'.mdifferentiableAt (by simp))
    (hcK.mdifferentiableAt (by simp))]
  have hb : Bijective (mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) hK.localInverse (y : M)) := by
    rw [← hKy]
    exact hK.localInverse_isLocalDiffeomorphAt.bijective_mfderiv (by simp)
  have hb' : Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) R (hK.localInverse (y : M))) := by
    rw [hKinv]
    exact hRb
  exact hb'.comp hb

namespace Seam

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The product piece with its two ends on the seam. -/
def cap (w : Surface.standard g × ℝ) : S.Y :=
  if w.2 = 0 then S.jS (0, E.kB w.1)
  else if w.2 = π then S.jS (0, h.symm (E'.kB w.1))
  else S.jW (B.jB w)

/-- The product piece at the lower end. -/
theorem cap_zero (q : Surface.standard g) : S.cap (q, 0) = S.jS (0, E.kB q) := if_pos rfl

/-- The product piece at the upper end. -/
theorem cap_pi (q : Surface.standard g) : S.cap (q, π) = S.jS (0, h.symm (E'.kB q)) :=
  (if_neg Real.pi_ne_zero).trans (if_pos rfl)

/-- The product piece between the ends. -/
theorem cap_of_mem {q : Surface.standard g} {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    S.cap (q, θ) = S.jW (B.jB (q, θ)) :=
  (if_neg hθ.1.ne').trans (if_neg hθ.2.ne)

/-- Near the lower end the product piece is the band. -/
theorem cap_eq_band_left {q : Surface.standard g} (hq : q ∈ d.punctured) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (π / 2)) : S.cap (q, θ) = S.jS (-θ, E.kB q) := by
  rcases eq_or_lt_of_le hθ.1 with h0 | h0
  · rw [← h0, S.cap_zero, neg_zero]
  · rw [S.cap_of_mem ⟨h0, by linarith [hθ.2, Real.pi_pos]⟩, S.jS_neg θ ⟨h0, hθ.2⟩,
      endMap_kB B E γ.isSide_rPlus hq ⟨h0, hθ.2⟩, angle_one]

/-- Near the upper end the product piece is the band. -/
theorem cap_eq_band_right {q : Surface.standard g} (hq : q ∈ d.punctured) {θ : ℝ}
    (hθ : θ ∈ Ioc (π / 2) π) : S.cap (q, θ) = S.jS (π - θ, h.symm (E'.kB q)) := by
  rcases eq_or_lt_of_le hθ.2 with h0 | h0
  · rw [h0, S.cap_pi, sub_self]
  · have hs : π - θ ∈ Ioo 0 (π / 2) := ⟨by linarith, by linarith [hθ.1]⟩
    rw [S.cap_of_mem ⟨by linarith [hθ.1, Real.pi_pos], h0⟩, S.jS_pos _ hs,
      h.apply_symm_apply, endMap_kB B E' γ.isSide_rMinus hq hs, angle_neg_one, sub_sub_cancel]

/-- The product piece is continuous with its ends. -/
theorem continuousOn_cap :
    ContinuousOn S.cap ((d.punctured : Set (Surface.standard g)) ×ˢ Icc 0 π) := by
  have hmid : ∀ x : E.S, ((0, x) : ℝ × E.S) ∈ bandOpens E.S := fun x =>
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rintro ⟨q, θ⟩ ⟨hq, hθ⟩
  rcases eq_or_lt_of_le hθ.1 with h0 | h0
  · subst h0
    have hc : ContinuousAt (fun w : Surface.standard g × ℝ => S.jS (-w.2, E.kB w.1)) (q, 0) :=
      (S.isLocalDiffeomorphAt_jS _ (hmid (E.kB q))).contMDiffAt.continuousAt.comp_of_eq
        ((continuous_snd.neg.continuousAt).prodMk
          ((E.isLocalDiffeomorphAt_kB q hq).contMDiffAt.continuousAt.comp_of_eq
            continuous_fst.continuousAt rfl)) (by simp)
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds
          (show ((q, 0) : Surface.standard g × ℝ).2 ∈ Iio (π / 2) by
            exact div_pos Real.pi_pos two_pos))] with w hw hw'
      exact S.cap_eq_band_left hw.1 ⟨hw.2.1, hw'⟩
    · exact S.cap_eq_band_left hq ⟨le_rfl, div_pos Real.pi_pos two_pos⟩
  rcases eq_or_lt_of_le hθ.2 with h1 | h1
  · subst h1
    have hc : ContinuousAt
        (fun w : Surface.standard g × ℝ => S.jS (π - w.2, h.symm (E'.kB w.1))) (q, π) :=
      (S.isLocalDiffeomorphAt_jS _ (hmid (h.symm (E'.kB q)))).contMDiffAt.continuousAt.comp_of_eq
        (((continuous_const.sub continuous_snd).continuousAt).prodMk
          (h.symm.continuous.continuousAt.comp_of_eq
            ((E'.isLocalDiffeomorphAt_kB q hq).contMDiffAt.continuousAt.comp_of_eq
              continuous_fst.continuousAt rfl) rfl)) (by simp)
    have hπ : π / 2 < π := half_lt_self Real.pi_pos
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds
          (show ((q, π) : Surface.standard g × ℝ).2 ∈ Ioi (π / 2) from hπ))] with w hw hw'
      exact S.cap_eq_band_right hw.1 ⟨hw', hw.2.2⟩
    · exact S.cap_eq_band_right hq ⟨hπ, le_rfl⟩
  · have hc : ContinuousAt (fun w => S.jW (B.jB w)) (q, θ) :=
      (S.isLocalDiffeomorph_jW _).contMDiffAt.continuousAt.comp
        (B.isLocalDiffeomorphAt_jB _ ⟨hq, h0, h1⟩).contMDiffAt.continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (S.cap_of_mem ⟨h0, h1⟩)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show ((q, θ) : Surface.standard g × ℝ).2 ∈ Ioo 0 π from ⟨h0, h1⟩))] with w hw
    exact S.cap_of_mem hw

open Classical in
/-- The map of `M` into the closed manifold. -/
def inclM (m : M) : S.Y :=
  if hp : m ∈ γ.rPlus then S.jS (0, E.ofSide ⟨m, γ.isSide_rPlus.subset_boundary hp⟩)
  else if hm : m ∈ γ.rMinus then
    S.jS (0, h.symm (E'.ofSide ⟨m, γ.isSide_rMinus.subset_boundary hm⟩))
  else if ha : ∃ i p, p.2 ∈ Ioo (-1 : ℝ) 1 ∧ γ.collar i p = m then
    S.cap (d.band ha.choose (ha.choose_spec.choose.1, 0), arccos ha.choose_spec.choose.2)
  else S.jW (B.jA m)

/-- Inside, the map is the middle. -/
theorem inclM_interior {m : M} (hm : m ∈ (𝓡∂ 3).interior M) : S.inclM m = S.jW (B.jA m) := by
  have hb : m ∉ (𝓡∂ 3).boundary M := fun hb =>
    ((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hm hb rfl
  rw [inclM, dif_neg fun hp => hb (γ.isSide_rPlus.subset_boundary hp),
    dif_neg fun hp => hb (γ.isSide_rMinus.subset_boundary hp), dif_neg]
  rintro ⟨i, p, -, hp⟩
  exact hb (hp ▸ γ.collar_subset i (mem_range_self p))

/-- On `R₊` the map is the seam. -/
theorem inclM_rPlus {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus) :
    S.inclM y = S.jS (0, E.ofSide y) := dif_pos hy

/-- On `R₋` the map is the seam. -/
theorem inclM_rMinus {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rMinus) :
    S.inclM y = S.jS (0, h.symm (E'.ofSide y)) :=
  (dif_neg fun hp => γ.disjoint_rPlus_rMinus.ne_of_mem hp hy rfl).trans (dif_pos hy)

/-- On an open annulus the map is the edge of the product piece. -/
theorem inclM_annulus (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    S.inclM (γ.collar i (z, t)) = S.cap (d.band i (z, 0), arccos t) := by
  have ha : ∃ j p, p.2 ∈ Ioo (-1 : ℝ) 1 ∧ γ.collar j p = γ.collar i (z, t) := ⟨i, (z, t), ht, rfl⟩
  rw [inclM, dif_neg fun hp => (lt_irrefl t (ht.2.trans_le ((γ.mem_rPlus_iff i _).1 hp))),
    dif_neg fun hp => (lt_irrefl t (((γ.mem_rMinus_iff i _).1 hp).trans_lt ht.1)), dif_pos ha]
  obtain ⟨hj, hp⟩ := γ.eq_of_collarToBoundary_eq (i := ha.choose) (j := i)
    (Subtype.ext ha.choose_spec.choose_spec.2)
  rw [show ha.choose_spec.choose = (z, t) from hp, show ha.choose = i from hj]

/-- In the elliptic coordinates about an annulus the map is the product piece. -/
theorem inclM_arm (i : Fin γ.numAnnuli) (z : Circle) {r θ : ℝ} (hr : r ∈ Ico (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Icc 0 π) :
    S.inclM (K.arm γ elliptic i ((z, r), θ)) = S.cap (d.band i (z, r), θ) := by
  rw [BoundaryCollar.arm_apply]
  have hch : ∀ {r : ℝ}, 0 ≤ r → r < 1 / 2 → cosh r < cosh (1 / 2) := fun h0 h1 =>
    Real.cosh_lt_cosh.2 (by rw [abs_of_nonneg h0, abs_of_pos (by norm_num)]; exact h1)
  rcases eq_or_lt_of_le hθ.1 with h0 | h0
  · rw [← h0]
    simp only [elliptic, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, K.lift_zero]
    rw [S.inclM_rPlus (y := γ.collarToBoundary i (z, cosh r))
        ((γ.mem_rPlus_iff i _).2 (Real.one_le_cosh r)),
      E.ofSide_collar γ.isSide_rPlus i z (by rw [one_mul]; exact Real.one_le_cosh r)
        (by rw [one_mul]; exact hch hr.1 hr.2),
      one_mul, Real.arcosh_cosh hr.1, S.cap_zero]
  rcases eq_or_lt_of_le hθ.2 with h1 | h1
  · rw [h1]
    simp only [elliptic, Real.sin_pi, mul_zero, Real.cos_pi, mul_neg, mul_one, K.lift_zero]
    rw [S.inclM_rMinus (y := γ.collarToBoundary i (z, -cosh r))
        ((γ.mem_rMinus_iff i _).2 (neg_le_neg (Real.one_le_cosh r))),
      E'.ofSide_collar γ.isSide_rMinus i z (by rw [neg_one_mul, neg_neg]; exact Real.one_le_cosh r)
        (by rw [neg_one_mul, neg_neg]; exact hch hr.1 hr.2),
      neg_one_mul, neg_neg, Real.arcosh_cosh hr.1, S.cap_pi]
  rcases eq_or_lt_of_le hr.1 with h2 | h2
  · subst h2
    simp only [elliptic, Real.sinh_zero, zero_mul, Real.cosh_zero, one_mul, K.lift_zero]
    have hc : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
      · rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    show S.inclM (γ.collar i (z, Real.cos θ)) = _
    rw [S.inclM_annulus i z hc, Real.arccos_cos hθ.1 hθ.2]
  · have hm : K.lift ((elliptic (r, θ)).1, γ.collarToBoundary i (z, (elliptic (r, θ)).2)) ∈
        (𝓡∂ 3).interior M := K.lift_mem_interior (elliptic_fst_pos h2 ⟨h0, h1⟩)
    rw [S.inclM_interior hm, S.cap_of_mem ⟨h0, h1⟩]
    exact congrArg S.jW ((B.eq_iff _ hm (d.band i (z, r), θ)
      ⟨d.band_mem_punctured i hr.2, h0, h1⟩).2 ⟨i, (z, r), ⟨h2, hr.2⟩, rfl, rfl⟩)

/-- About a point of an annulus the map is continuous. -/
theorem continuousAt_inclM_collar (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : ContinuousAt S.inclM (γ.collar i (z, t) : M) := by
  let C : EuclideanHalfSpace 1 × (Circle × ℝ) → M := fun q =>
    K.toFun (q.1, γ.collarToBoundary i q.2)
  have hCo : IsOpenEmbedding (γ.collarToBoundary i) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (γ.contMDiff_collarToBoundary i).continuous (γ.injective_collarToBoundary i)
      (γ.isLocalDiffeomorph_collarToBoundary i).isOpenMap
  have hC : IsOpenEmbedding C := K.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hCo)
  rw [show (γ.collar i (z, t) : M) = C (halfLineMk 0, (z, t)) from
      (K.apply_zero (γ.collarToBoundary i (z, t))).symm,
    ← hC.continuousAt_iff]
  let I : EuclideanHalfSpace 1 × (Circle × ℝ) → (Circle × ℝ) × ℝ := fun q =>
    ((q.2.1, (ellipticInv (halfLineCoord q.1, q.2.2)).1),
      (ellipticInv (halfLineCoord q.1, q.2.2)).2)
  have hIc : Continuous I := by
    have he : Continuous fun q : EuclideanHalfSpace 1 × (Circle × ℝ) =>
        ellipticInv (halfLineCoord q.1, q.2.2) := continuous_ellipticInv.comp
      ((Manifold.continuous_halfLineCoord.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    exact ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp he)).prodMk
      (continuous_snd.comp he)
  have hI0 : I (halfLineMk 0, (z, t)) = ((z, 0), arccos t) := by
    have := ellipticInv_elliptic (r := 0) le_rfl
      (θ := arccos t) ⟨arccos_nonneg t, arccos_le_pi t⟩
    simp only [elliptic, Real.sinh_zero, zero_mul, Real.cosh_zero, one_mul,
      Real.cos_arccos ht.1 ht.2] at this
    simp only [I, Manifold.halfLineCoord_mk_of_nonneg le_rfl, this]
  let D : Set ((Circle × ℝ) × ℝ) := {p | p.1.2 ∈ Ico (0 : ℝ) (1 / 2) ∧ p.2 ∈ Icc 0 π}
  have hval : ∀ q, I q ∈ D → (S.inclM ∘ C) q = S.cap (d.band i (I q).1, (I q).2) := by
    intro q hq
    show S.inclM (C q) = _
    rw [← S.inclM_arm i q.2.1 hq.1 hq.2, BoundaryCollar.arm_apply, Prod.mk.eta,
      elliptic_ellipticInv (Manifold.halfLineCoord_nonneg q.1)]
    exact congrArg S.inclM (K.lift_depth (q.1, γ.collarToBoundary i q.2)).symm
  have hev : ∀ᶠ q in 𝓝 (halfLineMk 0, (z, t)), I q ∈ D := by
    have hr : ∀ᶠ q in 𝓝 (halfLineMk 0, (z, t)), (I q).1.2 < 1 / 2 :=
      ((continuous_snd.comp (continuous_fst.comp hIc)).continuousAt).eventually
        (gt_mem_nhds (by rw [comp_apply, comp_apply, hI0]; norm_num))
    filter_upwards [hr] with q hq
    have hm := ellipticInv_mem (halfLineCoord q.1, q.2.2)
    exact ⟨⟨hm.1, hq⟩, hm.2⟩
  have hcap : ContinuousAt (fun q => S.cap (d.band i (I q).1, (I q).2))
      (halfLineMk 0, (z, t)) := by
    have hg : Continuous fun q => (d.band i (I q).1, (I q).2) :=
      ((d.continuous_band i).comp (continuous_fst.comp hIc)).prodMk (continuous_snd.comp hIc)
    have hmem : ∀ᶠ q in 𝓝 (halfLineMk 0, (z, t)), (d.band i (I q).1, (I q).2) ∈
        (d.punctured : Set (Surface.standard g)) ×ˢ Icc 0 π :=
      hev.mono fun q hq => ⟨d.band_mem_punctured i hq.1.2, hq.2⟩
    exact (S.continuousOn_cap _ hmem.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hg.continuousAt, hmem⟩)
  exact hcap.congr (hev.mono fun q hq => (hval q hq).symm)

/-- At `R₊` off the annuli the map reads as the band. -/
theorem contMDiffAt_inclM_rPlus {y : (𝓡∂ 3).boundary M} (hy : y ∈ sideOpen γ γ.rPlus) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ S.inclM (y : M) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.inclM (y : M)) := by
  have hπ : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hP := γ.isSide_rPlus
  refine K.contMDiffAt_of_lift_eq (w := ((0 : ℝ), y))
    (isLocalDiffeomorphAt_sideCoord hP hy hπ) (sideCoord_fst hP hπ).2.2
    (G := fun v : ℝ × (𝓡∂ 3).boundary M => S.jS (-v.1, E.kA v.2)) ?_ ?_
  · exact (((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph 0).prodMap
      (E.isLocalDiffeomorphAt_kA y hy)).comp _ _ (S.isLocalDiffeomorphAt_jS _
        (mem_bandOpens.2 (show -(0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) by rwa [neg_zero])))
  · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show ((0 : ℝ), y).1 ∈ Ioo (-(π / 2)) (π / 2) from hπ),
      ((isOpen_sideOpen hP).preimage continuous_snd).mem_nhds
        (show ((0 : ℝ), y).2 ∈ sideOpen γ γ.rPlus from hy)] with v hv hv' hx
    obtain ⟨s, y'⟩ := v
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact absurd hx (not_le.2 ((sideCoord_fst hP hv).2.1 hs))
    · rw [(sideCoord_fst hP hv).2.2, K.lift_zero, S.inclM_rPlus hv'.1,
        E.ofSide_of_mem hP hv', neg_zero]
    · rw [show K.lift (sideCoord γ 1 (s, y')) = sideMap K γ 1 (s, y') from rfl,
        S.inclM_interior (sideMap_mem_interior K hP hv' ⟨hs, hv.2⟩),
        S.jS_neg s ⟨hs, hv.2⟩, endMap_kA B E hv']

/-- At `R₋` off the annuli the map reads as the band. -/
theorem contMDiffAt_inclM_rMinus {y : (𝓡∂ 3).boundary M} (hy : y ∈ sideOpen γ γ.rMinus) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ S.inclM (y : M) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.inclM (y : M)) := by
  have hπ : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hP := γ.isSide_rMinus
  refine K.contMDiffAt_of_lift_eq (w := ((0 : ℝ), y))
    (isLocalDiffeomorphAt_sideCoord hP hy hπ) (sideCoord_fst hP hπ).2.2
    (G := fun v : ℝ × (𝓡∂ 3).boundary M => S.jS (v.1, h.symm (E'.kA v.2))) ?_ ?_
  · exact (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap
      ((E'.isLocalDiffeomorphAt_kA y hy).comp _ _ (h.symm.isLocalDiffeomorph _))).comp _ _
        (S.isLocalDiffeomorphAt_jS _ (mem_bandOpens.2 hπ))
  · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
      (show ((0 : ℝ), y).1 ∈ Ioo (-(π / 2)) (π / 2) from hπ),
      ((isOpen_sideOpen hP).preimage continuous_snd).mem_nhds
        (show ((0 : ℝ), y).2 ∈ sideOpen γ γ.rMinus from hy)] with v hv hv' hx
    obtain ⟨s, y'⟩ := v
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact absurd hx (not_le.2 ((sideCoord_fst hP hv).2.1 hs))
    · rw [(sideCoord_fst hP hv).2.2, K.lift_zero, S.inclM_rMinus hv'.1,
        E'.ofSide_of_mem hP hv']
    · rw [show K.lift (sideCoord γ (-1) (s, y')) = sideMap K γ (-1) (s, y') from rfl,
        S.inclM_interior (sideMap_mem_interior K hP hv' ⟨hs, hv.2⟩),
        S.jS_pos s ⟨hs, hv.2⟩, h.apply_symm_apply, endMap_kA B E' hv']

/-- At an open annulus the map reads as the product piece. -/
theorem contMDiffAt_inclM_annulus (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ S.inclM (γ.collar i (z, t) : M) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.inclM (γ.collar i (z, t) : M)) := by
  have hθ : arccos t ∈ Ioo 0 π := ⟨arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩
  let w : (Circle × ℝ) × ℝ := ((z, 0), arccos t)
  refine K.contMDiffAt_of_lift_eq (IN := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (N := (Circle × ℝ) × ℝ) (w := w) (y := γ.collarToBoundary i (z, t))
    (Φ := Prod.map id (γ.collarToBoundary i) ∘ planarLift elliptic) ?_ ?_
    (G := fun v => S.jW (B.jB (d.band i v.1, v.2))) ?_ ?_
  · exact (isLocalDiffeomorphAt_planarLift contDiff_elliptic (p := w)
      (injective_fderiv_elliptic (Or.inr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'))).comp _ _
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
        (γ.isLocalDiffeomorph_collarToBoundary i _))
  · simp [w, planarLift, elliptic, Real.cos_arccos ht.1.le ht.2.le]
  · exact (((d.isLocalDiffeomorphAt_band i (p := w.1) (by norm_num [w])).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)).comp _ _
      (B.isLocalDiffeomorphAt_jB _ ⟨d.band_mem_punctured i (by norm_num [w]), hθ⟩)).comp _ _
      (S.isLocalDiffeomorph_jW _)
  · have hopen : IsOpen {v : (Circle × ℝ) × ℝ | v.1.2 < 1 / 2 ∧ v.2 ∈ Ioo 0 π} :=
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd)
    filter_upwards [hopen.mem_nhds
      (show w.1.2 < 1 / 2 ∧ w.2 ∈ Ioo 0 π from ⟨by norm_num [w], hθ⟩)] with v hv hx
    obtain ⟨⟨z', r⟩, θ⟩ := v
    have hr : 0 ≤ r := Real.sinh_nonneg_iff.1 (nonneg_of_mul_nonneg_left hx
      (Real.sin_pos_of_pos_of_lt_pi hv.2.1 hv.2.2))
    exact (S.inclM_arm i z' ⟨hr, hv.1⟩ ⟨hv.2.1.le, hv.2.2.le⟩).trans (S.cap_of_mem hv.2)

/-- Inside the map is smooth with bijective differential. -/
theorem contMDiffAt_inclM_interior {m : M} (hm : m ∈ (𝓡∂ 3).interior M) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ S.inclM m ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.inclM m) ∧ o.PreservesAt S.orientation S.inclM m := by
  have he : S.inclM =ᶠ[𝓝 m] S.jW ∘ B.jA := by
    filter_upwards [(ModelWithCorners.isOpen_interior (n := ∞) (by simp)).mem_nhds hm] with x hx
    exact S.inclM_interior hx
  have hd := (B.isLocalDiffeomorphAt_jA m hm).comp _ _ (S.isLocalDiffeomorph_jW _)
  refine ⟨hd.contMDiffAt.congr_of_eventuallyEq he, ?_, ?_⟩
  · rw [he.mfderiv_eq]
    exact hd.bijective_mfderiv (by simp)
  · exact ((S.preserves_jW _).comp (B.preservesAt_jA m hm)
      ((S.isLocalDiffeomorph_jW _).contMDiffAt.mdifferentiableAt (by simp))
      ((B.isLocalDiffeomorphAt_jA m hm).contMDiffAt.mdifferentiableAt (by simp)))
        |>.congr_of_eventuallyEq he.symm

omit S in
/-- A boundary point is in a side off the annuli or in an annulus, if there are no tori. -/
theorem mem_side_or_annulus (hT : γ.tori = ∅) (y : (𝓡∂ 3).boundary M) :
    y ∈ sideOpen γ γ.rPlus ∨ y ∈ sideOpen γ γ.rMinus ∨
      ∃ i z t, t ∈ Icc (-1 : ℝ) 1 ∧ γ.collar i (z, t) = y := by
  by_cases ha : (y : M) ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 ha
    exact Or.inr (Or.inr ⟨i, z, t, ht, he⟩)
  · rcases γ.mem_or_mem_of_mem_boundary y.2 ha (by simp [hT]) with h | h
    · exact Or.inl ⟨h, ha⟩
    · exact Or.inr (Or.inl ⟨h, ha⟩)

/-- **The map of `M` is continuous.** -/
theorem continuous_inclM (hT : γ.tori = ∅) : Continuous S.inclM := by
  refine continuous_iff_continuousAt.2 fun m => ?_
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint m with hm | hm
  · exact (S.contMDiffAt_inclM_interior hm).1.continuousAt
  rcases mem_side_or_annulus hT ⟨m, hm⟩ with hy | hy | ⟨i, z, t, ht, he⟩
  · exact (S.contMDiffAt_inclM_rPlus hy).1.continuousAt
  · exact (S.contMDiffAt_inclM_rMinus hy).1.continuousAt
  · rw [show m = γ.collar i (z, t) from he.symm]
    exact S.continuousAt_inclM_collar i z ht

/-- **Off the corners the map is smooth with bijective differential.** -/
theorem contMDiffAt_inclM (hT : γ.tori = ∅) {m : M} (hm : m ∉ γ.corners) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ S.inclM m ∧ Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.inclM m) := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint m with hi | hb
  · exact ⟨(S.contMDiffAt_inclM_interior hi).1, (S.contMDiffAt_inclM_interior hi).2.1⟩
  rcases mem_side_or_annulus hT ⟨m, hb⟩ with hy | hy | ⟨i, z, t, ht, he⟩
  · exact S.contMDiffAt_inclM_rPlus hy
  · exact S.contMDiffAt_inclM_rMinus hy
  · rw [show m = γ.collar i (z, t) from he.symm] at hm ⊢
    refine S.contMDiffAt_inclM_annulus i z ⟨ht.1.lt_of_ne fun e => hm ?_,
      ht.2.lt_of_ne fun e => hm ?_⟩
    · exact mem_iUnion.2 ⟨i, (z, t), Or.inr e.symm, rfl⟩
    · exact mem_iUnion.2 ⟨i, (z, t), Or.inl e, rfl⟩

/-- **Off the corners the map preserves orientation.** -/
theorem preservesAt_inclM (hT : γ.tori = ∅) {m : M} (hm : m ∉ γ.corners) :
    o.PreservesAt S.orientation S.inclM m := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint m with hi | hb
  · exact (S.contMDiffAt_inclM_interior hi).2.2
  obtain ⟨hs, hd⟩ := S.contMDiffAt_inclM hT hm
  refine Manifold.Orientation.preservesAt_of_mem_closure (hs.of_le (by simp)) hd ?_
  have hlim : Tendsto (fun x : ℝ => K.lift (x, ⟨m, hb⟩)) (𝓝[>] 0) (𝓝 m) := by
    have := (K.continuous_lift.comp (continuous_id.prodMk
      (continuous_const (y := (⟨m, hb⟩ : (𝓡∂ 3).boundary M))))).tendsto 0
    rw [show (K.lift ∘ fun x : ℝ => (id x, (⟨m, hb⟩ : (𝓡∂ 3).boundary M))) 0 = m from
      K.lift_zero _] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (S.contMDiffAt_inclM_interior
    (K.lift_mem_interior (v := (x, (⟨m, hb⟩ : (𝓡∂ 3).boundary M))) hx)).2.2

end Seam

end GaugeAnalysis.Closure
