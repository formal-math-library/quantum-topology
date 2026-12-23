/-
Limits of curves for the members of a family of targets.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Boxes
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EllipticBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescale
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothSubsequence

/-!
# Limits of curves

Curves for the members of a family of targets, with locally bounded gradients and one bounded value,
have a subsequence that converges with all derivatives, and its limit is a curve for a member of the
family.  The same holds in affine coordinates that change with the curve.

## Main results

* `KnotContact.Compactness.TendstoSmoothlyOn.isCurve`: limits of curves are curves.
* `KnotContact.Compactness.IsFamily.exists_subseq_isCurve`: curves with bounded gradients have
  limits.
* `KnotContact.Compactness.IsFamily.exists_subseq_isBoundedCurve`: limits in affine coordinates.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {S : Set ℂ}

/-- **Elliptic bounds on balls of a given radius.** -/
theorem IsFamily.exists_norm_iteratedFDerivWithin_le_of_ball (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hS : S = univ ∨ S = upperHalf) {K : Set Phase} (hK : IsCompact K)
    (hK' : K ⊆ punctured) (G : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ C : ℝ, ∀ T ∈ 𝒯, ∀ u : ℂ → Phase, ∀ z ∈ S, IsCurve T.acs L S (ball z ρ) u →
      (∀ y ∈ ball z ρ ∩ S, u y ∈ K ∧ gradientSize S u y ≤ G) →
        ‖iteratedFDerivWithin ℝ k u S z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDerivWithin_le hL hS hK hK' (ρ * G) k
  obtain ⟨-, -, hu⟩ := isClosed_convex_uniqueDiffOn hS
  set g := dilation ρ hρ.ne' with hg
  have hgS : g ⁻¹' S = S := by
    rw [show (g : ℂ → ℂ) = fun z => (ρ : ℂ) * z from funext (dilation_apply _)]
    exact preimage_dilation hS hρ
  have hgS' : g.symm ⁻¹' S = S := by
    conv_lhs => rw [← hgS, ← preimage_comp, g.self_comp_symm, preimage_id]
  refine ⟨C * ‖(g.symm : ℂ →L[ℝ] ℂ)‖ ^ k, fun T hT u z hz hcu hb => ?_⟩
  set z' := g.symm z with hz'
  have hgz : g z' = z := g.apply_symm_apply z
  have hball : MapsTo g (ball z' 1) (ball z ρ) := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [← hgz, ← map_sub, dilation_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hy
  have hm : MapsTo g (ball z' 1 ∩ S) (ball z ρ ∩ S) := fun y hy => ⟨hball hy.1, by
    rw [← hgS] at hy
    exact hy.2⟩
  have hd : DifferentiableOn ℂ g (ball z' 1) := by
    rw [show (g : ℂ → ℂ) = fun z => (ρ : ℂ) * z from funext (dilation_apply _)]
    fun_prop
  have hv : IsCurve T.acs L S (ball z' 1) (u ∘ g) := hcu.comp (h.apply_apply T hT) hu
    isOpen_ball hd hm fun y hy => ⟨hball hy.1, by
      have h1 : g ⁻¹' frontier S = frontier S := by
        conv_rhs => rw [← hgS]
        exact g.toHomeomorph.preimage_frontier S
      rw [← mem_preimage, h1]
      exact hy.2⟩
  have hz'S : z' ∈ S := by
    rw [← hgS, mem_preimage, hgz]
    exact hz
  have h1 := hC T hT (u ∘ g) z' hz'S hv fun y hy => ⟨(hb _ (hm hy)).1, by
    have h2 : deriv g y = ρ := by
      rw [show (g : ℂ → ℂ) = fun z => (ρ : ℂ) * z from funext (dilation_apply _)]
      simp
    rw [gradientSize_comp hcu.contDiffOn isOpen_ball hu isOpen_ball hd hm hy, h2,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_le_mul_of_nonneg_left (hb _ (hm hy)).2 hρ.le⟩
  have h2 := g.symm.iteratedFDerivWithin_comp_right (u ∘ g) hu (x := z) hz'S k
  rw [hgS', Function.comp_assoc, g.self_comp_symm, Function.comp_id] at h2
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Curves with locally bounded gradients and one bounded value are locally bounded.** -/
theorem exists_eventually_mem_box (hS : S = univ ∨ S = upperHalf) {D : Set ℂ}
    (hc : IsPreconnected (D ∩ S)) {J : ℕ → Phase → Phase →L[ℝ] Phase} {u : ℕ → ℂ → Phase}
    (hu : ∀ z ∈ D ∩ S, ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop, IsCurve (J n) L S (ball z r) (u n) ∧
      ∀ y ∈ ball z r ∩ S, gradientSize S (u n) y ≤ G)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D ∩ S) {b₀ : ℝ} (h₀ : ∀ᶠ n in atTop, u n z₀ ∈ box b₀) :
    ∀ z ∈ D ∩ S, ∃ r > 0, ∃ G b : ℝ, ∀ᶠ n in atTop, IsCurve (J n) L S (ball z r) (u n) ∧
      ∀ y ∈ ball z r ∩ S, u n y ∈ box b ∧ gradientSize S (u n) y ≤ G := by
  obtain ⟨-, hconv, -⟩ := isClosed_convex_uniqueDiffOn hS
  have key : ∀ z ∈ D ∩ S, ∃ r > 0, ∃ G : ℝ, (∀ᶠ n in atTop, IsCurve (J n) L S (ball z r) (u n) ∧
      ∀ y ∈ ball z r ∩ S, gradientSize S (u n) y ≤ G) ∧ ∀ y ∈ ball z r ∩ S, ∀ b : ℝ,
        (∀ᶠ n in atTop, u n y ∈ box b) →
          ∀ᶠ n in atTop, ∀ y' ∈ ball z r ∩ S, u n y' ∈ box (b + |G| * (2 * r)) := fun z hz => by
    obtain ⟨r, hr, G, h⟩ := hu z hz
    refine ⟨r, hr, G, h, fun y hy b hb => ?_⟩
    filter_upwards [h, hb] with n hn hyb y' hy'
    refine box_mono (add_le_add_right ?_ b) (mem_box_of_gradientSize_le hn.1.contDiffOn isOpen_ball
      hn.1.mapsTo ((convex_ball z r).inter hconv) Subset.rfl hn.2 hy hy' hyb)
    refine mul_le_mul (le_abs_self G) ?_ (norm_nonneg _) (abs_nonneg G)
    rw [← dist_eq_norm, two_mul]
    exact ((dist_triangle_right _ _ z).trans_lt (add_lt_add hy'.1 hy.1)).le
  have hall : ∀ z ∈ D ∩ S, ∃ b : ℝ, ∀ᶠ n in atTop, u n z ∈ box b := fun z hz => by
    refine (hc.induction₂ (fun x y => (∃ b : ℝ, ∀ᶠ n in atTop, u n x ∈ box b) ↔
      ∃ b : ℝ, ∀ᶠ n in atTop, u n y ∈ box b) (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
        (fun _ _ _ _ h => h.symm) hz₀ hz).1 ⟨b₀, h₀⟩
    obtain ⟨r, hr, G, -, h⟩ := key x hx
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds x hr)] with y hy
    have hxr : x ∈ ball x r ∩ S := ⟨mem_ball_self hr, hx.2⟩
    have hyr : y ∈ ball x r ∩ S := ⟨hy.2, hy.1.2⟩
    exact ⟨fun ⟨b, hb⟩ => ⟨_, (h x hxr b hb).mono fun n hn => hn y hyr⟩,
      fun ⟨b, hb⟩ => ⟨_, (h y hyr b hb).mono fun n hn => hn x hxr⟩⟩
  intro z hz
  obtain ⟨r, hr, G, hG, h⟩ := key z hz
  obtain ⟨b, hb⟩ := hall z hz
  refine ⟨r, hr, G, b + |G| * (2 * r), ?_⟩
  filter_upwards [hG, h z ⟨mem_ball_self hr, hz.2⟩ b hb] with n hn hn'
  exact ⟨hn.1, fun y hy => ⟨hn' y hy, hn.2 y hy⟩⟩

/-- **A limit of curves is a curve**, if its covectors are not zero. -/
theorem TendstoSmoothlyOn.isCurve {D : Set ℂ} {u : ℕ → ℂ → Phase} {w : ℂ → Phase}
    (h : TendstoSmoothlyOn S D u w) (hw : ContDiffOn ℝ ∞ w (D ∩ S))
    (hw' : MapsTo w (D ∩ S) punctured) (hD : IsOpen D) (hS : S = univ ∨ S = upperHalf)
    (hL : IsLagrangianCone L) {T : ℕ → Target} {T' : Target} (hT : TendstoTarget T T')
    (hT' : ContDiffOn ℝ ∞ T'.acs punctured)
    (hu : ∀ z ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, IsCurve (T n).acs L S (ball z r) (u n)) :
    IsCurve T'.acs L S D w := by
  obtain ⟨hcl, -, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  refine ⟨hD, hw, hw', fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hu z hz
    obtain ⟨h1, h2⟩ := h.tendsto_prod hw hD hSu hz
    have h3 := h1.comp (tendsto_const_prod hz)
    have h4 := h2.comp (tendsto_const_prod hz)
    have h5 := (hT.tendsto_acs hT' (hw' hz)).comp (tendsto_id.prodMk h3)
    have hc : Continuous fun p : (Phase →L[ℝ] Phase) × (ℂ →L[ℝ] Phase) =>
      p.2 1 + p.1 (p.2 Complex.I) := by fun_prop
    refine tendsto_nhds_unique ((hc.tendsto _).comp (h5.prodMk_nhds h4))
      (tendsto_const_nhds.congr' (hr'.mono fun n hn => ?_))
    exact (hn.holomorphic z ⟨mem_ball_self hr, hz.2⟩).symm
  · have hzS : z ∈ S := hcl.frontier_subset hz.2
    obtain ⟨r, hr, hr'⟩ := hu z ⟨hz.1, hzS⟩
    have h1 := h.tendstoLocallyUniformlyOn.tendsto_at ⟨hz.1, hzS⟩
    exact hL.mem_of_mem_closure _ (mem_closure_of_tendsto h1 (hr'.mono fun n hn =>
      hn.boundary ⟨mem_ball_self hr, hz.2⟩)) (hw' ⟨hz.1, hzS⟩)

/-- **Limits of curves.**  Curves for the members of a family, with locally bounded gradients and
one bounded value, have a subsequence that converges with all derivatives to a curve for a member
of the family. -/
theorem IsFamily.exists_subseq_isCurve (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected (D ∩ S))
    {T : ℕ → Target} (hT : ∀ n, T n ∈ 𝒯) {u : ℕ → ℂ → Phase}
    (hu : ∀ z ∈ D ∩ S, ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop, IsCurve (T n).acs L S (ball z r) (u n) ∧
      ∀ y ∈ ball z r ∩ S, gradientSize S (u n) y ≤ G)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D ∩ S) {K : Set Phase} (hK : IsCompact K) (hK' : K ⊆ punctured)
    (h₀ : ∀ᶠ n in atTop, u n z₀ ∈ K) :
    ∃ T' ∈ 𝒯, ∃ (w : ℂ → Phase) (φ : ℕ → ℕ), StrictMono φ ∧ IsCurve T'.acs L S D w ∧
      TendstoTarget (fun n => T (φ n)) T' ∧ TendstoSmoothlyOn S D (fun n => u (φ n)) w := by
  obtain ⟨-, hconv, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  obtain ⟨b₀, hb₀⟩ := exists_subset_box hK hK'
  have hbox := exists_eventually_mem_box hS hc hu hz₀ (h₀.mono fun n hn => hb₀ hn)
  obtain ⟨T', hT', φ₁, hφ₁, hTT⟩ := h.exists_limit T hT
  obtain ⟨φ₂, w, hφ₂, hw, hlim⟩ := exists_subseq_tendstoSmoothlyOn hconv hSu (D := D)
    (f := fun n => u (φ₁ n)) fun z hz => by
      obtain ⟨r, hr, G, b, hev⟩ := hbox z hz
      have hev' := hφ₁.tendsto_atTop.eventually hev
      refine ⟨r / 2, half_pos hr, hev'.mono fun n hn => hn.1.contDiffOn.mono
        (inter_subset_inter_left S (ball_subset_ball (half_le_self hr.le))), fun k => ?_⟩
      obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDerivWithin_le_of_ball hL hS (isCompact_box b)
        (box_subset_punctured b) G (half_pos hr) k
      refine ⟨C, hev'.mono fun n hn y hy => ?_⟩
      have hsub : ball y (r / 2) ⊆ ball z r :=
        ball_subset_ball' (by linarith [mem_ball.1 hy.1])
      exact hC _ (hT _) _ y hy.2 (hn.1.mono isOpen_ball hsub) fun x hx => hn.2 x ⟨hsub hx.1, hx.2⟩
  have hφ : StrictMono fun n => φ₁ (φ₂ n) := hφ₁.comp hφ₂
  have hTT' : TendstoTarget (fun n => T (φ₁ (φ₂ n))) T' :=
    ⟨hTT.1.comp hφ₂.tendsto_atTop, hTT.2.comp hφ₂.tendsto_atTop⟩
  refine ⟨T', hT', w, fun n => φ₁ (φ₂ n), hφ, hlim.isCurve hw (fun z hz => ?_) hD hS hL hTT'
    (h.contDiffOn_acs T' hT') fun z hz => ?_, hTT', hlim⟩
  · obtain ⟨r, hr, G, b, hev⟩ := hbox z hz
    exact box_subset_punctured b ((isCompact_box b).isClosed.mem_of_tendsto
      (hlim.tendstoLocallyUniformlyOn.tendsto_at hz) ((hφ.tendsto_atTop.eventually hev).mono
        fun n hn => (hn.2 z ⟨mem_ball_self hr, hz.2⟩).1))
  · obtain ⟨r, hr, G, hev⟩ := hu z hz
    exact ⟨r, hr, (hφ.tendsto_atTop.eventually hev).mono fun n hn => hn.1⟩

/-- **Limits in other coordinates.**  Bounded curves whose gradients, in affine coordinates that
change with the curve, are locally bounded on a part `D₀` of a closed domain `S'`, and whose
covectors are bounded at one point after a translation, have a subsequence that converges there. -/
theorem IsFamily.exists_subseq_isBoundedCurve (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    {S' : Set ℂ} (hS' : S' = univ ∨ S' = upperHalf) {D₀ : Set ℂ}
    (hD₀ : IsOpen D₀) (hc : IsPreconnected (D₀ ∩ S')) {T : ℕ → Target} (hT : ∀ n, T n ∈ 𝒯) {R : ℝ}
    {D : ℕ → Set ℂ} {u : ℕ → ℂ → Phase} (hu : ∀ᶠ n in atTop, IsBoundedCurve (T n) L R S (D n) (u n))
    {b : ℕ → ℂ} {ρ s : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hs : ∀ n, 0 < s n)
    (hG : ∀ ζ ∈ D₀ ∩ S', ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop, ∀ y ∈ ball ζ r, b n + ρ n * y ∈ D n ∧
      (b n + ρ n * y ∈ S ↔ y ∈ S') ∧ (y ∈ S' → ρ n * gradientSize S (u n) (b n + ρ n * y) ≤ G))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ D₀ ∩ S') {a : ℝ}
    (h₀ : ∀ᶠ n in atTop, scaleFibre (s n) (u n (b n + ρ n * ζ₀)) ∈ box a) :
    ∃ T' ∈ 𝒯, ∃ (w : ℂ → Phase) (φ : ℕ → ℕ), StrictMono φ ∧ IsBoundedCurve T' L R S' D₀ w ∧
      TendstoTarget (fun n => (T (φ n)).scale (s (φ n))⁻¹) T' ∧ TendstoSmoothlyOn S' D₀
        (fun n ζ => scaleFibre (s (φ n)) (u (φ n) (b (φ n) + ρ (φ n) * ζ))) w := by
  obtain ⟨-, -, hSu'⟩ := isClosed_convex_uniqueDiffOn hS'
  have key : ∀ ζ ∈ D₀ ∩ S', ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop,
      IsBoundedCurve ((T n).scale (s n)⁻¹) L R S' (ball ζ r)
        (fun ζ => scaleFibre (s n) (u n (b n + ρ n * ζ))) ∧ ∀ y ∈ ball ζ r ∩ S',
          gradientSize S' (fun ζ => scaleFibre (s n) (u n (b n + ρ n * ζ))) y ≤ G := fun ζ hζ => by
    obtain ⟨r, hr, G, hev⟩ := hG ζ hζ
    refine ⟨r, hr, G, (hev.and hu).mono fun n ⟨hn, hun⟩ => ?_⟩
    obtain ⟨h1, h2⟩ := hun.rescale hL (h.apply_apply _ (hT n)) hSu' (hρ n) (hs n) isOpen_ball
      fun y hy => ⟨(hn y hy).1, (hn y hy).2.1⟩
    exact ⟨h1, fun y hy => (h2 y hy).trans_le ((hn y hy.1).2.2 hy.2)⟩
  obtain ⟨T', hT', w, φ, hφ, hw, hTT', hlim⟩ := h.exists_subseq_isCurve hL hS' hD₀ hc
    (T := fun n => (T n).scale (s n)⁻¹)
    (u := fun n ζ => scaleFibre (s n) (u n (b n + ρ n * ζ)))
    (fun n => h.scale_mem _ (hT n) _ (inv_pos.2 (hs n)))
    (fun ζ hζ => by
      obtain ⟨r, hr, G, hev⟩ := key ζ hζ
      exact ⟨r, hr, G, hev.mono fun n hn => ⟨hn.1.toIsCurve, hn.2⟩⟩)
    hζ₀ (isCompact_box a) (box_subset_punctured a) h₀
  refine ⟨T', hT', w, φ, hφ, ⟨hw, fun ζ hζ => ?_⟩, hTT', hlim⟩
  obtain ⟨r, hr, G, hev⟩ := key ζ hζ
  exact le_of_tendsto ((continuous_fst.norm.tendsto (w ζ)).comp
    (hlim.tendstoLocallyUniformlyOn.tendsto_at hζ)) ((hφ.tendsto_atTop.eventually hev).mono
      fun n hn => hn.1.norm_le ζ ⟨mem_ball_self hr, hζ.2⟩)

end KnotContact.Compactness
