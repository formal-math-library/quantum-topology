/-
Embedded planes that agree near a point are carried onto one another.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Surface.ArcPlane

/-!
# Embedded planes that agree near a point

Two embedded planes of a surface that agree near the origin are carried onto one another, on any
disc, by a homeomorphism of the surface: shrink the disc in the first plane and stretch it in the
second.  A germ of the plane that keeps the real line and its direction is, up to a reflection, the
germ of a homeomorphism of the plane that keeps the real line and rests outside a small disc, so
embedded planes can be made to agree along curves.

## Main results

* `InstantonKnot.exists_homeomorph_scale`: radial homeomorphisms of the plane.
* `InstantonKnot.exists_homeomorph_apply_eq`: planes that agree near the origin.
* `InstantonKnot.exists_homeomorph_of_lineGerm`: germs that keep the real line.
-/

open Set Metric Topology Filter
open scoped ComplexConjugate

namespace FurtherProofs.InstantonKnot

/-- A homeomorphism of the plane that moves each point along its ray, multiplies by `b / a` on the
disc of radius `a` and rests outside the disc of radius `R`. -/
theorem exists_homeomorph_scale {a b R : ℝ} (ha : 0 < a) (haR : a < R) (hb : 0 < b) (hbR : b < R) :
    ∃ S : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ ≤ a → S z = (b / a : ℝ) * z) ∧ (∀ z, R ≤ ‖z‖ → S z = z) ∧
      ∀ z, ∃ c : ℝ, 0 ≤ c ∧ S z = c * z := by
  have h0 : ∀ {a b : ℝ}, 0 < a → Jordan.radialProfile a b R 0 = 0 := fun ha => by
    rw [Jordan.radialProfile_of_le ha.le, mul_zero]
  have hS : ∀ z : ℂ, Schoenflies.radialFun 0 (Jordan.radialProfile a b R) z =
      (Jordan.radialProfile a b R ‖z‖ / ‖z‖ : ℝ) * z := fun z => by
    simp [Schoenflies.radialFun]
  refine ⟨Schoenflies.radialHomeo 0 (Jordan.radialProfile a b R) (Jordan.radialProfile b a R)
    (Jordan.continuous_radialProfile ha haR) (Jordan.continuous_radialProfile hb hbR) (h0 ha)
    (h0 hb) (fun s hs => Jordan.radialProfile_nonneg ha haR hb hbR hs)
    (fun s hs => Jordan.radialProfile_nonneg hb hbR ha haR hs)
    (fun s _ => Jordan.radialProfile_radialProfile ha haR hb hbR s)
    (fun s _ => Jordan.radialProfile_radialProfile hb hbR ha haR s), fun z hz => ?_, fun z hz => ?_,
    fun z => ⟨_, div_nonneg (Jordan.radialProfile_nonneg ha haR hb hbR (norm_nonneg z))
      (norm_nonneg z), hS z⟩⟩
  · rw [Schoenflies.radialHomeo_apply, hS, Jordan.radialProfile_of_le hz]
    rcases eq_or_ne z 0 with rfl | h
    · simp
    · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]
  · refine Schoenflies.radialFun_eq_self ?_
    rw [sub_zero]
    exact Jordan.radialProfile_of_ge haR hz

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Two embedded planes that agree near the origin are carried onto one another on any disc. -/
theorem exists_homeomorph_apply_eq {f g : ℂ → X} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : ∀ᶠ z in 𝓝 0, f z = g z) (R : ℝ) : ∃ H : X ≃ₜ X, ∀ z, ‖z‖ ≤ R → H (f z) = g z := by
  obtain ⟨ε, hε, hfg⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  set a := max R 1
  have ha : 0 < a := one_pos.trans_le (le_max_right _ _)
  obtain ⟨S, hS, hS', -⟩ := exists_homeomorph_scale ha (lt_add_of_pos_right a hε) hε
    (lt_add_of_pos_left ε ha)
  have hc : ∀ z ∉ closedBall (0 : ℂ) (a + ε), S z = z := fun z hz =>
    hS' z (not_le.1 (mt mem_closedBall_zero_iff.2 hz)).le
  obtain ⟨F, hF, -⟩ := Surface.exists_homeomorph_extend_plane hf S (isCompact_closedBall _ _) hc
  obtain ⟨G, hG, -⟩ := Surface.exists_homeomorph_extend_plane hg S (isCompact_closedBall _ _) hc
  refine ⟨F.trans G.symm, fun z hz => ?_⟩
  have hza : ‖z‖ ≤ a := hz.trans (le_max_left _ _)
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq, hF, hG]
  refine hfg (mem_closedBall_zero_iff.2 ?_)
  rw [hS z hza, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_left hza hε.le

/-- **Germs that keep the real line.**  A germ of the plane that keeps the real line and its
direction is, up to a reflection, the germ of a homeomorphism of the plane that keeps the real line
and rests outside a given disc. -/
theorem exists_homeomorph_of_lineGerm {G : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 0)
    (hG : ContinuousOn G U) (hi : InjOn G U) (h0 : G 0 = 0)
    (hline : ∀ z ∈ U, (G z).im = 0 ↔ z.im = 0)
    (hdir : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ U → 0 < (G x).re) {R : ℝ} (hR : 0 < R) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (κ : ℂ ≃ₜ ℂ), (κ = .refl ℂ ∨ κ = Complex.conjCLE.toHomeomorph) ∧
      (∀ᶠ z in 𝓝 0, Φ z = G (κ z)) ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      ∀ z, (Φ z).im = 0 ↔ z.im = 0 := by
  have hGt : Tendsto G (𝓝 0) (𝓝 0) := by simpa [h0] using (hG.continuousAt hU).tendsto
  obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_mem_set.2 hU).and (hGt.eventually (ball_mem_nhds 0 hR)))
  set r := min s (R / 2)
  have hr : 0 < r := lt_min hs (half_pos hR)
  have hrU : closedBall 0 r ⊆ U := fun z hz =>
    (hsU (closedBall_subset_closedBall (min_le_left _ _) hz)).1
  have hmem : ∀ x : ℝ, |x| = r → (x : ℂ) ∈ closedBall (0 : ℂ) r := fun x hx => by simp [hx]
  have side : ∀ S : Set ℂ, Convex ℝ S → (∀ z ∈ S, z ∈ closedBall (0 : ℂ) r ∧ z.im ≠ 0) →
      (∀ z ∈ S, 0 < (G z).im) ∨ ∀ z ∈ S, (G z).im < 0 := by
    intro S hS hsub
    by_contra! hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨c, hc, hc'⟩ := hS.isPreconnected.intermediate_value ha hb
      (Complex.continuous_im.comp_continuousOn (hG.mono fun z hz => hrU (hsub z hz).1)) ⟨ha', hb'⟩
    exact (hsub c hc).2 ((hline c (hrU (hsub c hc).1)).1 hc')
  have hP := side (closedBall 0 r ∩ {z | 0 < z.im}) ((convex_closedBall _ _).inter
    (convex_halfSpace_im_gt 0)) fun z hz => ⟨hz.1, (ne_of_lt hz.2).symm⟩
  have hM := side (closedBall 0 r ∩ {z | z.im < 0}) ((convex_closedBall _ _).inter
    (convex_halfSpace_im_lt 0)) fun z hz => ⟨hz.1, ne_of_lt hz.2⟩
  -- the image is a neighbourhood of the origin, so both signs occur
  obtain ⟨η, hη, hηG⟩ := Metric.isOpen_iff.1 (Complex.isOpen_image_of_continuousOn_of_injOn
    isOpen_ball (hG.mono (ball_subset_closedBall.trans hrU))
    (hi.mono (ball_subset_closedBall.trans hrU))) 0 ⟨0, mem_ball_self hr, h0⟩
  have both : ∀ t : ℝ, |t| = η / 2 → ∃ z ∈ closedBall (0 : ℂ) r, z.im ≠ 0 ∧ (G z).im = t := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := hηG (show (t : ℂ) * Complex.I ∈ ball 0 η by simp [ht, hη])
    have hzt' : (G z).im = t := by simp [hzt]
    refine ⟨z, ball_subset_closedBall hz, fun h => ?_, hzt'⟩
    rw [(hline z (hrU (ball_subset_closedBall hz))).2 h] at hzt'
    rw [← hzt', abs_zero] at ht
    linarith
  obtain ⟨p, hp, hp0, hp'⟩ := both (η / 2) (abs_of_pos (half_pos hη))
  obtain ⟨q, hq, hq0, hq'⟩ := both (-(η / 2)) (by rw [abs_neg, abs_of_pos (half_pos hη)])
  obtain ⟨κ, hκ, hκr, hκn, hκi, hu, hd⟩ : ∃ κ : ℂ ≃ₜ ℂ,
      (κ = .refl ℂ ∨ κ = Complex.conjCLE.toHomeomorph) ∧ (∀ x : ℝ, κ x = x) ∧ (∀ z, ‖κ z‖ = ‖z‖) ∧
        (∀ z, (κ z).im = 0 ↔ z.im = 0) ∧
        (∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (G (κ z)).im) ∧
          ∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (G (κ z)).im < 0 := by
    rcases hP with hP | hP <;> rcases hM with hM | hM
    · rcases lt_or_gt_of_ne hq0 with h | h
      · linarith [hM q ⟨hq, h⟩]
      · linarith [hP q ⟨hq, h⟩]
    · exact ⟨_, .inl rfl, fun _ => rfl, fun _ => rfl, fun _ => .rfl, fun z hz h => hP z ⟨hz, h⟩,
        fun z hz h => hM z ⟨hz, h⟩⟩
    · exact ⟨_, .inr rfl, fun x => Complex.conj_ofReal x, fun z => Complex.norm_conj z,
        fun z => neg_eq_zero, fun z hz h => hM _ ⟨by simpa using hz, by simpa using h⟩,
        fun z hz h => hP _ ⟨by simpa using hz, by simpa using h⟩⟩
    · rcases lt_or_gt_of_ne hp0 with h | h
      · linarith [hM p ⟨hp, h⟩]
      · linarith [hP p ⟨hp, h⟩]
  have hκb : MapsTo κ (closedBall 0 r) (closedBall 0 r) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [hκn]
  have hlt : (G ((-r : ℝ) : ℂ)).re < (G (r : ℝ)).re := by
    have h1 := hdir r hr (hrU (hmem r (abs_of_pos hr)))
    by_contra! h2
    have h3 : ∀ x ∈ Icc (-r) 0, (x : ℂ) ∈ closedBall (0 : ℂ) r := fun x hx => by
      simpa [abs_le] using ⟨hx.1, hx.2.trans hr.le⟩
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' (f := fun x : ℝ => (G x).re)
      (neg_nonpos.2 hr.le) (Complex.continuous_re.comp_continuousOn (hG.comp
        Complex.continuous_ofReal.continuousOn fun x hx => hrU (h3 x hx)))
      ⟨by simpa [h0] using h1.le, h2⟩
    have h4 : (x : ℂ) = r := hi (hrU (h3 x hx)) (hrU (hmem r (abs_of_pos hr)))
      (Complex.ext hxr (by rw [(hline _ (hrU (h3 x hx))).2 (Complex.ofReal_im x),
        (hline _ (hrU (hmem r (abs_of_pos hr)))).2 (Complex.ofReal_im r)]))
    linarith [hx.2, Complex.ofReal_inj.1 h4]
  obtain ⟨Φ, hΦ, hΦR, hΦi⟩ := Jordan.exists_homeomorph_extend_lineGerm (G := G ∘ κ) hr
    (show r < R from (min_le_right _ _).trans_lt (half_lt_self hR))
    (hG.comp κ.continuous.continuousOn fun z hz => hrU (hκb hz))
    (fun z hz w hw h => κ.injective (hi (hrU (hκb hz)) (hrU (hκb hw)) h)) hu hd
    (fun z hz h => (hline _ (hrU (hκb hz))).2 ((hκi z).2 h))
    (fun z hz => (hsU (closedBall_subset_closedBall (min_le_left _ _) (hκb hz))).2)
    (by simpa only [Function.comp_apply, hκr] using hlt)
  exact ⟨Φ, κ, hκ, eventually_of_mem (closedBall_mem_nhds 0 hr) fun z hz => hΦ hz, hΦR, hΦi⟩

omit [T2Space X] in
/-- Two embedded planes in which a curve is the real line are made to agree near a point of the
curve, up to a reflection. -/
theorem exists_homeomorph_match {f E : ℂ → X} (hf : IsOpenEmbedding f) (hE : IsOpenEmbedding E)
    {ψ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hψ : ContinuousOn ψ (Icc (-ε) ε))
    (hm : StrictMonoOn ψ (Icc (-ε) ε)) (h0 : ψ 0 = 0) (h : ∀ x ∈ Icc (-ε) ε, f (ψ x) = E x)
    {R : ℝ} (hR : 0 < R) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (κ : ℂ ≃ₜ ℂ), (κ = .refl ℂ ∨ κ = Complex.conjCLE.toHomeomorph) ∧
      (∀ᶠ z in 𝓝 0, f (Φ z) = E (κ z)) ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      ∀ z, (Φ z).im = 0 ↔ z.im = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.2 hε.le, hε.le⟩
  have hE0 : E 0 = f 0 := by
    have := h 0 hmem
    rw [h0] at this
    exact_mod_cast this.symm
  let P := hf.toOpenPartialHomeomorph f
  have hP : ∀ x ∈ range f, f (P.symm x) = x := fun x hx => P.right_inv (by simpa [P] using hx)
  have hP' : ∀ z, P.symm (f z) = z := fun z => P.left_inv (by simp [P])
  set G : ℂ → ℂ := fun z => P.symm (E z) with hGdef
  have hG0 : G 0 = 0 := by rw [hGdef]; simp only; rw [hE0, hP']
  have hGc : ContinuousOn G (E ⁻¹' range f) :=
    P.continuousOn_symm.comp hE.continuous.continuousOn fun z hz => by simpa [P] using hz
  have hN : E ⁻¹' range f ∈ 𝓝 (0 : ℂ) :=
    (hf.isOpen_range.preimage hE.continuous).mem_nhds ⟨0, hE0.symm⟩
  have h1 : ψ (-ε) < 0 := h0 ▸ hm ⟨le_rfl, by linarith⟩ hmem (by linarith)
  have h2 : 0 < ψ ε := h0 ▸ hm hmem ⟨by linarith, le_rfl⟩ hε
  have hGt : Tendsto G (𝓝 0) (𝓝 0) := by simpa [hG0] using (hGc.continuousAt hN).tendsto
  obtain ⟨U, hU⟩ : ∃ U, U = E ⁻¹' range f ∩ G ⁻¹' ball 0 (min (-ψ (-ε)) (ψ ε)) ∩ ball 0 ε :=
    ⟨_, rfl⟩
  have hUf : ∀ z ∈ U, f (G z) = E z := fun z hz => hP _ (hU ▸ hz).1.1
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ U → x ∈ Icc (-ε) ε ∧ G x = ψ x := by
    intro x hx
    have hx' : x ∈ Icc (-ε) ε := by
      have := mem_ball_zero_iff.1 (hU ▸ hx).2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at this
      exact ⟨this.1.le, this.2.le⟩
    exact ⟨hx', hf.injective ((hUf _ hx).trans (h x hx').symm)⟩
  have hline : ∀ z ∈ U, (G z).im = 0 ↔ z.im = 0 := by
    refine fun z hz => ⟨fun hi => ?_, fun hi => ?_⟩
    · have hy : ((G z).re : ℂ) = G z := Complex.ext rfl hi.symm
      have hlt := mem_ball_zero_iff.1 (hU ▸ hz).1.2
      rw [← hy, Complex.norm_real, Real.norm_eq_abs, lt_min_iff, abs_lt, abs_lt] at hlt
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by linarith) hψ
        (show (G z).re ∈ Icc (ψ (-ε)) (ψ ε) from ⟨by linarith [hlt.1.1], hlt.2.2.le⟩)
      have : E z = E x := by rw [← hUf z hz, ← h x hx, hxy, hy]
      rw [hE.injective this, Complex.ofReal_im]
    · have hy : (z.re : ℂ) = z := Complex.ext rfl hi.symm
      rw [← hy, (hreal _ (by rwa [hy])).2, Complex.ofReal_im]
  obtain ⟨Φ, κ, hκ, hΦ, hΦR, hΦi⟩ := exists_homeomorph_of_lineGerm (G := G) (U := U)
    (hU ▸ inter_mem (inter_mem hN (hGt (ball_mem_nhds 0 (lt_min (neg_pos.2 h1) h2))))
      (ball_mem_nhds 0 hε))
    (hGc.mono fun z hz => (hU ▸ hz).1.1)
    (fun z hz w hw hzw => hE.injective (by rw [← hUf z hz, ← hUf w hw, hzw])) hG0 hline
    (fun x hx hxU => by
      rw [(hreal x hxU).2, Complex.ofReal_re]
      exact h0 ▸ hm hmem (hreal x hxU).1 hx) hR
  have hκ0 : Tendsto κ (𝓝 0) (𝓝 0) := by
    have := κ.continuous.tendsto 0
    rwa [show κ 0 = 0 by rcases hκ with rfl | rfl <;> simp] at this
  refine ⟨Φ, κ, hκ, ?_, hΦR, hΦi⟩
  filter_upwards [hΦ, hκ0 hN] with z hz hz'
  rw [hz]
  exact hP _ hz'

end FurtherProofs.InstantonKnot
