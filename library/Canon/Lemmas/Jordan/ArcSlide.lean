/-
An arc of the plane is slid onto a short vertical segment near one of its points.
-/
import Canon.Lemmas.Analysis.PointSlide
import Canon.Lemmas.Jordan.ArcIsotopy
import Canon.Lemmas.Topology.DiscHomogeneous

/-!
# Sliding an arc onto a short segment

An arc in an open set of the plane lies in an open disc of that set, by straightening it.  In
this disc its two end points slide by translations to the end points of a short vertical segment,
smoothly, and then the moved arc goes onto the segment by an isotopy which fixes the end points.

## Main statements

* `Jordan.exists_slide_arc`: the two isotopies.
-/

open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace Jordan

/-- An arc in an open set of the plane lies in the preimage of the open unit disc under a
homeomorphism of the plane which maps the outside of the open set outside the closed disc. -/
theorem exists_homeomorph_mapsTo_ball {Ω : Set ℂ} (hΩ : IsOpen Ω) {α : Set ℂ} {a b : ℂ}
    (hα : IsArc α a b) (hαΩ : α ⊆ Ω) :
    ∃ g : ℂ ≃ₜ ℂ, g '' α ⊆ ball 0 1 ∧ g.symm '' closedBall 0 1 ⊆ Ω := by
  obtain ⟨R, hR0, hR⟩ := hα.isCompact.isBounded.subset_ball_lt 0 0
  set L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((R : ℂ)⁻¹) (by simp [hR0.ne'])
  have hLα : L '' α ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_ball_zero_iff.1 (hR hz)
    simp [L, abs_of_pos hR0, inv_mul_lt_one₀ hR0, hz']
  obtain ⟨g, s, t, -, hst, -, -, -, -, hg⟩ :=
    (hα.image L.continuous.continuousOn L.injective.injOn).exists_homeomorph_eq_segment hLα
  set G := L.trans g
  have hGα : G '' α = (fun u : ℝ => (u : ℂ)) '' Icc s t := by
    rw [← hg, image_image]
    rfl
  obtain ⟨δ, hδ, hsub⟩ := (hα.isCompact.image G.continuous).exists_cthickening_subset_open
    (G.isOpenMap _ hΩ) (image_mono hαΩ)
  set m := (s + t) / 2
  set w := (t - s) / 2 + δ / 2
  set η := δ / 2
  have hw : 0 < w := by simp only [w]; linarith
  have hη : 0 < η := by simp only [η]; linarith
  let Q : ℂ ≃ₜ ℂ :=
    { toFun := fun z => ⟨(z.re - m) / w, z.im / η⟩
      invFun := fun z => ⟨z.re * w + m, z.im * η⟩
      left_inv := fun z => by
        apply Complex.ext <;> (field_simp; try ring)
      right_inv := fun z => by
        apply Complex.ext <;> (field_simp; try ring)
      continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
          (((Complex.continuous_re.sub continuous_const).div_const _).prodMk
            (Complex.continuous_im.div_const _))
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
          (((Complex.continuous_re.mul continuous_const).add continuous_const).prodMk
            (Complex.continuous_im.mul continuous_const)) }
  refine ⟨G.trans Q, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, he⟩ : G z ∈ (fun u : ℝ => (u : ℂ)) '' Icc s t := hGα ▸ mem_image_of_mem G hz
    rw [mem_ball_zero_iff]
    show ‖Q (G z)‖ < 1
    rw [← he, show Q (u : ℂ) = (((u - m) / w : ℝ) : ℂ) from Complex.ext rfl (zero_div η),
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hw, div_lt_one hw, abs_lt]
    simp only [m, w]
    constructor <;> linarith [hu.1, hu.2]
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    show G.symm (Q.symm z) ∈ Ω
    have hre := (Complex.abs_re_le_norm z).trans hz
    have him := (Complex.abs_im_le_norm z).trans hz
    rw [abs_le] at hre him
    have hmem : Q.symm z ∈ G '' Ω := by
      refine hsub (mem_cthickening_of_dist_le _ (((max s (min t (Q.symm z).re)) : ℝ) : ℂ) δ _
        (hGα ▸ ⟨_, ⟨le_max_left _ _, max_le hst.le (min_le_left _ _)⟩, rfl⟩) ?_)
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (Q.symm z).re = z.re * w + m := rfl
      have e2 : (Q.symm z).im = z.im * η := rfl
      have h1 : |(Q.symm z).re - max s (min t (Q.symm z).re)| ≤ δ / 2 := by
        have l : s - δ / 2 ≤ (Q.symm z).re ∧ (Q.symm z).re ≤ t + δ / 2 := by
          rw [e1]
          simp only [m, w]
          constructor <;> nlinarith
        rcases le_total (Q.symm z).re t with h | h
        · rw [min_eq_right h]
          rcases le_total s (Q.symm z).re with h' | h'
          · rw [max_eq_right h', sub_self, abs_zero]
            linarith
          · rw [max_eq_left h', abs_le]
            constructor <;> linarith [l.1]
        · rw [min_eq_left h, max_eq_right hst.le, abs_le]
          constructor <;> linarith [l.2]
      have h2 : |(Q.symm z).im| ≤ δ / 2 := by
        rw [e2, abs_mul, abs_of_pos hη]
        exact mul_le_of_le_one_left hη.le (abs_le.2 him)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      linarith
    obtain ⟨x, hx, e⟩ := hmem
    rw [← e, G.symm_apply_apply]
    exact hx

/-- **Sliding an arc.**  An arc in an open set `Ω` of the plane is moved, by a smooth isotopy
which is a translation near each of the two end points, so that its end points are those of a
short vertical segment in `Ω`; a second isotopy, which fixes these points, carries it onto the
segment.  Both isotopies are supported in a compact subset of `Ω`. -/
theorem exists_slide_arc {Ω : Set ℂ} (hΩ : IsOpen Ω) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hinj : InjOn c (Icc 0 1)) (hcΩ : c '' Icc 0 1 ⊆ Ω) :
    ∃ (h : ℝ → ℂ ≃ₜ ℂ) (Λ : ℝ → ℂ → ℂ) (K : Set ℂ) (p : ℂ) (δ : ℝ), 0 < δ ∧
      IsCompact K ∧ K ⊆ Ω ∧ (∀ u ∈ Icc 0 δ, p + (u : ℂ) * Complex.I ∈ K) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => h q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (h q.1).symm q.2) ∧
      (∀ t, ∀ z, z ∉ K → h t z = z) ∧ (∀ t ≤ 0, ∀ z, h t z = z) ∧
      (∀ᶠ z in 𝓝 (c 0), h 1 z = z + (p - c 0)) ∧
      (∀ᶠ z in 𝓝 (c 1), h 1 z = z + (p + (δ : ℂ) * Complex.I - c 1)) ∧
      Continuous (fun q : ℝ × ℂ => Λ q.1 q.2) ∧
      (∀ t, Function.Injective (Λ t) ∧ Λ t p = p ∧
        Λ t (p + (δ : ℂ) * Complex.I) = p + (δ : ℂ) * Complex.I ∧
        ∀ z, z ∉ K → Λ t z = z) ∧
      (∀ t ≤ 0, ∀ z, Λ t z = z) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (Λ 1 (h 1 (c u))).re = p.re ∧
        (Λ 1 (h 1 (c u))).im ∈ Icc p.im (p.im + δ) := by
  have hα := IsArc.of_Icc zero_lt_one hc hinj
  obtain ⟨g, hg, hgΩ⟩ := exists_homeomorph_mapsTo_ball hΩ hα hcΩ
  set W := g ⁻¹' ball 0 1
  set K := g.symm '' closedBall 0 1
  have hW : IsOpen W := isOpen_ball.preimage g.continuous
  have hWK : W ⊆ K := fun z hz => ⟨g z, ball_subset_closedBall hz, g.symm_apply_apply z⟩
  have hWc : ∀ z : ℂ, IsPreconnected (W \ {z}) := fun z => by
    have e : W \ {z} = g ⁻¹' (ball 0 1 \ {g z}) := by
      ext w
      simp [W, g.injective.eq_iff]
    rw [e]
    exact g.isPreconnected_preimage.2 (DiscHomogeneous.isPreconnected_ball_diff (finite_singleton _))
  have hcW : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ W := fun u hu => hg ⟨c u, mem_image_of_mem c hu, rfl⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set p := c (1 / 2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW p (hcW _ hh)
  set δ := r / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set q := p + (δ : ℂ) * Complex.I
  have hseg : ∀ u ∈ Icc 0 δ, p + (u : ℂ) * Complex.I ∈ W := fun u hu => hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
    simp only [δ] at hu
    linarith [hu.2])
  have hqW : q ∈ W := hseg δ ⟨hδ.le, le_rfl⟩
  have hqp : q ≠ p := by simp [q, hδ.ne']
  have hp1 : p ≠ c 1 := fun e => by have := hinj hh h11 e; norm_num at this
  have h01' : c 0 ≠ c 1 := fun e => zero_ne_one (hinj h01 h11 e)
  obtain ⟨f, hf, hf', ⟨K₁, hK₁, hK₁c, hfK⟩, hf0, hf1⟩ := PointSlide.exists_isotopy
    (W := W \ {c 1}) (hW.sdiff isClosed_singleton)
    (hWc (c 1))
    (show c 0 ∈ W \ {c 1} from ⟨hcW 0 h01, h01'⟩) (show p ∈ W \ {c 1} from ⟨hcW _ hh, hp1⟩)
  obtain ⟨k, hk, hk', ⟨K₂, hK₂, hK₂c, hkK⟩, hk0, hk1⟩ := PointSlide.exists_isotopy
    (W := W \ {p}) (hW.sdiff isClosed_singleton)
    (hWc p)
    (show c 1 ∈ W \ {p} from ⟨hcW 1 h11, hp1.symm⟩) (show q ∈ W \ {p} from ⟨hqW, hqp⟩)
  let h : ℝ → ℂ ≃ₜ ℂ := fun t => (f t).trans (k t)
  have hid : ∀ t, ∀ z, z ∉ W → h t z = z := fun t z hz => by
    show k t (f t z) = z
    rw [hfK t z fun h => hz (hK₁ h).1, hkK t z fun h => hz (hK₂ h).1]
  have hh1 : ∀ᶠ z in 𝓝 (c 0), h 1 z = z + (p - c 0) := by
    have h1 : Tendsto (fun z => z + (p - c 0)) (𝓝 (c 0)) (𝓝 p) :=
      (continuous_id.add continuous_const).tendsto' _ _ (by simp)
    filter_upwards [hf1, h1.eventually (hK₂c.isClosed.isOpen_compl.mem_nhds
      fun h => (hK₂ h).2 rfl)] with z hz hz'
    show k 1 (f 1 z) = _
    rw [hz, hkK 1 _ hz']
  have hh2 : ∀ᶠ z in 𝓝 (c 1), h 1 z = z + (q - c 1) := by
    filter_upwards [hk1, hK₁c.isClosed.isOpen_compl.mem_nhds fun h => (hK₁ h).2 rfl] with z hz hz'
    show k 1 (f 1 z) = _
    rw [hfK 1 z hz', hz]
  have hp : h 1 (c 0) = p := by rw [hh1.self_of_nhds, add_sub_cancel]
  have hq : h 1 (c 1) = q := by rw [hh2.self_of_nhds, add_sub_cancel]
  have hmW : ∀ z ∈ W, h 1 z ∈ W := fun z hz => by
    by_contra h'
    rw [(h 1).injective (hid 1 _ h')] at h'
    exact h' hz
  set e : ℂ ≃ₜ ℂ := (h 1).trans g
  have hα' : IsArc (e '' (c '' Icc 0 1)) (g p) (g q) := by
    have := hα.image e.continuous.continuousOn e.injective.injOn
    rwa [show e (c 0) = g p from congrArg g hp, show e (c 1) = g q from congrArg g hq] at this
  have hβ : IsArc ((fun u : ℝ => g (p + (u : ℂ) * Complex.I)) '' Icc 0 δ) (g p) (g q) := by
    have := IsArc.of_Icc hδ (γ := fun u : ℝ => g (p + (u : ℂ) * Complex.I))
      (g.continuous.comp (by fun_prop)).continuousOn
      (g.injective.comp (fun u v e => by simpa using congrArg Complex.im e)).injOn
    simpa [q] using this
  obtain ⟨Ψ, hΨc, hΨ, hΨ0, hΨ1⟩ := exists_isotopy_arc hα' hβ
    (by rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact hmW _ (hcW u hu))
    (by rintro _ ⟨u, hu, rfl⟩; exact hseg u hu)
  refine ⟨h, fun t z => g.symm (Ψ t (g z)), K, p, δ, hδ, (isCompact_closedBall _ _).image
    g.symm.continuous, hgΩ, fun u hu => hWK (hseg u hu), ?_, ?_,
    fun t z hz => hid t z fun h => hz (hWK h),
    fun t ht z => by show k t (f t z) = z; rw [hf0 t ht, hk0 t ht], hh1, hh2,
    g.symm.continuous.comp (hΨc.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))),
    fun t => ⟨fun z w e => g.injective ((hΨ t).1 (g.symm.injective e)), ?_, ?_, fun z hz => ?_⟩,
    fun t ht z => by simp [hΨ0 t ht], fun u hu => ?_⟩
  · exact hk.comp (contDiff_fst.prodMk (hf.comp contDiff_id))
  · exact hf'.comp (contDiff_fst.prodMk (hk'.comp contDiff_id))
  · simp [(hΨ t).2.1]
  · simp [(hΨ t).2.2.1, q]
  · simp [(hΨ t).2.2.2 (g z) fun h => hz (hWK h)]
  · obtain ⟨v, hv, e'⟩ : Ψ 1 (g (h 1 (c u))) ∈ (fun u : ℝ => g (p + (u : ℂ) * Complex.I)) '' Icc 0 δ :=
      hΨ1 ▸ mem_image_of_mem _ (mem_image_of_mem e (mem_image_of_mem c hu))
    simp only [← e', g.symm_apply_apply]
    simp [hv.1, hv.2]

end Jordan
