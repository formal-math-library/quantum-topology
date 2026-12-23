/-
Embedded planes along arcs between the centres of two discs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.LineChart

/-!
# Embedded planes along arcs

An arc of a surface that starts and ends along the real lines of two embedded planes is the unit
interval of a third plane, which agrees with the first plane near the start and, up to a reflection,
with the second near the end.

## Main results

* `InstantonKnot.exists_arcChart`: the plane.
-/

open Set Metric Topology Filter
open scoped ComplexConjugate

namespace FurtherProofs.InstantonKnot

private theorem image_Icc_eq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b)) : g '' Icc a b = Icc (g a) (g b) :=
  hm.monotoneOn.image_Icc_subset.antisymm (intermediate_value_Icc hab hc)

/-- A homeomorphism of the plane that keeps the real line and two of its points keeps the segment
between them. -/
private theorem image_segment_eq {Θ : ℂ ≃ₜ ℂ} (h : ∀ z, (Θ z).im = 0 ↔ z.im = 0) (h0 : Θ 0 = 0)
    (h1 : Θ 1 = 1) : Θ '' (Complex.ofReal '' Icc 0 1) = Complex.ofReal '' Icc 0 1 := by
  have hr : ∀ x : ℝ, (((Θ x).re : ℝ) : ℂ) = Θ x := fun x =>
    Complex.ext rfl ((h x).2 (Complex.ofReal_im x)).symm
  have hc : Continuous fun x : ℝ => (Θ x).re := by fun_prop
  have h2 : (fun x : ℝ => (Θ x).re) '' Icc 0 1 = Icc 0 1 := by
    rw [image_Icc_eq zero_le_one hc.continuousOn (hc.continuousOn.strictMonoOn_of_injOn_Icc
      zero_le_one (by simp [h0, h1]) fun x _ y _ hxy => ?_)]
    · simp [h0, h1]
    · exact Complex.ofReal_injective (Θ.injective
        ((hr x).symm.trans ((congrArg Complex.ofReal hxy).trans (hr y))))
  conv_rhs => rw [← h2, image_image]
  rw [image_image]
  exact image_congr fun x _ => (hr x).symm

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **The plane along an arc.** -/
theorem exists_arcChart (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source)
    {E₀ E₁ : ℂ → X} (h₀ : IsOpenEmbedding E₀) (h₁ : IsOpenEmbedding E₁) {γ : ℝ → X}
    (hc : ContinuousOn γ (Icc (-2) 3)) (hi : InjOn γ (Icc (-2) 3))
    (hγ₀ : ∀ x ∈ Icc (-1 : ℝ) 1, γ (x - 1) = E₀ x) (hγ₁ : ∀ x ∈ Icc (-1 : ℝ) 1, γ (2 - x) = E₁ x) :
    ∃ (f : ℂ → X) (κ : ℂ ≃ₜ ℂ), IsOpenEmbedding f ∧
      (κ = .refl ℂ ∨ κ = Complex.conjCLE.toHomeomorph) ∧ (∀ᶠ z in 𝓝 0, f z = E₀ z) ∧
      (∀ᶠ z in 𝓝 0, f (1 - z) = E₁ (κ z)) ∧
        f '' (Complex.ofReal '' Icc 0 1) = γ '' Icc (-1) 2 := by
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, 5 * s - 2 ∈ Icc (-2 : ℝ) 3 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨f₀, hf₀, -, hf0, hf1, himg⟩ := Surface.exists_segmentChart hX
    (γ := fun s => γ (5 * s - 2)) (hc.comp (by fun_prop) hmap)
    (fun s hs t ht h => by linarith [hi (hmap s hs) (hmap t ht) h]) isOpen_univ (mapsTo_univ _ _)
  -- the parameter of the arc in the plane
  let P := hf₀.toOpenPartialHomeomorph f₀
  set θ : ℝ → ℝ := fun t => (P.symm (γ t)).re with hθ
  have hex : ∀ t ∈ Icc (-2 : ℝ) 3, ∃ x : ℝ, f₀ x = γ t := fun t ht => by
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ : γ t ∈ f₀ '' (Complex.ofReal '' Icc 0 1) := by
      rw [himg]
      refine ⟨(t + 2) / 5, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      exact congrArg γ (by ring)
    exact ⟨x, hx⟩
  have hfθ : ∀ t ∈ Icc (-2 : ℝ) 3, f₀ (θ t) = γ t := fun t ht => by
    obtain ⟨x, hx⟩ := hex t ht
    have : P.symm (γ t) = x := hx ▸ P.left_inv (by simp [P])
    show f₀ ((P.symm (γ t)).re : ℂ) = γ t
    rw [this, Complex.ofReal_re, hx]
  have hθc : ContinuousOn θ (Icc (-2) 3) := Complex.continuous_re.comp_continuousOn
    (P.continuousOn_symm.comp hc fun t ht => by
      obtain ⟨x, hx⟩ := hex t ht
      simp [P, ← hx])
  have hθi : InjOn θ (Icc (-2) 3) := fun s hs t ht h => hi hs ht (by rw [← hfθ s hs, h, hfθ t ht])
  have hm1 : (-2 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hm2 : (3 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hm3 : (-1 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hm4 : (2 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hθ0 : θ (-2) = 0 := by
    have := hf₀.injective ((hfθ _ hm1).trans (show γ (-2) = f₀ 0 by rw [hf0]; norm_num))
    exact_mod_cast this
  have hθ1 : θ 3 = 1 := by
    have := hf₀.injective ((hfθ _ hm2).trans (show γ 3 = f₀ 1 by rw [hf1]; norm_num))
    exact_mod_cast this
  have hθm : StrictMonoOn θ (Icc (-2) 3) :=
    hθc.strictMonoOn_of_injOn_Icc (by norm_num) (by rw [hθ0, hθ1]; exact zero_le_one) hθi
  set s := θ (-1) with hs
  set w := θ 2 - θ (-1) with hw
  have hlt : 0 < w := sub_pos.2 (hθm hm3 hm4 (by norm_num))
  -- the plane in which the arc is the unit interval
  let α : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (w : ℂ) (by exact_mod_cast hlt.ne')).trans
    (Homeomorph.addLeft (s : ℂ))
  have hα : ∀ z, α z = s + w * z := fun z => rfl
  have hf₁ : IsOpenEmbedding (f₀ ∘ α) := hf₀.comp α.isOpenEmbedding
  have hψ : ∀ t ∈ Icc (-2 : ℝ) 3, (f₀ ∘ α) ((θ t - s) / w : ℝ) = γ t := fun t ht => by
    rw [Function.comp_apply, hα, ← hfθ t ht]
    push_cast
    rw [mul_div_cancel₀ _ (by exact_mod_cast hlt.ne'), add_sub_cancel]
  have hsub₀ : ∀ x ∈ Icc (-1 : ℝ) 1, x - 1 ∈ Icc (-2 : ℝ) 3 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub₁ : ∀ x ∈ Icc (-1 : ℝ) 1, 2 - x ∈ Icc (-2 : ℝ) 3 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨Φ₀, κ₀, hκ₀, hΦ₀, hR₀, hi₀⟩ := exists_homeomorph_match hf₁ h₀ one_pos
    (ψ := fun x => (θ (x - 1) - s) / w)
    (((hθc.comp (by fun_prop) hsub₀).sub continuousOn_const).div_const _)
    (fun x hx y hy h => div_lt_div_of_pos_right (sub_lt_sub_right
      (hθm (hsub₀ x hx) (hsub₀ y hy) (by linarith)) _) hlt) (by simp [hs])
    (fun x hx => by rw [hψ _ (hsub₀ x hx), hγ₀ x hx]) one_half_pos
  obtain ⟨Φ₁, κ₁, hκ₁, hΦ₁, hR₁, hi₁⟩ := exists_homeomorph_match
    (hf₁.comp (Homeomorph.subLeft (1 : ℂ)).isOpenEmbedding) h₁ one_pos
    (ψ := fun x => 1 - (θ (2 - x) - s) / w)
    (continuousOn_const.sub (((hθc.comp (by fun_prop) hsub₁).sub continuousOn_const).div_const _))
    (fun x hx y hy h => sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right
      (hθm (hsub₁ y hy) (hsub₁ x hx) (by linarith)) _) hlt) _)
    (by simp only [sub_zero]; rw [← hw, div_self hlt.ne', sub_self])
    (fun x hx => by
      rw [← hγ₁ x hx, ← hψ _ (hsub₁ x hx)]
      simp) one_half_pos
  have hκ0 : κ₀ 0 = 0 ∧ κ₁ 0 = 0 :=
    ⟨by rcases hκ₀ with rfl | rfl <;> simp, by rcases hκ₁ with rfl | rfl <;> simp⟩
  have hκ : (∀ z, κ₀ (κ₀ z) = z) ∧ (∀ z, κ₀ (1 - z) = 1 - κ₀ z) ∧ (∀ x : ℝ, κ₀ x = x) ∧
      (κ₀.trans κ₁ = .refl ℂ ∨ κ₀.trans κ₁ = Complex.conjCLE.toHomeomorph) := by
    rcases hκ₀ with rfl | rfl <;> rcases hκ₁ with rfl | rfl <;>
      simp [Homeomorph.ext_iff]
  have hf0' : (f₀ ∘ α) 0 = E₀ 0 := by
    have := hγ₀ 0 (by norm_num)
    rw [zero_sub, ← hψ _ hm3, ← hs, sub_self, zero_div] at this
    exact_mod_cast this
  have hf1' : (f₀ ∘ α) 1 = E₁ 0 := by
    have := hγ₁ 0 (by norm_num)
    rw [sub_zero, ← hψ _ hm4, ← hw, div_self hlt.ne'] at this
    exact_mod_cast this
  have hΦ0 : Φ₀ 0 = 0 := hf₁.injective (by rw [hΦ₀.self_of_nhds, hκ0.1, hf0'])
  have hΦ1 : Φ₁ 0 = 0 := by
    have h1 : 1 - Φ₁ 0 = 1 := hf₁.injective (hΦ₁.self_of_nhds.trans (by rw [hκ0.2, hf1']))
    linear_combination -h1
  have hfar : ∀ᶠ z in 𝓝 (0 : ℂ), 1 / 2 ≤ ‖1 - z‖ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (one_half_pos (α := ℝ))] with z hz
    have := norm_sub_norm_le 1 z
    rw [norm_one] at this
    linarith [mem_ball_zero_iff.1 hz]
  let Θ : ℂ ≃ₜ ℂ := (Homeomorph.subLeft 1).trans (Φ₁.trans ((Homeomorph.subLeft 1).trans Φ₀))
  have hΘ : ∀ z, Θ z = Φ₀ (1 - Φ₁ (1 - z)) := fun z => rfl
  refine ⟨(f₀ ∘ α) ∘ Θ ∘ κ₀, κ₀.trans κ₁,
    hf₁.comp (Θ.isOpenEmbedding.comp κ₀.isOpenEmbedding), hκ.2.2.2, ?_, ?_, ?_⟩
  · have ht : Tendsto κ₀ (𝓝 0) (𝓝 0) := by simpa [hκ0.1] using κ₀.continuous.tendsto 0
    filter_upwards [ht hΦ₀, ht hfar] with z hz hz'
    simp only [Function.comp_apply] at hz ⊢
    rw [hΘ, hR₁ _ hz', sub_sub_cancel, hz, hκ.1]
  · have ht : Tendsto κ₀ (𝓝 0) (𝓝 0) := by simpa [hκ0.1] using κ₀.continuous.tendsto 0
    have ht' : Tendsto (Φ₁ ∘ κ₀) (𝓝 0) (𝓝 0) := by
      simpa [hκ0.1, hΦ1] using (Φ₁.continuous.comp κ₀.continuous).tendsto 0
    filter_upwards [ht hΦ₁, ht' hfar] with z hz hz'
    show (f₀ ∘ α) (Θ (κ₀ (1 - z))) = _
    rw [hΘ, hκ.2.1, sub_sub_cancel, hR₀ (1 - Φ₁ (κ₀ z)) hz']
    exact hz
  · have h1 : κ₀ '' (Complex.ofReal '' Icc 0 1) = Complex.ofReal '' Icc 0 1 := by
      rw [image_image]
      exact image_congr fun x _ => hκ.2.2.1 x
    have h2 := image_segment_eq (Θ := Θ) (fun z => by
        rw [hΘ, hi₀, Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero, hi₁]
        simp) (by rw [hΘ, sub_zero, hR₁ 1 (by norm_num), sub_self, hΦ0])
      (by rw [hΘ, sub_self, hΦ1, sub_zero, hR₀ 1 (by norm_num)])
    have hs' : Icc (-1 : ℝ) 2 ⊆ Icc (-2) 3 := Icc_subset_Icc (by norm_num) (by norm_num)
    have h3 := image_Icc_eq (g := fun t => (θ t - s) / w) (by norm_num)
      (((hθc.mono hs').sub continuousOn_const).div_const _) fun x hx y hy h =>
        div_lt_div_of_pos_right (sub_lt_sub_right (hθm (hs' hx) (hs' hy) h) _) hlt
    rw [← hs, sub_self, zero_div, hs, ← hw, div_self hlt.ne'] at h3
    rw [image_comp (f₀ ∘ α), image_comp Θ, h1, h2, ← h3, image_image, image_image]
    exact image_congr fun t ht => hψ t (hs' ht)

end FurtherProofs.InstantonKnot
