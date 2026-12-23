/-
Sheets of a fibre next to the seams of a double.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Sheet
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Seam
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SheetSlab

/-!
# Sheets next to the seams

In the double of the complement of a fibre let a map `G` be a crossing map times a large power of
the angle next to both seams.  Then two sheets of its fibre at one seam, and one at the other seam,
can be taken away one after the other, and in a slab on the lower sheet of the double the fibre does
not separate.

## Main results

* `FurtherProofs.PropertyP.IsCrossing.of_homotopy`
* `FurtherProofs.PropertyP.IsCrossing.exists_odd`
* `FurtherProofs.PropertyP.IsFold.exists_sheets`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Crossing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g b : S → ℂ}

/-- A crossing map crosses the fibres of homotopic maps, too. -/
theorem IsCrossing.of_homotopy {B : ℝ × S → ℂ} (hB : Continuous B) (hB1 : ∀ p, ‖B p‖ = 1) {u : ℝ}
    (hg : IsCrossing g fun s => B (u, s)) (v : ℝ) : IsCrossing g fun s => B (v, s) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hg.exists_curve
  exact { hg with exists_curve := ⟨γ, h1, h2, h3, HasDegree.of_homotopy (f := B)
    (C := fun u t => (u, γ t)) (hB.comp (continuous_fst.prodMk (h1.continuous.comp continuous_snd)))
    (fun _ _ => hB1 _) (fun u t => by simp only [h1.periodic t]) (u := u) h4 v⟩ }

/-- A crossing map has an odd pairing with the map it crosses. -/
theorem IsCrossing.exists_odd [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    (hg : IsCrossing g b) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (o : Manifold.Orientation (𝓡 2) S) : ∃ m : ℤ, Odd m ∧ circlePairing o g b = m := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hg.exists_curve
  have h5 := abs_circlePairing_eq o hg.contMDiff hg.norm_eq_one hb hb1
    (fun s hs => hg.mfderiv_ne_zero s (by rw [hs]; norm_num)) h1 h2 h3 h4
  rw [Int.cast_one, abs_one] at h5
  rcases (abs_eq zero_le_one).1 h5 with h | h
  · exact ⟨1, odd_one, by simpa using h⟩
  · exact ⟨-1, odd_neg_one, by simpa using h⟩

end Crossing

section Sheets

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {b E : N → ℂ} {J : S × ℝ → N} {ρ r : ℝ} {g g' : S → ℂ}

/-- The angle of a point of the circle. -/
private theorem arg_exp {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (t * Complex.I)) = t := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨ht.1, by linarith [ht.2]⟩

/-- **Three sheets of the fibre of `G` next to the seams**, two at one of them and one at the other
one, and a slab at the first seam which the fibre does not separate. -/
theorem IsFold.exists_sheets (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (H : IsFold 3 E r)
    (hr : Real.pi - ρ < r) (hb : Continuous b) (hb1 : ∀ x, ‖b x‖ = 1)
    (hg : IsCrossing g fun s => b (J (s, 0))) (hg' : IsCrossing g' fun s => b (J (s, 0))) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ G : H.Double → ℂ,
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ n) →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g' s * H.angle y ^ n) →
      ∃ (τ₀ τ₁ τ₂ : ℝ) (G₁ G₂ G₃ : H.Double → ℂ) (J₁ J₂ J₃ : S × ℝ → H.Double) (ρ₁ ρ₂ ρ₃ : ℝ)
        (μ₁ μ₂ μ₃ ν₁ ν₂ ν₃ : ℝ → ℝ) (O : Set H.Double),
        HasMoreSheet (b ∘ H.proj) (H.seam τ₀) G₁ G J₁ ρ₁ g μ₁ ν₁ ∧
        HasMoreSheet (b ∘ H.proj) (H.seam τ₁) G₂ G₁ J₂ ρ₂ g μ₂ ν₂ ∧
        HasMoreSheet (b ∘ H.proj) (H.seam τ₂) G₃ G₂ J₃ ρ₃ g' μ₃ ν₃ ∧
        (-(Real.pi / 2) < τ₀ ∧ τ₀ < τ₁ ∧ τ₁ < 0 ∧ 0 < τ₂ ∧ τ₂ < Real.pi / 2) ∧
        r * Real.sin τ₁ < -(Real.pi - ρ) ∧ Real.pi - ρ < r * Real.sin τ₂ ∧
        IsOpen O ∧ (O ∩ {x | G x = 1}).Nonempty ∧ IsPreconnected (O \ {x | G x = 1}) ∧
        ∀ y ∈ O, H.height y < 0 := by
  have hπ := Real.pi_pos
  have hr0 := H.mem_Ioo.1
  have hrπ := H.mem_Ioo.2
  obtain ⟨s₀, -⟩ := hg.isConnected.nonempty
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨c, δ, hδ, hc, hp⟩ := hJ.exists_isCollar_double_neg hρ H hr
  obtain ⟨c', δ', hδ', hc', hp'⟩ := hJ.exists_isCollar_double hρ H hr
  have hδ0 := hc.pos
  have hδ0' := hc'.pos
  have hI : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hang : ∀ s, ∀ t ∈ Ioo (-δ) δ,
      H.angle (c (s, t)) = Complex.exp ((t - Real.pi / 2 : ℝ) * Complex.I) := fun s t ht => by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hI, ← hc.apply_eq s t ht,
      mul_div_cancel_left₀ _ Complex.I_ne_zero]
  have hang' : ∀ s, ∀ t ∈ Ioo (-δ') δ',
      H.angle (c' (s, t)) = Complex.exp ((t + Real.pi / 2 : ℝ) * Complex.I) := fun s t ht => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hI, ← hc'.apply_eq s t ht]
    linear_combination H.angle (c' (s, t)) * Complex.I_sq
  have hcos : ∀ {t : ℝ}, |t| < Real.pi / 2 → r * Real.cos t ∈ Ioc 0 r := fun ht =>
    ⟨mul_pos hr0 (Real.cos_pos_of_mem_Ioo (abs_lt.1 ht)),
      mul_le_of_le_one_right hr0.le (Real.cos_le_one _)⟩
  -- the places of the collars
  have hJc : ∀ s, ∀ t ∈ Ioo (-δ) δ, Real.pi - r * Real.cos t ∈ Ioo 0 ρ ∧
      H.proj (c (s, t)) = J (s, Real.pi - r * Real.cos t) := fun s t ht => by
    obtain ⟨t', ht', h⟩ := hp s t ht
    have h1 := H.apply_proj (c (s, t))
    have h2 := hcos ((abs_lt.2 ht).trans hδ)
    rw [h, hJ.apply_eq s t' ⟨by linarith [ht'.1], ht'.2⟩, hang s t ht, Complex.exp_ofReal_mul_I_im,
      Real.sin_sub_pi_div_two] at h1
    have h3 : t' = Real.pi - r * Real.cos t := by
      rw [← arg_exp (t := t') ⟨by linarith [ht'.1], ht'.2.trans hρ⟩, h1, ← arg_exp
        (t := Real.pi - r * Real.cos t) ⟨by linarith [h2.2], by linarith [h2.1]⟩]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_div, one_div,
        ← Complex.exp_neg]
      push_cast
      ring_nf
    exact h3 ▸ ⟨ht', h⟩
  have hJc' : ∀ s, ∀ t ∈ Ioo (-δ') δ', r * Real.cos t - Real.pi ∈ Ioo (-ρ) 0 ∧
      H.proj (c' (s, t)) = J (s, r * Real.cos t - Real.pi) := fun s t ht => by
    obtain ⟨t', ht', h⟩ := hp' s t ht
    have h1 := H.apply_proj (c' (s, t))
    have h2 := hcos ((abs_lt.2 ht).trans hδ')
    rw [h, hJ.apply_eq s t' ⟨ht'.1, by linarith [ht'.2]⟩, hang' s t ht,
      Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two] at h1
    have h3 : t' = r * Real.cos t - Real.pi := by
      rw [← arg_exp (t := t') ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, h1, ← arg_exp
        (t := r * Real.cos t - Real.pi) ⟨by linarith [h2.1], by linarith [h2.2]⟩]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      push_cast
      ring_nf
    exact h3 ▸ ⟨ht', h⟩
  have hbp : Continuous (b ∘ H.proj) := hb.comp H.regularZero.contMDiff_proj.continuous
  have hbp1 : ∀ y, ‖(b ∘ H.proj) y‖ = 1 := fun y => hb1 _
  have hB : Continuous fun p : ℝ × S => b (J (p.2, p.1)) :=
    hb.comp (hJ.contMDiff.continuous.comp continuous_swap)
  have hgc : IsCrossing g fun s => (b ∘ H.proj) (c (s, 0)) := by
    convert hg.of_homotopy (u := 0) hB (fun _ => hb1 _) (Real.pi - r * Real.cos 0) using 2 with s
    exact congrArg b (hJc s 0 ⟨neg_lt_zero.2 hδ0, hδ0⟩).2
  have hgc' : IsCrossing g' fun s => (b ∘ H.proj) (c' (s, 0)) := by
    convert hg'.of_homotopy (u := 0) hB (fun _ => hb1 _) (r * Real.cos 0 - Real.pi) using 2 with s
    exact congrArg b (hJc' s 0 ⟨neg_lt_zero.2 hδ0', hδ0'⟩).2
  obtain ⟨K₁, hK₁⟩ := hc.exists_hasMoreSheet hbp hbp1 (by linarith) hgc (τ := δ / 4) (η := δ / 8)
    (by linarith) ⟨by linarith, by linarith⟩
  obtain ⟨K₂, hK₂⟩ := hc.exists_hasMoreSheet hbp hbp1 (by linarith) hgc (τ := 3 * δ / 4)
    (η := δ / 8) (by linarith) ⟨by linarith, by linarith⟩
  obtain ⟨K₃, hK₃⟩ := hc'.exists_hasMoreSheet hbp hbp1 (by linarith) hgc' (τ := -(δ' / 4))
    (η := δ' / 8) (by linarith) ⟨by linarith, by linarith⟩
  obtain ⟨K₄, hK₄⟩ := hc.exists_slab hgc (τ := -(δ / 2)) (η := δ / 4) (by linarith)
    ⟨by linarith, by linarith⟩
  refine ⟨max (max K₁ K₂) (max K₃ K₄), fun n hn G hG hG' => ?_⟩
  obtain ⟨⟨hn₁, hn₂⟩, hn₃, hn₄⟩ := max_le_iff.1 hn |>.imp max_le_iff.1 max_le_iff.1
  have hpow : ∀ θ t : ℝ, Complex.exp ((t + θ : ℝ) * Complex.I) ^ n =
      Complex.exp ((n * θ : ℝ) * Complex.I) * Complex.exp (n * t * Complex.I) := fun θ t => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have hGc : ∀ s, ∀ t ∈ Ioo (-δ) δ, G (c (s, t)) = g s *
      (Complex.exp ((n * -(Real.pi / 2) : ℝ) * Complex.I) * Complex.exp (n * t * Complex.I)) :=
    fun s t ht => by rw [hG _ s _ (hJc s t ht).1 (hJc s t ht).2, hang s t ht, sub_eq_add_neg, hpow]
  have hGc' : ∀ s, ∀ t ∈ Ioo (-δ') δ', G (c' (s, t)) = g' s *
      (Complex.exp ((n * (Real.pi / 2) : ℝ) * Complex.I) * Complex.exp (n * t * Complex.I)) :=
    fun s t ht => by rw [hG' _ s _ (hJc' s t ht).1 (hJc' s t ht).2, hang' s t ht, hpow]
  have hκ : ∀ θ : ℝ, ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hseam : ∀ t : ℝ, (fun x => Complex.exp (-t * Complex.I) * (Complex.I * H.angle x)) =
      H.seam (t - Real.pi / 2) := fun t => funext fun x => by
    rw [IsFold.seam, Complex.ofReal_sub, neg_sub, sub_eq_neg_add, add_mul, Complex.exp_add, hI,
      mul_assoc]
  have hseam' : ∀ t : ℝ, (fun x => Complex.exp (-t * Complex.I) * (-Complex.I * H.angle x)) =
      H.seam (t + Real.pi / 2) := fun t => funext fun x => by
    rw [IsFold.seam, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add,
      neg_mul ((Real.pi / 2 : ℝ) : ℂ), Complex.exp_neg, hI, Complex.inv_I, mul_assoc]
  have harg : ∀ {τ θ : ℝ} {y}, H.angle y = Complex.exp (θ * Complex.I) →
      θ - τ ∈ Ioo (-Real.pi) Real.pi → Complex.arg (H.seam τ y) = θ - τ := fun {τ θ y} hy h => by
    rw [IsFold.seam, hy, ← Complex.exp_add, ← arg_exp h]
    push_cast
    ring_nf
  obtain ⟨t₀, ρ₁, G₁, μ₁, ν₁, hρ₁, h₁⟩ := hK₁ n hn₁ (hκ _) fun s t ht => hGc s t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hseam] at h₁
  have hρ₁0 := h₁.isCollar.pos
  have ht₀ := abs_lt.1 ((lt_add_of_pos_right |t₀ - δ / 4| hρ₁0).trans hρ₁)
  have hρ₁δ : ρ₁ < δ / 8 := (le_add_of_nonneg_left (abs_nonneg _)).trans_lt hρ₁
  have hG₁ : ∀ s, ∀ t ∈ Ioo (3 * δ / 4 - δ / 8) (3 * δ / 4 + δ / 8), G₁ (c (s, t)) = g s *
      (Complex.exp ((n * -(Real.pi / 2) : ℝ) * Complex.I) * Complex.exp (n * t * Complex.I)) :=
    fun s t ht => by
      have h2 : t ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← hGc s t h2, h₁.eq_off]
      rw [harg (hang s t h2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact le_abs.2 (.inl (by linarith [ht.1]))
  obtain ⟨t₁, ρ₂, G₂, μ₂, ν₂, hρ₂, h₂⟩ := hK₂ n hn₂ (hκ _) hG₁
  rw [hseam] at h₂
  have hρ₂0 := h₂.isCollar.pos
  have ht₁ := abs_lt.1 ((lt_add_of_pos_right |t₁ - 3 * δ / 4| hρ₂0).trans hρ₂)
  have hρ₂δ : ρ₂ < δ / 8 := (le_add_of_nonneg_left (abs_nonneg _)).trans_lt hρ₂
  have hG₂ : ∀ s, ∀ t ∈ Ioo (-(δ' / 4) - δ' / 8) (-(δ' / 4) + δ' / 8), G₂ (c' (s, t)) = g' s *
      (Complex.exp ((n * (Real.pi / 2) : ℝ) * Complex.I) * Complex.exp (n * t * Complex.I)) :=
    fun s t ht => by
      have h2 : t ∈ Ioo (-δ') δ' := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← hGc' s t h2, h₁.eq_off, h₂.eq_off]
      · rw [harg (hang' s t h2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        exact le_abs.2 (.inl (by linarith [ht.1]))
      · rw [harg (hang' s t h2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        exact le_abs.2 (.inl (by linarith [ht.1]))
  obtain ⟨t₂, ρ₃, G₃, μ₃, ν₃, hρ₃, h₃⟩ := hK₃ n hn₃ (hκ _) hG₂
  rw [hseam'] at h₃
  have hρ₃0 := h₃.isCollar.pos
  have ht₂ := abs_lt.1 ((lt_add_of_pos_right |t₂ - -(δ' / 4)| hρ₃0).trans hρ₃)
  obtain ⟨O, hO, hOc, hne, hOG⟩ := hK₄ n hn₄ (hκ _) fun s t ht => hGc s t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨_, _, _, G₁, G₂, G₃, _, _, _, ρ₁, ρ₂, ρ₃, μ₁, μ₂, μ₃, ν₁, ν₂, ν₃, O, h₁, h₂, h₃,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, hO, hne, hOG,
    fun y hy => ?_⟩
  · have := (hJc s₀ t₁ ⟨by linarith, by linarith⟩).1.2
    rw [Real.sin_sub_pi_div_two]
    linarith
  · have := (hJc' s₀ t₂ ⟨by linarith, by linarith⟩).1.1
    rw [Real.sin_add_pi_div_two]
    linarith
  · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hOc hy
    have h2 := congrArg Complex.re (hang s t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two] at h2
    have h3 : Real.sin t < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2])
      (by linarith [ht.1])
    rw [← h2] at h3
    exact (div_neg_iff.1 h3).elim (fun h => absurd h.2 hr0.not_gt) fun h => h.1

end Sheets

end FurtherProofs.PropertyP
