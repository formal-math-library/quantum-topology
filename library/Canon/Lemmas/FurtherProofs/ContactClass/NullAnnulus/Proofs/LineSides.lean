/-
Middle lines of strips that do not separate a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedOff
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageOpen

/-!
# Lines that do not separate a page

The middle line of a strip in a connected part of a page does not separate this part if its two
sides are joined off it.  A circle about one end joins them if this part is next to the binding the
whole page there and the other end lies on another binding circle.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_sdiff_of_joined`: a line whose sides are joined.
* `FurtherProofs.ContactClass.isPreconnected_sdiff_of_end`: a line that ends at a free circle.
-/

open Set FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ}
  (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
  (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {X : Set M} (hX : IsPreconnected X)
  (hXp : X ⊆ openPage L ρ) {f : ℝ × ℝ → M} (hf : IsStripSystem ρ T δ fun _ : Unit => f)
  (hfX : MapsTo f (Ioo 0 1 ×ˢ Ioo (-1) 1) X)

include o hsm hρ hX hXp hf hfX

/-- A strip in a connected part of the page has a middle line that does not separate this part if
the two sides of the line are joined off it. -/
theorem isPreconnected_sdiff_of_joined {R : Set M} (hR : IsPreconnected R)
    (hRX : R ⊆ X \ f '' (Icc 0 1 ×ˢ {0})) (h₁ : (f '' (Ioo 0 1 ×ˢ Ioo (-1) 0) ∩ R).Nonempty)
    (h₂ : (R ∩ f '' (Ioo 0 1 ×ˢ Ioo 0 1)).Nonempty) :
    IsPreconnected (X \ f '' (Icc 0 1 ×ˢ {0})) := by
  have hline : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (by norm_num)
  have hC : IsClosed (f '' (Icc 0 1 ×ˢ {0})) := ((isCompact_Icc.prod
    isCompact_singleton).image_of_continuousOn ((hf.continuousOn ()).mono hline)).isClosed
  obtain ⟨W, hW, hfW⟩ := exists_isOpen_image_eq o hsm hρ (isOpen_Ioo.prod isOpen_Ioo)
    (hf.contMDiffOn ()) (hf.mfderiv_injective ()) (hfX.mono_right hXp)
  have hS : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsPreconnected (f '' (Ioo 0 1 ×ˢ Ioo a b)) :=
    fun a b ha hb => ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo a b)).isPreconnected.image f
      ((hf.continuousOn ()).mono (prod_mono Ioo_subset_Icc_self
        ((Ioo_subset_Ioo ha hb).trans Ioo_subset_Icc_self)))
  have hSX : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → (0 : ℝ) ∉ Ioo a b →
      f '' (Ioo 0 1 ×ˢ Ioo a b) ⊆ X \ f '' (Icc 0 1 ×ˢ {0}) := by
    rintro a b ha hb h0 _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hp : p.2 ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb hp2
    refine ⟨hfX ⟨hp1, hp⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    have h2 : q = p := hf.injOn () (hline hq) ⟨Ioo_subset_Icc_self hp1, Ioo_subset_Icc_self hp⟩ hqp
    exact h0 (by rwa [← show q.2 = 0 from hq.2, h2])
  refine isPreconnected_sdiff_of_sides
    (T := f '' (Ioo 0 1 ×ˢ Ioo (-1) 0) ∪ (R ∪ f '' (Ioo 0 1 ×ˢ Ioo 0 1))) hX hC hW ?_ ?_
    (union_subset (hSX _ _ le_rfl (by norm_num) (by simp)) (union_subset hRX
      (hSX _ _ (by norm_num) le_rfl (by simp)))) ?_
  · rintro _ ⟨hx, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    obtain rfl : u = 0 := hu
    have hcore : ∀ (i : Fin n) (x r : ℝ), r = 0 → T i (x, (r : ℂ)) ∉ X := by
      rintro i x _ rfl h
      exact (hXp h).2 (mem_iUnion.2 ⟨i, x, by rw [Complex.ofReal_zero, T.core]⟩)
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
      · rintro rfl
        obtain ⟨i, t, c, k, -, -, -, h⟩ := hf.exists_end_zero ()
        rw [h 0 ⟨le_rfl, hf.pos.le⟩ 0 (by norm_num)] at hx
        exact hcore _ _ _ (by ring) hx
      · rintro rfl
        obtain ⟨i, t, c, k, -, -, -, h⟩ := hf.exists_end_one ()
        rw [h 1 ⟨by linarith [hf.pos], le_rfl⟩ 0 (by norm_num)] at hx
        exact hcore _ _ _ (by ring) hx
    exact (hfW.le ⟨(s, 0), ⟨hs', by norm_num⟩, rfl⟩).1
  · exact (hS _ _ le_rfl (by norm_num)).union'
      (h₁.mono (inter_subset_inter_right _ subset_union_left))
      (hR.union' h₂ (hS _ _ (by norm_num) le_rfl))
  · rintro x ⟨⟨hx, hxW⟩, hxC⟩
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hfW.ge ⟨hxW, hXp hx⟩
    rcases lt_trichotomy u 0 with h | rfl | h
    · exact Or.inl ⟨_, ⟨hs, hu.1, h⟩, rfl⟩
    · exact absurd ⟨(s, 0), ⟨Ioo_subset_Icc_self hs, rfl⟩, rfl⟩ hxC
    · exact Or.inr (Or.inr ⟨_, ⟨hs, h, hu.2⟩, rfl⟩)

/-- A strip from a binding circle next to which the part of the page is the whole page to another
circle has a middle line that does not separate this part. -/
theorem isPreconnected_sdiff_of_end {b : Fin n} (h0 : f (0, 0) ∈ range (L b))
    (h1 : f (1, 0) ∉ range (L b)) {K : Set M} (hK : IsClosed K) (hKb : Disjoint K (range (L b)))
    (hKX : openPage L ρ \ K ⊆ X) : IsPreconnected (X \ f '' (Icc 0 1 ×ˢ {0})) := by
  obtain ⟨i, t, c, k, hc, hk, hk1, he⟩ := hf.exists_end_zero ()
  obtain rfl : i = b := by
    obtain ⟨s, hs⟩ := h0
    rw [he 0 ⟨le_rfl, hf.pos.le⟩ 0 (by norm_num), ← T.core] at hs
    exact (T.injective hs).1.symm
  -- the circles near the core miss the rest
  have hδ : Icc δ 1 ×ˢ ({0} : Set ℝ) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono (Icc_subset_Icc_left hf.pos.le) (by norm_num)
  have hK' : IsClosed (K ∪ f '' (Icc δ 1 ×ˢ {0})) := hK.union ((isCompact_Icc.prod
    isCompact_singleton).image_of_continuousOn ((hf.continuousOn ()).mono hδ)).isClosed
  have hKi : Disjoint (K ∪ f '' (Icc δ 1 ×ˢ {0})) (range (L i)) := by
    refine disjoint_union_left.2 ⟨hKb, disjoint_left.2 ?_⟩
    rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ h
    obtain rfl : u = 0 := hu
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact h1 h
    · exact (hf.mem_page () (s, 0) ⟨⟨hf.pos.trans_le hs.1, hs1⟩, by norm_num⟩).2
        (mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := t) (b := t + 2 * π)) (isCompact_singleton (x := (0 : ℂ)))
    (hK'.isOpen_compl.preimage (T.continuous i)) (by
      rintro ⟨s, w⟩ ⟨-, hw⟩ h
      obtain rfl : w = 0 := hw
      exact disjoint_left.1 hKi h ⟨s, (T.core i s).symm⟩)
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  obtain ⟨s₀, hs₀, hsδ, hsr⟩ : ∃ s₀ > 0, s₀ < δ ∧ s₀ < r :=
    ⟨min δ r / 2, half_pos (lt_min hf.pos hr), (half_lt_self (lt_min hf.pos hr)).trans_le
      (min_le_left _ _), (half_lt_self (lt_min hf.pos hr)).trans_le (min_le_right _ _)⟩
  have hks : 0 < k * s₀ := mul_pos hk hs₀
  have hw0 : ((-(k * s₀) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_neg_of_pos hks).ne
  have hwn : ‖((-(k * s₀) : ℝ) : ℂ)‖ = k * s₀ := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hks.le]
  obtain ⟨u₀, hu₀, hu1, hcu⟩ : ∃ u₀ > 0, u₀ < 1 ∧ c * u₀ < 2 * π := by
    refine ⟨min (1 / 2) (1 / c), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_lt ?_
    rw [mul_one_div_cancel hc.ne']
    linarith [Real.two_le_pi]
  have hcu0 : 0 < c * u₀ := mul_pos hc hu₀
  have hs01 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs₀, by linarith [hf.le_quarter]⟩
  refine isPreconnected_sdiff_of_joined o hsm hρ hX hXp hf hfX
    (R := (fun τ => T i (τ, ((-(k * s₀) : ℝ) : ℂ))) '' Ioo t (t + 2 * π))
    (isPreconnected_Ioo.image _ ((T.continuous i).comp (by fun_prop)).continuousOn) ?_ ?_ ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    have h2 : T i (τ, ((-(k * s₀) : ℝ) : ℂ)) ∉ K ∪ f '' (Icc δ 1 ×ˢ {0}) :=
      @huv (τ, _) ⟨hu (Ioo_subset_Icc_self hτ), hrv (by
        rw [mem_ball_zero_iff, hwn]
        exact (mul_le_of_le_one_left hs₀.le hk1).trans_lt hsr)⟩
    refine ⟨hKX ⟨⟨?_, notMem_iUnion_range_of_ne_zero T i τ hw0⟩, fun h => h2 (Or.inl h)⟩, ?_⟩
    · rw [mem_ofPred_eq, hρ _ _ _ hw0, hwn, Complex.ofReal_neg, neg_div,
        div_self (Complex.ofReal_ne_zero.2 hks.ne')]
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, h3⟩
      obtain rfl : u = 0 := hu
      rcases le_total δ s with h4 | h4
      · exact h2 (Or.inr ⟨(s, 0), ⟨⟨h4, hs.2⟩, rfl⟩, h3⟩)
      · rw [he s ⟨hs.1, h4⟩ 0 (by norm_num), mul_zero, sub_zero] at h3
        obtain ⟨-, -, m, hm⟩ := T.injective h3
        have h5 : (-1 : ℝ) < m := by nlinarith [hτ.2, Real.pi_pos]
        have h6 : (m : ℝ) < 0 := by nlinarith [hτ.1, Real.pi_pos]
        have h7 : (-1 : ℤ) < m := by exact_mod_cast h5
        have h8 : m < 0 := by exact_mod_cast h6
        omega
  · refine ⟨_, ⟨(s₀, -u₀), ⟨hs01, by linarith, by linarith⟩, rfl⟩, t + c * u₀,
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [he s₀ ⟨hs₀.le, hsδ.le⟩ (-u₀) ⟨by linarith, by linarith⟩, mul_neg, sub_neg_eq_add]
  · refine ⟨_, ⟨t - c * u₀ + 2 * π, ⟨by linarith, by linarith⟩, rfl⟩, (s₀, u₀),
      ⟨hs01, by linarith, by linarith⟩, ?_⟩
    rw [he s₀ ⟨hs₀.le, hsδ.le⟩ u₀ ⟨by linarith, by linarith⟩]
    exact (T.periodic i _ _).symm

end FurtherProofs.ContactClass
