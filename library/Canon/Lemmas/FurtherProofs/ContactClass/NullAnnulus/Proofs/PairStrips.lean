/-
The strips of an open book with two more binding circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPage
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.LineSides
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.ArcCut
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.OneMoreStrip

/-!
# Strips for two more binding circles

An open book with strips gets two more binding circles.  A strip between them and a strip from one
of them to the old binding are added to the old strips, and the strips cut the new page into a disc:
the middle lines do not separate the page, since the two sides of each of them are joined.

## Main results

* `FurtherProofs.ContactClass.IsPairBook.exists_isStripBook`: the strips of the new book.
-/

open Set FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n n' d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'}
  {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ t₀ σ : ℝ} {F : Fin d → ℝ × ℝ → M}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}

/-- The middle lines of the strips of an open book do not separate its page. -/
theorem IsStripBook.isPreconnected_openPage_sdiff [T2Space M] (hB : IsStripBook o T ρ δ F) :
    IsPreconnected (openPage L ρ \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0})) := by
  obtain ⟨Q, α, hQ⟩ := hB.exists_isPageCut
  obtain ⟨D⟩ := nonempty_homeomorph_ball hQ
  have := isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : ℂ) 1).isPreconnected
  rw [openPage]
  convert isPreconnected_iff_preconnectedSpace.2
    (D.symm.surjective.denseRange.preconnectedSpace D.symm.continuous) using 2
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    obtain rfl : u = 0 := hu
    exact ⟨2 * s - 1, ⟨by linarith [hs.1], sub_le_iff_le_add.2
        ((two_mul _).trans_le (add_le_add hs.2 hs.2))⟩, by simp⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨((s + 1) / 2, 0), ⟨⟨div_nonneg (neg_le_iff_add_nonneg.1 hs.1) zero_le_two,
        (div_le_one₀ zero_lt_two).2
        (le_sub_iff_add_le.1 (hs.2.trans (by norm_num)))⟩, rfl⟩, rfl⟩

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)

include h

/-- Strips away from the new circles stay strips. -/
theorem isStripSystem (hF : IsStripSystem ρ T δ F)
    (hF0 : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ ζ θ, ‖ζ‖ ≤ 5 →
      roundMap T j t₀ σ ζ θ ≠ F i p) : ∃ δ', IsStripSystem ρ' T' δ' F := by
  obtain ⟨r, hr, hT⟩ := h.exists_tube_eq
  have hend : ∀ {k s : ℝ}, 0 < k → k ≤ 1 → s ∈ Icc 0 (min δ r) → ‖((-(k * s) : ℝ) : ℂ)‖ ≤ r := by
    intro k s hk hk1 hs
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (mul_nonneg hk.le hs.1)]
    exact (mul_le_of_le_one_left hs.1 hk1).trans (hs.2.trans (min_le_right _ _))
  refine ⟨min δ r, lt_min hF.pos hr, (min_le_left _ _).trans hF.le_quarter, hF.continuousOn,
    hF.injOn, hF.disjoint, fun i p hp => ?_, hF.contMDiffOn, hF.mfderiv_injective, fun i => ?_,
    fun i => ?_⟩
  · have hp' := prod_mono_left Ioo_subset_Icc_self hp
    obtain ⟨h1, h2⟩ := hF.mem_page i p hp
    refine ⟨(h.angle_eq _ (hF0 i p hp')).trans h1, fun h3 => ?_⟩
    obtain ⟨ζ, θ, h4, h5⟩ := (h.mem_binding_iff.1 h3).resolve_left h2
    exact hF0 i p hp' ζ θ (by rcases h4 with rfl | rfl <;> simp) h5
  · obtain ⟨l, t, c, k, hc, hk, hk1, h1⟩ := hF.exists_end_one i
    refine ⟨e l, t, c, k, hc, hk, hk1, fun s hs u hu => ?_⟩
    rw [h1 s ⟨(sub_le_sub (by norm_num) (min_le_left δ r)).trans hs.1, hs.2⟩ u hu, hT _ _ _
        (hend hk hk1
      ⟨sub_nonneg.2 hs.2, sub_le_comm.1 hs.1⟩)]
  · obtain ⟨l, t, c, k, hc, hk, hk1, h1⟩ := hF.exists_end_zero i
    refine ⟨e l, t, c, k, hc, hk, hk1, fun s hs u hu => ?_⟩
    rw [h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ u hu, hT _ _ _ (hend hk hk1 hs)]

end IsPairBook

/-- The strip between the new circles lies over a small disc. -/
theorem IsPairStrip.exists_eq {r : ℝ → ℝ} {f : ℝ × ℝ → M}
    (hf : IsPairStrip T j t₀ σ T' ρ' a b r δ f) (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ∃ ζ, ‖ζ‖ ≤ 3 ∧ f p = roundMap T j t₀ σ ζ (3 * π / 4 * p.2) := by
  obtain ⟨s, u⟩ := p
  obtain ⟨hs, hu⟩ : s ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (-1 : ℝ) 1 := hp
  rcases hs.1.eq_or_lt with rfl | h0
  · exact ⟨Complex.I, by simp, by rw [hf.apply_zero u hu, h.apply_right, neg_neg]⟩
  rcases hs.2.eq_or_lt with rfl | h1
  · exact ⟨-Complex.I, by simp, by rw [hf.apply_one u hu, h.apply_left]⟩
  refine ⟨_, norm_pairPoint_le (hf.image_eq.le ⟨s, ⟨h0, h1⟩, rfl⟩).le (by norm_num) ?_,
    hf.apply_eq s ⟨h0, h1⟩ u hu⟩
  have h2 : Real.cos (π - π / 4) ≤ Real.cos (3 * π / 4 * u) := by
    rw [← Real.cos_abs (3 * π / 4 * u)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (sub_le_self _ (div_nonneg Real.pi_pos.le (by norm_num))) ?_
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_le.2 hu, Real.pi_pos]
  rw [Real.cos_pi_sub, Real.cos_pi_div_four] at h2
  rw [Real.cos_pi_sub]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A circle about the new binding circles joins the two sides of the strip to the old binding. -/
theorem IsRadialStrip.exists_ring {ε : ℝ} {g : ℝ × ℝ → M}
    (hg : IsRadialStrip T j t₀ σ T' ρ' ε δ g) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) :
    ∃ R : Set M, IsPreconnected R ∧ (∀ x ∈ R, ∃ ζ, ‖ζ‖ = 15 ∧ roundMap T j t₀ σ ζ π = x) ∧
      Disjoint R (g '' (Icc 0 1 ×ˢ {0})) ∧ (g '' (Ioo 0 1 ×ˢ Ioo (-1) 0) ∩ R).Nonempty ∧
      (R ∩ g '' (Ioo 0 1 ×ˢ Ioo 0 1)).Nonempty := by
  have hn : ∀ θ : ℝ,
      ‖-10 * Complex.I * ((0 + 3 * (1 / 2) : ℝ) * Complex.exp (θ * Complex.I))‖ = 15 := fun θ => by
    rw [norm_mul, norm_mul_exp (by norm_num)]
    norm_num
  have hmid : ∀ u : ℝ, g (1 / 2, u) = roundMap T j t₀ σ
      (-10 * Complex.I * ((0 + 3 * (1 / 2) : ℝ) * Complex.exp ((ε * u : ℝ) * Complex.I))) π :=
    fun u => hg.apply_eq (1 / 2, u) (by norm_num) (by norm_num)
  have hε := hg.pos
  have hε1 := hg.le_one
  have hre : ∀ {ζ : ℂ} {r : ℝ}, ‖ζ‖ ≤ r → r ≤ 36 → |ζ.re| ≤ 36 ∧ -40 ≤ ζ.im := fun {ζ r} h1 h2 =>
    ⟨(Complex.abs_re_le_norm ζ).trans (h1.trans h2),
      by linarith [abs_le.1 ((Complex.abs_im_le_norm ζ).trans (h1.trans h2))]⟩
  refine ⟨(fun θ : ℝ => roundMap T j t₀ σ
    (-10 * Complex.I * ((0 + 3 * (1 / 2) : ℝ) * Complex.exp (θ * Complex.I))) π) '' Ioo 0 (2 * π),
    isPreconnected_Ioo.image _ (Continuous.continuousOn ((continuous_roundMap T j t₀ σ).comp
      (f := fun θ : ℝ => ((-10 * Complex.I * ((0 + 3 * (1 / 2) : ℝ) * Complex.exp (θ * Complex.I)),
        π) : ℂ × ℝ)) (by fun_prop))), ?_, disjoint_left.2 ?_, ?_, ?_⟩
  · rintro _ ⟨θ, -, rfl⟩
    exact ⟨_, hn θ, rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩ ⟨⟨s, u⟩, ⟨hs, hu⟩, h1⟩
    obtain rfl : u = 0 := hu
    have h2 := hg.mem_of_eq (s, 0) ⟨hs, by norm_num⟩ _ (by rw [hn]; norm_num) (by rw [hn]; norm_num)
      h1
    have hs0 : 0 ≤ 0 + 3 * s := by linarith [hs.1]
    have hs2 :
        ‖-10 * Complex.I * ((0 + 3 * s : ℝ) * Complex.exp ((ε * 0 : ℝ) * Complex.I))‖ ≤ 20 := by
      rw [norm_mul, norm_mul_exp hs0]
      norm_num
      linarith [h2.2]
    rw [hg.apply_eq (s, 0) h2.1 h2.2, polarStrip] at h1
    have h3 := hre (hn θ).le (by norm_num)
    have h4 := hre hs2 (by norm_num)
    have h5 := mul_left_cancel₀ (by simp) (eq_of_roundMap_eq hσ hσ1 h1 h4.1 h4.2 h3.1 h3.2).1
    have h6 := congrArg norm h5
    rw [norm_mul_exp hs0, norm_mul_exp (by norm_num)] at h6
    rw [h6] at h5
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h5)
    have h7 : 0 = θ + k * (2 * π) := by simpa using congrArg Complex.im hk
    have h8 : (-1 : ℝ) < k := by nlinarith [hθ.2, Real.pi_pos]
    have h9 : (k : ℝ) < 0 := by nlinarith [hθ.1, Real.pi_pos]
    have h10 : (-1 : ℤ) < k := by exact_mod_cast h8
    have h11 : k < 0 := by exact_mod_cast h9
    omega
  · refine ⟨g (1 / 2, -(1 / 2)), ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩, 2 * π - ε / 2,
      ⟨by linarith [Real.pi_gt_three], sub_lt_self _ (div_pos hε zero_lt_two)⟩, ?_⟩
    rw [hmid]
    beta_reduce
    rw [show ((2 * π - ε / 2 : ℝ) : ℂ) * Complex.I =
      ((ε * -(1 / 2) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_periodic]
  · exact ⟨g (1 / 2, 1 / 2), ⟨ε * (1 / 2),
      ⟨mul_pos hε (by norm_num), by linarith [Real.pi_gt_three]⟩,
      (hmid _).symm⟩, _, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- **The strips of an open book with two more binding circles.** -/
theorem IsPairBook.exists_isStripBook [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)
    (hB : IsStripBook o T ρ δ F) (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1)
    (hF : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ ζ θ, |ζ.re| ≤ 36 → -40 ≤ ζ.im →
      ζ.im ≤ 36 → roundMap T j t₀ σ ζ θ ≠ F i p)
    {r : ℝ → ℝ} {δ₁ δ₂ ε : ℝ} {f g : ℝ × ℝ → M} (hf : IsPairStrip T j t₀ σ T' ρ' a b r δ₁ f)
    (hg : IsRadialStrip T j t₀ σ T' ρ' ε δ₂ g)
    {m : ℕ} (hm : n' = n + 2 ∧ Surface.IsOfType ↥((⋃ i, range (L' i)) ∪ {q | ρ' q = -1}) m n' 0)
    (hd : d + 1 = 2 * m + n) :
    ∃ μ ν δ' : ℝ, 0 < μ ∧ μ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 ∧ IsStripBook o T' ρ' δ'
      (Fin.cons f (Fin.cons (fun p => g (p.1, μ * p.2)) fun i p => F i (p.1, ν * p.2)) :
        Fin (d + 2) → ℝ × ℝ → M) := by
  have hre : ∀ {ζ : ℂ} {r : ℝ}, ‖ζ‖ ≤ r → r ≤ 36 → |ζ.re| ≤ 36 ∧ -40 ≤ ζ.im ∧ ζ.im ≤ 36 :=
    fun {ζ r} h1 h2 => ⟨(Complex.abs_re_le_norm ζ).trans (h1.trans h2), by
      constructor <;> linarith [abs_le.1 ((Complex.abs_im_le_norm ζ).trans (h1.trans h2))]⟩
  have hF0 : ∀ {ζ : ℂ} {r : ℝ}, ‖ζ‖ ≤ r → r ≤ 36 → ∀ θ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      roundMap T j t₀ σ ζ θ ≠ F i p := fun {ζ r} h1 h2 θ i p hp =>
    hF i p hp ζ θ (hre h1 h2).1 (hre h1 h2).2.1 (hre h1 h2).2.2
  have hline : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (by norm_num)
  obtain ⟨δ₀, hF'⟩ := h.isStripSystem hB.isStripSystem fun i p hp ζ θ hζ =>
    hF0 hζ (by norm_num) θ i p hp
  -- the strips are disjoint
  have hgF : ∀ i, Disjoint (F i '' (Icc 0 1 ×ˢ {0})) (g '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    refine fun i => disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h1⟩
    obtain ⟨ζ, θ, h2, h3, h4, h5, -⟩ := hg.exists_eq q hq
    exact hF i p (hline hp) ζ θ h2 h3 h4 (h5.symm.trans h1)
  have hfF : ∀ i, Disjoint (F i '' (Icc 0 1 ×ˢ {0})) (f '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    refine fun i => disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h1⟩
    obtain ⟨ζ, h2, h3⟩ := hf.exists_eq h hq
    exact hF0 h2 (by norm_num) _ i p (hline hp) (h3.symm.trans h1)
  have hfg : Disjoint (g '' (Icc 0 1 ×ˢ Icc (-1) 1)) (f '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h1⟩
    obtain ⟨ζ, h2, h3⟩ := hf.exists_eq h hq
    obtain ⟨ζ', θ, h4, h5, -, h6, h7⟩ := hg.exists_eq p hp
    rw [h3, h6] at h1
    have h8 := hre h2 (by norm_num)
    obtain ⟨rfl, h9⟩ := eq_of_roundMap_eq hσ hσ1 h1 h8.1 h8.2.1 h4 h5
    obtain ⟨x, ψ, -, hψ, -, rfl⟩ := h7 (h2.trans (by norm_num))
    obtain ⟨k, hk⟩ := h9 (by
      have := abs_le.1 ((Complex.abs_im_le_norm ζ).trans h2)
      exact (lt_of_lt_of_le (by norm_num) this.1).ne')
    have h10 := abs_le.1 hψ
    have h11 : (-1 : ℝ) < k := by nlinarith [hq.2.1, Real.pi_pos]
    have h12 : (k : ℝ) < 0 := by nlinarith [hq.2.2, Real.pi_pos]
    have h13 : (-1 : ℤ) < k := by exact_mod_cast h11
    have h14 : k < 0 := by exact_mod_cast h12
    omega
  -- the system of all strips
  have hthin : ∀ (ν : ℝ) (F : ℝ × ℝ → M),
      (fun p : ℝ × ℝ => F (p.1, ν * p.2)) '' (Icc 0 1 ×ˢ {0}) = F '' (Icc 0 1 ×ˢ {0}) := by
    refine fun ν F => image_congr ?_
    rintro ⟨s, u⟩ ⟨-, hu⟩
    obtain rfl : u = 0 := hu
    rw [mul_zero]
  obtain ⟨δ₃, μ₁, hμ₁, hμ₁1, hS₁⟩ := exists_isStripSystem_cons hF' hg.isStripSystem hgF
  obtain ⟨δ₄, μ₂, hμ₂, hμ₂1, hS₂⟩ := exists_isStripSystem_cons hS₁ hf.isStripSystem (Fin.cases
    (hfg.mono_left (image_mono hline)) fun i => (hthin μ₁ (F i)).symm ▸ hfF i)
  set G : Fin (d + 2) → ℝ × ℝ → M :=
    Fin.cons f (Fin.cons (fun p => g (p.1, μ₂ * p.2)) fun i p => F i (p.1, μ₁ * μ₂ * p.2))
  have hS : IsStripSystem ρ' T' δ₄ G := by
    convert hS₂ using 1
    refine congrArg (Fin.cons (α := fun _ => ℝ × ℝ → M) f) (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact funext fun p => by simp only [Fin.cons_succ, mul_assoc]
  have hlines : ⋃ i, G i '' (Icc 0 1 ×ˢ {0}) = ((⋃ i, F i '' (Icc 0 1 ×ˢ {0})) ∪
      g '' (Icc 0 1 ×ˢ {0})) ∪ f '' (Icc 0 1 ×ˢ {0}) := by
    ext x
    simp only [G, mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, hthin, mem_union]
    tauto
  have hsm := h.isTurnedBook.isOpenBook.1
  have hρ := h.isTurnedBook.angle_tube
  have hc : IsPreconnected (openPage L' ρ' \ ⋃ i, G i '' (Icc 0 1 ×ˢ {0})) := by
    rw [hlines, ← Set.sdiff_sdiff, ← Set.sdiff_sdiff]
    have hbox : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Ioo 0 1 ×ˢ Icc (-1) 1 :=
      prod_mono_right Ioo_subset_Icc_self
    have hbox' : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hX : IsPreconnected (openPage L' ρ' \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0})) := by
      refine h.isPreconnected_openPage_sdiff hT hσ hσ1 (disjoint_left.2 ?_)
        hB.isPreconnected_openPage_sdiff
      rintro x hx ⟨ζ, hζ, θ, rfl⟩
      obtain ⟨i, p, hp, h1⟩ := mem_iUnion.1 hx
      exact hF0 (mem_ball_zero_iff.1 hζ).le (by norm_num) θ i p (hline hp) h1.symm
    obtain ⟨R, hR, hR1, hR2, hR3, hR4⟩ := hg.exists_ring hσ hσ1
    have hX' : IsPreconnected ((openPage L' ρ' \ ⋃ i, F i '' (Icc 0 1 ×ˢ {0})) \
        g '' (Icc 0 1 ×ˢ {0})) := by
      refine isPreconnected_sdiff_of_joined o hsm hρ hX sdiff_subset hg.isStripSystem
        (fun p hp => ⟨hg.isStripSystem.mem_page () p (hbox hp), fun h1 => ?_⟩) hR
        (subset_sdiff.2 ⟨fun x hx => ?_, hR2⟩) hR3 hR4
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        exact disjoint_left.1 (hgF i) hi ⟨p, hbox' hp, rfl⟩
      · obtain ⟨ζ, hζ, rfl⟩ := hR1 x hx
        have h1 := pairFunction_of_le (ζ := ζ) (by rw [hζ]; norm_num)
        rw [hζ] at h1
        norm_num at h1
        obtain ⟨h2, h3⟩ := bounds_of_norm_le (ζ := ζ) (by rw [hζ]; norm_num)
        refine ⟨(h.roundMap_mem_openPage_iff hT hσ hσ1 h2 h3 (by rw [h1]; norm_num)).2 ?_,
          fun h2 => ?_⟩
        · rw [Complex.exp_pi_mul_I, h1]
          norm_num
        · obtain ⟨i, p, hp, h3⟩ := mem_iUnion.1 h2
          exact hF0 hζ.le (by norm_num) _ i p (hline hp) h3.symm
    refine isPreconnected_sdiff_of_end o hsm hρ hX' (sdiff_subset.trans sdiff_subset)
      hf.isStripSystem (fun p hp => ⟨⟨hf.isStripSystem.mem_page () p (hbox hp), fun h1 => ?_⟩,
        fun h1 => ?_⟩) (b := b) ?_ ?_ (K := (⋃ i, F i '' (Icc 0 1 ×ˢ {0})) ∪ g '' (Icc 0 1 ×ˢ {0}))
      ?_ ?_ (Set.sdiff_sdiff.ge)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 (hfF i) hi ⟨p, hbox' hp, rfl⟩
    · exact disjoint_left.1 hfg (image_mono hline h1) ⟨p, hbox' hp, rfl⟩
    · exact ⟨_, (hf.apply_zero 0 (by norm_num)).symm⟩
    · rw [hf.apply_one 0 (by norm_num)]
      rintro ⟨t, ht⟩
      exact h.ne (L'.injective' _ _ _ _ ht).1.symm
    · have h1 := isCompact_Icc.prod (isCompact_singleton (x := (0 : ℝ))) (s := Icc (0 : ℝ) 1)
      exact (isClosed_iUnion_of_finite fun i =>
        (h1.image_of_continuousOn ((hF'.continuousOn i).mono hline)).isClosed).union
          (h1.image_of_continuousOn ((hg.isStripSystem.continuousOn ()).mono hline)).isClosed
    · refine disjoint_left.2 ?_
      rintro x hx ⟨t, ht⟩
      rw [h.apply_right] at ht
      rcases hx with hx | ⟨q, hq, rfl⟩
      · obtain ⟨i, p, hp, h1⟩ := mem_iUnion.1 hx
        exact hF0 Complex.norm_I.le (by norm_num) _ i p (hline hp) (ht.trans h1.symm)
      · obtain ⟨ζ, θ, h1, h2, -, h3, h4⟩ := hg.exists_eq q (hline hq)
        rw [h3] at ht
        obtain rfl := (eq_of_roundMap_eq hσ hσ1 ht (by simp) (by norm_num) h1 h2).1
        obtain ⟨x, ψ, -, -, h5, -⟩ := h4 (by simp)
        by_cases h6 : (x : ℂ) * Complex.exp (ψ * Complex.I) = 1
        · simp [h6, pairPoint] at h5
        · exact pairPoint_ne_I h6 h5.symm
  obtain ⟨Q, α, hQ⟩ := exists_isPageCut_of_isPreconnected o hsm hρ hS hm.2 (by omega) hc
  exact ⟨μ₂, μ₁ * μ₂, δ₄, hμ₂, hμ₂1, mul_pos hμ₁ hμ₂, mul_le_one₀ hμ₁1 hμ₂.le hμ₂1,
    by omega, h.isTurnedBook.isOpenBook, h.isTurnedBook.preservesOrientation, hρ, hS, ⟨Q, α, hQ⟩,
    m, by omega, hm.2⟩

end FurtherProofs.ContactClass
