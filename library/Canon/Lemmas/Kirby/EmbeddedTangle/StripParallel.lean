/-
Parallels of closed strands of diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ClosedStrip
import Canon.Lemmas.Kirby.EmbeddedTangle.StripClosure

/-!
# Parallels of closed strips

The closed strip beside the closure of a line leads to a parallel of it.

## Main definitions

* `Kirby.CubeTangle.sideStrands`: the strands beside the closed lines.

## Main results

* `Kirby.CubeTangle.IsStripOf.exists_isParallel`: the parallel.
-/

open Set Function Filter Metric Topology TangleB

noncomputable section

namespace Kirby.CubeTangle

variable {l l' : ℕ} {A A' N X Y : Finset ℝ} {D : ∀ n, KirbyDiagram (l + n + 0) (l' + n + 0)}
  {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η r u : ℝ} {S : Set (ℝ × ℝ × ℝ)} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}
  {p : ℝ × ℝ × ℝ}

theorem isPartMap_stripPart : IsPartMap stripPart :=
  ⟨fun _ h => ⟨half_pos h.1, (half_lt_self h.1).trans h.2.1, h.2.2.1, h.2.2.2.1,
    by simp only [stripPart]; linarith [h.2.2.2.2.1],
    by simp only [stripPart]; linarith [h.2.2.2.2.2]⟩, 1 / 2, 0, 1 / 4, 1 / 2, by norm_num,
    by norm_num, fun q => Prod.ext (by simp [stripPart, div_eq_inv_mul])
      (Prod.ext rfl (by simp only [stripPart]; ring))⟩

/-! ### The strands beside the closed lines -/

theorem isClosed_outerStrands (A A' N : Finset ℝ) : IsClosed (outerStrands A A' N) := by
  have h : ∀ (a b : ℝ) (F : Finset ℝ), IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc a b ∧
      (2 * p.1 ∈ F ∨ p.1 ∈ N)} := fun a b F => (isClosed_Icc.preimage (by fun_prop)).inter
    ((F.finite_toSet.isClosed.preimage (by fun_prop :
      Continuous fun p : ℝ × ℝ × ℝ => 2 * p.1)).union
      (N.finite_toSet.isClosed.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1)))
  exact (isClosed_eq (by fun_prop) continuous_const).inter ((h _ _ _).union (h _ _ _))

/-- The strands beside the closed lines of a strip: vertical strands over `N` on the right, the
strands beside the strip, and their continuations. -/
def sideStrands (A A' N : Finset ℝ) (S : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  outerStrands A A' N ∪ stripPart '' S ∪
    {p | p.1 ∈ N ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4)}

namespace IsStripOf

variable (h : IsStripOf D A ∅ A' ∅ q η S 𝒟)

include h

/-- The strands and the disks beside a strip are those of a Kirby tangle. -/
theorem exists_eq : ∃ (X Y : Finset ℝ) (K : CubeTangle X Y), K.undotted = S ∧ K.disks = 𝒟 ∧
    Disjoint K.dotted (q '' stripAt (3 / 8) η) := by
  obtain ⟨K, h1, h2, h3, -⟩ := h.exists_hasClass ∅ (by simp)
  exact ⟨_, _, K, by simpa using h1, h2, h3⟩

theorem isClosed_sideStrands : IsClosed (sideStrands A A' N S) := by
  obtain ⟨_, _, K, hK, -⟩ := h.exists_eq
  exact ((isClosed_outerStrands A A' N).union (hK ▸ (K.isCompact_undotted.image
      isPartMap_stripPart.exists_inverse.1.continuous).isClosed)).union
    ((N.finite_toSet.isClosed.preimage continuous_fst).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage (by fun_prop))))

/-- The strands beside the closed lines do not meet them. -/
theorem disjoint_sideStrands (hA : AreEnds l 0 A ∅) (hA' : AreEnds l' 0 A' ∅)
    (hu : |u - 3 / 8| < η) (hN : ∀ x ∈ N, 1 - u / 2 < x) :
    Disjoint (sideStrands A A' N S) (closedLine q u) := by
  refine disjoint_union_left.2 ⟨h.disjoint_closedLine hA hA' hu hN, ?_⟩
  obtain ⟨hu', hs⟩ := mem_Ioo_of_abs_lt h.isFlatStrip hu
  rw [Set.disjoint_left]
  rintro ⟨x, y, z⟩ ⟨h1, h2, h3⟩ h4
  have hx := hN x h1
  obtain ⟨p, hp, e⟩ | ⟨h5, -⟩ | h5 | h5 := mem_closedLine.1 h4
  · have := (h.isFlatStrip.mem p (hs hp)).1.2
    rw [e] at this
    simp only at this
    linarith [hu'.2]
  · linarith
  · linarith [(fst_mem_Icc_of_mem_bentLine (by linarith [hu'.2]) h5).1.2]
  · linarith [(fst_mem_Icc_of_mem_bentLine (by linarith [hu'.2]) h5).1.2]

end IsStripOf

/-! ### The parallel -/

/-- The points of a closed line in the place of the strip lie on the strip. -/
theorem mem_of_stripPart_mem_closedLine {u : ℝ} (hq : IsFlatStrip q (3 / 8) η)
    (hu : |u - 3 / 8| < η) {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox 1 1)
    (h : stripPart p ∈ closedLine q u) : p ∈ q '' ({u} ×ˢ Icc 0 1) := by
  obtain ⟨hu', -⟩ := mem_Ioo_of_abs_lt hq hu
  obtain ⟨x, y, z⟩ := p
  obtain h | ⟨h, -⟩ | h | h := mem_closedLine.1 h
  · convert h using 1
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))
  · linarith [hu'.2, hp.2.1]
  · have := snd_snd_nonneg_of_mem_bentLine (by linarith [hu'.2]) h
    simp only at this
    linarith [hp.2.2.2.2.2]
  · have := snd_snd_nonneg_of_mem_bentLine (by linarith [hu'.2]) h
    simp only at this
    linarith [hp.2.2.2.2.1]

/-- **The parallel of a closed line.**  The annulus is parametrised on the right of the strip, round
the height `5 / 8`, by the height. -/
theorem IsStripOf.exists_isParallel (h : IsStripOf D A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) (hr : 0 < r) (hη : 4 * r < η) (hN : ∀ x ∈ N, 13 / 16 + 2 * r < x)
    {K : CubeTangle X Y} (hC : K.undotted = sideStrands A A' N S ∪ closedLine q (3 / 8))
    (hd : K.disks = (stripPart '' ·) '' 𝒟) : ∃ a : ℝ × ℝ → ℝ × ℝ × ℝ, K.IsParallel a ∧
      (range fun t => a (t, 1)) = closedLine q (3 / 8 - 4 * r) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        a (t, u) = (13 / 16 + 2 * r * u, 0, 5 / 8 + 2 * (1 / 64) * t)) ∧
      ∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, 1 / 2 < (a (t, u)).1 →
        2 * (1 / 64) ≤ |(a (t, u)).2.2 - 5 / 8| := by
  have hq := h.isFlatStrip
  have hη₀ : |(3 / 8 : ℝ) - 3 / 8| < η := by simpa using hq.pos
  obtain ⟨_, _, K₀, hK₀, hd₀, hdot⟩ := h.exists_eq
  obtain ⟨a, σ, ha, hper, hline, hbox, hout, hstrip⟩ := exists_annulus (r := r) (d := 5 / 8)
    (h := 1 / 64) hq hr hη.le (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a, ?_, by simpa using hline 1 ⟨zero_le_one, le_rfl⟩, hbox, hout⟩
  have hu4 : ∀ u ∈ Icc (0 : ℝ) 1, |3 / 8 - 4 * r * u - 3 / 8| < η ∧
      ∀ x ∈ N, 1 - (3 / 8 - 4 * r * u) / 2 < x := fun u hu => by
    have h1 : 0 ≤ 4 * r * u := mul_nonneg (by linarith) hu.1
    have h2 : 4 * r * u ≤ 4 * r := mul_le_of_le_one_right (by linarith) hu.2
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg h1]
    exact ⟨by linarith, fun x hx => by linarith [hN x hx]⟩
  have h0 : (range fun t => a (t, 0)) = closedLine q (3 / 8) := by
    simpa using hline 0 ⟨le_rfl, zero_le_one⟩
  have himage : ∀ p ∈ a '' (univ ×ˢ Icc 0 1), ∃ u ∈ Icc (0 : ℝ) 1,
      p ∈ closedLine q (3 / 8 - 4 * r * u) := by
    rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
    exact ⟨u, hu, hline u hu ▸ mem_range_self t⟩
  have hdot' : Disjoint K.dotted (a '' (univ ×ˢ Icc 0 1)) := by
    rw [dotted_eq_image isPartMap_stripPart.exists_inverse.1 isPartMap_stripPart.injective
      isPartMap_stripPart.injective_fderiv (hd.trans (by rw [hd₀])), Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hs'
    obtain ⟨u, hu, h1⟩ := himage _ hs'
    obtain ⟨Δ, hΔ, h2⟩ := K₀.dotted_subset hs
    exact hdot.notMem_of_mem_left hs (image_mono (mem_Ioo_of_abs_lt hq (hu4 u hu).1).2
      (mem_of_stripPart_mem_closedLine hq (hu4 u hu).1 (subset_openBox_of_mem_disks hΔ h2) h1))
  -- the disks
  have hdisk : ∀ Δ ∈ K.disks, ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∈ Δ →
      (∀ q ∈ Δ, q.2.2 = (a (t, u)).2.2) ∧ (fderiv ℝ a (t, u) (1, 0)).2.2 ≠ 0 ∧
        ∀ v ∈ Icc (0 : ℝ) 1, a (t, v) ∈ Δ := by
    rw [hd]
    rintro _ ⟨Δ, hΔ, rfl⟩ t u hu ⟨s, hs, e⟩
    have h1 := subset_openBox_of_mem_disks (hd₀.superset hΔ) hs
    obtain ⟨h2, h3, h4, h5⟩ := hstrip t u hu (by
        rw [← e]
        simp only [stripPart]
        linarith [h1.2.1]) (by
      rw [← e]
      exact ⟨by simp only [stripPart]; linarith [h1.2.2.2.2.1], by
        simp only [stripPart]; linarith [h1.2.2.2.2.2]⟩)
    have h6 := h5.self_of_nhds
    obtain rfl := isPartMap_stripPart.injective (e.trans (h6 u hu))
    have h7 : ∀ v ∈ Icc (0 : ℝ) 1, 3 / 8 - 4 * r * v ∈ Icc (3 / 8 - η) (3 / 8 + η) := fun v hv =>
      ⟨by linarith [(abs_lt.1 (hu4 v hv).1).1], by linarith [(abs_lt.1 (hu4 v hv).1).2]⟩
    obtain ⟨h8, h9, h10⟩ := h.crosses Δ hΔ (3 / 8 - 4 * r * u, σ t)
      ⟨h7 u hu, Ioo_subset_Icc_self h2⟩ hs
    have h14 : ∀ v ∈ Icc (0 : ℝ) 1, q (3 / 8 - 4 * r * v, σ t) ∈ Δ := fun v hv => h10 _ (h7 v hv)
    refine ⟨?_, ?_, fun v hv => h6 v hv ▸ mem_image_of_mem _ (h14 v hv)⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [h6 u hu, stripPart, stripPart, h9 w hw, h9 _ hs]
    · have h11 : HasDerivAt (fun t => a (t, u)) (fderiv ℝ a (t, u) (1, 0)) t :=
        (ha.1.differentiable (by simp) (t, u)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))
      have h12 : (fun t => (a (t, u)).2.2) =ᶠ[𝓝 t] fun t => 1 / 2 + σ t / 4 := by
        filter_upwards [h5, (continuousAt_const.prodMk h3.continuousAt).eventually h8]
          with t' h13 h14
        rw [h13 u hu, stripPart, h14]
      have h13 : HasDerivAt (fun t => (a (t, u)).2.2) (fderiv ℝ a (t, u) (1, 0)).2.2 t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h11
      rw [h13.unique (((h3.hasDerivAt.div_const 4).const_add _).congr_of_eventuallyEq h12)]
      exact div_ne_zero h4 four_ne_zero
  refine ⟨ha, hper, ?_, ?_, hdot', fun i w hw t u hu e => ?_⟩
  · rw [h0]
    exact closedLine_mem_closedComponents hq hη₀ h.isClosed_sideStrands
      (h.disjoint_sideStrands hA hA' hη₀ fun x hx => by linarith [hN x hx]) hC
  · rw [h0, hC]
    refine Subset.antisymm ?_ fun p hp => ⟨Or.inr hp, ?_⟩
    · rintro p ⟨hp | hp, hp'⟩
      · obtain ⟨u, hu, h1⟩ := himage p hp'
        exact absurd h1
          ((h.disjoint_sideStrands hA hA' (hu4 u hu).1 (hu4 u hu).2).notMem_of_mem_left hp)
      · exact hp
    · rw [← h0] at hp
      obtain ⟨t, rfl⟩ := hp
      exact ⟨(t, 0), ⟨trivial, by simp⟩, rfl⟩
  · have hΔ : K.toKirbyTangle.disk i '' closedBall 0 1 ∈ K.disks := mem_range_self i
    obtain ⟨h1, h2, h3⟩ := hdisk _ hΔ t u hu ⟨w, hw, e⟩
    refine ⟨notMem_range_fderiv_disk (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun e' => ?_) h2
      (e ▸ h1), h3⟩
    exact disjoint_left.1 hdot' (mem_iUnion.2 ⟨i, w, mem_sphere_zero_iff_norm.2 e', e⟩)
      ⟨(t, u), ⟨trivial, hu⟩, rfl⟩

end Kirby.CubeTangle

end
