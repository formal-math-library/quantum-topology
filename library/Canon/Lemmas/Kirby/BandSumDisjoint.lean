/-
The two knots of a band sum are disjoint.
-/
import Canon.Kirby.BandSum
import Canon.Lemmas.Kirby.BandSumArcs

/-!
# The two knots of a band sum are disjoint

A band from `K₁` to `K₂` meets the two knots in its opposite edges.  If one knot `K` contains `K₁`
and `K₂` except for the open edges of the band, then `K₁` and `K₂` are disjoint: their common
points are open and closed in `K`, and `K` passes through the corners of the band, which lie on one
of them only.  So the condition that the knots of a band sum are disjoint follows from the others.

## Main results

* `Kirby.eventually_mem_range_of_eventually_mem`: a simple closed curve that runs inside another
  one near a parameter covers it there.
* `Kirby.IsBand.disjoint_carrier`: the two knots are disjoint.
-/

open scoped Manifold
open Set

namespace Kirby

/-- A simple closed curve `L` that runs inside the simple closed curve `K` near a parameter covers
`K` near the same point. -/
theorem eventually_mem_range_of_eventually_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    {K L : ℝ → X} (hK : Continuous K) (hKp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hL : Continuous L)
    (hLi : ∀ s t, L s = L t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) {s t : ℝ} (hst : K s = L t)
    (hmem : ∀ᶠ t' in nhds t, L t' ∈ range K) : ∀ᶠ s' in nhds s, K s' ∈ range L := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 hmem
  -- a short arc of `L` around the parameter
  set ε := min (δ / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (half_pos hδ) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let e : ℝ → X := fun x => L (t + (2 * x - 1) * ε)
  have he : Continuous e := hL.comp (by fun_prop)
  have hei : InjOn e (Icc 0 1) := fun x hx y hy hxy => by
    obtain ⟨k, hk⟩ := hLi _ _ hxy
    have h2 : 2 * (x - y) * ε = k * (2 * Real.pi) := by linarith
    have hπ := Real.two_le_pi
    have h1 : |2 * (x - y) * ε| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hε0, abs_mul, abs_two]
      have : |x - y| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
      nlinarith [abs_nonneg (x - y)]
    rcases lt_trichotomy (2 * (x - y) * ε) 0 with h0 | h0 | h0
    · exact absurd h2 (ne_int_mul_two_pi_of_neg (abs_lt.1 h1).1 h0 k)
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact absurd h0 hε0.ne'
    · exact absurd h2 (ne_int_mul_two_pi_of_pos h0 (abs_lt.1 h1).2 k)
  obtain ⟨s₁, s₂, -, -, hin, hout⟩ := exists_arc_of_injOn hK hKp hKi he.continuousOn hei
    fun x hx => h _ (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε0]
      have : |2 * x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith)
  -- the parameter of `K`, moved into one period
  obtain ⟨_, hs', k, rfl⟩ :
      ∃ s' ∈ Ico s₁ (s₁ + 2 * Real.pi), ∃ k : ℤ, s' = s + k * (2 * Real.pi) := by
    refine ⟨toIcoMod Real.two_pi_pos s₁ s, toIcoMod_mem_Ico _ _ _,
      -toIcoDiv Real.two_pi_pos s₁ s, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  have hKk : ∀ x, K (x + k * (2 * Real.pi)) = K x := fun x => (hKp.int_mul k) x
  have hs₂ : s₂ < s + k * (2 * Real.pi) := by
    by_contra hle
    refine hout _ ⟨hs'.1, not_lt.1 hle⟩ ⟨1 / 2, by norm_num, ?_⟩
    change L (t + (2 * (1 / 2) - 1) * ε) = _
    rw [hKk, hst]
    norm_num
  have hnear : ∀ᶠ x in nhds s, x + k * (2 * Real.pi) ∈ Ioo s₂ (s₁ + 2 * Real.pi) :=
    (continuous_id.add continuous_const).continuousAt.eventually_mem (Ioo_mem_nhds hs₂ hs'.2)
  filter_upwards [hnear] with x hx
  obtain ⟨y, -, hy⟩ := hin _ (Ioo_subset_Icc_self hx)
  exact ⟨_, hy.trans (hKk x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two knots with a band between them are disjoint if a third knot contains both of them except for
the open edges of the band. -/
theorem IsBand.disjoint_carrier {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1} (hb : IsBand b K₁ K₂)
    (h₁ : K₁.carrier \ b '' {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1} ⊆ K.carrier)
    (h₂ : K₂.carrier \ b '' {p | p.1 = 1 ∧ p.2 ∈ Ioo 0 1} ⊆ K.carrier) :
    Disjoint K₁.carrier K₂.carrier := by
  have := K.t2Space
  have hrange : ∀ L : Knot.Link I M 1, L.carrier = range (L 0) := fun L => iSup_unique _
  have hcont : ∀ L : Knot.Link I M 1, Continuous (L 0) := fun L => (L.contMDiff' 0).continuous
  have hinj : ∀ (L : Knot.Link I M 1) (s t), L 0 s = L 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun L s t h => (L.injective' 0 0 s t h).2
  have hclosed : ∀ L : Knot.Link I M 1, IsClosed L.carrier := fun L => by
    rw [hrange, ← (L.periodic' 0).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image (hcont L)).isClosed
  -- the band contains no common point of the two knots
  have hsq : IsClosed (b '' Icc 0 1) := (isCompact_Icc.image hb.1.continuous).isClosed
  have hoff : ∀ x ∈ K₁.carrier, x ∈ K₂.carrier → x ∉ b '' Icc 0 1 := by
    rintro _ hx₁ hx₂ ⟨p, hp, rfl⟩
    exact zero_ne_one (((hb.2.2.2.1 p hp).1 hx₁).symm.trans ((hb.2.2.2.2 p hp).1 hx₂))
  have he : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → b '' {p | p.1 = s ∧ p.2 ∈ Ioo 0 1} ⊆ b '' Icc 0 1 :=
    fun s h0 h1 => image_mono fun p hp =>
      ⟨⟨hp.1.symm ▸ h0, hp.2.1.le⟩, ⟨hp.1.trans_le h1, hp.2.2.le⟩⟩
  -- so `K` runs along both knots near such a point
  have hopen : IsOpen {s | K 0 s ∈ K₁.carrier ∧ K 0 s ∈ K₂.carrier} := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have key : ∀ (L : Knot.Link I M 1) (e : Set M), e ⊆ b '' Icc 0 1 → L.carrier \ e ⊆ K.carrier →
        K 0 s ∈ L.carrier → ∀ᶠ x in nhds s, K 0 x ∈ L.carrier := by
      intro L e he hL hsL
      rw [hrange] at hsL ⊢
      obtain ⟨t, ht⟩ := hsL
      refine eventually_mem_range_of_eventually_mem (hcont K) (K.periodic' 0) (hinj K) (hcont L)
        (hinj L) ht.symm ?_
      filter_upwards [(hcont L).continuousAt.eventually_mem
        (hsq.isOpen_compl.mem_nhds (ht ▸ hoff _ hs.1 hs.2))] with x hx
      exact hrange K ▸ hL ⟨hrange L ▸ mem_range_self x, fun h => hx (he h)⟩
    filter_upwards [key K₁ _ (he 0 le_rfl zero_le_one) h₁ hs.1,
      key K₂ _ (he 1 zero_le_one le_rfl) h₂ hs.2] with x hx hx' using ⟨hx, hx'⟩
  refine disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨s, rfl⟩ : x ∈ range (K 0) :=
    hrange K ▸ h₁ ⟨hx₁, fun h => hoff x hx₁ hx₂ (he 0 le_rfl zero_le_one h)⟩
  have huniv := IsClopen.eq_univ ⟨((hclosed K₁).preimage (hcont K)).inter
    ((hclosed K₂).preimage (hcont K)), hopen⟩ ⟨s, hx₁, hx₂⟩
  -- a corner of the band lies on `K`, but on one of the two knots only
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨u, hu⟩ : b 0 ∈ range (K 0) := hrange K ▸ h₁ ⟨(hb.2.2.2.1 0 h0).2 rfl, by
    rintro ⟨p, hp, hpb⟩
    exact hp.2.1.ne (congrArg Prod.snd (hb.2.1 ⟨⟨hp.1.ge, hp.2.1.le⟩,
      ⟨hp.1.trans_le zero_le_one, hp.2.2.le⟩⟩ h0 hpb)).symm⟩
  have hu' : u ∈ K 0 ⁻¹' K₁.carrier ∩ K 0 ⁻¹' K₂.carrier := huniv ▸ mem_univ u
  exact hoff _ hu'.1 hu'.2 ⟨0, h0, hu.symm⟩

end Kirby
