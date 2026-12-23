/-
The components of the zeros of a complex function after half twists.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Zeros

/-!
# The components after half twists

An odd number of half twists of two strands of zeros that belong to different components joins
these components.

## Main results

* `HalfTwist.card_le_of_cover`: a link covered by connected subsets has no more components than
  these.
* `HalfTwist.exists_cover_of_odd`: the connected sets after an odd number of half twists.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A link that is covered by connected subsets has no more components than these. -/
theorem card_le_of_cover [T2Space M] {k : ℕ} (K : Knot.Link (𝓡 3) M k) {ι : Type*} (J : Finset ι)
    {S : ι → Set M} (hS : ∀ j, IsPreconnected (S j)) (hsub : ∀ j, S j ⊆ K.carrier)
    (hcov : K.carrier ⊆ ⋃ j ∈ J, S j) : k ≤ J.card := by
  have hmem : ∀ i, ∃ j ∈ J, K i 0 ∈ S j := fun i => by
    simpa using hcov (mem_iUnion.2 ⟨i, 0, rfl⟩)
  choose f hfJ hf using hmem
  have hcomp : ∀ i, IsCompact (range (K i)) := fun i => by
    rw [← (K.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (K.contMDiff i).continuous
  rw [← Fintype.card_fin k, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun i _ => hfJ i) fun i _ i' _ he => ?_
  by_contra hne
  obtain ⟨x, -, ⟨u, rfl⟩, hx⟩ := isPreconnected_closed_iff.1 (hS (f i)) (range (K i))
    (⋃ l ∈ (Finset.univ.erase i : Finset (Fin k)), range (K l)) (hcomp i).isClosed
    ((Finset.univ.erase i).isCompact_biUnion fun l _ => hcomp l).isClosed
    (fun x hx => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hsub _ hx)
      by_cases hli : l = i
      · exact Or.inl (hli ▸ hl)
      · exact Or.inr (mem_iUnion₂.2 ⟨l, by simp [hli], hl⟩))
    ⟨K i 0, hf i, 0, rfl⟩
    ⟨K i' 0, he ▸ hf i', mem_iUnion₂.2 ⟨i', by simp [Ne.symm hne], 0, rfl⟩⟩
  obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.1 hx
  exact (Finset.ne_of_mem_erase hl) (K.injective hv).1

section Strand

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {Φ : ℝ × ℂ → M} {ε : ℝ} {e : ℂ} {j : Fin n} {t c : ℝ}

/-- The part of a component outside a strand. -/
def outerArc (L : Knot.Link (𝓡 3) M n) (j : Fin n) (t c ε : ℝ) : Set M :=
  L j '' Icc (t + c * (ε / 2)) (t - c * (ε / 2) + 2 * Real.pi)

/-- A strand in a chart turns at most half round the component. -/
theorem mul_le_pi_of_strand (hinj : InjOn Φ (box ε)) (he : ‖e‖ = 1) (hc : 0 < c)
    (h : ∀ u, |u| < ε → Φ (u, e) = L j (t + c * u)) : c * ε ≤ Real.pi := by
  by_contra! hn
  have h1 : |Real.pi / c| < ε := by
    rw [abs_of_pos (div_pos Real.pi_pos hc), div_lt_iff₀ hc]
    linarith
  have hb : ∀ u, |u| < ε → ((u, e) : ℝ × ℂ) ∈ box ε := fun u hu =>
    ⟨abs_lt.1 hu, mem_ball_zero_iff.2 (by rw [he]; norm_num)⟩
  have h2 : Φ (Real.pi / c, e) = Φ (-(Real.pi / c), e) := by
    rw [h _ h1, h _ (by rwa [abs_neg]), ← L.periodic j (t + c * -(Real.pi / c))]
    congr 1
    field_simp
    ring
  have h3 := congrArg Prod.fst (hinj (hb _ h1) (hb _ (by rwa [abs_neg])) h2)
  have h4 := div_pos Real.pi_pos hc
  dsimp only at h3
  linarith

/-- A point of a component off the strand lies on the outer arc. -/
theorem mem_outerArc (hc : 0 < c) {z : M} (hz : z ∈ range (L j))
    (hn : ∀ u, |u| < ε / 2 → z ≠ L j (t + c * u)) : z ∈ outerArc L j t c ε := by
  obtain ⟨τ, rfl⟩ := hz
  obtain ⟨τ', hτ, he⟩ := (L.periodic j).exists_mem_Ico Real.two_pi_pos τ (t + c * (ε / 2))
  refine ⟨τ', ⟨hτ.1, ?_⟩, he.symm⟩
  by_contra! h
  refine hn ((τ' - 2 * Real.pi - t) / c) ?_ ?_
  · rw [abs_lt, lt_div_iff₀ hc, div_lt_iff₀ hc]
    constructor <;> linarith [hτ.2]
  · rw [he, ← L.periodic j (t + _)]
    congr 1
    field_simp
    ring

/-- The outer arc misses the strand. -/
theorem ne_of_mem_outerArc (hc : 0 < c) {z : M} (hz : z ∈ outerArc L j t c ε) {u : ℝ}
    (hu : |u| < ε / 2) : z ≠ L j (t + c * u) := by
  obtain ⟨τ, hτ, rfl⟩ := hz
  intro h
  obtain ⟨-, k, hk⟩ := L.injective h
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have h3 : -(c * (ε / 2)) < c * u := by nlinarith
  have h4 : c * u < c * (ε / 2) := by nlinarith
  have h5 : (0 : ℝ) < k := by
    by_contra! h5
    nlinarith [hτ.1, Real.pi_pos]
  have h6 : (k : ℝ) < 1 := by
    by_contra! h6
    nlinarith [hτ.2, Real.pi_pos]
  have h7 : 0 < k := by exact_mod_cast h5
  have h8 : k < 1 := by exact_mod_cast h6
  omega

end Strand

variable [IsManifold (𝓡 3) ∞ M] {m n : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) M n} {π s : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ} {χ a : ℝ → ℝ}

/-- Outside the time of the twists the half turn is trivial or the half turn of the plane. -/
theorem IsTwist.exp_angle (h : IsTwist m ε χ a) {u : ℝ} (hu : ε / 2 ≤ |u|) :
    Complex.exp (a u * Complex.I) = 1 := by
  rcases le_abs.1 hu with hu | hu
  · rw [h.angle_eq _ hu, Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩
  · simp [h.angle_eq_zero _ (show u ≤ -(ε / 2) by linarith)]

/-- The outer arcs are zeros after the half twists. -/
theorem outerArc_subset_zeros (hs : IsBookFunction L π s) (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist m ε χ a) {e : ℂ} (he : e = 1 ∨ e = -1) {j j' : Fin n} (hj : j ≠ j') {t c : ℝ}
    (hc : 0 < c) (h₁ : ∀ u, |u| < ε → Φ (u, e) = L j (t + c * u))
    (h₀ : ∀ u, |u| < ε → Φ (u, -e) ∈ range (L j')) :
    outerArc L j t c ε ⊆ {x | twist χ a s Φ ε x = 0} := by
  intro z hz
  have hzL : z ∈ range (L j) := image_subset_range _ _ hz
  have hsz : s z = 0 := (hs.eq_zero_iff z).2 (mem_iUnion.2 ⟨j, hzL⟩)
  by_cases hzb : z ∈ Φ '' box ε
  · obtain ⟨p, hp, rfl⟩ := hzb
    have h1 := (hΦ.apply_eq_zero_iff hp).1 hsz
    have h2 : p.2 = e ∨ p.2 = -e := by
      rcases he with rfl | rfl
      · exact h1
      · rw [neg_neg]
        exact h1.symm
    have h3 : |p.1| < ε := abs_lt.2 hp.1
    show twist χ a s Φ ε (Φ p) = 0
    rw [hΦ.twist_apply χ a hp, h.twistModel_eq_zero_iff, sq_eq_one_iff.2 h1]
    rcases h2 with h2 | h2
    · refine (h.exp_angle ?_).symm
      by_contra! h4
      exact ne_of_mem_outerArc hc hz h4 (by rw [← h₁ _ h3, ← h2])
    · obtain ⟨u, hu⟩ := h₀ _ h3
      obtain ⟨v, hv⟩ := hzL
      rw [← h2] at hu
      exact absurd (L.injective (hv.trans hu.symm)).1 hj
  · exact (hΦ.twist_of_notMem h fun hc =>
      hzb (image_mono (twistCore_subset_box hΦ.pos) hc)).trans hsz

/-- **An odd number of half twists joins two components.** -/
theorem exists_cover_of_odd (hs : IsBookFunction L π s) (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist m ε χ a) (hm : Odd m) {j₁ j₀ : Fin n} (hj : j₁ ≠ j₀) {t₁ t₀ c₁ c₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (h₁ : ∀ u, |u| < ε → Φ (u, 1) = L j₁ (t₁ + c₁ * u))
    (h₀ : ∀ u, |u| < ε → Φ (u, -1) = L j₀ (t₀ + c₀ * u)) :
    ∃ S : Fin n → Set M, (∀ j, IsPreconnected (S j)) ∧
      (∀ j, S j ⊆ {x | twist χ a s Φ ε x = 0}) ∧
      {x | twist χ a s Φ ε x = 0} ⊆ ⋃ j ∈ Finset.univ.erase j₀, S j := by
  have hε := hΦ.pos
  -- the two crossed curves
  let C : ℂ → Set M := fun e => (fun u => Φ (strandTurn a (u, e))) '' Icc (-(ε / 2)) (ε / 2)
  have hb : ∀ u ∈ Icc (-(ε / 2)) (ε / 2), ∀ e : ℂ, ‖e‖ = 1 → ((u, e) : ℝ × ℂ) ∈ box ε :=
    fun u hu e he => ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
      mem_ball_zero_iff.2 (by rw [he]; norm_num)⟩
  have hC : ∀ e : ℂ, ‖e‖ = 1 → IsPreconnected (C e) := fun e he =>
    isPreconnected_Icc.image _ fun u hu => ContinuousAt.continuousWithinAt <|
      (hΦ.isLocalDiffeomorphAt _
        (strandTurn_mem_box a (hb u hu e he))).contMDiffAt.continuousAt.comp
        (f := fun u => strandTurn a (u, e)) (continuousAt_id.prodMk (continuousAt_const.mul
          (Complex.continuous_exp.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
            (h.contDiff_angle.continuous.continuousAt.div_const 2)).mul continuousAt_const))))
  have hCz : ∀ e : ℂ, e = 1 ∨ e = -1 → C e ⊆ {x | twist χ a s Φ ε x = 0} := by
    rintro e he _ ⟨u, hu, rfl⟩
    have he' : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
    show twist χ a s Φ ε _ = 0
    rw [hΦ.twist_apply χ a (strandTurn_mem_box a (hb u hu e he')), h.twistModel_eq_zero_iff,
      strandTurn, mul_pow, sq_eq_one_iff.2 he, one_mul, exp_half_sq]
  -- the ends of the two curves
  have hlo : -(ε / 2) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨le_rfl, by linarith⟩
  have hhi : ε / 2 ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, le_rfl⟩
  have hlo' : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
  have hhi' : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have hturn0 : ∀ e, strandTurn a (-(ε / 2), e) = (-(ε / 2), e) := fun e => by
    simp [strandTurn, h.angle_eq_zero _ le_rfl]
  have hturn1 : strandTurn a (ε / 2, 1) = (ε / 2, -1) := by
    obtain ⟨k, rfl⟩ := hm
    have h1 : ((((2 * k + 1 : ℕ) : ℝ) * (2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I =
        (k : ℤ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [strandTurn, h.angle_eq _ le_rfl, h1, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I]
    simp
  have hcπ₁ := mul_le_pi_of_strand hΦ.injOn (by simp) hc₁ h₁
  have hcπ₀ := mul_le_pi_of_strand hΦ.injOn (by simp) hc₀ h₀
  have hπ := Real.pi_pos
  have hstart : ∀ (j : Fin n) (t c : ℝ), c * ε ≤ Real.pi →
      L j (t + c * -(ε / 2)) ∈ outerArc L j t c ε := fun j t c hcπ =>
    ⟨t - c * (ε / 2) + 2 * Real.pi, ⟨by linarith, le_rfl⟩, by
      rw [L.periodic j, mul_neg, ← sub_eq_add_neg]⟩
  have hend : ∀ (j : Fin n) (t c : ℝ), c * ε ≤ Real.pi →
      L j (t + c * (ε / 2)) ∈ outerArc L j t c ε := fun j t c hcπ =>
    ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
  have hD : ∀ (j : Fin n) (t c : ℝ), IsPreconnected (outerArc L j t c ε) := fun j t c =>
    isPreconnected_Icc.image _ (L.contMDiff j).continuous.continuousOn
  let J : Set M := outerArc L j₁ t₁ c₁ ε ∪ C 1 ∪ outerArc L j₀ t₀ c₀ ε ∪ C (-1)
  have hJ : IsPreconnected J := by
    refine (((hD j₁ t₁ c₁).union (Φ (-(ε / 2), 1)) ?_ ?_ (hC 1 (by simp))).union
      (Φ (ε / 2, -1)) (Or.inr ?_) ?_ (hD j₀ t₀ c₀)).union (Φ (-(ε / 2), -1)) (Or.inr ?_) ?_
        (hC (-1) (by simp))
    · rw [h₁ _ hlo']
      exact hstart _ _ _ hcπ₁
    · exact ⟨_, hlo, congrArg Φ (hturn0 1)⟩
    · exact ⟨_, hhi, congrArg Φ hturn1⟩
    · rw [h₀ _ hhi']
      exact hend _ _ _ hcπ₀
    · rw [h₀ _ hlo']
      exact hstart _ _ _ hcπ₀
    · exact ⟨_, hlo, congrArg Φ (hturn0 (-1))⟩
  have hJz : J ⊆ {x | twist χ a s Φ ε x = 0} := by
    refine union_subset (union_subset (union_subset ?_ (hCz 1 (Or.inl rfl))) ?_)
      (hCz (-1) (Or.inr rfl))
    · exact outerArc_subset_zeros hs hΦ h (Or.inl rfl) hj hc₁ h₁ fun u hu => ⟨_, (h₀ u hu).symm⟩
    · exact outerArc_subset_zeros hs hΦ h (Or.inr rfl) hj.symm hc₀ h₀ fun u hu => by
        rw [neg_neg]
        exact ⟨_, (h₁ u hu).symm⟩
  -- a point of the two old components off the inner strands lies on the outer arcs
  have hbox : ∀ u, |u| < ε / 2 → ∀ e : ℂ, ‖e‖ = 1 → ((u, e) : ℝ × ℂ) ∈ box ε := fun u hu e he =>
    hb u ⟨by linarith [(abs_lt.1 hu).1], (abs_lt.1 hu).2.le⟩ e he
  have hout₁ : ∀ z ∈ range (L j₁), (∀ u, |u| < ε / 2 → z ≠ Φ (u, 1)) → z ∈ J := fun z hz hn =>
    Or.inl (Or.inl (Or.inl (mem_outerArc hc₁ hz fun u hu => by
      rw [← h₁ u (hu.trans (by linarith))]
      exact hn u hu)))
  have hout₀ : ∀ z ∈ range (L j₀), (∀ u, |u| < ε / 2 → z ≠ Φ (u, -1)) → z ∈ J := fun z hz hn =>
    Or.inl (Or.inr (mem_outerArc hc₀ hz fun u hu => by
      rw [← h₀ u (hu.trans (by linarith))]
      exact hn u hu))
  have hJmem : ∀ z ∈ J, z ∈ ⋃ j ∈ Finset.univ.erase j₀,
      (if j = j₁ then J else if j = j₀ then ∅ else range (L j)) := fun z hz =>
    mem_iUnion₂.2 ⟨j₁, by simp [hj], by rwa [if_pos rfl]⟩
  refine ⟨fun j => if j = j₁ then J else if j = j₀ then ∅ else range (L j), fun j => ?_,
    fun j => ?_, fun z hz => ?_⟩
  · dsimp only
    split_ifs
    · exact hJ
    · exact isPreconnected_empty
    · exact isPreconnected_range (L.contMDiff j).continuous
  · dsimp only
    split_ifs with h1 h2
    · exact hJz
    · exact empty_subset _
    · intro z hz
      have hsz : s z = 0 := (hs.eq_zero_iff z).2 (mem_iUnion.2 ⟨j, hz⟩)
      refine (hΦ.twist_of_notMem h fun hc => ?_).trans hsz
      obtain ⟨p, hp, rfl⟩ := image_mono (twistCore_subset_box hΦ.pos) hc
      have h3 : |p.1| < ε := abs_lt.2 hp.1
      obtain ⟨v, hv⟩ := hz
      rcases (hΦ.apply_eq_zero_iff hp).1 hsz with h4 | h4
      · have h5 := h₁ _ h3
        rw [← h4] at h5
        exact h1 (L.injective (hv.trans h5)).1
      · have h5 := h₀ _ h3
        rw [← h4] at h5
        exact h2 (L.injective (hv.trans h5)).1
  · by_cases hzb : z ∈ Φ '' box ε
    · obtain ⟨p, hp, rfl⟩ := hzb
      have h1 : p.2 ^ 2 = Complex.exp (a p.1 * Complex.I) :=
        (h.twistModel_eq_zero_iff p).1 ((hΦ.twist_apply χ a hp).symm.trans hz)
      refine hJmem _ ?_
      have h3 : |p.1| < ε := abs_lt.2 hp.1
      rcases le_or_gt |p.1| (ε / 2) with h2 | h2
      · have h4 : p.2 / Complex.exp ((a p.1 / 2 : ℝ) * Complex.I) = 1 ∨
            p.2 / Complex.exp ((a p.1 / 2 : ℝ) * Complex.I) = -1 := by
          rw [← sq_eq_one_iff, div_pow, exp_half_sq, h1, div_self (Complex.exp_ne_zero _)]
        have h5 : Φ (strandTurn a (p.1, p.2 / Complex.exp ((a p.1 / 2 : ℝ) * Complex.I))) =
            Φ p := by
          rw [strandTurn, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
        rcases h4 with h4 | h4
        · exact Or.inl (Or.inl (Or.inr ⟨p.1, abs_le.1 h2, h4 ▸ h5⟩))
        · exact Or.inr ⟨p.1, abs_le.1 h2, h4 ▸ h5⟩
      · rw [h.exp_angle h2.le, sq_eq_one_iff] at h1
        rcases h1 with h1 | h1
        · refine hout₁ _ ⟨_, by rw [← h₁ _ h3, ← h1]⟩ fun u hu he => ?_
          have := congrArg Prod.fst (hΦ.injOn hp (hbox u hu 1 (by simp)) he)
          rw [this] at h2
          exact hu.not_gt h2
        · refine hout₀ _ ⟨_, by rw [← h₀ _ h3, ← h1]⟩ fun u hu he => ?_
          have := congrArg Prod.fst (hΦ.injOn hp (hbox u hu (-1) (by simp)) he)
          rw [this] at h2
          exact hu.not_gt h2
    · have hsz : s z = 0 := (hΦ.twist_of_notMem h fun hc =>
        hzb (image_mono (twistCore_subset_box hΦ.pos) hc)).symm.trans hz
      obtain ⟨j, hzj⟩ := mem_iUnion.1 ((hs.eq_zero_iff z).1 hsz)
      by_cases h1 : j = j₁
      · exact hJmem _ (hout₁ z (h1 ▸ hzj) fun u hu he =>
          hzb ⟨_, hbox u hu 1 (by simp), he.symm⟩)
      · by_cases h2 : j = j₀
        · exact hJmem _ (hout₀ z (h2 ▸ hzj) fun u hu he =>
            hzb ⟨_, hbox u hu (-1) (by simp), he.symm⟩)
        · exact mem_iUnion₂.2 ⟨j, by simp [h2], by simpa [h1, h2] using hzj⟩

end FurtherProofs.ContactClass.HalfTwist
