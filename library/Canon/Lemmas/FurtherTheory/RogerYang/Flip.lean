/-
Changing one crossing of a link over curves of a surface.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.BoxBump
import Canon.Lemmas.FurtherTheory.RogerYang.Branches
import Canon.Lemmas.FurtherTheory.RogerYang.CrossingChange

/-!
# Crossing changes of links over curves

At a transversal double point away from the punctures the order of the heights of a link over
curves is reversed by a crossing change, so the class in the classical limit stays.

## Main definition and result

* `FurtherTheory.RogerYang.flatHeights`: heights moved near one point of the surface.
* `FurtherTheory.RogerYang.IsLift.exists_flip`: the crossing change.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang Skein.RogerYang.Poisson

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H : Fin n ⊕ Fin m → ℝ → ℝ}
  {r : ℝ} {κ₁ κ₂ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} {x : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {ε : ℝ}
  {β f : Sbar → ℝ} {θ : ℝ → ℝ} {M c : ℝ}

/-- The heights `H` moved to `M` where `β = 1`, and then by `c` up or down along the sign `θ` where
`f = 1`. -/
def flatHeights (β f : Sbar → ℝ) (θ : ℝ → ℝ) (M c : ℝ) (K : Fin n ⊕ Fin m → ℝ → Sbar)
    (H : Fin n ⊕ Fin m → ℝ → ℝ) (κ : Fin n ⊕ Fin m) (t : ℝ) : ℝ :=
  H κ t + β (K κ t) * (M - H κ t) + c * (f (K κ t) * θ (H κ t))

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsLift.eq_of_sameParam (h : IsLift K H r) {κ κ' : Fin n ⊕ Fin m} {t t' : ℝ}
    (hs : SameParam κ κ' t t') : H κ t = H κ' t' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := hs
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    simpa using ((h.periodic i).int_mul z t).symm

/-- The only double point in the box is its centre. -/
theorem IsCrossingBox.eq_zero (hB : IsCrossingBox V K κ₁ κ₂ s₁ s₂ x χ ε) {κ κ' : Fin n ⊕ Fin m}
    {t t' : ℝ} (ht : t ∈ coreDom (n := n) (m := m) κ) (ht' : t' ∈ coreDom (n := n) (m := m) κ')
    {z : ℂ} (h1 : |z.re| ≤ 3 * ε) (h2 : |z.im| ≤ 3 * ε) (e : K κ t = χ.symm z)
    (e' : K κ' t' = χ.symm z) (hne : ¬SameParam κ κ' t t') :
    z = 0 ∧ (SameParam κ κ₁ t s₁ ∧ SameParam κ' κ₂ t' s₂ ∨
      SameParam κ κ₂ t s₂ ∧ SameParam κ' κ₁ t' s₁) := by
  rcases hB.only κ t ht z h1 h2 e with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases hB.only κ' t' ht' z h1 h2 e' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact absurd (a2.trans b2.symm) hne
  · exact ⟨Complex.ext b1 a1, .inl ⟨by simpa [b1] using a2, by simpa [a1] using b2⟩⟩
  · exact ⟨Complex.ext a1 b1, .inr ⟨by simpa [b1] using a2, by simpa [a1] using b2⟩⟩
  · exact absurd (a2.trans b2.symm) hne

theorem IsCrossingBox.symm_zero (hB : IsCrossingBox V K κ₁ κ₂ s₁ s₂ x χ ε) : χ.symm 0 = x :=
  hB.chart.map_self ▸ χ.left_inv hB.chart.mem_source

/-- The moved heights keep the bands apart. -/
theorem IsLift.isLift_flatHeights (hK : IsShadow V K) (h : IsLift K H r)
    (hB : IsCrossingBox V K κ₁ κ₂ s₁ s₂ x χ ε) (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (hθ : ContDiff ℝ ∞ θ)
    (hsupp : ∀ q, β q ≠ 0 ∨ f q ≠ 0 → ∃ z : ℂ, |z.re| ≤ 3 * ε ∧ |z.im| ≤ 3 * ε ∧ q = χ.symm z)
    (hβx : β x = 1) (hfx : f x = 1) (hθ₁ : θ (H κ₁ s₁) = 1) (hθ₂ : θ (H κ₂ s₂) = -1)
    (hc : r < |c|) : IsLift K (flatHeights β f θ M c K H) r := by
  refine ⟨h.pos, fun i => ?_, fun i t => ?_, fun j => ?_, fun κ κ' t ht t' ht' e hne => ?_⟩
  · have h1 : ∀ {g : Sbar → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g →
        ContDiff ℝ ∞ fun t => g (K (.inl i) t) :=
      fun hg => (hg.comp (hK.contMDiff i)).contDiff
    exact ((h.contDiff i).add ((h1 hβ).mul (contDiff_const.sub (h.contDiff i)))).add
      (contDiff_const.mul ((h1 hf).mul (hθ.comp (h.contDiff i))))
  · simp only [flatHeights, h.periodic i t, hK.periodic i t]
  · have h1 : ∀ {g : Sbar → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g →
        ContDiffOn ℝ ∞ (fun t => g (K (.inr j) t)) (Icc 0 1) :=
      fun hg => (hg.comp_contMDiffOn (hK.arcs.contMDiffOn j)).contDiffOn
    exact ((h.contDiffOn j).add ((h1 hβ).mul (contDiffOn_const.sub (h.contDiffOn j)))).add
      (contDiffOn_const.mul ((h1 hf).mul (hθ.comp_contDiffOn (h.contDiffOn j))))
  · by_cases hq : β (K κ t) ≠ 0 ∨ f (K κ t) ≠ 0
    · obtain ⟨z, h1, h2, hz⟩ := hsupp _ hq
      obtain ⟨rfl, h3⟩ := hB.eq_zero ht ht' h1 h2 hz (e ▸ hz) hne
      have hx : K κ t = x := hz.trans hB.symm_zero
      have hr := h.pos
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · simp only [flatHeights, ← e, hx, hβx, hfx, h.eq_of_sameParam h3,
          h.eq_of_sameParam h4, hθ₁, hθ₂]
        rw [show H κ₁ s₁ + 1 * (M - H κ₁ s₁) + c * (1 * 1) -
          (H κ₂ s₂ + 1 * (M - H κ₂ s₂) + c * (1 * -1)) = 2 * c by ring, abs_mul, abs_two]
        linarith
      · simp only [flatHeights, ← e, hx, hβx, hfx, h.eq_of_sameParam h3,
          h.eq_of_sameParam h4, hθ₁, hθ₂]
        rw [show H κ₂ s₂ + 1 * (M - H κ₂ s₂) + c * (1 * -1) -
          (H κ₁ s₁ + 1 * (M - H κ₁ s₁) + c * (1 * 1)) = -(2 * c) by ring, abs_neg, abs_mul, abs_two]
        linarith
    · rw [not_or, not_not, not_not] at hq
      simpa [flatHeights, ← e, hq.1, hq.2] using h.separated κ κ' t ht t' ht' e hne

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem sumElim_bands (K : Fin n ⊕ Fin m → ℝ → Sbar) (H : Fin n ⊕ Fin m → ℝ → ℝ) (r : ℝ)
    (κ : Fin n ⊕ Fin m) (t y : ℝ) :
    Sum.elim (loopBands K H r) (arcBands K H r) κ (t, y) = (K κ t, H κ t + r * y) := by
  cases κ <;> rfl

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem IsLift.continuousAt (h : IsLift K H r) {κ : Fin n ⊕ Fin m} {s : ℝ}
    (hs : coreDom (n := n) (m := m) κ ∈ 𝓝 s) : ContinuousAt (H κ) s := by
  rcases κ with i | j
  · exact (h.contDiff i).continuous.continuousAt
  · exact (h.contDiffOn j).continuousOn.continuousAt hs

/-- A smooth sign that tells the heights above `M + g / 4` from those below `M - g / 4`. -/
theorem exists_heightSign (M : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, M + g / 4 ≤ z → θ z = 1) ∧
      ∀ z, z ≤ M - g / 4 → θ z = -1 := by
  refine ⟨fun z => 2 * Real.smoothTransition (2 * (z - M) / g + 1 / 2) - 1, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub
      contDiff_const
  · have : 1 / 2 ≤ 2 * (z - M) / g := (le_div_iff₀ hg).2 (by linarith)
    simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · have : 2 * (z - M) / g ≤ -(1 / 2) := (div_le_iff₀ hg).2 (by linarith)
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

/-- A plateau over a square of a chart, and a hill in the middle of the square. -/
theorem exists_plateau_hill [T2Space Sbar] (hχ : Straighten.IsEndChart V χ x) (hε : 0 < ε)
    (hbox : ∀ z : ℂ, |z.re| ≤ 6 * ε → |z.im| ≤ 6 * ε → z ∈ χ.target) :
    ∃ β f : Sbar → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q, β q ≠ 0 → ∃ z : ℂ, |z.re| ≤ 6 * ε ∧ |z.im| ≤ 6 * ε ∧ q = χ.symm z) ∧
      (∀ q, f q ≠ 0 → ∃ z : ℂ, |z.re| ≤ ε ∧ |z.im| ≤ ε ∧ q = χ.symm z) ∧
      ∀ z : ℂ, |z.re| ≤ 3 * ε → |z.im| ≤ 3 * ε →
        β (χ.symm z) = 1 ∧ f (χ.symm z) = hill (z.re / ε) * hill (z.im / ε) := by
  let b : ℝ → ℝ := fun t => Real.smoothTransition (2 - (t / (3 * ε)) ^ 2)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hb1 : ∀ t, |t| ≤ 3 * ε → b t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : |t / (3 * ε)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 * ε)]
      exact (div_le_one (by positivity)).2 ht
    nlinarith [sq_abs (t / (3 * ε)), abs_nonneg (t / (3 * ε))]
  have hb0 : ∀ t, b t ≠ 0 → |t| ≤ 6 * ε := fun t ht => by
    by_contra hlt
    refine ht (Real.smoothTransition.zero_of_nonpos ?_)
    have : 2 ≤ |t / (3 * ε)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 * ε)]
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    nlinarith [sq_abs (t / (3 * ε))]
  have hh0 : ∀ t, hill (t / ε) ≠ 0 → |t| ≤ ε := fun t ht => by
    by_contra hlt
    refine ht (hill_of_one_le ?_)
    rw [abs_div, abs_of_pos hε]
    exact (one_le_div hε).2 (not_le.1 hlt).le
  obtain ⟨β, hβ, β1, β0⟩ := exists_boxBump hχ hbox (g := fun z => b z.re * b z.im)
    ((hb.comp Complex.reCLM.contDiff).mul (hb.comp Complex.imCLM.contDiff))
    fun z hz => ⟨hb0 _ (left_ne_zero_of_mul hz), hb0 _ (right_ne_zero_of_mul hz)⟩
  obtain ⟨f, hf, f1, f0⟩ := exists_boxBump hχ
    (fun z h1 h2 => hbox z (by linarith) (by linarith))
    (g := fun z => hill (z.re / ε) * hill (z.im / ε))
    ((contDiff_hill.comp (Complex.reCLM.contDiff.div_const ε)).mul
      (contDiff_hill.comp (Complex.imCLM.contDiff.div_const ε)))
    fun z hz => ⟨hh0 _ (left_ne_zero_of_mul hz), hh0 _ (right_ne_zero_of_mul hz)⟩
  refine ⟨β, f, hβ, hf, β0, f0, fun z h1 h2 => ?_⟩
  have hz := hbox z (by linarith) (by linarith)
  exact ⟨by rw [β1 z hz, hb1 _ h1, hb1 _ h2, one_mul], f1 z hz⟩

/-- **A crossing change of a link over curves.** -/
theorem IsLift.exists_flip [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [SigmaCompactSpace Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (u : V → Rˣ) (hV : V.Finite)
    (hK : IsShadow V K) (h : IsLift K H r) (hx : x ∉ V)
    (hs₁ : s₁ ∈ coreDom (n := n) (m := m) κ₁) (hs₂ : s₂ ∈ coreDom (n := n) (m := m) κ₂)
    (e₁ : K κ₁ s₁ = x) (e₂ : K κ₂ s₂ = x)
    (hli : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K κ₁) s₁ (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K κ₂) s₂ (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    (honly : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t = x →
      SameParam κ κ₁ t s₁ ∨ SameParam κ κ₂ t s₂) (hlt : H κ₂ s₂ < H κ₁ s₁) :
    ∃ (H' : Fin n ⊕ Fin m → ℝ → ℝ) (h' : IsLift K H' r),
      ClassicalLimit.mk o R u (h.link hK) = ClassicalLimit.mk o R u (h'.link hK) ∧
      H' κ₁ s₁ < H' κ₂ s₂ ∧
      ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
        K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ≠ x → H' κ t = H κ t := by
  have hr := h.pos
  have d₁ := hK.coreDom_mem_nhds hs₁ (e₁ ▸ hx)
  have d₂ := hK.coreDom_mem_nhds hs₂ (e₂ ▸ hx)
  obtain ⟨χ, ε₀, hε₀, hbox⟩ := exists_isCrossingBox hV hK hx hs₁ hs₂ e₁ e₂ hli honly
  have hχ := (hbox ε₀ ⟨hε₀, le_rfl⟩).chart
  obtain ⟨σ, r₀, hσ, hr₀, hball⟩ := Merge.exists_isPunctureBall o hχ (mem_insert x V)
  -- the heights near the double point
  obtain ⟨g, hg⟩ : ∃ g, g = H κ₁ s₁ - H κ₂ s₂ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (H κ₁ s₁ + H κ₂ s₂) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_heightSign M hg0
  obtain ⟨δ₁, hδ₁, n₁⟩ := Metric.eventually_nhds_iff.1 ((h.continuousAt d₁).eventually
    (lt_mem_nhds (show M + g / 4 < H κ₁ s₁ by linarith)))
  obtain ⟨δ₂, hδ₂, n₂⟩ := Metric.eventually_nhds_iff.1 ((h.continuousAt d₂).eventually
    (gt_mem_nhds (show H κ₂ s₂ < M - g / 4 by linarith)))
  obtain ⟨ε, hε, l₁, l₂, l₃, l₄⟩ : ∃ ε > 0, 2 * ε ≤ ε₀ ∧ ε ≤ r₀ ∧ 3 * ε < δ₁ ∧ 3 * ε < δ₂ := by
    refine ⟨min (min ε₀ r₀) (min δ₁ δ₂) / 4, by positivity, ?_, ?_, ?_, ?_⟩ <;>
    linarith [min_le_left (min ε₀ r₀) (min δ₁ δ₂), min_le_right (min ε₀ r₀) (min δ₁ δ₂),
      min_le_left ε₀ r₀, min_le_right ε₀ r₀, min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
  have hB := hbox (2 * ε) ⟨by positivity, l₁⟩
  have l₆ : 3 * (2 * ε) = 6 * ε := by ring
  obtain ⟨β, f, hβ, hf, β0, f0, hval⟩ := exists_plateau_hill hχ hε
    fun z h1 h2 => hB.mem_target z (l₆ ▸ h1) (l₆ ▸ h2)
  have hx1 := hval 0 (by simpa using hε.le) (by simpa using hε.le)
  simp only [hB.symm_zero, Complex.zero_re, Complex.zero_im, zero_div, hill_zero, mul_one] at hx1
  have hr4 : ∀ e : ℝ, |e| = 1 → r < |4 * r * e| := fun e he => by
    rw [abs_mul, he, abs_of_pos (by positivity)]
    linarith
  have hE : ∀ e : ℝ, |e| = 1 → IsLift K (flatHeights β f θ M (4 * r * e) K H) r := fun e he =>
    h.isLift_flatHeights hK hB hβ hf hθ (fun q hq => by
      rcases hq with hq | hq
      · exact l₆ ▸ β0 q hq
      · obtain ⟨z, h1, h2, hz⟩ := f0 q hq
        exact ⟨z, by linarith, by linarith, hz⟩) hx1.1 hx1.2 (hθ₁ _ (by linarith))
      (hθ₂ _ (by linarith)) (hr4 e he)
  have v₁ : ∀ e a : ℝ, |a| ≤ 3 * ε →
      flatHeights β f θ M (4 * r * e) K H κ₁ (s₁ + a) = M + 4 * r * e * hill (a / ε) := by
    intro e a ha
    obtain ⟨h1, h2⟩ := hval a (by simpa using ha) (by simpa using hε.le)
    rw [hB.eq₁ a (by linarith)] at h1 h2
    simp only [flatHeights, h1, h2, Complex.ofReal_re, Complex.ofReal_im, zero_div, hill_zero,
      hθ₁ _ (n₁ (y := s₁ + a) (by simpa [Real.dist_eq] using ha.trans_lt l₃)).le]
    ring
  have v₂ : ∀ e b : ℝ, |b| ≤ 3 * ε →
      flatHeights β f θ M (4 * r * e) K H κ₂ (s₂ + b) = M - 4 * r * e * hill (b / ε) := by
    intro e b hb
    obtain ⟨h1, h2⟩ := hval (b * Complex.I) (by simpa using hε.le) (by simpa using hb)
    rw [hB.eq₂ b (by linarith)] at h1 h2
    simp only [flatHeights, h1, h2, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_div, hill_zero,
      hθ₂ _ (n₂ (y := s₂ + b) (by simpa [Real.dist_eq] using hb.trans_lt l₄)).le]
    ring
  -- the ball
  obtain ⟨φ, ⟨hφ, -⟩, -, hφp⟩ := hball ε ⟨hε, l₂⟩ (fun z => M + 4 * r * z) (by fun_prop) fun z => by
    simp [hr]
  have hoff : ∀ p ∈ standardBall, (φ p).1 ∉ V := fun p hp hmem => by
    obtain ⟨h1, h2⟩ := hφp p hp
    rw [h2] at hmem
    exact hx (hχ.inter_subset ⟨χ.map_target h1, mem_insert_of_mem x hmem⟩ ▸ hmem)
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hhill : ∀ a, hill (σ * a) = hill a := fun a => by
    rcases abs_eq_abs.1 (hσ.trans abs_one.symm) with rfl | rfl <;> simp [hill_neg]
  have hεσ : ∀ a, |a| ≤ 3 → |ε * σ * a| ≤ 3 * ε := fun a ha => by
    rw [abs_mul, abs_mul, hσ, abs_of_pos hε]
    nlinarith
  have hstrip : ∀ e : ℝ, |e| = 1 → ∀ b : Bool, ∀ a ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-1 : ℝ) 1,
      Quantum.crossingStrip e b (a, y) ∈ standardBall ∧
      φ (Quantum.crossingStrip e b (a, y)) =
        (K (cond b κ₁ κ₂) (cond b s₁ s₂ + cond b (ε * σ) ε * a),
          flatHeights β f θ M (4 * r * e) K H (cond b κ₁ κ₂)
            (cond b s₁ s₂ + cond b (ε * σ) ε * a) + r * y) := by
    intro e he b a ha y hy
    have h0 : Quantum.crossingStrip e b (a, y) ∈ standardBall := by
      have h1 : |e * hill a + y / 4| ≤ 3 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, he, one_mul, abs_of_nonneg (hill_nonneg a), abs_div]
        have := abs_le.2 hy
        norm_num
        linarith [hill_le_one a]
      have h2 : |-(e * hill a) + y / 4| ≤ 3 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, he, one_mul, abs_of_nonneg (hill_nonneg a), abs_div]
        have := abs_le.2 hy
        norm_num
        linarith [hill_le_one a]
      intro k
      cases b <;> fin_cases k <;> simp [Quantum.crossingStrip, h1, h2, abs_le.2 ha]
    refine ⟨h0, (hφp _ h0).2.trans ?_⟩
    have ha' := abs_le.2 ha
    have h3 := hεσ a ha'
    cases b
    · have h4 : |ε * a| ≤ 3 * ε := by
        rw [abs_mul, abs_of_pos hε]
        nlinarith
      have h5 := v₂ e _ h4
      rw [mul_div_cancel_left₀ a hε.ne'] at h5
      simp only [cond_false, h5, ← hB.eq₂ (ε * a) (by linarith)]
      refine Prod.ext (congrArg χ.symm ?_) ?_
      · apply Complex.ext <;> simp [Quantum.crossingStrip]
      · simp [Quantum.crossingStrip]
        ring
    · have h5 := v₁ e _ h3
      rw [show ε * σ * a / ε = σ * a by field_simp, hhill] at h5
      simp only [cond_true, h5, ← hB.eq₁ (ε * σ * a) (by linarith)]
      refine Prod.ext (congrArg χ.symm ?_) ?_
      · apply Complex.ext <;> simp [Quantum.crossingStrip]
      · simp [Quantum.crossingStrip]
        ring
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hpt : ∀ e : ℝ, |e| = 1 → ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ z : ℂ, |z.re| ≤ 3 * ε → |z.im| ≤ 3 * ε → K κ t = χ.symm z → ∃ b, ∃ a ∈ Icc (-3 : ℝ) 3,
        (K κ t, flatHeights β f θ M (4 * r * e) K H κ t + r * y) =
          φ (Quantum.crossingStrip e b (a, y)) := by
    intro e he κ t ht y hy z h1 h2 hz
    rcases hB.only κ t ht z (by linarith) (by linarith) hz with ⟨-, h3⟩ | ⟨-, h3⟩
    · have h4 : σ * z.re / ε ∈ Icc (-3 : ℝ) 3 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_mul, hσ, one_mul, abs_of_pos hε]
        exact (div_le_iff₀ hε).2 h1
      refine ⟨true, _, h4, ?_⟩
      rw [(hstrip e he true _ h4 y hy).2, (hE e he).eq_of_sameParam h3, hK.eq_of_sameParam h3]
      simp only [cond_true, show ε * σ * (σ * z.re / ε) = σ * σ * z.re by field_simp, hσ2, one_mul]
    · have h4 : z.im / ε ∈ Icc (-3 : ℝ) 3 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hε]
        exact (div_le_iff₀ hε).2 h2
      refine ⟨false, _, h4, ?_⟩
      rw [(hstrip e he false _ h4 y hy).2, (hE e he).eq_of_sameParam h3, hK.eq_of_sameParam h3]
      simp only [cond_false, mul_div_cancel₀ _ hε.ne']
  have hcross : ∀ e : ℝ, (he : |e| = 1) → HasCrossing φ e ((hE e he).link hK) := by
    intro e he
    have hdom : ∀ b : Bool, ∀ a ∈ Icc (-3 : ℝ) 3, cond b s₁ s₂ + cond b (ε * σ) ε * a ∈
        coreDom (n := n) (m := m) (cond b κ₁ κ₂) := fun b a ha => by
      have h3 := hεσ a (abs_le.2 ha)
      cases b
      · refine mem_of_mem_nhds (hB.dom₂ (ε * a) ?_)
        rw [abs_mul, abs_of_pos hε]
        nlinarith [abs_le.2 ha]
      · exact mem_of_mem_nhds (hB.dom₁ (ε * σ * a) (by linarith))
    refine ⟨n, m, _, _, fun b => cond b κ₁ κ₂, fun b => cond b s₁ s₂, fun b => cond b (ε * σ) ε,
      (hE e he).isLinkParam hK, rfl, fun b => by cases b <;> simp [hε.ne', hσ0],
      fun b a ha y hy => ⟨hdom b a ha, ?_⟩, ?_⟩
    · rw [(hstrip e he b a ha y hy).2, sumElim_bands]
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hp, w, hw, rfl⟩
        obtain ⟨κ, t, ht, y, hy, h1⟩ := ((hE e he).mem_link hK).1 hp
        have h2 := (hφp w hw).2
        obtain ⟨b, a, ha, h3⟩ := hpt e he κ t ht y hy _ (hεσ _ (hw 0)) (by
          simp only [abs_mul, abs_of_pos hε]
          nlinarith [hw 1]) (congrArg Prod.fst (h1.symm.trans h2))
        rw [h1, h3]
        refine mem_image_of_mem φ ?_
        cases b
        · exact .inr ⟨_, ⟨ha, hy⟩, rfl⟩
        · exact .inl ⟨_, ⟨ha, hy⟩, rfl⟩
      · have key : ∀ b : Bool, ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
            φ (Quantum.crossingStrip e b q) ∈ ((hE e he).link hK).1 ∩ φ '' standardBall :=
          fun b q hq => ⟨((hE e he).mem_link hK).2 ⟨_, _, hdom b q.1 hq.1, q.2, hq.2,
            (hstrip e he b q.1 hq.1 q.2 hq.2).2⟩,
            mem_image_of_mem φ (hstrip e he b q.1 hq.1 q.2 hq.2).1⟩
        rintro _ ⟨_, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩
        exacts [key true q hq, key false q hq]
  have hout : ∀ e e' : ℝ, (he : |e| = 1) → (he' : |e'| = 1) →
      ((hE e he).link hK).1 \ φ '' standardBall ⊆ ((hE e' he').link hK).1 \ φ '' standardBall := by
    rintro e e' he he' p ⟨hp, hpb⟩
    obtain ⟨κ, t, ht, y, hy, rfl⟩ := ((hE e he).mem_link hK).1 hp
    have hf0' : f (K κ t) = 0 := by
      by_contra hne
      obtain ⟨z, h1, h2, hz⟩ := f0 _ hne
      obtain ⟨b, a, ha, h3⟩ := hpt e he κ t ht y hy z (by linarith) (by linarith) hz
      exact hpb (h3 ▸ mem_image_of_mem φ (hstrip e he b a ha y hy).1)
    exact ⟨((hE e' he').mem_link hK).2 ⟨κ, t, ht, y, hy, by
      simp only [flatHeights, hf0', zero_mul, mul_zero]⟩, hpb⟩
  have hne : ∀ e : ℝ, ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ,
      ∀ t' ∈ coreDom (n := n) (m := m) κ', K κ t = K κ' t' → ¬SameParam κ κ' t t' → K κ t ≠ x →
        flatHeights β f θ M (4 * r * e) K H κ t = H κ t := by
    intro e κ κ' t ht t' ht' heq hs hx'
    have h0 : ∀ z : ℂ, |z.re| ≤ 6 * ε → |z.im| ≤ 6 * ε → K κ t ≠ χ.symm z := fun z h1 h2 hz => by
      have h3 := (hB.eq_zero ht ht' (by linarith) (by linarith) hz (heq ▸ hz) hs).1
      exact hx' (by rw [hz, h3, hB.symm_zero])
    have h1 : β (K κ t) = 0 := by
      by_contra hne
      obtain ⟨z, h1, h2, hz⟩ := β0 _ hne
      exact h0 z h1 h2 hz
    have h2 : f (K κ t) = 0 := by
      by_contra hne
      obtain ⟨z, h1, h2, hz⟩ := f0 _ hne
      exact h0 z (by linarith) (by linarith) hz
    simp [flatHeights, h1, h2]
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h2 : |(-1 : ℝ)| = 1 := by simp
  have w₁ := fun e => v₁ e 0 (by simpa using hε.le)
  have w₂ := fun e => v₂ e 0 (by simpa using hε.le)
  simp only [add_zero, zero_div, hill_zero, mul_one] at w₁ w₂
  refine ⟨_, hE (-1) h2, ?_, ?_, hne (-1)⟩
  · refine Eq.trans ?_ (mk_eq_of_hasCrossing o R u hV hφ hoff (hcross 1 h1) (hcross (-1) h2)
      ((hout 1 (-1) h1 h2).antisymm (hout (-1) 1 h2 h1)))
    rw [ClassicalLimit.mk, ClassicalLimit.mk, h.mk_eq_of_order hK (hE 1 h1)]
    intro κ κ' t ht t' ht' heq hs hlt'
    by_cases hx' : K κ t = x
    · rcases honly κ t ht hx' with a1 | a1 <;> rcases honly κ' t' ht' (heq ▸ hx') with b1 | b1
      · exact absurd (a1.trans b1.symm) hs
      · rw [h.eq_of_sameParam a1, h.eq_of_sameParam b1] at hlt'
        exact absurd hlt' hlt.le.not_gt
      · rw [(hE 1 h1).eq_of_sameParam a1, (hE 1 h1).eq_of_sameParam b1, w₁, w₂]
        linarith
      · exact absurd (a1.trans b1.symm) hs
    · rwa [hne 1 κ κ' t ht t' ht' heq hs hx', hne 1 κ' κ t' ht' t ht heq.symm (fun h => hs h.symm)
        (heq ▸ hx')]
  · rw [w₁, w₂]
    linarith

end FurtherTheory.RogerYang
