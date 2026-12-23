/-
The closed surface of a represented diagram in its manifold.
-/
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts

/-!
# Closing the surface of a represented diagram

The punctured surface in the manifold, closed by the marked disc on the boundary, is the surface of
the diagram: the chart at the puncture goes polar to the disc inside the radius `1/4` and is pushed
out between that radius and `1/2`.

## Main results

* `FloerTheory.BorderedUniqueness.polar_eq_iff`: the polar coordinates of the marked disc.
* `FloerTheory.BorderedUniqueness.exists_closedEmbedding`: the embedding.
-/

open scoped Manifold Real Topology
open Set Metric Function BorderedFloer BorderedFloer.Gluing BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- Two turns of the full circle give one point only at its ends. -/
theorem exp_two_pi_eq_iff {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    Complex.exp ((2 * π * t : ℝ) * Complex.I) = Complex.exp ((2 * π * t' : ℝ) * Complex.I) ↔
      SameTurn t t' := by
  have h := exp_turn_eq_iff (a := fun u => -(2 * π * u)) (fun a _ b _ hab => by
    show -(2 * π * b) < -(2 * π * a)
    nlinarith [Real.pi_pos]) (by simp) (by simp) ht ht'
  rw [← h]
  simp only [Complex.ofReal_neg, neg_mul, Complex.exp_neg, inv_inj]

/-- Polar coordinates of radius at most one half are those of a disc. -/
theorem polar_eq_iff {r r' t t' : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (hr' : r' ∈ Icc (0 : ℝ) (1 / 2))
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    Surface.polar Z r t = Surface.polar Z r' t' ↔ r = r' ∧ (r = 0 ∨ SameTurn t t') := by
  have h1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  have h1' : r' ∈ Icc (0 : ℝ) 1 := ⟨hr'.1, by linarith [hr'.2]⟩
  rw [Z.polar_eq_planePoint h1, Z.polar_eq_planePoint h1', ← exp_two_pi_eq_iff ht ht']
  refine ⟨fun h => ?_, ?_⟩
  · have he := Z.eq_of_planePoint_eq ((norm_polar hr.1).trans_lt (by linarith [hr.2]))
      ((norm_polar hr'.1).trans_le h1'.2) h
    have hn := congrArg norm he
    rw [norm_polar hr.1, norm_polar hr'.1] at hn
    subst hn
    rcases eq_or_ne r 0 with h0 | h0
    · exact ⟨rfl, .inl h0⟩
    · exact ⟨rfl, .inr (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) he)⟩
  · rintro ⟨rfl, h | h⟩
    · simp [h]
    · rw [h]

/-- The marked disc in its polar coordinates. -/
theorem markedDisc_eq_polar :
    Surface.markedDisc Z =
      (fun v : ℝ × ℝ => Surface.polar Z v.1 v.2) '' (Icc 0 (1 / 2) ×ˢ Icc 0 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, t, hr, rfl⟩
    refine ⟨(r, Int.fract t), ⟨hr, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
    show Surface.polar Z r (Int.fract t) = Surface.polar Z r t
    rw [Z.polar_eq_planePoint h1, Z.polar_eq_planePoint h1]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊t⌋, ?_⟩
    rw [← Int.self_sub_floor]
    push_cast
    ring
  · rintro _ ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
    exact ⟨r, t, hr, rfl⟩

/-- Polar coordinates of the surface are continuous. -/
theorem continuousOn_polar :
    ContinuousOn (fun v : ℝ × ℝ => Surface.polar Z v.1 v.2) (Icc 0 1 ×ˢ univ) :=
  (Z.continuousOn_planePoint.comp (Continuous.continuousOn (f := fun v : ℝ × ℝ =>
      (v.1 : ℂ) * Complex.exp ((2 * π * v.2 : ℝ) * Complex.I)) (by fun_prop))
    fun _ hv => mem_closedBall_zero_iff.2 ((norm_polar hv.1.1).trans_le hv.1.2)).congr
    fun v hv => Z.polar_eq_planePoint hv.1 v.2

variable {H : AnalyticBorderedDiagram Z} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {ψ : Z.Surface → Y} {e : H.Surface → Y} {Hα Hβ : Set Y}
  {turn : ℝ → ℝ}

/-- **The surface of the diagram closed by the marked disc.** -/
theorem exists_closedEmbedding (hP : IsPiece H o ψ e Hα Hβ turn) :
    ∃ f : H.Surface → Y, Topology.IsEmbedding f ∧
      range f = e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc Z ∧
      (∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), f x = e x) ∧
      (∀ r ∈ Icc (0 : ℝ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
        f (chartPolar H r (turn t)) = ψ (Surface.polar Z (2 * r) t)) ∧
      ∀ r ∈ Ioc (1 / 4 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        f (chartPolar H r (turn t)) = e (chartPolar H (2 * (r - 1 / 4)) (turn t)) := by
  obtain ⟨htc, hta, ht0, ht1, -⟩ := hP.isTurn
  have hψi := hP.bordered.isEmbedding_boundary.1.injective
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ψ (Surface.markedCircle Z t) = ψ (Surface.markedCircle Z t') ↔ SameTurn t t' :=
    fun t ht t' ht' => by
      rw [hψi.eq_iff, Surface.markedCircle, Surface.markedCircle,
        polar_eq_iff hhalf hhalf ht ht']
      simp
  obtain ⟨f₁, hf₁, hf₁r, hf₁o, hf₁p⟩ := exists_pieceEmbedding H (e := e) (turn := turn)
    (bd := fun t => ψ (Surface.markedCircle Z t)) (Θ := fun _ => turn) hP.isEmbedding hbd
    (fun x hx t _ => hP.ne_boundary hx _) hP.isTurn hP.continuousOn_end
    (htc.comp continuousOn_snd fun _ hv => hv.2) (fun _ _ => hta) (fun _ => ht0) (fun _ => ht1)
    (fun _ _ => rfl)
  set K : Set H.Surface := (H.endChart.symm '' ball 0 (1 / 4))ᶜ
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 4) ×ˢ Icc 0 1
  have hK : IsClosed K := (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
    mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hr1 : ∀ p : R, p.1.1 ∈ Ico (0 : ℝ) 1 := fun p => ⟨p.2.1.1, by linarith [p.2.1.2]⟩
  have hr2 : ∀ p : R, 2 * p.1.1 ∈ Icc (0 : ℝ) (1 / 2) := fun p =>
    ⟨by linarith [p.2.1.1], by linarith [p.2.1.2]⟩
  let P : K ⊕ R → H.Surface := Sum.elim Subtype.val fun p => chartPolar H p.1.1 (turn p.1.2)
  let F : K ⊕ R → Y := Sum.elim (fun x => f₁ x) fun p => ψ (Surface.polar Z (2 * p.1.1) p.1.2)
  have htR : Continuous fun p : R => turn p.1.2 :=
    htc.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => p.2.2
  have hPc : Continuous P := by
    refine continuous_sum_dom.2 ⟨continuous_subtype_val, ?_⟩
    refine H.endChart.continuousOn_symm.comp_continuous ?_ fun p =>
      mem_endChart_target H ((norm_polar p.2.1.1).trans_lt (hr1 p).2)
    exact (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp htR).mul continuous_const))
  have hFc : Continuous F := by
    refine continuous_sum_dom.2 ⟨hf₁.continuous, hP.bordered.isEmbedding_boundary.1.continuous.comp
      (continuousOn_polar.comp_continuous (f := fun p : R => ((2 * p.1.1, p.1.2) : ℝ × ℝ))
        (by fun_prop) fun p => ⟨⟨(hr2 p).1, (hr2 p).2.trans (by norm_num)⟩, mem_univ _⟩)⟩
  have hedge : ∀ t ∈ Icc (0 : ℝ) 1, chartPolar H (1 / 4) (turn t) ∈ K ∧
      f₁ (chartPolar H (1 / 4) (turn t)) = ψ (Surface.markedCircle Z t) := fun t ht =>
    ⟨fun hm => lt_irrefl _ ((chartPolar_mem_ball_iff H ⟨by norm_num, by norm_num⟩
      (by norm_num)).1 hm), by rw [hf₁p _ ⟨le_rfl, by norm_num⟩ t ht, if_pos rfl]⟩
  have hKi : ∀ {x y}, x ∈ K → y ∈ K → f₁ x = f₁ y → x = y := fun {x y} hx hy he =>
    congrArg Subtype.val (hf₁.injective
      (show K.domRestrict f₁ ⟨x, hx⟩ = K.domRestrict f₁ ⟨y, hy⟩ from he))
  have hpp : ∀ p q : R, P (.inr p) = P (.inr q) ↔
      Surface.polar Z (2 * p.1.1) p.1.2 = Surface.polar Z (2 * q.1.1) q.1.2 := fun p q => by
    rw [polar_eq_iff (hr2 p) (hr2 q) p.2.2 q.2.2]
    show chartPolar H _ _ = chartPolar H _ _ ↔ _
    obtain ⟨⟨r, t⟩, hp⟩ := p
    obtain ⟨⟨r', t'⟩, hq⟩ := q
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, mul_right_inj' (two_ne_zero (α := ℝ))]
    rw [← exp_turn_eq_iff hta ht0 ht1 hp.2 hq.2]
    refine ⟨fun he => ?_, ?_⟩
    · have hn : ‖(r : ℂ) * Complex.exp (turn t * Complex.I)‖ < 1 :=
        (norm_polar hp.1.1).trans_lt (hr1 ⟨_, hp⟩).2
      have hn' : ‖(r' : ℂ) * Complex.exp (turn t' * Complex.I)‖ < 1 :=
        (norm_polar hq.1.1).trans_lt (hr1 ⟨_, hq⟩).2
      have h2 := H.endChart.symm.injOn (mem_endChart_target H hn) (mem_endChart_target H hn') he
      obtain rfl : r = r' := by
        have hn2 := congrArg norm h2
        rwa [norm_polar hp.1.1, norm_polar hq.1.1] at hn2
      rcases eq_or_ne r 0 with h0 | h0
      · exact ⟨rfl, .inl h0⟩
      · exact ⟨rfl, .inr (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h2)⟩
    · rintro ⟨rfl, h | h⟩
      · simp [chartPolar, h]
      · rw [chartPolar, chartPolar, h]
  have hmix : ∀ (x : K) (p : R), P (.inl x) = P (.inr p) ↔ F (.inl x) = F (.inr p) := by
    rintro ⟨x, hx⟩ ⟨⟨r, t⟩, hr, ht⟩
    show x = chartPolar H r (turn t) ↔ f₁ x = ψ (Surface.polar Z (2 * r) t)
    constructor
    · intro he
      obtain rfl : r = 1 / 4 := hr.2.antisymm (not_lt.1 fun hlt => hx (he ▸
        (chartPolar_mem_ball_iff H ⟨hr.1, by linarith⟩ (by norm_num)).2 hlt))
      rw [he, (hedge t ht).2, Surface.markedCircle]
      norm_num
    · intro he
      rcases hf₁r.le (mem_image_of_mem f₁ hx) with ⟨y, hy, hye⟩ | ⟨t', ht', hte⟩
      · exact absurd (hye.trans he) (hP.ne_boundary hy _)
      have hx' : x = chartPolar H (1 / 4) (turn t') :=
        hKi hx (hedge t' ht').1 (hte.symm.trans (hedge t' ht').2.symm)
      have hpol : Surface.polar Z (2 * (1 / 4)) t' = Surface.polar Z (2 * r) t := by
        rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
        exact hψi (hte.trans he)
      exact hx'.trans ((hpp ⟨(1 / 4, t'), ⟨by norm_num, le_rfl⟩, ht'⟩ ⟨(r, t), hr, ht⟩).2 hpol)
  have hfib : ∀ a b, P a = P b ↔ F a = F b := by
    rintro (x | p) (y | q)
    · exact ⟨fun he => congrArg f₁ he, fun he => hKi x.2 y.2 he⟩
    · exact hmix x q
    · rw [eq_comm, hmix y p, eq_comm]
    · exact (hpp p q).trans hψi.eq_iff.symm
  have hPs : Surjective P := fun x => by
    by_cases hx : x ∈ K
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := not_not.1 hx
    obtain ⟨t, ht, hzt⟩ := exists_turn_eq (z := z) htc ht0 ht1
    exact ⟨.inr ⟨(‖z‖, t), ⟨norm_nonneg _, (mem_ball_zero_iff.1 hz).le⟩, ht⟩,
      congrArg H.endChart.symm hzt.symm⟩
  have : Nonempty Y := ⟨ψ (Surface.markedCircle Z 0)⟩
  obtain ⟨f, hf, hfr, hfP⟩ := exists_embedding_of_fibres hPc hPs hFc hfib
  refine ⟨f, hf, ?_, fun x hx => ?_, fun r hr t ht => hfP (.inr ⟨(r, t), hr, ht⟩),
    fun r hr t ht => ?_⟩
  · rw [hfr]
    ext y
    constructor
    · rintro ⟨x | ⟨⟨r, t⟩, hr, ht⟩, rfl⟩
      · rcases hf₁r.le (mem_image_of_mem f₁ x.2) with h | ⟨t, -, he⟩
        · exact .inl h
        · exact .inr ⟨_, (markedCircle_mem t).1, he⟩
      · exact .inr (mem_image_of_mem ψ
          ⟨2 * r, t, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩)
    · rintro (hy | ⟨z, hz, rfl⟩)
      · obtain ⟨x, hx, hxy⟩ := hf₁r.ge (Or.inl hy)
        exact ⟨.inl ⟨x, hx⟩, hxy⟩
      · obtain ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ := markedDisc_eq_polar.le hz
        refine ⟨.inr ⟨(r / 2, t), ⟨by linarith [hr.1], by linarith [hr.2]⟩, ht⟩, ?_⟩
        show ψ (Surface.polar Z (2 * (r / 2)) t) = ψ (Surface.polar Z r t)
        rw [mul_div_cancel₀ r two_ne_zero]
  · have hxK : x ∈ K := fun hm => hx (image_mono (ball_subset_ball (by norm_num)) hm)
    exact (hfP (.inl ⟨x, hxK⟩)).trans (hf₁o x hx)
  · have hxK : chartPolar H r (turn t) ∈ K := fun hm =>
      not_lt.2 hr.1.le ((chartPolar_mem_ball_iff H ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (by norm_num)).1 hm)
    have := (hfP (.inl ⟨_, hxK⟩)).trans (hf₁p r ⟨hr.1.le, hr.2⟩ t ht)
    rwa [if_neg hr.1.ne'] at this

end FloerTheory.BorderedUniqueness

end
