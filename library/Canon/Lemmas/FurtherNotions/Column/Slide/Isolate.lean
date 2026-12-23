/-
Isolation of the strand of a relative framed link over a point of the disc.
-/
import Canon.Lemmas.FurtherNotions.Column.Basic
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# The strand of a link over a point of the disc

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, let `(b, a)` parametrise a relative
framed link of the region with a dent, and let exactly one point of its centre lines lie over the
point `q₀` of the open disc.  This file shows that over a small disc about `q₀` the narrowings of
the link by the tapers `(η, Skein.taperFun δ₀ η)`, for all small `η`, consist of the narrowed band
through that point alone: the other pieces of the bands are compact and their centre lines do not
pass over `q₀`.

## Main results

* `FurtherNotions.Column.IsColumn.exists_forall_notMem_image_closedBall`: a compact family of points
  none of which lies over `q₀` on the centre lines stays off a small disc about `q₀` near the centre
  lines.
* `FurtherNotions.Column.IsColumn.exists_isolated_band`,
  `FurtherNotions.Column.IsColumn.exists_isolated_arc`: the isolation of the strand, for a closed band
  and for a rectangle. -/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

namespace IsColumn

/-- Let `f` be a continuous map of a compact set `C` of parameters to the manifold and `θ` a
continuous function on `C`.  If no parameter with `θ = 0` is sent to the vertical line over `q₀`,
then the parameters with small `|θ|` are not sent into the column over a small disc about `q₀`. -/
theorem exists_forall_notMem_image_closedBall (hΦ : IsColumn I Φ) {T : Type*}
    [TopologicalSpace T] [T2Space T] {C : Set T} (hC : IsCompact C) {f : T → W}
    (hf : ContinuousOn f C) {θ : T → ℝ} (hθ : ContinuousOn θ C) {q₀ : EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ p ∈ C, θ p = 0 → f p ∉ line Φ q₀) :
    ∃ r' η₀ : ℝ, 0 < r' ∧ 0 < η₀ ∧
      ∀ p ∈ C, |θ p| ≤ η₀ → f p ∉ Φ '' (Metric.closedBall q₀ r' ×ˢ univ) := by
  -- the parameters with `θ = 0` are sent to a compact set which does not meet the vertical line
  have hC₀ : IsCompact (C ∩ θ ⁻¹' {0}) :=
    hC.of_isClosed_subset (hθ.preimage_isClosed_of_isClosed hC.isClosed isClosed_singleton)
      inter_subset_left
  have hA : IsCompact (f '' (C ∩ θ ⁻¹' {0})) :=
    hC₀.image_of_continuousOn (hf.mono inter_subset_left)
  have hline : IsCompact (line Φ q₀) :=
    (isCompact_singleton.prod isCompact_univ).image hΦ.contMDiff.continuous
  have hq : Disjoint (f '' (C ∩ θ ⁻¹' {0})) (line Φ q₀) := by
    rw [disjoint_left]
    rintro _ ⟨p, ⟨hpC, hp0⟩, rfl⟩
    exact h0 p hpC hp0
  obtain ⟨U, V, hU, hV, hAU, hqV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA hline hq
  -- the column over a small disc about `q₀` is sent into `V`
  obtain ⟨u, v, hu, -, hqu, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := q₀)) (isCompact_univ (X := unitInterval))
    (hV.preimage hΦ.contMDiff.continuous) fun p hp => hqV (mem_image_of_mem Φ hp)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu q₀ (hqu rfl)
  -- the parameters sent outside `U` have `θ` away from `0`
  have hB : IsCompact (C ∩ f ⁻¹' Uᶜ) :=
    hC.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hC.isClosed hU.isClosed_compl)
      inter_subset_left
  have hθB : IsClosed (θ '' (C ∩ f ⁻¹' Uᶜ)) :=
    (hB.image_of_continuousOn (hθ.mono inter_subset_left)).isClosed
  have h0B : (0 : ℝ) ∉ θ '' (C ∩ f ⁻¹' Uᶜ) := by
    rintro ⟨p, ⟨hpC, hpU⟩, hp0⟩
    exact hpU (hAU ⟨p, ⟨hpC, hp0⟩, rfl⟩)
  obtain ⟨η₁, hη₁, hη₁B⟩ := Metric.isOpen_iff.1 hθB.isOpen_compl 0 h0B
  refine ⟨ε / 2, η₁ / 2, half_pos hε, half_pos hη₁, fun p hpC hpθ hpD => ?_⟩
  obtain ⟨z, hz, hzp⟩ := hpD
  have hpV : f p ∈ V := by
    rw [← hzp]
    exact huv ⟨hεu (Metric.closedBall_subset_ball (half_lt_self hε) hz.1), hv (mem_univ _)⟩
  have hpU : f p ∉ U := fun hpU => disjoint_left.1 hUV hpU hpV
  have hball : θ p ∈ Metric.ball (0 : ℝ) η₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hpθ (half_lt_self hη₁)
  exact hη₁B hball ⟨p, ⟨hpC, hpU⟩, rfl⟩

/-- **Isolation, closed band.**  If the centre line of the closed band `b i₀` passes over
the point `q₀` of the open disc at the parameter `s₀`, and no other point of a centre line
lies over `q₀`, then over a small disc about `q₀` the narrowings of the link by the tapers
`(η, taperFun δ₀ η)`, `η` small, are the narrowings of the band `b i₀` near `(s₀, 0)`. -/
theorem exists_isolated_band [IsManifold I ∞ W] (hΦ : IsColumn I Φ) {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I (dented Φ) ξ b a) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hend : ∀ j s t, 0 ≤ s → s ≤ 1 → (s ≤ δ₀ ∨ 1 - δ₀ ≤ s) → |t| ≤ 1 →
      a j (s, t) ∈ outer Φ)
    {q₀ : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {i₀ : Fin n} {s₀ : ℝ}
    (hb : ∀ i s, b i (s, 0) ∈ line Φ q₀ → i = i₀ ∧ ∃ z : ℤ, s = s₀ + z)
    (ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ line Φ q₀) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ r' η₀ : ℝ, 0 < r' ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ x : W, x ∈ Φ '' (Metric.closedBall q₀ r' ×ˢ univ) →
        (x ∈ narrowSet η (taperFun δ₀ η) b a ↔
          ∃ q : ℝ × ℝ, |q.1| < δ ∧ |q.2| ≤ η ∧ b i₀ ((s₀, 0) + q) = x) := by
  refine ⟨1 / 2, by norm_num, fun δ hδ _ => ?_⟩
  have hq₀' : ‖q₀‖ < 1 := mem_ball_zero_iff.1 hq₀
  -- the parameters of the closed bands away from `(i₀, s₀)`, in one period about `s₀`
  set Cb : Set (Fin n × ℝ × ℝ) := {p | p.2.1 ∈ Icc (s₀ - 1 / 2) (s₀ + 1 / 2) ∧
    p.2.2 ∈ Icc (-1 : ℝ) 1 ∧ (p.1 ≠ i₀ ∨ δ ≤ |p.2.1 - s₀|)} with hCb_def
  have hCb : IsCompact Cb := by
    have hbox : IsCompact ((univ : Set (Fin n)) ×ˢ
        (Icc (s₀ - 1 / 2) (s₀ + 1 / 2) ×ˢ Icc (-1 : ℝ) 1)) :=
      isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ fun p hp => ⟨mem_univ _, hp.1, hp.2.1⟩
    have h1 : IsClosed {p : Fin n × ℝ × ℝ | p.2.1 ∈ Icc (s₀ - 1 / 2) (s₀ + 1 / 2)} :=
      isClosed_Icc.preimage continuous_snd.fst
    have h2 : IsClosed {p : Fin n × ℝ × ℝ | p.2.2 ∈ Icc (-1 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd.snd
    have h3 : IsClosed {p : Fin n × ℝ × ℝ | p.1 ≠ i₀} :=
      (isClosed_discrete {i : Fin n | i ≠ i₀}).preimage continuous_fst
    have h4 : IsClosed {p : Fin n × ℝ × ℝ | δ ≤ |p.2.1 - s₀|} :=
      isClosed_le continuous_const
        (continuous_abs.comp (continuous_snd.fst.sub continuous_const))
    exact h1.inter (h2.inter (h3.union h4))
  have hfb : Continuous fun p : Fin n × ℝ × ℝ => b p.1 (p.2.1, p.2.2) := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (h.1.1 i).continuous.comp (by fun_prop)
  obtain ⟨rb, ηb, hrb, hηb, hCb'⟩ := hΦ.exists_forall_notMem_image_closedBall hCb
    hfb.continuousOn (θ := fun p => p.2.2) continuous_snd.snd.continuousOn (q₀ := q₀) (by
      rintro ⟨i, s, t⟩ ⟨hs, -, hbad⟩ ht heq
      have ht0 : t = 0 := ht
      subst ht0
      obtain ⟨hi, z, hz⟩ := hb i s heq
      have hz0 : z = 0 := by
        have h1 : |(z : ℝ)| ≤ 1 / 2 := by
          have : (z : ℝ) = s - s₀ := by rw [hz]; ring
          rw [this, abs_le]
          constructor <;> linarith [hs.1, hs.2]
        have h2 : |(z : ℝ)| < 1 := lt_of_le_of_lt h1 (by norm_num)
        have h3 : |z| < 1 := by exact_mod_cast h2
        exact Int.abs_lt_one_iff.1 h3
      rcases hbad with hbad | hbad
      · exact hbad hi
      · rw [hz, hz0] at hbad
        simp at hbad
        linarith)
  -- the parameters of the rectangles
  set Ca : Set (Fin m × ℝ × ℝ) := (univ : Set (Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    with hCa_def
  have hCa : IsCompact Ca := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hfa : ContinuousOn (fun p : Fin m × ℝ × ℝ => a p.1 (p.2.1, p.2.2)) Ca := by
    refine continuousOn_prod_of_discrete_left.2 fun j => ?_
    exact (h.2.2.1 j).continuousOn.comp (by fun_prop) fun p hp => hp.2
  obtain ⟨ra, ηa, hra, hηa, hCa'⟩ := hΦ.exists_forall_notMem_image_closedBall hCa hfa
    (θ := fun p => p.2.2) continuous_snd.snd.continuousOn (q₀ := q₀) (by
      rintro ⟨j, s, t⟩ ⟨-, hs, -⟩ ht
      have ht0 : t = 0 := ht
      subst ht0
      exact ha j s hs)
  refine ⟨min (min rb ra) ((1 - ‖q₀‖) / 2), min (min ηb ηa) 1,
    lt_min (lt_min hrb hra) (by linarith), lt_min (lt_min hηb hηa) one_pos, min_le_right _ _,
    fun η hη hηle x hx => ?_⟩
  have hη1 : η ≤ 1 := hηle.trans (min_le_right _ _)
  have hηb' : η ≤ ηb := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηa' : η ≤ ηa := hηle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htap : IsTaper η (taperFun δ₀ η) := isTaper_taperFun hη hη1
  have hxb : x ∈ Φ '' (Metric.closedBall q₀ rb ×ˢ univ) :=
    image_mono (prod_mono (Metric.closedBall_subset_closedBall
      ((min_le_left _ _).trans (min_le_left _ _))) subset_rfl) hx
  have hxa : x ∈ Φ '' (Metric.closedBall q₀ ra ×ˢ univ) :=
    image_mono (prod_mono (Metric.closedBall_subset_closedBall
      ((min_le_left _ _).trans (min_le_right _ _))) subset_rfl) hx
  have hxd : x ∉ outer Φ := by
    obtain ⟨v, hv, rfl⟩ := hx
    rw [apply_mem_outer_iff hΦ.injective, not_le]
    have h1 : dist v.1 q₀ ≤ (1 - ‖q₀‖) / 2 :=
      (Metric.mem_closedBall.1 hv.1).trans (min_le_right _ _)
    have h2 : ‖v.1‖ ≤ ‖v.1 - q₀‖ + ‖q₀‖ := by
      simpa using norm_add_le (v.1 - q₀) q₀
    rw [dist_eq_norm] at h1
    linarith
  rw [mem_narrowSet_iff htap]
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · -- a point of a closed band: move the parameter into the period about `s₀`
      have hper : b i (s - round (s - s₀), t) = b i (s, t) := by
        have h1 := apply_add_int_of_periodic (h.1.2.1 i) (-round (s - s₀)) s t
        rw [← h1]
        push_cast
        ring_nf
      have hround : |s - round (s - s₀) - s₀| ≤ 1 / 2 := by
        have := abs_sub_round (s - s₀)
        rwa [show s - s₀ - round (s - s₀) = s - round (s - s₀) - s₀ by ring] at this
      by_cases hbad : i ≠ i₀ ∨ δ ≤ |s - round (s - s₀) - s₀|
      · exfalso
        refine hCb' (i, s - round (s - s₀), t) ⟨?_, abs_le.1 (ht.trans hη1), hbad⟩
          (ht.trans hηb') ?_
        · rw [abs_le] at hround
          constructor <;> linarith [hround.1, hround.2]
        · change b i (s - round (s - s₀), t) ∈ _
          rw [hper]
          exact hxb
      · push Not at hbad
        obtain ⟨hi, hlt⟩ := hbad
        subst hi
        refine ⟨(s - round (s - s₀) - s₀, t), hlt, ht, ?_⟩
        rw [Prod.mk_add_mk, zero_add, add_sub_cancel, hper]
    · -- a point of a rectangle is not over the small disc
      exfalso
      have ht1 : |t| ≤ 1 := ht.trans (htap.width_le_one s ⟨hs0, hs1⟩)
      by_cases hs : s ≤ δ₀ ∨ 1 - δ₀ ≤ s
      · exact hxd (hend j s t hs0 hs1 hs ht1)
      · push Not at hs
        rw [taperFun_eq hδ₀ hs.1.le hs.2.le] at ht
        exact hCa' (j, s, t) ⟨mem_univ _, ⟨hs0, hs1⟩, abs_le.1 ht1⟩ (ht.trans hηa') hxa
  · rintro ⟨q, -, hq2, rfl⟩
    have hq : ((s₀, 0) : ℝ × ℝ) + q = (s₀ + q.1, q.2) := by ext <;> simp
    exact Or.inl ⟨i₀, s₀ + q.1, q.2, hq2, by rw [hq]⟩

/-- **Isolation, rectangle.**  If the centre line of the rectangle `a j₀` passes over the
point `q₀` of the open disc at the parameter `s₀`, and no other point of a centre line lies
over `q₀`, then over a small disc about `q₀` the narrowings of the link by the tapers
`(η, taperFun δ₀ η)`, `η` small, are the narrowings of the rectangle `a j₀` near `(s₀, 0)`. -/
theorem exists_isolated_arc [IsManifold I ∞ W] (hΦ : IsColumn I Φ) {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I (dented Φ) ξ b a) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hend : ∀ j s t, 0 ≤ s → s ≤ 1 → (s ≤ δ₀ ∨ 1 - δ₀ ≤ s) → |t| ≤ 1 →
      a j (s, t) ∈ outer Φ)
    {q₀ : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {j₀ : Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (h₀ : a j₀ (s₀, 0) ∈ line Φ q₀)
    (hb : ∀ i s, b i (s, 0) ∉ line Φ q₀)
    (ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ line Φ q₀ → j = j₀ ∧ s = s₀) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ r' η₀ : ℝ, 0 < r' ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η, 0 < η → η ≤ η₀ → ∀ x : W, x ∈ Φ '' (Metric.closedBall q₀ r' ×ˢ univ) →
        (x ∈ narrowSet η (taperFun δ₀ η) b a ↔
          ∃ q : ℝ × ℝ, |q.1| < δ ∧ |q.2| ≤ η ∧ a j₀ ((s₀, 0) + q) = x) := by
  have hq₀' : ‖q₀‖ < 1 := mem_ball_zero_iff.1 hq₀
  -- the parameter `s₀` is away from the two ends
  have hs₀' : δ₀ < s₀ ∧ s₀ < 1 - δ₀ := by
    by_contra hcon
    have hs : s₀ ≤ δ₀ ∨ 1 - δ₀ ≤ s₀ := by
      by_cases h1 : δ₀ < s₀
      · exact Or.inr (not_lt.1 fun h2 => hcon ⟨h1, h2⟩)
      · exact Or.inl (not_lt.1 h1)
    have h1 := hend j₀ s₀ 0 hs₀.1 hs₀.2 hs (by norm_num)
    exact h1 (image_mono (prod_mono (singleton_subset_iff.2 hq₀) subset_rfl) h₀)
  refine ⟨min (s₀ - δ₀) (1 - δ₀ - s₀), lt_min (by linarith [hs₀'.1]) (by linarith [hs₀'.2]),
    fun δ hδ hδ1 => ?_⟩
  have hδa : δ ≤ s₀ - δ₀ := hδ1.trans (min_le_left _ _)
  have hδb : δ ≤ 1 - δ₀ - s₀ := hδ1.trans (min_le_right _ _)
  -- the parameters of the closed bands, in one period
  set Cb : Set (Fin n × ℝ × ℝ) := (univ : Set (Fin n)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    with hCb_def
  have hCb : IsCompact Cb := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hfb : Continuous fun p : Fin n × ℝ × ℝ => b p.1 (p.2.1, p.2.2) := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (h.1.1 i).continuous.comp (by fun_prop)
  obtain ⟨rb, ηb, hrb, hηb, hCb'⟩ := hΦ.exists_forall_notMem_image_closedBall hCb
    hfb.continuousOn (θ := fun p => p.2.2) continuous_snd.snd.continuousOn (q₀ := q₀) (by
      rintro ⟨i, s, t⟩ - ht
      have ht0 : t = 0 := ht
      subst ht0
      exact hb i s)
  -- the parameters of the rectangles away from `(j₀, s₀)`
  set Ca : Set (Fin m × ℝ × ℝ) := {p | p.2.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Icc (-1 : ℝ) 1 ∧
    (p.1 ≠ j₀ ∨ δ ≤ |p.2.1 - s₀|)} with hCa_def
  have hCasub : Ca ⊆ (univ : Set (Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun p hp => ⟨mem_univ _, hp.1, hp.2.1⟩
  have hCa : IsCompact Ca := by
    have hbox : IsCompact ((univ : Set (Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ hCasub
    have h1 : IsClosed {p : Fin m × ℝ × ℝ | p.2.1 ∈ Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd.fst
    have h2 : IsClosed {p : Fin m × ℝ × ℝ | p.2.2 ∈ Icc (-1 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd.snd
    have h3 : IsClosed {p : Fin m × ℝ × ℝ | p.1 ≠ j₀} :=
      (isClosed_discrete {j : Fin m | j ≠ j₀}).preimage continuous_fst
    have h4 : IsClosed {p : Fin m × ℝ × ℝ | δ ≤ |p.2.1 - s₀|} :=
      isClosed_le continuous_const
        (continuous_abs.comp (continuous_snd.fst.sub continuous_const))
    exact h1.inter (h2.inter (h3.union h4))
  have hfa : ContinuousOn (fun p : Fin m × ℝ × ℝ => a p.1 (p.2.1, p.2.2)) Ca := by
    refine ContinuousOn.mono (continuousOn_prod_of_discrete_left.2 fun j => ?_) hCasub
    exact (h.2.2.1 j).continuousOn.comp (by fun_prop) fun p hp => hp.2
  obtain ⟨ra, ηa, hra, hηa, hCa'⟩ := hΦ.exists_forall_notMem_image_closedBall hCa hfa
    (θ := fun p => p.2.2) continuous_snd.snd.continuousOn (q₀ := q₀) (by
      rintro ⟨j, s, t⟩ ⟨hs, -, hbad⟩ ht heq
      have ht0 : t = 0 := ht
      subst ht0
      obtain ⟨hj, hss⟩ := ha j s hs heq
      rcases hbad with hbad | hbad
      · exact hbad hj
      · rw [hss] at hbad
        simp at hbad
        linarith)
  refine ⟨min (min rb ra) ((1 - ‖q₀‖) / 2), min (min ηb ηa) 1,
    lt_min (lt_min hrb hra) (by linarith), lt_min (lt_min hηb hηa) one_pos, min_le_right _ _,
    fun η hη hηle x hx => ?_⟩
  have hη1 : η ≤ 1 := hηle.trans (min_le_right _ _)
  have hηb' : η ≤ ηb := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηa' : η ≤ ηa := hηle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htap : IsTaper η (taperFun δ₀ η) := isTaper_taperFun hη hη1
  have hxb : x ∈ Φ '' (Metric.closedBall q₀ rb ×ˢ univ) :=
    image_mono (prod_mono (Metric.closedBall_subset_closedBall
      ((min_le_left _ _).trans (min_le_left _ _))) subset_rfl) hx
  have hxa : x ∈ Φ '' (Metric.closedBall q₀ ra ×ˢ univ) :=
    image_mono (prod_mono (Metric.closedBall_subset_closedBall
      ((min_le_left _ _).trans (min_le_right _ _))) subset_rfl) hx
  have hxd : x ∉ outer Φ := by
    obtain ⟨v, hv, rfl⟩ := hx
    rw [apply_mem_outer_iff hΦ.injective, not_le]
    have h1 : dist v.1 q₀ ≤ (1 - ‖q₀‖) / 2 :=
      (Metric.mem_closedBall.1 hv.1).trans (min_le_right _ _)
    have h2 : ‖v.1‖ ≤ ‖v.1 - q₀‖ + ‖q₀‖ := by
      simpa using norm_add_le (v.1 - q₀) q₀
    rw [dist_eq_norm] at h1
    linarith
  rw [mem_narrowSet_iff htap]
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · -- a point of a closed band is not over the small disc
      exfalso
      have hfr : b i (Int.fract s, t) = b i (s, t) := by
        have h1 := apply_add_int_of_periodic (h.1.2.1 i) (-⌊s⌋) s t
        rw [← h1, Int.fract]
        push_cast
        ring_nf
      refine hCb' (i, Int.fract s, t) ⟨mem_univ _, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        abs_le.1 (ht.trans hη1)⟩ (ht.trans hηb') ?_
      change b i (Int.fract s, t) ∈ _
      rw [hfr]
      exact hxb
    · -- a point of a rectangle
      have ht1 : |t| ≤ 1 := ht.trans (htap.width_le_one s ⟨hs0, hs1⟩)
      by_cases hs : s ≤ δ₀ ∨ 1 - δ₀ ≤ s
      · exact absurd (hend j s t hs0 hs1 hs ht1) hxd
      · push Not at hs
        rw [taperFun_eq hδ₀ hs.1.le hs.2.le] at ht
        by_cases hbad : j ≠ j₀ ∨ δ ≤ |s - s₀|
        · exact absurd hxa (hCa' (j, s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht1, hbad⟩ (ht.trans hηa'))
        · push Not at hbad
          obtain ⟨hj, hlt⟩ := hbad
          subst hj
          refine ⟨(s - s₀, t), hlt, ht, ?_⟩
          rw [Prod.mk_add_mk, zero_add, add_sub_cancel]
  · rintro ⟨q, hq1, hq2, rfl⟩
    rw [abs_lt] at hq1
    have hs1 : δ₀ ≤ s₀ + q.1 := by linarith [hq1.1]
    have hs2 : s₀ + q.1 ≤ 1 - δ₀ := by linarith [hq1.2]
    have hq : ((s₀, 0) : ℝ × ℝ) + q = (s₀ + q.1, q.2) := by ext <;> simp
    refine Or.inr ⟨j₀, s₀ + q.1, q.2, by linarith, by linarith, ?_, by rw [hq]⟩
    rwa [taperFun_eq hδ₀ hs1 hs2]

end IsColumn

end FurtherNotions.Column
