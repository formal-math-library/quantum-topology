/-
Small perturbations of a concordance near an interior point.
-/
import Canon.Lemmas.Knot.Concordance.SlabMap
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Small perturbations of a concordance

A concordance of knots of a normed space `E` is a map of the plane into `E × ℝ`, invariant under
the deck translations.  This file gives the criterion for such a map to be a concordance in
terms of Fréchet derivatives, and shows that a concordance remains a concordance when it is
changed a little, in the `C¹` sense, on small discs about the deck translates of an interior
point.  The stability is proved for slab maps (`Knot.IsSlabMap`), the maps of the plane which
are concordances at a set of heights only.

## Main results

* `Knot.isConcordance_iff_fderiv`: a concordance in a normed space in terms of Fréchet
  derivatives.
* `Knot.IsAnnulusHeight.exists_height_bounds`, `Knot.IsConcordance.exists_height_bounds`: away
  from the two edges of the strip, the heights stay away from `0` and `1`.
* `Knot.IsConcordance.snd_mem_of_fderiv_eq_zero`: the critical points of the height of a
  concordance lie in the open parameter strip.
* `Knot.exists_expanding_of_injective_fderiv`: a smooth map of the plane with injective
  derivative at a point expands distances on a disc about the point.
* `Knot.IsSlabMap.exists_forall_isSlabMap_of_close`: a smooth deck invariant map that agrees
  with a slab map outside small discs about the deck translates of an interior point, whose
  height is an inner point of the set of heights, and whose derivative is close to that of the
  slab map on these discs is a slab map for the same set of heights.
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ K₁ : Link 𝓘(ℝ, E) E 1}
  {F : ℝ × ℝ → E × ℝ}

/-! ### Concordances in terms of Fréchet derivatives -/

/-- A concordance between knots of a normed space, in terms of Fréchet derivatives. -/
theorem isConcordance_iff_fderiv :
    IsConcordance K₀ K₁ F ↔
      ContDiff ℝ ∞ F ∧ (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
      (∃ ε > 0, ∀ t u, u < ε → F (t, u) = (K₀ 0 t, u)) ∧
      (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = (K₁ 0 t, u)) ∧
      (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
      (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ p, Function.Injective (fderiv ℝ F p) := by
  unfold IsConcordance
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    chartedSpaceSelf_prod]
  simp only [contMDiff_iff_contDiff, mfderiv_eq_fderiv]
  exact Iff.rfl

/-! ### Maps of the plane invariant under the deck translations -/

/-- A map of the plane that is invariant under the first deck translation is invariant under
all of them. -/
theorem apply_add_deck_of_forall {V : Type*} {G : ℝ × ℝ → V} (h : ∀ p, G (p + deck 1) = G p)
    (p : ℝ × ℝ) (k : ℤ) : G (p + deck k) = G p := by
  have hperiodic : Function.Periodic (fun t : ℝ => G (t, p.2)) (2 * Real.pi) := fun t => by
    have := h (t, p.2)
    simpa [deck] using this
  have h1 := hperiodic.int_mul k p.1
  have e : p + deck k = (p.1 + k * (2 * Real.pi), p.2) := by
    ext <;> simp [deck]
  rw [e]
  exact h1

/-- The derivative of a map of the plane that is invariant under the first deck translation is
invariant under all of them. -/
theorem fderiv_add_deck_of_forall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : ℝ × ℝ → V} (h : ∀ p, G (p + deck 1) = G p) (p : ℝ × ℝ) (k : ℤ) :
    fderiv ℝ G (p + deck k) = fderiv ℝ G p := by
  have h' : (fun x => G (x + deck k)) = G := funext fun x => apply_add_deck_of_forall h x k
  rw [← fderiv_comp_add_right, h']

/-- Every point of the plane is a deck translate of a point whose first parameter lies in
`[0, 2π)`. -/
theorem exists_add_deck_mem_Ico (p : ℝ × ℝ) :
    ∃ k : ℤ, (p + deck k).1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  refine ⟨-toIcoDiv Real.two_pi_pos 0 p.1, ?_⟩
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
  have h2 := self_sub_toIcoMod Real.two_pi_pos 0 p.1
  rw [zero_add] at h1
  have h3 : (p + deck (-toIcoDiv Real.two_pi_pos 0 p.1)).1 = toIcoMod Real.two_pi_pos 0 p.1 := by
    simp only [Prod.fst_add, deck_fst, Int.cast_neg, neg_mul]
    rw [zsmul_eq_mul] at h2
    linarith
  rw [h3]
  exact h1

/-- A point at distance more than `ρ` from all deck translates of `c` has a neighbourhood of
such points. -/
theorem eventually_forall_lt_norm_sub_deck {c p : ℝ × ℝ} {ρ : ℝ}
    (h : ∀ k : ℤ, ρ < ‖p - (c + deck k)‖) : ∀ᶠ x in 𝓝 p, ∀ k : ℤ, ρ < ‖x - (c + deck k)‖ := by
  set S : Set (ℝ × ℝ) := (fun x : ℝ × ℝ => x - c) ⁻¹' Set.range deck with hS
  have hSc : IsClosed S := isClosed_range_deck.preimage (continuous_id.sub continuous_const)
  have hmem : ∀ k : ℤ, c + deck k ∈ S := fun k => ⟨k, by simp⟩
  obtain ⟨y, ⟨k₀, hk₀⟩, hyd⟩ := hSc.exists_infDist_eq_dist ⟨_, hmem 0⟩ p
  have hy : y = c + deck k₀ := by
    have hk₀' : deck k₀ = y - c := hk₀
    rw [hk₀']
    abel
  have hlt : ρ < Metric.infDist p S := by
    rw [hyd, hy, dist_eq_norm]
    exact h k₀
  have hopen : IsOpen {x | ρ < Metric.infDist x S} :=
    isOpen_lt continuous_const (Metric.continuous_infDist_pt S)
  filter_upwards [hopen.mem_nhds hlt] with x hx k
  calc ρ < Metric.infDist x S := hx
    _ ≤ dist x (c + deck k) := Metric.infDist_le_dist_of_mem (hmem k)
    _ = ‖x - (c + deck k)‖ := dist_eq_norm _ _

/-! ### Bounds on a concordance -/

/-- A concordance takes each of its values at a point whose first parameter lies in `[0, 2π)`. -/
theorem IsConcordance.exists_mem_Ico (hF : IsConcordance K₀ K₁ F) (t u : ℝ) :
    ∃ t' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), F (t, u) = F (t', u) := by
  have hper : Function.Periodic (fun s => F (s, u)) (2 * Real.pi) := fun s => hF.2.1 s u
  exact hper.exists_mem_Ico₀ Real.two_pi_pos t

/-- The first components of the points of a concordance are the first components of the points
with parameters in the rectangle `[0, 2π] × [0, 1]`. -/
theorem IsConcordance.exists_mem_rect (hF : IsConcordance K₀ K₁ F) (p : ℝ × ℝ) :
    ∃ q ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1, (F p).1 = (F q).1 := by
  obtain ⟨t', ht', he⟩ := hF.exists_mem_Ico p.1 p.2
  obtain ⟨-, -, ⟨ε₀, hε₀, hbot⟩, ⟨ε₁, hε₁, htop⟩, -⟩ := hF
  have ht'' : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht'.1, ht'.2.le⟩
  rcases lt_or_ge p.2 0 with h | h
  · refine ⟨(t', 0), ⟨ht'', by simp⟩, ?_⟩
    rw [show p = (p.1, p.2) from rfl, he, hbot t' p.2 (h.trans hε₀), hbot t' 0 hε₀]
  rcases le_or_gt p.2 1 with h' | h'
  · exact ⟨(t', p.2), ⟨ht'', h, h'⟩, by rw [show p = (p.1, p.2) from rfl, he]⟩
  · refine ⟨(t', 1), ⟨ht'', by simp⟩, ?_⟩
    rw [show p = (p.1, p.2) from rfl, he, htop t' p.2 (by linarith), htop t' 1 (by linarith)]

/-- The first components of the points of a concordance are bounded. -/
theorem IsConcordance.exists_norm_fst_le (hF : IsConcordance K₀ K₁ F) :
    ∃ R, ∀ p, ‖(F p).1‖ ≤ R := by
  have hc : Continuous fun q => (F q).1 :=
    (contDiff_fst.comp (isConcordance_iff_fderiv.1 hF).1).continuous
  obtain ⟨R, hR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨R, fun p => ?_⟩
  obtain ⟨q, hq, he⟩ := hF.exists_mem_rect p
  rw [he]
  exact hR q hq

/-- Away from the two edges of the strip, the values of a height function on the periodic strip
stay away from `0` and `1`. -/
theorem IsAnnulusHeight.exists_height_bounds {g : ℝ × ℝ → ℝ} (hg : IsAnnulusHeight g) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ δ, 0 < δ ∧ ∀ t u, ε ≤ u → u ≤ 1 - ε → δ ≤ g (t, u) ∧ g (t, u) ≤ 1 - δ := by
  have hc : Continuous g := hg.contDiff.continuous
  have hS : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc ε (1 - ε)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc ε (1 - ε)).Nonempty :=
    ⟨(0, 1 / 2), ⟨le_rfl, Real.two_pi_pos.le⟩, by constructor <;> linarith⟩
  obtain ⟨q₁, hq₁, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  obtain ⟨q₂, hq₂, hmax⟩ := hS.exists_isMaxOn hne hc.continuousOn
  have h1 : 0 < g q₁ := (hg.mem_Ioo q₁.1 q₁.2 (by linarith [hq₁.2.1]) (by linarith [hq₁.2.2])).1
  have h2 : g q₂ < 1 := (hg.mem_Ioo q₂.1 q₂.2 (by linarith [hq₂.2.1]) (by linarith [hq₂.2.2])).2
  refine ⟨min (g q₁) (1 - g q₂), lt_min h1 (by linarith), fun t u hu hu' => ?_⟩
  have hper : Function.Periodic (fun s => g (s, u)) (2 * Real.pi) := fun s => hg.periodic s u
  obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  have hq : (t', u) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc ε (1 - ε) :=
    ⟨⟨ht'.1, ht'.2.le⟩, hu, hu'⟩
  have he' : g (t, u) = g (t', u) := he
  rw [he']
  have a1 : g q₁ ≤ g (t', u) := hmin hq
  have a2 : g (t', u) ≤ g q₂ := hmax hq
  exact ⟨(min_le_left _ _).trans a1, by linarith [min_le_right (g q₁) (1 - g q₂)]⟩

/-- Away from its two ends, the heights of a concordance stay away from `0` and `1`. -/
theorem IsConcordance.exists_height_bounds (hF : IsConcordance K₀ K₁ F) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) :
    ∃ δ, 0 < δ ∧ ∀ t u, ε ≤ u → u ≤ 1 - ε → δ ≤ (F (t, u)).2 ∧ (F (t, u)).2 ≤ 1 - δ :=
  hF.isAnnulusHeight.exists_height_bounds hε hε'

/-- The critical points of the height of a concordance have their second parameter strictly
between `0` and `1`. -/
theorem IsConcordance.snd_mem_of_fderiv_eq_zero (hF : IsConcordance K₀ K₁ F) {p : ℝ × ℝ}
    (hp : fderiv ℝ (fun q => (F q).2) p = 0) : 0 < p.2 ∧ p.2 < 1 :=
  hF.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero hp

/-! ### A map with injective derivative expands distances locally -/

/-- A smooth map of the plane whose derivative at `c` is injective expands distances, by a
fixed positive factor, on a disc about `c`; so does its derivative at every point of the
disc. -/
theorem exists_expanding_of_injective_fderiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F) {c : ℝ × ℝ}
    (hc : Function.Injective (fderiv ℝ F c)) :
    ∃ ρ₁ > 0, ∃ μ > 0, (∀ p q, ‖p - c‖ < ρ₁ → ‖q - c‖ < ρ₁ → μ * ‖p - q‖ ≤ ‖F p - F q‖) ∧
      ∀ p, ‖p - c‖ < ρ₁ → ∀ v, μ * ‖v‖ ≤ ‖fderiv ℝ F p v‖ := by
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ F c : ℝ × ℝ →ₗ[ℝ] V) (LinearMap.ker_eq_bot.2 hc)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hlow : ∀ v, (K : ℝ)⁻¹ * ‖v‖ ≤ ‖fderiv ℝ F c v‖ := fun v => by
    rw [inv_mul_le_iff₀ hKr]
    exact (fderiv ℝ F c).bound_of_antilipschitz hK v
  have hcont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt ((K : ℝ)⁻¹ / 2)
    (by positivity)
  refine ⟨ρ₁, hρ₁, (K : ℝ)⁻¹ / 2, by positivity, fun p q hp hq => ?_, fun p hp v => ?_⟩
  · have hH : ∀ x ∈ Metric.ball c ρ₁,
        DifferentiableAt ℝ (fun x => F x - fderiv ℝ F c x) x := fun x _ =>
      (hFd x).sub (fderiv ℝ F c).differentiableAt
    have hbound : ∀ x ∈ Metric.ball c ρ₁,
        ‖fderiv ℝ (fun x => F x - fderiv ℝ F c x) x‖ ≤ (K : ℝ)⁻¹ / 2 := fun x hx => by
      rw [fderiv_fun_sub (hFd x) (fderiv ℝ F c).differentiableAt, ContinuousLinearMap.fderiv,
        ← dist_eq_norm]
      exact (hball (Metric.mem_ball.1 hx)).le
    have hmv := (convex_ball c ρ₁).norm_image_sub_le_of_norm_fderiv_le hH hbound (x := q)
      (y := p) (by rwa [Metric.mem_ball, dist_eq_norm]) (by rwa [Metric.mem_ball, dist_eq_norm])
    have h1 := hlow (p - q)
    have h2 : fderiv ℝ F c (p - q) =
        (F p - F q) - ((F p - fderiv ℝ F c p) - (F q - fderiv ℝ F c q)) := by
      rw [map_sub]
      abel
    have h3 : ‖fderiv ℝ F c (p - q)‖ ≤
        ‖F p - F q‖ + ‖(F p - fderiv ℝ F c p) - (F q - fderiv ℝ F c q)‖ := by
      rw [h2]
      exact norm_sub_le _ _
    linarith
  · have h1 := hlow v
    have h2 : ‖(fderiv ℝ F p - fderiv ℝ F c) v‖ ≤ (K : ℝ)⁻¹ / 2 * ‖v‖ := by
      refine (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← dist_eq_norm]
      exact (hball (by rwa [dist_eq_norm])).le
    have h3 : ‖fderiv ℝ F c v‖ ≤ ‖fderiv ℝ F p v‖ + ‖(fderiv ℝ F p - fderiv ℝ F c) v‖ := by
      calc ‖fderiv ℝ F c v‖ = ‖fderiv ℝ F p v - (fderiv ℝ F p - fderiv ℝ F c) v‖ := by simp
        _ ≤ ‖fderiv ℝ F p v‖ + ‖(fderiv ℝ F p - fderiv ℝ F c) v‖ := norm_sub_le _ _
    linarith

/-! ### Small perturbations of a slab map near an interior point -/

/-- The image of a small closed disc about an interior point `c` of the parameter strip, on
which the heights of the slab map `F` lie in its set of heights `S`, stays at a positive
distance from the images of the points outside the discs of a larger radius about the deck
translates of `c`. -/
theorem IsSlabMap.exists_forall_le_norm_sub {S : Set ℝ} (hF : IsSlabMap F S) {c : ℝ × ℝ}
    {ρ₀ ρ₁ : ℝ} (h0 : 0 ≤ ρ₀) (h01 : ρ₀ < ρ₁) (hc0 : ρ₀ < c.2) (hc1 : c.2 + ρ₀ < 1)
    (hS : ∀ p, ‖p - c‖ ≤ ρ₀ → (F p).2 ∈ S) :
    ∃ d > 0, ∀ p q, ‖p - c‖ ≤ ρ₀ → (∀ k : ℤ, ρ₁ ≤ ‖q - (c + deck k)‖) → d ≤ ‖F p - F q‖ := by
  have hcont : Continuous F := hF.contDiff.continuous
  -- the heights over the disc stay away from `0` and `1`
  obtain ⟨δ, hδ, hδ''⟩ := hF.isAnnulusHeight.exists_height_bounds
    (ε := min (c.2 - ρ₀) (1 - c.2 - ρ₀))
    (lt_min (by linarith) (by linarith)) (by
      have := min_le_left (c.2 - ρ₀) (1 - c.2 - ρ₀)
      have := min_le_right (c.2 - ρ₀) (1 - c.2 - ρ₀)
      linarith)
  have hδ' : ∀ t u, min (c.2 - ρ₀) (1 - c.2 - ρ₀) ≤ u → u ≤ 1 - min (c.2 - ρ₀) (1 - c.2 - ρ₀) →
      δ ≤ (F (t, u)).2 ∧ (F (t, u)).2 ≤ 1 - δ := hδ''
  have hheight : ∀ p, ‖p - c‖ ≤ ρ₀ → δ ≤ (F p).2 ∧ (F p).2 ≤ 1 - δ := fun p hp => by
    have h1 : |p.2 - c.2| ≤ ρ₀ := (norm_snd_le (p - c)).trans hp
    have h2 := abs_le.1 h1
    exact hδ' p.1 p.2 (by linarith [min_le_left (c.2 - ρ₀) (1 - c.2 - ρ₀), h2.1])
      (by linarith [min_le_right (c.2 - ρ₀) (1 - c.2 - ρ₀), h2.2])
  -- the far points of a fundamental rectangle
  set Q : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1) ∩
    ⋂ k : ℤ, {q | ρ₁ ≤ ‖q - (c + deck k)‖} with hQ
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_iInter fun k => isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm)
  obtain ⟨d₁, hd₁, hd₁'⟩ := ((isCompact_closedBall c ρ₀).prod hQc).exists_forall_le'
    (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => ‖F z.1 - F z.2‖)
    ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).norm.continuousOn (a := 0) (by
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      have h3 : ‖p - c‖ ≤ ρ₀ := by simpa [dist_eq_norm] using hp
      obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (hS p h3) (show F p = F q from heq)
      have h1 : ρ₁ ≤ ‖q - (c + deck (-k))‖ := Set.mem_iInter.1 hq.2 (-k)
      have h2 : q - (c + deck (-k)) = p - c := by
        rw [hk, deck_neg]
        abel
      rw [h2] at h1
      linarith)
  refine ⟨min d₁ δ, lt_min hd₁ hδ, fun p q hp hq => ?_⟩
  obtain ⟨hpδ, hpδ'⟩ := hheight p hp
  have hsnd : |(F p).2 - (F q).2| ≤ ‖F p - F q‖ := norm_snd_le (F p - F q)
  have hq2 := hF.isAnnulusHeight.snd_mem_Icc q
  by_cases hq0 : q.2 < 0
  · have h1 : (F q).2 < 0 := by
      have := hq2.1
      by_contra hcon
      rw [min_eq_right (not_lt.1 hcon)] at this
      linarith
    have := le_abs_self ((F p).2 - (F q).2)
    linarith [min_le_right d₁ δ]
  by_cases hq1 : 1 < q.2
  · have h1 : 1 < (F q).2 := by
      have := hq2.2
      by_contra hcon
      rw [max_eq_right (not_lt.1 hcon)] at this
      linarith
    have := neg_abs_le ((F p).2 - (F q).2)
    linarith [min_le_right d₁ δ]
  · obtain ⟨k, hk⟩ := exists_add_deck_mem_Ico q
    have hqk : q + deck k ∈ Q := by
      refine ⟨⟨⟨hk.1, hk.2.le⟩, ?_⟩, Set.mem_iInter.2 fun l => ?_⟩
      · simpa [deck_snd] using And.intro (not_lt.1 hq0) (not_lt.1 hq1)
      · have h1 := hq (l - k)
        have h2 : q + deck k - (c + deck l) = q - (c + deck (l - k)) := by
          rw [sub_eq_add_neg l k, deck_add, deck_neg]
          abel
        show ρ₁ ≤ ‖q + deck k - (c + deck l)‖
        rw [h2]
        exact h1
    have h1 := hd₁' (p, q + deck k) ⟨by simpa [dist_eq_norm] using hp, hqk⟩
    simp only [hF.apply_add_deck] at h1
    exact (min_le_left _ _).trans h1

/-- **Small perturbations of a slab map.**  Let `c` be a point of the open parameter strip
whose height is an inner point of the set of heights `S` of a slab map `F`.  For all small `ρ`,
a smooth map invariant under the deck translations that agrees with `F` outside the discs of
radius `ρ` about the deck translates of `c` and whose derivative is close to that of `F` on the
disc about `c` is a slab map for the same set of heights. -/
theorem IsSlabMap.exists_forall_isSlabMap_of_close {S : Set ℝ} (hF : IsSlabMap F S)
    {c : ℝ × ℝ} (hc0 : 0 < c.2) (hc1 : c.2 < 1) (hcS : S ∈ 𝓝 (F c).2) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ F' : ℝ × ℝ → E × ℝ, ContDiff ℝ ∞ F' →
      (∀ p, F' (p + deck 1) = F' p) →
      (∀ p, (∀ k : ℤ, ρ ≤ ‖p - (c + deck k)‖) → F' p = F p) →
      (∀ p, ‖p - c‖ < ρ → ‖fderiv ℝ F' p - fderiv ℝ F p‖ ≤ ε₀) → IsSlabMap F' S := by
  have hsm : ContDiff ℝ ∞ F := hF.contDiff
  have hg : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  obtain ⟨εb, hεb, hbot'⟩ := hg.bottom
  obtain ⟨εt, hεt, htop'⟩ := hg.top
  have hbot : ∀ t u, u < εb → (F (t, u)).2 = u := hbot'
  have htop : ∀ t u, 1 - εt < u → (F (t, u)).2 = u := htop'
  have hmem : ∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1 := hg.mem_Ioo
  -- a radius on which the heights lie in `S`
  obtain ⟨ρS, hρS, hSball⟩ : ∃ ρS > 0, ∀ p, ‖p - c‖ ≤ ρS → (F p).2 ∈ S := by
    have hcont : ContinuousAt (fun p => (F p).2) c := hg.contDiff.continuous.continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hcS)
    refine ⟨r / 2, by positivity, fun p hp => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hFd : Differentiable ℝ F := hsm.differentiable (by simp)
  obtain ⟨ρ₁, hρ₁, μ, hμ, hexp, hexp'⟩ := exists_expanding_of_injective_fderiv hsm
    (hF.injective_fderiv c (mem_of_mem_nhds hcS))
  set ρ₀ : ℝ := min (ρ₁ / 2) (min (c.2 / 2) (min ((1 - c.2) / 2) (min 1 ρS))) with hρ₀def
  have hρ₀ : 0 < ρ₀ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (lt_min one_pos hρS)))
  have hρ₀1 : ρ₀ ≤ ρ₁ / 2 := min_le_left _ _
  have hρ₀2 : ρ₀ ≤ c.2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀3 : ρ₀ ≤ (1 - c.2) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₀4 : ρ₀ ≤ 1 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ₀5 : ρ₀ ≤ ρS := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨d, hd, hsep⟩ := hF.exists_forall_le_norm_sub (c := c) hρ₀.le
    (by linarith : ρ₀ < ρ₁) (by linarith) (by linarith) fun p hp => hSball p (hp.trans hρ₀5)
  obtain ⟨δ, hδ, hδ''⟩ := hg.exists_height_bounds (ε := min (c.2 / 2) ((1 - c.2) / 2))
    (lt_min (by positivity) (by linarith)) (by
      have := min_le_left (c.2 / 2) ((1 - c.2) / 2)
      have := min_le_right (c.2 / 2) ((1 - c.2) / 2)
      linarith)
  have hδ' : ∀ t u, min (c.2 / 2) ((1 - c.2) / 2) ≤ u → u ≤ 1 - min (c.2 / 2) ((1 - c.2) / 2) →
      δ ≤ (F (t, u)).2 ∧ (F (t, u)).2 ≤ 1 - δ := hδ''
  refine ⟨ρ₀, hρ₀, min (μ / 2) (min (d / 8) (δ / 4)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun ρ hρ hρρ₀ F' hF'sm hF'per hout hclose => ?_⟩
  set ε₀ : ℝ := min (μ / 2) (min (d / 8) (δ / 4)) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₀1 : ε₀ ≤ μ / 2 := min_le_left _ _
  have hε₀2 : ε₀ ≤ d / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀3 : ε₀ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hF'd : Differentiable ℝ F' := hF'sm.differentiable (by simp)
  have hFk : ∀ p (k : ℤ), F (p + deck k) = F p := hF.apply_add_deck
  have hF'k : ∀ p (k : ℤ), F' (p + deck k) = F' p := apply_add_deck_of_forall hF'per
  have hDFk : ∀ p (k : ℤ), fderiv ℝ F (p + deck k) = fderiv ℝ F p :=
    fderiv_add_deck_of_forall fun p => hFk p 1
  have hDF'k : ∀ p (k : ℤ), fderiv ℝ F' (p + deck k) = fderiv ℝ F' p :=
    fderiv_add_deck_of_forall hF'per
  have htr : ∀ (p : ℝ × ℝ) (k : ℤ), p - (c + deck k) = p + deck (-k) - c := fun p k => by
    rw [deck_neg]
    abel
  -- the derivatives agree outside the closed discs
  have hDout : ∀ p, (∀ k : ℤ, ρ < ‖p - (c + deck k)‖) → fderiv ℝ F' p = fderiv ℝ F p := by
    intro p hp
    have hev : F' =ᶠ[𝓝 p] F := by
      filter_upwards [eventually_forall_lt_norm_sub_deck hp] with x hx
      exact hout x fun k => (hx k).le
    exact hev.fderiv_eq
  -- the derivatives are close on the closed disc
  have hDin : ∀ p, ‖p - c‖ ≤ ρ → ‖fderiv ℝ F' p - fderiv ℝ F p‖ ≤ ε₀ := by
    intro p hp
    have hclosed : IsClosed {x | ‖fderiv ℝ F' x - fderiv ℝ F x‖ ≤ ε₀} :=
      isClosed_le ((hF'sm.continuous_fderiv (by simp)).sub
        (hsm.continuous_fderiv (by simp))).norm continuous_const
    have hsub : Metric.ball c ρ ⊆ {x | ‖fderiv ℝ F' x - fderiv ℝ F x‖ ≤ ε₀} := fun x hx =>
      hclose x (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
    have h1 := closure_minimal hsub hclosed
    rw [closure_ball c hρ.ne'] at h1
    exact h1 (by rwa [Metric.mem_closedBall, dist_eq_norm])
  -- the derivatives are close everywhere
  have hD : ∀ p, ‖fderiv ℝ F' p - fderiv ℝ F p‖ ≤ ε₀ := by
    intro p
    by_cases h : ∃ k : ℤ, ‖p - (c + deck k)‖ ≤ ρ
    · obtain ⟨k, hk⟩ := h
      rw [htr] at hk
      have := hDin _ hk
      rwa [hDF'k, hDFk] at this
    · push Not at h
      rw [hDout p h, sub_self, norm_zero]
      exact hε₀.le
  -- the difference of the two maps is Lipschitz
  have hlip : ∀ p q, ‖(F' p - F p) - (F' q - F q)‖ ≤ ε₀ * ‖p - q‖ := by
    intro p q
    refine (convex_univ : Convex ℝ (Set.univ : Set (ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => F' x - F x) (fun x _ => (hF'd x).sub (hFd x)) (fun x _ => ?_)
      (Set.mem_univ q) (Set.mem_univ p)
    rw [fderiv_fun_sub (hF'd x) (hFd x)]
    exact hD x
  -- the difference of the two maps is small
  have hsmall₀ : ∀ p, ‖p - c‖ < ρ → ‖F' p - F p‖ ≤ 2 * ε₀ * ρ := by
    intro p hp
    have hq : F' (c + (0, ρ)) = F (c + (0, ρ)) := by
      refine hout _ fun k => ?_
      have h1 : c + ((0 : ℝ), ρ) - (c + deck k) = (0, ρ) - deck k := by abel
      rw [h1]
      refine le_trans ?_ (norm_snd_le _)
      simp [deck_snd, abs_of_pos hρ]
    have h2 := hlip p (c + (0, ρ))
    rw [hq, sub_self, sub_zero] at h2
    have h3 : ‖p - (c + ((0 : ℝ), ρ))‖ ≤ ‖p - c‖ + ‖((0 : ℝ), ρ)‖ := by
      have : p - (c + ((0 : ℝ), ρ)) = (p - c) - (0, ρ) := by abel
      rw [this]
      exact norm_sub_le _ _
    have h4 : ‖((0 : ℝ), ρ)‖ = ρ := by simp [Prod.norm_def, abs_of_pos hρ, hρ.le]
    nlinarith [mul_le_mul_of_nonneg_left h3 hε₀.le]
  have hsmall : ∀ p, ‖F' p - F p‖ ≤ 2 * ε₀ * ρ := by
    intro p
    by_cases h : ∃ k : ℤ, ‖p - (c + deck k)‖ < ρ
    · obtain ⟨k, hk⟩ := h
      rw [htr] at hk
      have := hsmall₀ _ hk
      rwa [hF'k, hFk] at this
    · push Not at h
      rw [hout p h, sub_self, norm_zero]
      positivity
  -- injectivity
  have hinjA : ∀ p q, ‖p - c‖ < ρ → F' p = F' q → ∃ k : ℤ, p = q + deck k := by
    intro p q hp heq
    have hdiff : F p - F q = (F' q - F q) - (F' p - F p) := by
      rw [heq]
      abel
    have hnear : ∃ k : ℤ, ‖q - (c + deck k)‖ < ρ₁ := by
      by_contra hfar
      push Not at hfar
      have h1 := hsep p q (hp.le.trans hρρ₀) hfar
      rw [hdiff] at h1
      have h2 := norm_sub_le (F' q - F q) (F' p - F p)
      have h3 := hsmall q
      have h4 := hsmall p
      nlinarith
    obtain ⟨k, hk⟩ := hnear
    rw [htr] at hk
    have h1 := hexp p (q + deck (-k)) (by linarith) hk
    rw [hFk, hdiff] at h1
    have h2 := hlip (q + deck (-k)) p
    rw [hF'k, hFk, norm_sub_rev (q + deck (-k)) p] at h2
    have h4 : ‖p - (q + deck (-k))‖ ≤ 0 := by nlinarith [norm_nonneg (p - (q + deck (-k)))]
    exact ⟨-k, sub_eq_zero.1 (norm_le_zero_iff.1 h4)⟩
  have hinjB : ∀ p q, (∃ k : ℤ, ‖p - (c + deck k)‖ < ρ) → F' p = F' q →
      ∃ k : ℤ, p = q + deck k := by
    rintro p q ⟨k₀, hk₀⟩ heq
    rw [htr] at hk₀
    obtain ⟨k, hk⟩ := hinjA (p + deck (-k₀)) q hk₀ (by rw [hF'k]; exact heq)
    refine ⟨k + k₀, ?_⟩
    rw [deck_add, ← add_assoc, ← hk, deck_neg]
    abel
  have hinj' : ∀ p q, (F' p).2 ∈ S → F' p = F' q → ∃ k : ℤ, p = q + deck k := by
    intro p q hpS heq
    by_cases hp : ∃ k : ℤ, ‖p - (c + deck k)‖ < ρ
    · exact hinjB p q hp heq
    by_cases hq : ∃ k : ℤ, ‖q - (c + deck k)‖ < ρ
    · obtain ⟨k, hk⟩ := hinjB q p hq heq.symm
      exact ⟨-k, by rw [hk, deck_neg]; abel⟩
    · push Not at hp hq
      rw [hout p hp] at hpS
      rw [hout p hp, hout q hq] at heq
      exact hF.exists_eq_add_deck hpS heq
  have hfar : ∀ t u : ℝ, ρ < |u - c.2| → ∀ k : ℤ, ρ ≤ ‖(t, u) - (c + deck k)‖ := by
    intro t u hu k
    have h1 : |u - c.2| ≤ ‖(t, u) - (c + deck k)‖ := by
      have := norm_snd_le ((t, u) - (c + deck k))
      simpa [deck_snd] using this
    linarith
  refine ⟨hF'sm, hF'k, ⟨contDiff_snd.comp hF'sm, fun t u => ?_,
    ⟨min εb (c.2 / 2), lt_min hεb (by positivity), fun t u hu => ?_⟩,
    ⟨min εt ((1 - c.2) / 2), lt_min hεt (by linarith), fun t u hu => ?_⟩,
    fun t u hu0 hu1 => ?_⟩, fun {p q} hpS heq => hinj' p q hpS heq, fun p hpS => ?_⟩
  · have := hF'per (t, u)
    have h1 : F' (t + 2 * Real.pi, u) = F' (t, u) := by simpa [deck] using this
    exact congrArg Prod.snd h1
  · have h2 := neg_abs_le (u - c.2)
    have h3 : F' (t, u) = F (t, u) :=
      hout _ (hfar t u (by linarith [min_le_right εb (c.2 / 2)]))
    show (F' (t, u)).2 = u
    rw [h3]
    exact hbot t u (hu.trans_le (min_le_left _ _))
  · have h2 := le_abs_self (u - c.2)
    have h3 : F' (t, u) = F (t, u) :=
      hout _ (hfar t u (by linarith [min_le_right εt ((1 - c.2) / 2)]))
    show (F' (t, u)).2 = u
    rw [h3]
    exact htop t u (by linarith [min_le_left εt ((1 - c.2) / 2)])
  · show 0 < (F' (t, u)).2 ∧ (F' (t, u)).2 < 1
    by_cases h : ∃ k : ℤ, ‖(t, u) - (c + deck k)‖ < ρ
    · obtain ⟨k, hk⟩ := h
      rw [htr] at hk
      set p' : ℝ × ℝ := (t, u) + deck (-k) with hp'
      have h1 : F' (t, u) = F' p' := (hF'k _ _).symm
      have h2 : |p'.2 - c.2| < ρ := lt_of_le_of_lt (norm_snd_le (p' - c)) hk
      have h3 := abs_lt.1 h2
      have h4 := hδ' p'.1 p'.2 (by linarith [min_le_left (c.2 / 2) ((1 - c.2) / 2)])
        (by linarith [min_le_right (c.2 / 2) ((1 - c.2) / 2)])
      have h5 : |(F' p').2 - (F p').2| ≤ 2 * ε₀ * ρ :=
        (norm_snd_le (F' p' - F p')).trans (hsmall p')
      have h6 := abs_le.1 h5
      rw [h1]
      rw [Prod.mk.eta] at h4
      have h7 : 2 * ε₀ * ρ < δ := by nlinarith
      constructor <;> linarith [h4.1, h4.2, h6.1, h6.2]
    · push Not at h
      rw [hout _ h]
      exact hmem t u hu0 hu1
  · by_cases h : ∃ k : ℤ, ‖p - (c + deck k)‖ ≤ ρ
    · obtain ⟨k, hk⟩ := h
      rw [htr] at hk
      rw [← hDF'k p (-k)]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := hexp' (p + deck (-k)) (by linarith) v
      have h2 := (fderiv ℝ F' (p + deck (-k)) - fderiv ℝ F (p + deck (-k))).le_opNorm v
      have h3 : fderiv ℝ F (p + deck (-k)) v =
          -((fderiv ℝ F' (p + deck (-k)) - fderiv ℝ F (p + deck (-k))) v) := by
        simp [hv]
      rw [h3, norm_neg] at h1
      have h4 := mul_le_mul_of_nonneg_right (hD (p + deck (-k))) (norm_nonneg v)
      have h5 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
      exact norm_le_zero_iff.1 h5
    · push Not at h
      rw [hDout p h]
      rw [hout p fun k => (h k).le] at hpS
      exact hF.injective_fderiv p hpS

end Knot
