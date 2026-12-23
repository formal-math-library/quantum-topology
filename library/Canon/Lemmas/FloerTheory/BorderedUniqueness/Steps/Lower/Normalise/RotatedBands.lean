/-
Rotations of neck bands round the circles that are no glued arcs.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.RightSystems
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.StripBands
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Rotated bands

The bands of the circles that are no glued arcs may be rotated such that their angles `0` and `π`
are off the upper circles, as those of the arcs are in the neck.  If a band path starts at such a
circle, its band is rotated such that the angle `2π` is just after the path.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_rotated_bands`: the rotated bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The middle circle of a band has two opposite points off a set that meets it finitely often,
the first in any interval of angles. -/
private theorem exists_shift_notMem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {B : ℝ × ℝ → S} (hB : IsBand B) {T : Set S}
    (hT : ((range fun t => B (t, 0)) ∩ T).Finite) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, B (c, 0) ∉ T ∧ B (c + π, 0) ∉ T := by
  have hbad : ((fun t => B (t, 0)) ⁻¹' T).Countable := by
    rw [← preimage_range_inter, ← biUnion_preimage_singleton]
    refine hT.countable.biUnion fun x hx => ?_
    obtain ⟨t₀, rfl⟩ := hx.1
    refine (countable_range fun k : ℤ => t₀ + k * (2 * π)).mono fun t ht => ?_
    obtain ⟨-, k, hk⟩ := hB.injective (t, 0) (t₀, 0) (by simp) (by simp) ht
    exact ⟨k, by linarith⟩
  obtain ⟨c, hc, hcI⟩ := ((hbad.union (hbad.preimage (add_left_injective π))).dense_compl
    ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  exact ⟨c, hcI, fun h => hc (.inl h), fun h => hc (.inr h)⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The neck points of radius `1/4` are on no upper circle. -/
private theorem neckPoint_notMem_upperCircle (q : Fin (4 * 1)) :
    neckPoint L H q (1 / 4) ∉ circleSet (upperCircle L H) := fun h => by
  have hn := norm_neck L H q (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨hs, he'⟩ := neckPoint_spec L H q (r := 1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨b | b, t, ht⟩ := mem_iUnion.1 h
  · have he := (left L H).injOn (mem_left_of_notMem L H (ρ := 1 / 4) (by norm_num)
      (notMem_disc L (beta_notMem L b t)
        (Metric.closedBall_subset_ball (show (1 / 4 : ℝ) < 1 by norm_num)))) hs ht
    exact beta_notMem L b t
      (he ▸ L.endChart.map_target (mem_endChart_target L (hn.trans_lt (by norm_num))))
  · rw [he'] at ht
    have hz : ‖((1 / (16 * (1 / 4)) : ℝ) : ℂ) *
        Complex.exp (((-neckAngle L H q (1 / 4) : ℝ) : ℂ) * Complex.I)‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      norm_num
    have he := (right L H).injOn (mem_piece' L H (notMem_disc H (beta_notMem H b t)
      (Metric.ball_subset_ball (by norm_num)))) (by
        rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))),
          hz]
        norm_num) ht
    exact beta_notMem H b t
      (he ▸ H.endChart.map_target (mem_endChart_target H (hz.trans_lt (by norm_num))))

/-- **Rotated bands.** The bands of the circles are rotated so that their zeros are off the upper
circles and the path reaches the angle `2π` off them. -/
theorem exists_rotated_bands {Q : Set (GluedSurface L H)}
    {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H Q G)
    {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G ∅ s j ψ u₀ w₀ δ)
    {δ₁ u₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ) (hu₂ : u₀ + δ₁ ≤ u₂)
    (hs : ∀ l, s = arcPlace L H l → u₂ = 2 * π)
    (hrect : Disjoint (pathRect ψ δ₁ 1) (circleSet (gluedBased L H).upper))
    (hgap : ∀ u ∈ Icc (u₀ - δ₁) u₂, G s (u, 0) ∉ circleSet (gluedBased L H).upper) :
    ∃ (G' : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H)
      (c : Fin (L.genus + H.genus) → ℝ) (δ' : ℝ), 0 < δ' ∧ δ' ≤ δ₁ ∧
      IsNeckBands L H Q G' ∧ (∀ i p, G' i p = G i (p.1 + c i, p.2)) ∧
      IsBandPath G' (circleSet (gluedBased L H).upper) s j ψ (u₀ - c s) (w₀ - c j) δ' ∧
      ∀ i, G' i (0, 0) ∉ circleSet (gluedBased L H).upper ∧
        G' i (π, 0) ∉ circleSet (gluedBased L H).upper := by
  set D := gluedBased L H
  have hupper : circleSet D.upper = circleSet (upperCircle L H) :=
    circleSet_comp _ (upperIndex L H)
  have hfin : ∀ i, ((range fun t => G i (t, 0)) ∩ circleSet D.upper).Finite := fun i =>
    (finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).subset
      fun x hx => ⟨mem_iUnion.2 ⟨i, hG.core i ▸ hx.1⟩, hx.2⟩
  have hex : ∀ i, ∃ c : ℝ, (G i (c, 0) ∉ circleSet D.upper ∧
      G i (c + π, 0) ∉ circleSet D.upper) ∧ ((∃ l, i = arcPlace L H l) → c = 0) ∧
      ((¬∃ l, i = arcPlace L H l) → c ∈ Ioo (u₀ - 2 * π + δ₁ / 2) (u₀ - 2 * π + δ₁)) := fun i => by
    by_cases hi : ∃ l, i = arcPlace L H l
    · obtain ⟨l, rfl⟩ := hi
      obtain ⟨q, -, h0, hπ⟩ := hG.crossing l
      refine ⟨0, ⟨?_, ?_⟩, fun _ => rfl, fun h => absurd ⟨l, rfl⟩ h⟩
      · rw [h0, hupper]
        exact neckPoint_notMem_upperCircle q
      · rw [zero_add, hπ, hupper]
        exact neckPoint_notMem_upperCircle _
    · obtain ⟨c, hc, h⟩ := exists_shift_notMem (hG.bands.isBand i) (hfin i)
        (show u₀ - 2 * π + δ₁ / 2 < u₀ - 2 * π + δ₁ by linarith)
      exact ⟨c, h, fun h' => absurd h' hi, fun _ => hc⟩
  choose c hc hcarc hccirc using hex
  set G' : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H :=
    fun i p => G i (p.1 + c i, p.2)
  have hre : ∀ i, G' i = fun p : ℝ × ℝ => G i (c i + 1 * p.1, 1 * p.2) := fun i => by
    simp only [G', one_mul, add_comm (c i)]
  have harc : ∀ l, G' (arcPlace L H l) = G (arcPlace L H l) := fun l => by
    funext p
    simp only [G', hcarc _ ⟨l, rfl⟩, add_zero]
  have hle : δ₁ / 2 ≤ δ := by linarith
  have hbox : ∀ {x : ℝ}, |x| ≤ δ₁ / 2 → |x| ≤ δ := fun h => h.trans hle
  have hlt : ∀ {p : ℝ × ℝ}, |p.2| ≤ δ₁ / 2 → |p.2| < 1 := fun h => by linarith [hψ.lt]
  -- two bands meet only at the same height
  have hfar : ∀ i k (v : ℝ × ℝ) (p : ℝ × ℝ), |v.2| ≤ δ → δ₁ / 2 < v.2 → |p.2| ≤ δ₁ / 2 →
      G i v ≠ G' k p := fun i k v p hv hv' hp he => by
    have hv1 : |v.2| < 1 := by linarith [hψ.lt]
    obtain rfl := hG.bands.eq_of_apply_eq i k v (p.1 + c k, p.2) hv1 (hlt hp) he
    obtain ⟨h2, -⟩ := (hG.bands.isBand i).injective v (p.1 + c i, p.2) hv1 (hlt hp) he
    linarith [le_abs_self p.2, show v.2 = p.2 from h2]
  have hstart : π < u₀ - c s - δ₁ / 2 ∧ u₀ - c s + δ₁ / 2 < 2 * π ∧ 2 * π + c s ≤ u₂ := by
    by_cases hsa : ∃ l, s = arcPlace L H l
    · obtain ⟨l, hl⟩ := hsa
      rw [hcarc s ⟨l, hl⟩, hs l hl]
      exact ⟨by linarith [hψ.start.1], by linarith [hψ.start.2], by linarith⟩
    · obtain ⟨h1, h2⟩ := hccirc s hsa
      exact ⟨by linarith [hψ.lt, Real.pi_gt_three], by linarith, by linarith⟩
  refine ⟨G', c, δ₁ / 2, half_pos hδ₁, by linarith, ?_, fun i p => rfl, ?_, fun i => ⟨?_, ?_⟩⟩
  · refine isNeckBands_of_strips hG (fun k => ?_)
      (fun k p hp => ⟨(p.1 + c k, p.2), hp, rfl⟩)
      (fun k => (Equiv.addRight (c k)).surjective.range_comp fun t => G k (t, 0)) fun l => ?_
    · rw [hre k]
      exact isBand_reparam (hG.bands.isBand k) (c k) (.inl rfl) (.inl rfl)
    · rw [harc l]
      exact ⟨hG.crossing l, hG.mem_leftPart l, hG.mem_rightPart l⟩
  · obtain ⟨U, hU, hsub, hsm, hinj, hloc⟩ := hψ.chart
    refine ⟨hψ.ne, fun k => ?_, half_pos hδ₁, by linarith [hψ.lt], ⟨hstart.1, hstart.2.1⟩,
      ⟨U, hU, (prod_mono (Icc_subset_Icc (by linarith) hle) subset_rfl).trans hsub, hsm, hinj,
        hloc⟩, fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy hy' k p hp => ?_,
      hrect.mono_left (image_mono (prod_mono (Icc_subset_Icc (by linarith) (by linarith))
        subset_rfl)), fun u hu => ?_⟩
    · rw [hre k]
      exact isPositiveAt_reparam (hG.bands.isBand k) (hψ.positive k) (c k) (by norm_num)
    · rw [hψ.apply_start x y (hbox hx) (hbox hy)]
      exact congrArg (G s) (Prod.ext (by ring) rfl)
    · rw [hψ.apply_end x y (hbox hx) (hbox hy)]
      exact congrArg (G j) (Prod.ext (by ring) rfl)
    · rcases le_or_gt y δ with hyδ | hyδ
      · have hya : |y| ≤ δ := abs_le.2 ⟨by linarith [hψ.pos], hyδ⟩
        rw [hψ.apply_start x y (hbox hx) hya]
        exact hfar s k _ p hya hy hp
      rcases lt_or_ge y (1 - δ) with hyu | hyu
      · exact hψ.apply_between x y (hbox hx) hyδ hyu k (p.1 + c k, p.2) (hbox hp)
      · have hya : |1 - y| ≤ δ := abs_le.2 ⟨by linarith [hψ.lt], by linarith⟩
        have he := hψ.apply_end x (1 - y) (hbox hx) hya
        rw [sub_sub_cancel] at he
        rw [he]
        exact hfar j k _ p hya (show δ₁ / 2 < 1 - y by linarith) hp
    · exact hgap _ ⟨by linarith [hu.1], by linarith [hu.2, hstart.2.2]⟩
  · simpa [G'] using (hc i).1
  · simpa [G', add_comm π] using (hc i).2

end FloerTheory.BorderedUniqueness.Lower

end
