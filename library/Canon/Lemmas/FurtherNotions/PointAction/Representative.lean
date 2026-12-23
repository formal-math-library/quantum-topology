/-
Mapping classes of a surface with marked points represented by diffeomorphisms which keep the
intervals of banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals
import Canon.Lemmas.FurtherNotions.PointAction.PointGerm
import Canon.WRT.MappingClassOperator

/-!
# Representatives which keep the intervals

The mapping class group of a surface with marked points consists of classes of diffeomorphisms
which preserve the set of the points.  If the points are the centres of banded points, every class
has a representative which carries the intervals to intervals, with their parameters: near the
centres the intervals are straight in charts which a representative carries to each other, and the
flow which shrinks the intervals spreads this over the whole intervals.

## Main results

* `FurtherNotions.PointAction.exists_mk_eq_forall_interval`: the representative.
* `FurtherNotions.PointAction.exists_preservingDiffeo`: if the class preserves the colours, the
  representative preserves the coloured banded points.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

variable {S : BordismB.ExtendedSurface} (P : WRT.BandedPoints S)

/-- **A representative which keeps the intervals.**  Every class of the mapping class group of the
surface with the centres of the banded points as marked points has a representative which carries
each interval to an interval, with its parameter. -/
theorem exists_mk_eq_forall_interval
    (f : Surface.diffeoGroup S.surface.orientation (markedPoints P)) :
    ∃ (g : Surface.diffeoGroup S.surface.orientation (markedPoints P))
      (σ : Equiv.Perm (Fin P.count)),
      (QuotientGroup.mk f : Surface.Mod S.surface.orientation (markedPoints P)) =
        QuotientGroup.mk g ∧
      (∀ i, (f : S.surface.carrier ≃ₜ S.surface.carrier) (P.interval i 0) = P.interval (σ i) 0) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        (g : S.surface.carrier ≃ₜ S.surface.carrier) (P.interval i t) = P.interval (σ i) t := by
  obtain ⟨E, hE, hEi, hEd, hEo, hEt⟩ := exists_intervalCharts P
  have hE0 : ∀ i, E i 0 = P.interval i 0 := fun i => by
    rw [← hEt i 0 (by norm_num)]
    congr 1
    ext k
    fin_cases k <;> rfl
  have hM : markedPoints P = range fun i => E i 0 := by
    simp only [markedPoints, hE0]
  -- a representative with the right germs at the centres
  obtain ⟨g, σ, hfg, hσ, hgerm⟩ : ∃ (g : Surface.diffeoGroup S.surface.orientation (markedPoints P))
      (σ : Equiv.Perm (Fin P.count)),
      (QuotientGroup.mk f : Surface.Mod S.surface.orientation (markedPoints P)) =
        QuotientGroup.mk g ∧
      (∀ i, (f : S.surface.carrier ≃ₜ S.surface.carrier) (E i 0) = E (σ i) 0) ∧
      ∀ i, ∀ᶠ z in 𝓝 0, (g : S.surface.carrier ≃ₜ S.surface.carrier) (E i z) = E (σ i) z := by
    revert f
    rw [hM]
    exact exists_mk_eq_forall_germ hE hEi hEd hEo
  -- the shrinking flow
  obtain ⟨Θ, hΘ, h0, hadd, ho, harc⟩ := exists_shrinkFlow P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective
  have hleft : ∀ s x, Θ (-s) (Θ s x) = x := fun s x => by rw [← hadd, neg_add_cancel, h0]
  have hright : ∀ s x, Θ s (Θ (-s) x) = x := fun s x => by rw [← hadd, add_neg_cancel, h0]
  have hΘs : ∀ s, ContMDiff (𝓡 2) (𝓡 2) ∞ (Θ s) := fun s =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hcentre : ∀ s i, Θ s (P.interval i 0) = P.interval i 0 := fun s i => by
    rcases le_total 0 s with hs | hs
    · simpa using harc i s hs 0 (by norm_num)
    · have h := harc i (-s) (by linarith) 0 (by norm_num)
      rw [mul_zero] at h
      conv_lhs => rw [← h]
      exact hright s _
  let D : ℝ → S.surface.carrier ≃ₜ S.surface.carrier := fun s =>
    { toFun := Θ s
      invFun := Θ (-s)
      left_inv := hleft s
      right_inv := hright s
      continuous_toFun := (hΘs s).continuous
      continuous_invFun := (hΘs (-s)).continuous }
  have hD : ∀ s, D s ∈ Surface.diffeoGroup S.surface.orientation (markedPoints P) := fun s =>
    ⟨⟨⟨hΘs s, hΘs (-s), ho _ s⟩, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩, by
      show Θ s '' markedPoints P = markedPoints P
      refine (image_congr ?_).trans (image_id' _)
      rintro _ ⟨i, rfl⟩
      exact hcentre s i⟩
  -- near the centres the representative carries the intervals to intervals
  have hsmall : ∀ i, ∀ᶠ T in atTop, ∀ t ∈ Icc (-1 : ℝ) 1,
      (g : S.surface.carrier ≃ₜ S.surface.carrier) (P.interval i (Real.exp (-T) * t)) =
        P.interval (σ i) (Real.exp (-T) * t) := by
    intro i
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgerm i)
    have hlim : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    filter_upwards [hlim.eventually_lt_const (lt_min hδ one_pos)] with T hT t ht
    have ht' : |Real.exp (-T) * t| ≤ Real.exp (-T) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ht)
    have hmem := abs_le.1 (ht'.trans (hT.le.trans (min_le_right _ _)))
    rw [← hEt i _ hmem, ← hEt (σ i) _ hmem]
    refine hball _ ?_
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    simpa [Real.sqrt_sq_eq_abs] using ht'.trans_lt (hT.trans_le (min_le_left _ _))
  obtain ⟨T, hT, hT0⟩ := ((eventually_all.2 hsmall).and (eventually_ge_atTop 0)).exists
  refine ⟨⟨D (-T), hD _⟩ * g * ⟨D T, hD T⟩, σ, hfg.trans (Surface.Mod.mk_eq_mk_iff.2
    ⟨fun u => D (-(u * T)) * g * D (u * T), fun u => mul_mem (mul_mem (hD _) g.2) (hD _), ?_,
      Homeomorph.ext fun x => ?_, Homeomorph.ext fun x => ?_⟩),
    fun i => by rw [← hE0, hσ, hE0], fun i t ht => ?_⟩
  · have hmul : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × S.surface.carrier => p.1 * T :=
      (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
    exact hΘ.comp (hmul.neg.prodMk ((Surface.contMDiff_of_mem_diffeoGroup g.2).comp
      (hΘ.comp (hmul.prodMk contMDiff_snd))))
  · show Θ (-(0 * T)) ((g : S.surface.carrier ≃ₜ S.surface.carrier) (Θ (0 * T) x)) = _
    rw [zero_mul, neg_zero, h0, h0]
  · show Θ (-(1 * T)) ((g : S.surface.carrier ≃ₜ S.surface.carrier) (Θ (1 * T) x)) = _
    rw [one_mul]
    rfl
  · show Θ (-T) ((g : S.surface.carrier ≃ₜ S.surface.carrier) (Θ T (P.interval i t))) = _
    rw [harc i T hT0 t ht, hT i t ht, ← harc (σ i) T hT0 t ht, hleft]

/-- **The lift to the ribbon mapping class group.**  A class of the mapping class group of the
surface with marked points which preserves the colours has a representative which preserves the
coloured banded points. -/
theorem exists_preservingDiffeo {d : S.surface.carrier → ℕ}
    (hd : ∀ i, d (P.interval i 0) = P.colour i)
    (f : Surface.diffeoGroup S.surface.orientation (markedPoints P))
    (hf : ∀ x ∈ markedPoints P, d ((f : S.surface.carrier ≃ₜ S.surface.carrier) x) = d x) :
    ∃ (g : Surface.diffeoGroup S.surface.orientation (markedPoints P))
      (h : StatementNotions.PreservingDiffeo P),
      (QuotientGroup.mk f : Surface.Mod S.surface.orientation (markedPoints P)) =
        QuotientGroup.mk g ∧
      ∀ x, h.1.1 x = (g : S.surface.carrier ≃ₜ S.surface.carrier) x := by
  obtain ⟨g, σ, hfg, hσ, hg⟩ := exists_mk_eq_forall_interval P f
  let G : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    { toEquiv := (g : S.surface.carrier ≃ₜ S.surface.carrier).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup g.2
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup g.2 }
  refine ⟨g, ⟨⟨G, g.2.1.1.2.2⟩, σ, fun i => ?_, fun i => ⟨?_, hg i (-1) (by norm_num)⟩⟩, hfg,
    fun _ => rfl⟩
  · rw [← hd, ← hd, ← hσ, hf _ ⟨i, rfl⟩]
  · rw [image_image]
    exact image_congr fun t ht => hg i t ht

end FurtherNotions.PointAction
