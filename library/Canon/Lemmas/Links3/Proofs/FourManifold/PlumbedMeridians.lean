import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Circles
import Canon.Lemmas.DiscEmbedding.Grope.PlumbedMeridians
import Canon.Published3.FourManifold.Meridian

/-!
# Meridians of plumbed discs

The proof of the disc embedding theorem has its own meridians: of thickened surfaces, of plumbed
discs, and of the second sheet at a couple of double points. They are the official ones.

## Main results

* `Published3.Links.PlumbedMeridians.meridian_apply`: the meridians of thickened surfaces.
* `Published3.Links.PlumbedMeridians.isMeridian_iff`: the circles that are meridians of a family of
  plumbed discs.
* `Published3.Links.PlumbedMeridians.isMeridianLoop_iff`: the loops that run round them.
* `Published3.Links.PlumbedMeridians.pairedDiscs_meridian`: the circle round the middle of the tube
  of a couple.
-/

open Set Metric Complex DiscEmbedding

namespace Published3.Links.PlumbedMeridians

/-- **Meridians of thickened surfaces.** The meridian of the proofs with a given centre and radius
is the official one. -/
theorem meridian_apply {Y : Type*} [TopologicalSpace Y] {ι : Type*} {U : ι → Type*}
    [∀ i, TopologicalSpace (U i)] {F : ∀ i, U i × ℂ → Y} {i : ι} {c : U i × ℝ}
    (hc : c ∈ goodSet F i) (t : unitInterval) :
    (DiscEmbedding.meridian hc t : Y) = meridianLoop (F i) c.1 c.2 t := by
  change F i (c.1, meridianPoint c.2 t) = _
  rw [meridianPoint, meridianLoop, mul_right_comm]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The fibres of plumbed discs are embedded. -/
theorem eq_of_toFun_fibre (D : PlumbedDiscs J M ι) {i : ι} {x v w : ℂ} (hx : ‖x‖ ≤ 1)
    (hv : ‖v‖ < D.radius) (hw : ‖w‖ < D.radius) (h : D.toFun i (x, v) = D.toFun i (x, w)) :
    v = w := by
  have hx' : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hx
  obtain ⟨-, -, h⟩ | ⟨pq, hpq, h⟩ := D.eq_imp i i x hx' x hx' v w hv hw h
  · exact h
  · have h1 : ∀ a b : ℂ, ‖x - a‖ < D.radius → ‖x - b‖ < D.radius → ‖a - b‖ < 2 * D.radius :=
      fun a b ha hb => by
        have := norm_sub_le_norm_sub_add_norm_sub a x b
        rw [norm_sub_rev a x] at this
        linarith
    obtain ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩ := h
    · exact absurd ((D.separated pq hpq pq hpq).2.2 (h2.trans h3.symm)) (h1 _ _ h4 h5).not_gt
    · exact absurd ((D.separated pq hpq pq hpq).2.2 (h3.trans h2.symm)) (h1 _ _ h5 h4).not_gt

/-- **Meridian loops of plumbed discs.** Within the fibres, the loops of the proofs that run round a
meridian are the official ones that begin at the positive real direction of the fibre. -/
theorem isMeridianLoop_iff (D : PlumbedDiscs J M ι) {i : ι} {x : ℂ} {ρ : ℝ} (hx : ‖x‖ ≤ 1)
    (h0 : 0 ≤ ρ) (hρ : ρ < D.radius) {S : Set M} {b : S} (μ : Path b b) :
    D.IsMeridianLoop i x ρ μ ↔
      IsMeridianLoop (D.toFun i) x ρ (μ.map continuous_subtype_val) ∧
        (b : M) = D.toFun i (x, ρ) := by
  have hexp : ∀ t : ℝ, ‖(ρ : ℂ) * exp (2 * Real.pi * t * I)‖ < D.radius := fun t => by
    have := norm_meridianPoint h0 t
    rw [meridianPoint] at this
    rwa [this]
  constructor
  · refine fun h => ⟨⟨0, fun t => ?_⟩, ?_⟩
    · rw [zero_add, meridianLoop, mul_right_comm]
      exact h t
    · simpa using h 0
  · rintro ⟨⟨a, ha⟩, hb⟩ t
    have h1 : (ρ : ℂ) * exp (2 * Real.pi * a * I) = ρ := by
      refine eq_of_toFun_fibre D (i := i) hx (hexp a) (by simpa [abs_of_nonneg h0] using hρ) ?_
      have := ha 0
      simp only [meridianLoop, Path.map_coe, Function.comp_apply, μ.source] at this
      rw [← hb, this]
      simp [mul_right_comm]
    have h2 := ha t
    simp only [meridianLoop, Path.map_coe, Function.comp_apply] at h2
    rw [h2]
    nth_rw 2 [← h1]
    rw [mul_assoc (ρ : ℂ), ← Complex.exp_add]
    congr 4
    push_cast
    ring

/-- **Meridians of plumbed discs.** Within the fibres, the meridians of the proofs are the official
ones, for the discs as maps of the closed unit disc. -/
theorem isMeridian_iff (D : PlumbedDiscs J M ι) (X : Set M) (i : ι) {x : ℂ} {ρ : ℝ} (hx : ‖x‖ < 1)
    (hρ : ρ < D.radius) :
    D.IsMeridian X i x ρ ↔
      IsMeridianCircle (fun i (p : closedBall (0 : ℂ) 1 × ℂ) => D.toFun i (p.1, p.2)) X i
        ⟨x, mem_closedBall_zero_iff.2 hx.le⟩ ρ := by
  have hr : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  constructor
  · refine fun h => ⟨h.radius_mem.1, h.notMem, fun v hv j y he => ?_⟩
    have hv0 : v = 0 := by
      by_contra hv0
      exact h.notMem_support v hv hv0 (mem_iUnion.2 ⟨j, y, y.2, he⟩)
    subst hv0
    obtain ⟨rfl, h2, -⟩ | ⟨pq, hpq, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
      D.eq_cases y.2 (mem_closedBall_zero_iff.2 hx.le) hr hr he
    · exact ⟨rfl, by rw [show y = ⟨x, _⟩ from Subtype.ext h2]⟩
    · exact absurd (Prod.ext h2.symm (by simpa [sheetFlip_zero] using h4)) (h.single pq hpq).2
    · exact absurd (Prod.ext h2.symm (by simpa [sheetFlip_zero] using h3)) (h.single pq hpq).1
  · intro h
    refine ⟨hx, fun pq hpq => ?_, ⟨h.radius_pos, hρ⟩, h.notMem, fun z hz hz0 hs => ?_⟩
    · have hp := D.plumbed pq hpq 0 0 hr hr
      simp only [add_zero, sheetFlip_zero] at hp
      have hn := D.norm_pairs pq hpq
      have h1 : ‖pq.1.2‖ ≤ 1 := by linarith [D.radius_pos]
      have h2 : ‖pq.2.2‖ ≤ 1 := by linarith [D.radius_pos]
      have hne : pq.1 ≠ pq.2 := fun e => by
        have := (D.separated pq hpq pq hpq).2.2 (congrArg Prod.fst e)
        rw [e, sub_self, norm_zero] at this
        linarith [D.radius_pos]
      have hc : ∀ j y, ‖y‖ ≤ 1 → D.toFun j (y, 0) = D.toFun i (x, 0) → (j, y) = (i, x) :=
        fun j y hy he => congrArg (fun p : Σ _ : ι, closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ)))
          (h.eq_centre 0 (by simpa using h.radius_pos.le) j ⟨y, mem_closedBall_zero_iff.2 hy⟩ he).2
      refine ⟨fun e => hne ?_, fun e => hne ?_⟩
      · rw [← e, ← hc pq.2.1 pq.2.2 h2 (by rw [← hp, ← e])]
      · rw [← e, ← hc pq.1.1 pq.1.2 h1 (by rw [hp, ← e])]
    · obtain ⟨j, y, hy, he⟩ := mem_iUnion.1 hs
      exact hz0 (h.eq_centre z hz j ⟨y, hy⟩ he).1

/-- **The meridian of a couple.** The middle line of the circle round the tube of a couple is the
official meridian of the second sheet over the middle of the segment, begun after a quarter turn. -/
theorem pairedDiscs_meridian (P : PairedDiscs J M ι) (ε δ : ℝ) (k : (ι × ℂ) × (ι × ℂ)) (t : ℝ) :
    P.meridian ε δ k (t, 0) = meridianLoop (P.toFun k.2.1) k.2.2 ε (1 / 4 + t) := by
  have h : P.meridian ε δ k (t, 0) = P.tubeMap ε k (t, 0) := by
    simp [PairedDiscs.meridian, PairTube.bandCircle]
  have h0 : PairTube.step 0 = 0 := PairTube.step_eq_self (by norm_num)
  rw [h, P.tubeMap_zero, meridianLoop]
  simp only [polarPoint, circlePoint, ofReal_im, ofReal_re, h0]
  refine congrArg _ (Prod.ext (by simp) ?_)
  dsimp only
  congr 2 <;> push_cast <;> ring

end Published3.Links.PlumbedMeridians
