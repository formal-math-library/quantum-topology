/-
Short necks at concentric discs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.ShrunkCoordinates
import Canon.Lemmas.Sutured.PathClamp

/-!
# Necks at smaller discs

A disc about a point contains smaller ones with the same centre.  A plain neck at the disc is a
short neck at every smaller one: its path is the complex structure where a point lies between the
two discs.  Data of necks at the smaller disc are data of necks at the bigger one.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNeckData_of_shrunk`: the data.
* `FurtherProofs.FloerNaturality.IsPlainBase.isShortNeck_of_shrunk`: plain necks.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff NNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N N₁ : NeckPlace D} {r : ℝ}
  (hr : IsShrunkCoordinate N₁.coord N.coord r) {c : BoundaryCoordinates D.Surface 1} {l l₁ b : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {hc₁ : IsShrunkCoordinate c N₁.coord l₁}
  {A : AnalyticData D} {A' : AnalyticData (N.model hc)} {χ : AngleTorus → ℝ} {U : Set AngleTorus}
  {J J' : D.target.Path D.d} {K : ℝ≥0} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  {Y : MarkedSurface (ModelSurface c)}

include hr in
/-- The coordinate of the smaller disc. -/
theorem norm_coord_of_shrunk {a : D.Surface} (ha : a ∈ (N₁.coord.coord 0).source) :
    a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ = r * ‖N₁.coord.coord 0 a‖ := by
  refine ⟨((hr.mem_source a).1 ha).1, ?_⟩
  rw [hr.coord_eq a ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.pos.le]

include hr in
/-- The points outside a circle are outside the circle of this radius in the smaller disc. -/
theorem forall_notMem_disc_of_shrunk {ρ : ℝ} {x : SymmetricProductSpace D.Surface D.d}
    (h : ∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ ρ)) :
    ∀ a ∈ points x, ¬ (a ∈ (N₁.coord.coord 0).source ∧ ‖N₁.coord.coord 0 a‖ ≤ ρ) :=
  fun a ha ⟨h1, h2⟩ => h a ha ⟨(norm_coord_of_shrunk hr h1).1, by
    rw [(norm_coord_of_shrunk hr h1).2]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.le_one).trans h2⟩

include hr in
/-- A path that gives plain paths at a disc does so at every smaller one. -/
theorem IsPlainBase.of_shrunk (h : IsPlainBase N hc A A' χ J) : IsPlainBase N₁ hc₁ A A' χ J where
  isPath := h.isPath
  eq_I s hs x := fun ⟨a, ha, h1, h2⟩ v => h.eq_I s hs x ⟨a, ha, (norm_coord_of_shrunk hr h1).1, by
    rw [mem_preimage, mem_ball_zero_iff, (norm_coord_of_shrunk hr h1).2]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.le_one).trans_lt (mem_ball_zero_iff.1 h2)⟩ v
  eq_I_of_mem s hs x hx e he hA v := by
    by_cases hxD : x ∈ N.discTuples
    · exact h.eq_I s hs x hxD v
    · exact h.eq_I_of_mem s hs x (fun a ha h' => hxD ⟨a, ha, h'.1, mem_ball_zero_iff.2 (by
        linarith [h'.2])⟩) e he hA v

include hr in
/-- **Plain paths do not depend on the size of the disc.** -/
theorem eqOn_plainPath_of_shrunk (hc : IsShrunkCoordinate c N.coord l)
    (hc₁ : IsShrunkCoordinate c N₁.coord l₁) (hl₁ : 8 * l₁ ≤ 1) (hY : IsNeckMarking c P Y)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v) :
    EqOn (N.plainPath χ J Y) (N₁.plainPath χ J Y) (Icc 0 1) := by
  intro s hs
  have hl : l ≤ l₁ := by
    rw [eq_of_isShrunkCoordinate hc (isShrunkCoordinate_trans hr hc₁)]
    exact mul_le_of_le_one_left hc₁.pos.le hr.le_one
  have hin : ∀ e ∈ (newMap c).source, ∀ ρ,
      Y.map (newMap c e) ∈ neckInner N₁.coord Y.map.toHomeomorph ρ := fun e he ρ =>
    mem_image_of_mem _ (Or.inl ((newMap c).map_source he))
  refine funext fun y => ContinuousLinearMap.ext fun u => ?_
  by_cases H : ∃ x, ∃ e ∈ (newMap c).source, N.IsSplitTuple Y (1 / 2) (x, Y.map (newMap c e)) ∧
      glueTuple Y (x, Y.map (newMap c e)) = y
  · obtain ⟨x, e, he, hx, rfl⟩ := H
    have hx₁ : N₁.IsSplitTuple Y (1 / 2) (x, Y.map (newMap c e)) :=
      ⟨forall_notMem_disc_of_shrunk hr hx.1, hin e he _⟩
    obtain ⟨⟨ξ, τ⟩, rfl⟩ := (bijective_glueDeriv hc hY (by linarith) (by norm_num) hx).2 u
    refine (N.plainPath_apply (χ := χ) hc hY (hJ s hs) (by linarith) le_rfl hx ξ τ).trans
      (N₁.plainPath_apply (χ := χ) hc₁ hY (fun x ⟨a, ha, h1, h2⟩ => hJ s hs x ⟨a, ha,
        (norm_coord_of_shrunk hr h1).1, ?_⟩) (by linarith) le_rfl hx₁ ξ τ).symm
    rw [mem_preimage, mem_ball_zero_iff, (norm_coord_of_shrunk hr h1).2]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.le_one).trans_lt (mem_ball_zero_iff.1 h2)
  · refine (N.plainPath_apply_of_forall hc hY (by linarith) (fun x e he hx hy _ => ?_) u).trans
      (N₁.plainPath_apply_of_forall hc₁ hY (by linarith) (fun x e he hx hy _ => ?_) u).symm
    · exact (H ⟨x, e, he, hx, hy⟩).elim
    · by_cases hxD : x ∈ N.discTuples
      · exact hJ s hs x hxD
      · refine (H ⟨x, e, he, ⟨fun a ha h' => hxD ⟨a, ha, h'.1, mem_ball_zero_iff.2 (by
          linarith [h'.2])⟩, ?_⟩, hy⟩).elim
        exact mem_image_of_mem _ (Or.inl ((newMap c).map_source he))

/-- Short necks depend on the members of the path on the unit interval only. -/
theorem IsShortNeck.congr {Q Q' : (markedDiagram (N.model hc) Y).target.Path (D.d + 1)}
    (h : IsShortNeck N hc A J U K b P Y A' Q) (hQ : EqOn Q' Q (Icc 0 1)) :
    IsShortNeck N hc A J U K b P Y A' Q' where
  toIsNeckMarking := h.toIsNeckMarking
  toIsNeckData := h.toIsNeckData
  isPath := IsNearlySymmetricPathFor.congr h.isPath hQ
  eq_I s hs := by
    rw [hQ hs]
    exact h.eq_I s hs
  split s hs := by
    rw [hQ hs]
    exact h.split s hs

include hr in
/-- **Plain necks are short at every smaller disc.** -/
theorem IsPlainBase.isShortNeck_of_shrunk (hJ' : IsPlainBase N hc A A' χ J')
    (hY : IsNeckMarking c P Y) (hA' : IsNeckData N₁ hc₁ A K A') (hlb : l₁ ≤ b) (hb : 64 * b ≤ 1)
    (hχ : IsCrossingCutoff U χ) (hJJ : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ x : SymmetricProductSpace D.Surface D.d,
      (∀ a ∈ points x, ¬ (a ∈ (N₁.coord.coord 0).source ∧ ‖N₁.coord.coord 0 a‖ ≤ 2 * √b)) →
        J' s x = J s x) :
    IsShortNeck N₁ hc₁ A J {e | χ e = 1} K b P Y A' (N.plainPath χ J' Y) :=
  ((hJ'.of_shrunk hr (hc₁ := hc₁)).isShortNeck_plainPath hY hA' hlb hb hχ hJJ).congr
    (eqOn_plainPath_of_shrunk hr hc hc₁ (by linarith) hY hJ'.eq_I)

/-- The part inside a circle of the smaller disc. -/
theorem innerSide_subset_of_shrunk (hr : IsShrunkCoordinate N₁.coord N.coord r) {ρ ρ' : ℝ}
    (h : r * ρ ≤ ρ') : innerSide c N₁.coord ρ ⊆ innerSide c N.coord ρ' := by
  rintro _ (hp | ⟨x, ⟨hx, h1, h2⟩, rfl⟩)
  · exact Or.inl hp
  · refine Or.inr ⟨x, ⟨hx, (norm_coord_of_shrunk hr h1).1, ?_⟩, rfl⟩
    rw [mem_preimage, mem_ball_zero_iff, (norm_coord_of_shrunk hr h1).2]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 h2) hr.pos).trans_le h

/-- **Data of necks at a smaller disc** are data of necks at the bigger one. -/
theorem exists_isNeckData_of_shrunk (hr : IsShrunkCoordinate N₁.coord N.coord r)
    (A : AnalyticData D) (K : ℝ≥0) : ∃ K' : ℝ≥0, K ≤ K' ∧ ∀ (l l₁ : ℝ)
      (c : BoundaryCoordinates D.Surface 1) (hc : IsShrunkCoordinate c N.coord l)
      (hc₁ : IsShrunkCoordinate c N₁.coord l₁), 64 * l₁ ≤ 1 → l₁ ≤ r →
      ∀ A' : AnalyticData (N.model hc), IsNeckData N₁ hc₁ A K A' → IsNeckData N hc A K' A' := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨J₀, ⟨-, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨μ, M, hμ, -, hsize⟩ := exists_neckSize N.target hg
  refine ⟨K + (μ⁻¹).toNNReal, le_self_add, fun l l₁ c hc hc₁ hl₁ hlr A' h => ?_⟩
  have hl := eq_of_isShrunkCoordinate hc (isShrunkCoordinate_trans hr hc₁)
  have hr0 := hr.pos
  have hl0 := hc₁.pos
  have hr1 := hr.le_one
  have hsqrt : √l₁ ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  refine ⟨h.hasAreaBound.mono le_self_add, fun x hx hxi v w => h.metric_old x hx (fun h' => hxi
    (innerSide_subset_of_shrunk hr ?_ h')) v w, fun e hes hen hed y hy v => ?_⟩
  · rw [hl, Real.sqrt_mul hr0.le]
    have h1 : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith [Real.sqrt_nonneg l₁]
  obtain ⟨e₀, hes₀, -, he₀, -, hen₀, hed₀⟩ := hc.exists_innerChart (by nlinarith)
  have heq : EqOn e e₀ {y | l / 4 < ‖centredLift y‖} := eqOn_innerChart hc hen hen₀ hed hed₀
  have hy' : l / 4 < ‖centredLift y‖ := by rwa [hes] at hy
  have hy0 : 0 < ‖centredLift y‖ := (by linarith [hc.pos] : (0 : ℝ) < l / 4).trans hy'
  have hpos : ∀ w : ℂ, 0 ≤ A'.metric.inner (e y) w w := fun w => by
    by_cases hw : w = 0
    · subst hw
      exact (map_zero (show ℂ →L[ℝ] ℝ from A'.metric.inner (e y) (0 : ℂ))).ge
    · exact (A'.metric.pos (e y) w hw).le
  rw [NNReal.coe_add, Real.coe_toNNReal _ (inv_pos.2 hμ).le, add_mul]
  by_cases hyl : l₁ / 4 < ‖centredLift y‖
  · obtain ⟨e₁, hes₁, -, -, -, hen₁, hed₁⟩ := hc₁.exists_innerChart (by linarith)
    have hopen : IsOpen {y | l₁ / 4 < ‖centredLift y‖} := hes₁ ▸ e₁.open_source
    refine (h.norm_le (e.restrOpen _ hopen) ?_ (fun z hz => hen hz) (fun ζ h1 h2 => ?_) y
      ⟨hy, hyl⟩ v).trans (le_add_of_nonneg_right (mul_nonneg (inv_pos.2 hμ).le (hpos _)))
    · rw [OpenPartialHomeomorph.restrOpen_source, hes]
      exact inter_eq_right.2 fun z hz => (by nlinarith : l / 4 ≤ l₁ / 4).trans_lt hz
    · have ht : ζ ∈ (N₁.coord.coord 0).target := hr.target ▸ mem_ball_zero_iff.2 (by linarith)
      have hs := (N₁.coord.coord 0).map_target ht
      have hn : ‖(r : ℂ) * ζ‖ = r * ‖ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [← (N.coord.coord 0).left_inv ((hr.mem_source _).1 hs).1, hr.coord_eq _ hs,
        (N₁.coord.coord 0).right_inv ht, ← hed (r * ζ) (by rw [hn, hl]; nlinarith)
        (by rw [hn]; nlinarith)]
      refine congrArg (fun w => e (centredProj w)) ?_
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      rw [hl]
      push_cast
      rw [mul_div_assoc, mul_div_mul_left _ _ hr']
  · have hb : (0 : ℝ) < l / 4 := by linarith [hc.pos]
    have hb0 : ((l / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    set t := centredLift y
    set F : ℂ → D.Surface := (N.coord.coord 0).symm ∘ fun t => ((l / 4 : ℝ) : ℂ) / t
    have hζn : ‖((l / 4 : ℝ) : ℂ) / t‖ = l / 4 / ‖t‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
    have hζr : r ≤ ‖((l / 4 : ℝ) : ℂ) / t‖ := by
      rw [hζn, le_div_iff₀ hy0, hl]
      nlinarith
    have hζ1 : ‖((l / 4 : ℝ) : ℂ) / t‖ < 1 := by
      rw [hζn, div_lt_one hy0]
      exact hy'
    have hlr' : l < r := by nlinarith
    have hty : centredProj t = y := centredProj_centredLift y
    have hev : e₀ ∘ centredProj =ᶠ[𝓝 t] oldMap c ∘ F := by
      have hcont : ContinuousAt (fun t : ℂ => ‖((l / 4 : ℝ) : ℂ) / t‖) t :=
        (continuousAt_const.div continuousAt_id (norm_pos_iff.1 hy0)).norm
      filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds ⟨hlr'.trans_le hζr, hζ1⟩)] with t' ht'
      have h1 := hed₀ _ ht'.1 ht'.2
      rwa [div_div_cancel₀ hb0] at h1
    have ht0 : t ≠ 0 := norm_pos_iff.1 hy0
    have hb4 : l / 4 ≤ ‖((l / 4 : ℝ) : ℂ) / t‖ ^ 2 := by nlinarith
    have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (N.coord.coord 0).symm (((l / 4 : ℝ) : ℂ) / t) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (N.coord.coord_mem 0)).contMDiffAt
        ((N.coord.coord 0).open_target.mem_nhds (N.target ▸ mem_ball_zero_iff.2
          (by linarith)))).mdifferentiableAt (by simp)
    have h1 := mul_sq_norm_le_inner_of_inversion hg (F := F) hb ht0 (by
        rw [hζn, div_pow, le_div_iff₀ (by positivity), sq (l / 4)] at hb4
        exact le_of_mul_le_mul_left hb4 hb) hm Filter.EventuallyEq.rfl hμ.le
      (hsize _ (mem_closedBall_zero_iff.2 (by linarith))).1 v
    obtain ⟨hx, hx₀, hxv⟩ := hc.symm_mem_oldMap_source (hlr'.trans_le hζr) (by linarith)
    have hmet := h.metric_old (F t) hx (fun hin => ?_) (derivAt F t v) (derivAt F t v)
    · have hd₀ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₀ (centredProj t) :=
        mdifferentiableAt_real_of_complex ((he₀.contMDiffAt (e₀.open_source.mem_nhds
          (by rw [hty, hes₀]; exact hy'))).mdifferentiableAt (by simp))
      have hd₁ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap c) (F t) :=
        mdifferentiableAt_real_of_complex (((contMDiffOn_oldMap c).1.contMDiffAt
          ((oldMap c).open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      have hp := hasMFDerivAt_centredProj t
      have hFt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F t :=
        mdifferentiableAt_real_of_complex (hm.comp t (mdifferentiableAt_iff_differentiableAt.2
          ((differentiableAt_const _).div differentiableAt_id ht0)))
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
        (hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)))
      have h3 := (derivAt_comp (f := centredProj) hd₀ hp.mdifferentiableAt v).symm.trans
        (h2.trans (derivAt_comp hd₁ hFt v))
      have h4 : derivAt centredProj t v = v := by
        rw [derivAt, hp.mfderiv]
        rfl
      have h5 : e =ᶠ[𝓝 y] e₀ := heq.eventuallyEq_of_mem (hes ▸ e.open_source.mem_nhds hy)
      have key : ∀ p q : ModelSurface c, p = q → ∀ w w' : ℂ, w = w' →
          A'.metric.inner p w w = A'.metric.inner q w' w' := by
        rintro p _ rfl w _ rfl
        rfl
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg K.coe_nonneg (hpos _)))
      rw [le_inv_mul_iff₀ hμ]
      refine h1.trans_eq (hmet.symm.trans (key _ _ ?_ _ _ ?_))
      · exact (hev.self_of_nhds.symm.trans (congrArg e₀ hty)).trans h5.self_of_nhds.symm
      · refine h3.symm.trans ?_
        rw [h4, hty]
        exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5.mfderiv_eq).symm
    · obtain ⟨h2, h3⟩ := (hc₁.oldMap_mem_innerSide_iff (by
        nlinarith [Real.sq_sqrt hl0.le, Real.sqrt_nonneg l₁]) hx).1 hin
      have h4 := (norm_coord_of_shrunk hr h2).2
      rw [hxv] at h4
      nlinarith

end FurtherProofs.FloerNaturality

end
