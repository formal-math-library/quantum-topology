/-
A placed diagram fixes the directions of the link, and so those of the slices of a drawn family.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.Traced
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Directions of drawn links

The segments of a placed diagram run forwards along the components, so two links with the same
points on which one diagram is placed by one chart run the same way.  Hence a traced family that
starts with the placed diagram of the bottom link gives the slices with their directions.

## Main results

* `FloerLinks.EventValues.exists_reparam_of_draws`: two such links differ by parameters.
* `FloerLinks.EventValues.isSliceAt_of_draws`: the slices of a drawn family.
* `FloerLinks.EventValues.isGenericOver_of_draws`: their general position.
-/

noncomputable section

open Set FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

open Canon Canon.LinkCobordism in
/-- Two links with the same points on which one diagram is placed by one chart differ by a
numbering and changes of parameter that keep the directions. -/
theorem exists_reparam_of_draws {n m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) (hD' : Draws D L' h)
    (himg : L.carrier = L'.carrier) :
    ∃ (e : Fin n ≃ Fin m) (g : Fin n → CircleReparam),
      ∀ i t, L.toPeriodOne.curve i t = L'.toPeriodOne.curve (e i) ((g i).toFun t) := by
  have hI : L.toPeriodOne.image = L'.toPeriodOne.image := by
    rw [Knot.Link.image_toPeriodOne, Knot.Link.image_toPeriodOne, himg]
  refine Canon.Link.exists_reparam_of_image_eq_of_direction hI fun i => ?_
  obtain ⟨j, hj⟩ := Canon.Link.exists_range_subset_of_image_subset hI.subset i
  obtain ⟨r, g, hg⟩ := exists_circleReparam (L.toPeriodOne.smooth i) (L'.toPeriodOne.smooth j)
    (L.toPeriodOne.periodic i) (L'.toPeriodOne.periodic j) (L.toPeriodOne.deriv_ne_zero i)
    (L'.toPeriodOne.deriv_ne_zero j) (fun s t e => (L.toPeriodOne.eq_imp i i s t e).2)
    (fun s t e => (L'.toPeriodOne.eq_imp _ _ s t e).2) hj
  cases r
  · refine ⟨0, j, g.toFun 0, hg 0, deriv g.toFun 0, g.deriv_pos 0, ?_⟩
    exact ((((L'.toPeriodOne.smooth j).differentiable (by simp)) _).hasDerivAt.scomp 0
      (g.differentiable 0).hasDerivAt).congr_of_eventuallyEq (.of_forall fun t => hg t) |>.deriv
  exfalso
  obtain ⟨-, -, comp, u, hu, -, hall, -⟩ := id hD
  obtain ⟨-, -, comp', u', hu', -, -, -⟩ := id hD'
  obtain ⟨e, s₁, -, he⟩ := hall i 0
  obtain rfl : comp e = i := (L.injective he).1.symm
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : ∀ x : ℝ, 2 * Real.pi * (x / (2 * Real.pi)) = x := fun x => mul_div_cancel₀ x hπ
  set line : ℝ → ℝ × ℝ := fun s => AffineMap.lineMap (D.tail e) (D.head e) s
  set bad : Set ℝ := {s | ∃ c, Placement.IsCrossPoint D c (line s)}
  have hbad : bad.Finite := by
    simp only [bad, Set.ofPred_exists]
    refine Set.finite_iUnion fun c => Set.Subsingleton.finite fun s hs t ht => ?_
    exact AffineMap.lineMap_injective ℝ (D.tail_ne_head e) (Placement.crossPoint_unique hs ht)
  set f : ℝ → ℝ := fun s => g.toFun (-(u e s / (2 * Real.pi))) - u' e s / (2 * Real.pi)
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ bad → ∃ k : ℤ, f s = k := by
    intro s hs hgood
    have heq : L' j (2 * Real.pi * g.toFun (-(u e s / (2 * Real.pi)))) = L (comp e) (u e s) := by
      have := (hg (-(u e s / (2 * Real.pi)))).symm
      simp only [↓reduceIte, Knot.Link.toPeriodOne_curve, neg_neg, h2] at this
      exact this
    have hsame : L (comp e) (u e s) = L' (comp' e) (u' e s) := by
      by_contra hne
      have hmem : L' (comp' e) (u' e s) ∈ L.carrier := himg ▸ mem_iUnion.2 ⟨_, _, rfl⟩
      obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double hD
        (mem_iUnion.2 ⟨_, _, rfl⟩) hmem hne (((hu e).2.2 s hs).trans ((hu' e).2.2 s hs).symm)
      rw [(hu e).2.2 s hs, Homeomorph.symm_apply_apply] at hc
      exact hgood ⟨c, hc⟩
    obtain ⟨-, k, hk⟩ := L'.toPeriodOne.eq_imp (comp' e) j (u' e s / (2 * Real.pi))
      (g.toFun (-(u e s / (2 * Real.pi)))) (by
        show L' _ (2 * Real.pi * _) = L' _ (2 * Real.pi * _)
        rw [h2, heq, hsame])
    exact ⟨k, by simp only [f]; linarith⟩
  have hanti : StrictAntiOn f (Icc 0 1) := fun s hs t ht hst => by
    have h₁ := g.strictMono (neg_lt_neg (div_lt_div_of_pos_right ((hu e).2.1 hs ht hst)
      (by positivity : (0 : ℝ) < 2 * Real.pi)))
    have h₂ := div_lt_div_of_pos_right ((hu' e).2.1 hs ht hst)
      (by positivity : (0 : ℝ) < 2 * Real.pi)
    simp only [f]
    linarith
  have hf : ContinuousOn f (Icc 0 1) :=
    (g.differentiable.continuous.comp_continuousOn
      ((hu e).1.div_const _).neg).sub ((hu' e).1.div_const _)
  obtain ⟨s₀, hs₀, hs₀'⟩ := ((Ioo_infinite (zero_lt_one (α := ℝ))).sdiff hbad).nonempty
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hf s₀ (Ioo_subset_Icc_self hs₀)) 1
    one_pos
  obtain ⟨s₂, hs₂, hs₂'⟩ := ((Ioo_infinite (lt_min (lt_add_of_pos_right s₀ hδ) hs₀.2)).sdiff
    hbad).nonempty
  have hm : s₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨(hs₀.1.trans hs₂.1).le, (hs₂.2.trans_le (min_le_right _ _)).le⟩
  have hlt := hanti (Ioo_subset_Icc_self hs₀) hm hs₂.1
  have hd := hclose hm (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs₂.1)]
    linarith [hs₂.2.trans_le (min_le_left _ _)])
  obtain ⟨k, hk⟩ := hint s₀ (Ioo_subset_Icc_self hs₀) hs₀'
  obtain ⟨k', hk'⟩ := hint s₂ hm hs₂'
  rw [Real.dist_eq, hk, hk', ← Int.cast_sub, ← Int.cast_abs] at hd
  rw [hk, hk'] at hlt
  have h₁ : |k' - k| < 1 := by exact_mod_cast hd
  have h₂ : k' < k := by exact_mod_cast hlt
  rw [abs_lt] at h₁
  omega

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}

open Canon Canon.LinkCobordism in
/-- **A family that starts with the placed diagram of the bottom link gives the slices**, with
their directions. -/
theorem isSliceAt_of_draws (htr : IsTracedBy X Y E Φ) {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hdraw : Draws X.diagram (Φ 0) h) (heq : EqOn h X.chart (diagramSupport X.diagram))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : E.toSlab.IsSliceAt t (Φ t).toPeriodOne := by
  let c : Fin X.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i τ s => (Φ τ).toPeriodOne.curve i s
  have hc : ∀ i, ContDiff ℝ ∞ (Function.uncurry (c i)) := fun i =>
    (htr.1 i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hlev : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x, τ) ∈ E.toSlab.carrier ↔
      x ∈ (Φ τ).toPeriodOne.image := fun τ hτ x => by
    rw [Knot.Link.image_toPeriodOne]
    exact ⟨fun hx => (htr.2 τ hτ x).1 hx.1, fun hx => ⟨(htr.2 τ hτ x).2 hx, hτ.1, hτ.2⟩⟩
  have himg : (Φ 0).carrier = X.link.carrier := by
    ext x
    rw [← Knot.Link.image_toPeriodOne, ← Knot.Link.image_toPeriodOne,
      ← hlev 0 (left_mem_Icc.2 zero_le_one)]
    exact Set.ext_iff.1 E.toSlab.slice_zero.1 x
  have hX : Draws X.diagram X.link h := by
    obtain ⟨-, hP, comp, u, hu, hrest⟩ := X.draws
    refine ⟨hdraw.1, hP, comp, u, fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, hrest⟩
    rw [(hu e).2.2 s hs]
    refine (heq (mem_iUnion.2 ⟨e, ?_⟩)).symm
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  obtain ⟨σ, g, hg⟩ := exists_reparam_of_draws hdraw hX himg
  refine isTracedBy_of_slice_eq hc (fun i τ s => (Φ τ).toPeriodOne.deriv_ne_zero i s)
    (T := E.toSlab) (fun τ hτ => Set.ext fun x => hlev τ hτ x) ?_ t ht
  exact isTracedSlice_reparam (IsOrientedSlice.isTracedSlice E.toSlab.slice_zero) σ g
    (fun i => (X.link.toPeriodOne.smooth i).differentiable (by simp)) hg

open Canon Canon.LinkCobordism in
/-- While a drawn family runs the picture is in general position. -/
theorem isGenericOver_of_draws (htr : IsTracedBy X Y E Φ) {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t)) {L₀ L₁ : Canon.Link}
    {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ} (hab : a < b) (hT : E.toSlab.IsPart T a b) {τ : ℝ}
    (hτ : τ ∈ Icc a b) : T.IsGenericOver τ univ :=
  isGenericOver_of_isPart htr hab hT hτ (hdraw _ ⟨div_nonneg (by linarith [hτ.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hτ.2])⟩).2.1

end FloerLinks.EventValues

end
