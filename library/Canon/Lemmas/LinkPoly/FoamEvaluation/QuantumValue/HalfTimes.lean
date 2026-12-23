/-
The parameters of a link at the halves of the segments of its drawn diagram.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.StrandColouring

/-!
# A link along its drawn diagram

A drawn diagram that is placed on the projection of a link cuts the components of the link into
pieces, one for each half of a segment.

## Main definitions

* `GlFoam.HalfTimes`: the parameters at which a link runs through the halves of the segments.

## Main results

* `GlFoam.nonempty_halfTimes`
-/

namespace GlFoam

open Set FoamCat
open scoped Manifold

/-- The parameters at which the link `L` runs through the halves of the segments of the diagram `D`,
which `h` places on its projection.  The parameter `t` stands for the angle `2πt`. -/
structure HalfTimes (D : DrawnDiagram) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) where
  /-- The component of a segment. -/
  comp : Fin D.numEdges → Fin n
  /-- The parameter at which a half starts. -/
  start : Fin D.numEdges × Bool → ℝ
  /-- The parameter at which a half ends. -/
  stop : Fin D.numEdges × Bool → ℝ
  /-- The part of a half that has been run through. -/
  part : Fin D.numEdges × Bool → ℝ → ℝ
  start_lt_stop x : start x < stop x
  start_nextHalf x : ∃ z : ℤ, start (D.nextHalf x) = stop x + z
  comp_succEdge e : comp (D.succEdge e) = comp e
  part_start x : part x (start x) = 0
  part_stop x : part x (stop x) = 1
  continuousOn_part x : ContinuousOn (part x) (Icc (start x) (stop x))
  strictMonoOn_part x : StrictMonoOn (part x) (Icc (start x) (stop x))
  planeProj_eq x : ∀ t ∈ Icc (start x) (stop x), planeProj (L (comp x.1) (2 * Real.pi * t)) =
    h (AffineMap.lineMap (D.halfTail x) (D.halfHead x) (part x t))
  existsUnique_half i (t : ℝ) :
    ∃! x : Fin D.numEdges × Bool, comp x.1 = i ∧ ∃ z : ℤ, t + z ∈ Ico (start x) (stop x)
  under_lt_over c : L (comp (D.underEdge c)) (2 * Real.pi * start (D.underEdge c, true)) 2 <
    L (comp (D.overEdge c)) (2 * Real.pi * start (D.overEdge c, true)) 2

/-- Only one segment passes through an inner point of a segment on the link. -/
theorem _root_.FoamCat.DrawingCode.IsTracing.eq_of_apply_eq {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    (H : DrawingCode.IsTracing D L h comp u) {e e' : Fin D.numEdges} {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (he : L (comp e) (u e s) = L (comp e') (u e' s')) : e = e' ∧ s = s' := by
  have hp : AffineMap.lineMap (D.tail e) (D.head e) s =
      AffineMap.lineMap (D.tail e') (D.head e') s' :=
    h.injective (by rw [← H.proj _ _ (Ioo_subset_Icc_self hs), ← H.proj _ _ hs', he])
  by_cases hee : e = e'
  · subst hee
    exact ⟨rfl, AffineMap.lineMap_injective ℝ (D.tail_ne_head e) hp⟩
  exfalso
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧
      ¬(D.overEdge c = e' ∧ D.underEdge c = e)
  · have hmem := (D.meet e e' hee hc (a := AffineMap.lineMap (D.tail e) (D.head e) s)
      ⟨by rw [segment_eq_image_lineMap]; exact ⟨_, Ioo_subset_Icc_self hs, rfl⟩,
        by rw [hp, segment_eq_image_lineMap]; exact ⟨_, hs', rfl⟩⟩).1
    have inj := AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
    rcases hmem with h0 | h0
    · exact hs.1.ne' (inj (h0.trans (AffineMap.lineMap_apply_zero _ _).symm))
    · exact hs.2.ne (inj (h0.trans (AffineMap.lineMap_apply_one _ _).symm))
  · push Not at hc
    obtain ⟨c, hc⟩ := hc
    by_cases h1 : D.overEdge c = e ∧ D.underEdge c = e'
    · obtain ⟨rfl, rfl⟩ := h1
      have := H.over c s (Ioo_subset_Icc_self hs) s' hs' hp
      rw [he] at this
      exact lt_irrefl _ this
    · obtain ⟨rfl, rfl⟩ := hc fun h2 h3 => h1 ⟨h2, h3⟩
      have := H.over c s' hs' s (Ioo_subset_Icc_self hs) hp.symm
      rw [he] at this
      exact lt_irrefl _ this

/-- **A link runs along its drawn diagram.** -/
theorem nonempty_halfTimes {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) : Nonempty (HalfTimes D L h) := by
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing hD
  have hπ := Real.two_pi_pos
  choose c hc hcut using D.exists_cut_eq
  -- the ends of a half on its segment
  let a : Fin D.numEdges × Bool → ℝ := fun x => if x.2 then c x.1 else 0
  let b : Fin D.numEdges × Bool → ℝ := fun x => if x.2 then 1 else c x.1
  have ha : ∀ x, a x ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨e, _ | _⟩
    exacts [⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self (hc e)]
  have hb : ∀ x, b x ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨e, _ | _⟩
    exacts [Ioo_subset_Icc_self (hc e), ⟨zero_le_one, le_rfl⟩]
  have hab : ∀ x, a x < b x := by
    rintro ⟨e, _ | _⟩
    exacts [(hc e).1, (hc e).2]
  have htail : ∀ x, D.halfTail x = AffineMap.lineMap (D.tail x.1) (D.head x.1) (a x) := by
    rintro ⟨e, _ | _⟩
    · exact (AffineMap.lineMap_apply_zero _ _).symm
    · exact hcut e
  have hhead : ∀ x, D.halfHead x = AffineMap.lineMap (D.tail x.1) (D.head x.1) (b x) := by
    rintro ⟨e, _ | _⟩
    · exact hcut e
    · exact (AffineMap.lineMap_apply_one _ _).symm
  -- the position on a segment as a function of the parameter
  let v : Fin D.numEdges → ℝ → ℝ := fun e => Function.invFunOn (u e) (Icc 0 1)
  have hv : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, v e (u e s) = s := fun e s hs =>
    (H.strictMonoOn e).injOn.leftInvOn_invFunOn hs
  have hpar : ∀ x, ∀ t ∈ Icc (u x.1 (a x) / (2 * Real.pi)) (u x.1 (b x) / (2 * Real.pi)),
      ∃ s ∈ Icc (a x) (b x), s ∈ Icc (0 : ℝ) 1 ∧ u x.1 s = 2 * Real.pi * t := by
    intro x t ht
    rw [mem_Icc, div_le_iff₀ hπ, le_div_iff₀ hπ, mul_comm t] at ht
    obtain ⟨s, hs, he⟩ := H.exists_param x.1 (ha x) (hb x) (hab x).le ht
    exact ⟨s, hs, ⟨(ha x).1.trans hs.1, hs.2.trans (hb x).2⟩, he⟩
  have hfollow : ∀ e, comp (D.succEdge e) = comp e ∧
      ∃ k : ℤ, u (D.succEdge e) 0 - u e 1 = k * (2 * Real.pi) := fun e =>
    L.injective (H.next _ _ (D.tail_succEdge e))
  have huniq : ∀ {e e' s s'}, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
      L (comp e) (u e s) = L (comp e') (u e' s') → e = e' ∧ s = s' := by
    intro e e' s s' hs hs' he
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · rcases eq_or_lt_of_le hs'.1 with rfl | h0'
      · have h1 : D.tail e = D.tail e' := by
          have := h.injective ((H.proj e 0 ⟨le_rfl, zero_le_one⟩).symm.trans
            ((congrArg planeProj he).trans (H.proj e' 0 ⟨le_rfl, zero_le_one⟩)))
          simpa using this
        obtain ⟨f, hf, -⟩ := D.existsUnique_prev e
        exact ⟨(D.existsUnique_next f).unique hf.symm (h1.symm.trans hf.symm), rfl⟩
      · obtain ⟨h1, h2⟩ := H.eq_of_apply_eq ⟨h0', hs'.2⟩ ⟨le_rfl, zero_le_one⟩ he.symm
        exact ⟨h1.symm, h2.symm⟩
    · exact H.eq_of_apply_eq ⟨h0, hs.2⟩ (Ico_subset_Icc_self hs') he
  refine ⟨{
    comp := comp
    start := fun x => u x.1 (a x) / (2 * Real.pi)
    stop := fun x => u x.1 (b x) / (2 * Real.pi)
    part := fun x t => (v x.1 (2 * Real.pi * t) - a x) / (b x - a x)
    start_lt_stop := fun x =>
      div_lt_div_of_pos_right (H.strictMonoOn x.1 (ha x) (hb x) (hab x)) hπ
    start_nextHalf := ?_
    comp_succEdge := fun e => (hfollow e).1
    part_start := fun x => ?_
    part_stop := fun x => ?_
    continuousOn_part := fun x => ?_
    strictMonoOn_part := fun x t ht t' ht' htt' => ?_
    planeProj_eq := fun x t ht => ?_
    existsUnique_half := fun i t => ?_
    under_lt_over := fun d => ?_ }⟩
  · rintro ⟨e, _ | _⟩
    · exact ⟨0, by simp [DrawnDiagram.nextHalf, a, b]⟩
    · obtain ⟨-, k, hk⟩ := hfollow e
      refine ⟨k, ?_⟩
      simp only [DrawnDiagram.nextHalf, if_true, a, b, Bool.false_eq_true, if_false]
      rw [show u (D.succEdge e) 0 = u e 1 + k * (2 * Real.pi) by linarith, add_div,
        mul_div_cancel_right₀ _ hπ.ne']
  · simp only [mul_div_cancel₀ _ hπ.ne', hv _ _ (ha x), sub_self, zero_div]
  · simp only [mul_div_cancel₀ _ hπ.ne', hv _ _ (hb x)]
    exact div_self (sub_pos.2 (hab x)).ne'
  · refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
    have hcont : ContinuousOn (v x.1) (u x.1 '' Icc 0 1) :=
      Jordan.continuousOn_invFunOn isCompact_Icc (H.continuousOn x.1) (H.strictMonoOn x.1).injOn
    refine hcont.comp (by fun_prop) fun t ht => ?_
    obtain ⟨s, -, hs, he⟩ := hpar x t ht
    exact ⟨s, hs, he⟩
  · obtain ⟨s, -, hs, he⟩ := hpar x t ht
    obtain ⟨s', -, hs', he'⟩ := hpar x t' ht'
    simp only [← he, ← he', hv _ _ hs, hv _ _ hs']
    refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) (sub_pos.2 (hab x))
    refine ((H.strictMonoOn x.1).lt_iff_lt hs hs').1 ?_
    rw [he, he']
    exact mul_lt_mul_of_pos_left htt' hπ
  · obtain ⟨s, -, hs, he⟩ := hpar x t ht
    simp only [← he, hv _ _ hs]
    rw [H.proj _ _ hs, htail, hhead, ← AffineMap.apply_lineMap]
    congr 2
    rw [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ (sub_pos.2 (hab x)).ne', sub_add_cancel]
  · obtain ⟨e, s, hs, hcomp, hst, z, hz⟩ : ∃ e, ∃ s ∈ Ico (0 : ℝ) 1, comp e = i ∧
        L (comp e) (u e s) = L i (2 * Real.pi * t) ∧ ∃ z : ℤ, u e s = 2 * Real.pi * (t + z) := by
      obtain ⟨e, s, hs, he⟩ := H.cover i (2 * Real.pi * t)
      obtain ⟨hi, k, hk⟩ := L.injective he
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · obtain ⟨h2, k', hk'⟩ := hfollow e
        refine ⟨D.succEdge e, 0, ⟨le_rfl, zero_lt_one⟩, h2.trans hi.symm,
          (H.next _ _ (D.tail_succEdge e)).trans he.symm, k' - k, ?_⟩
        push_cast
        linarith
      · refine ⟨e, s, ⟨hs.1, h1⟩, hi.symm, he.symm, -k, ?_⟩
        push_cast
        linarith
    have hlt : ∀ {r}, r ∈ Icc (0 : ℝ) 1 → (t + z < u e r / (2 * Real.pi) ↔ s < r) := by
      intro r hr
      rw [lt_div_iff₀ hπ, mul_comm, ← hz, (H.strictMonoOn e).lt_iff_lt (Ico_subset_Icc_self hs) hr]
    refine ⟨(e, decide (c e ≤ s)), ⟨hcomp, z, ?_, ?_⟩, ?_⟩
    · refine not_lt.1 fun h => ?_
      rw [hlt (ha _)] at h
      by_cases hcs : c e ≤ s
      · simp only [a, hcs, decide_true, if_true] at h
        exact absurd hcs (not_le.2 h)
      · simp only [a, hcs, decide_false, Bool.false_eq_true, if_false] at h
        exact absurd hs.1 (not_le.2 h)
    · rw [hlt (hb _)]
      by_cases hcs : c e ≤ s
      · simpa only [b, hcs, decide_true, if_true] using hs.2
      · simpa only [b, hcs, decide_false, Bool.false_eq_true, if_false] using not_le.1 hcs
    · rintro ⟨f, o⟩ ⟨hf, z', hz'⟩
      obtain ⟨s', hs'ab, hs', he'⟩ := hpar (f, o) _ (Ico_subset_Icc_self hz')
      have hlt' : s' < b (f, o) := by
        have := hz'.2
        rw [lt_div_iff₀ hπ, mul_comm, ← he'] at this
        exact ((H.strictMonoOn f).lt_iff_lt hs' (hb (f, o))).1 this
      have hf' : L (comp f) (u f s') = L (comp e) (u e s) := by
        rw [hst, he', hf, mul_add, mul_comm _ (z' : ℝ)]
        exact (L.periodic i).int_mul z' _
      obtain ⟨rfl, rfl⟩ := huniq ⟨hs'.1, hlt'.trans_le (hb (f, o)).2⟩ hs hf'
      refine Prod.ext rfl ?_
      cases o
      · exact (decide_eq_false (not_le.2 hlt')).symm
      · exact (decide_eq_true hs'ab.1).symm
  · simp only [a, if_true, mul_div_cancel₀ _ hπ.ne']
    refine H.over d _ (Ioo_subset_Icc_self (hc _)) _ (Ioo_subset_Icc_self (hc _)) ?_
    rw [← hcut, ← hcut, (D.cut_eq d).1, (D.cut_eq d).2]

end GlFoam
