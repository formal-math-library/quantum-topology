/-
Cutting a ribbon diagram at a height near which its ribbons are vertical.
-/
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.Pushdown.RowSlab
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.FramingPush

/-!
# Cuts at heights with vertical ribbons

When the ribbons of a diagram near some height lie over finitely many points of the plane of the
centres, with framings that point to the viewer, and no coupon has this height, the diagram can be
cut there.

## Main results

* `FurtherNotions.KirbyStack.pos_of_pos_of_isPreconnected`: ribbons do not change their direction.
* `FurtherNotions.KirbyStack.exists_isCut`: the cut, with its boundary.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace FurtherNotions.KirbyStack

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Along a curve on the ribbons of a diagram on which these are nowhere horizontal, all ribbons
rise when one does. -/
theorem pos_of_pos_of_isPreconnected (D : Diagram A B) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    {I : Set ℝ} (hI : _root_.IsPreconnected I) (hcov : ∀ t ∈ I, ∃ z ∈ D.figure.1, z.1 = γ t)
    (hne : ∀ t ∈ I, ∀ z ∈ D.figure.1, z.1 = γ t → z.2.1.2.2 ≠ 0) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ I)
    (h₁ : t₁ ∈ I) {z₀ z₁ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz₀ : z₀ ∈ D.figure.1)
    (hz₁ : z₁ ∈ D.figure.1) (e₀ : z₀.1 = γ t₀) (e₁ : z₁.1 = γ t₁) (h : 0 < z₀.2.1.2.2) :
    0 < z₁.2.1.2.2 := by
  let Q (σ : ℝ) : Set (ℝ × ℝ × ℝ) := ⋃ r, D.strand r ''
    (Icc 0 1 ∩ {s | 0 ≤ σ * (outward (D.graph.dir r) * (deriv (D.strand r) s).2.2)})
  have hQ : ∀ σ, IsClosed (Q σ) := fun σ => isClosed_iUnion_of_finite fun r => by
    have hd : Continuous (deriv (D.strand r)) :=
      (D.strand_contDiff r).continuous_deriv (by simp)
    exact ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image
      (D.strand_contDiff r).continuous).isClosed
  have hmem : ∀ {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}, z ∈ D.figure.1 → ∀ {σ : ℝ},
      0 ≤ σ * z.2.1.2.2 → z.1 ∈ Q σ := by
    rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ σ hσ
    refine mem_iUnion.2 ⟨r, s, ⟨hs, ?_⟩, rfl⟩
    have h2 : 0 ≤ a * (σ * (outward (D.graph.dir r) * (deriv (D.strand r) s).2.2)) := by
      refine hσ.trans_eq ?_
      show σ * (a * outward (D.graph.dir r) * (deriv (D.strand r) s).2.2) = _
      ring
    exact nonneg_of_mul_nonneg_right h2 ha
  by_contra h'
  have h1 : z₁.2.1.2.2 < 0 := lt_of_le_of_ne (not_lt.1 h') (hne t₁ h₁ z₁ hz₁ e₁)
  obtain ⟨t, ht, h2, h3⟩ := isPreconnected_closed_iff.1 hI (γ ⁻¹' Q 1) (γ ⁻¹' Q (-1))
    ((hQ 1).preimage hγ) ((hQ (-1)).preimage hγ) (fun t ht => by
      obtain ⟨z, hz, e⟩ := hcov t ht
      rcases le_total 0 z.2.1.2.2 with h2 | h2
      · exact Or.inl (show γ t ∈ Q 1 from e ▸ hmem hz (by linarith))
      · exact Or.inr (show γ t ∈ Q (-1) from e ▸ hmem hz (by linarith)))
    ⟨t₀, h₀, show γ t₀ ∈ Q 1 from e₀ ▸ hmem hz₀ (by linarith)⟩
    ⟨t₁, h₁, show γ t₁ ∈ Q (-1) from e₁ ▸ hmem hz₁ (by linarith)⟩
  obtain ⟨r, s, ⟨hs, h4⟩, e⟩ := mem_iUnion.1 h2
  obtain ⟨r', s', ⟨hs', h5⟩, e'⟩ := mem_iUnion.1 h3
  obtain ⟨rfl, h6, -⟩ := D.eq_of_strand_eq hs hs' (e.trans e'.symm)
  refine hne t ht _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ e ?_
  simp only [mem_ofPred_eq] at h4 h5
  rw [← h6] at h5
  show (1 * outward (D.graph.dir r)) * (deriv (D.strand r) s).2.2 = 0
  linarith

/-- Where no coupon is, a ribbon goes on. -/
theorem eventually_exists_strand_eq (D : Diagram A B) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : (D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2.2 ≠ (D.strand r s).2.2) :
    ∀ᶠ s' in 𝓝 s, ∃ s'' ∈ Icc (0 : ℝ) 1, D.strand r s'' = D.strand r s' := by
  by_cases hr : D.graph.annular r = true
  · refine Filter.Eventually.of_forall fun s' => ?_
    obtain ⟨n, hn⟩ := Diagram.exists_fract_eq s'
    exact ⟨s' + n, Ico_subset_Icc_self hn, D.strand_add_intCast hr s' n⟩
  have hne : ∀ e, s ≠ level e := by
    rintro e rfl
    by_cases hf : D.graph.IsFree (r, e)
    · obtain ⟨top, a, -, -, -, hv⟩ := D.free_end (r, e) hf
      rw [hv.1] at h0
      exact absurd h0 (level_notMem_openUnit top)
    · obtain ⟨c, top, hc⟩ : ∃ c top, (r, e) ∈ D.graph.legs c top := by
        by_contra! h
        exact hf ⟨by simpa using hr, h⟩
      obtain ⟨x, hx, hat⟩ := D.exists_isLegAt hc
      exact hw _ ⟨c, rfl⟩ ⟨(x, level top), Ioo_subset_Icc_self hx, level_mem_Icc top⟩
        (congrArg (fun p => p.2.2) hat.1).symm
  filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hs.1 (hne false).symm)
    (lt_of_le_of_ne hs.2 (hne true))] with s' hs'
  exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩

/-- Ribbons over finitely many points are vertical. -/
theorem vertical_of_finite (D : Diagram A B) {F : Set ℝ} (hF : F.Finite) {I : Set ℝ}
    (hI : IsOpen I) (h : ∀ z ∈ D.figure.1, z.1.2.2 ∈ I → z.1.1 = 1 / 2 ∧ z.1.2.1 ∈ F)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) (hzI : z.1.2.2 ∈ I) :
    z.2.1.1 = 0 ∧ z.2.1.2.1 = 0 ∧ z.2.1.2.2 ≠ 0 := by
  have key : z.2.1.1 = 0 ∧ z.2.1.2.1 = 0 := by
    obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
    have hg := (D.strand_contDiff r).continuous
    have hmem : ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s').2.2 ∈ I →
        (D.strand r s').1 = 1 / 2 ∧ (D.strand r s').2.1 ∈ F := fun s' hs' h' =>
      h (D.strand r s', _) ⟨r, s', hs', 1, one_pos, 1, one_pos, 0, rfl⟩ h'
    have hev : ∀ᶠ s' in 𝓝[Icc 0 1] s, (D.strand r s').1 = 1 / 2 ∧
        (D.strand r s').2.1 = (D.strand r s).2.1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hg.snd.snd.continuousAt.preimage_mem_nhds (hI.mem_nhds hzI)), mem_nhdsWithin_of_mem_nhds
          (hg.snd.fst.continuousAt.preimage_mem_nhds ((hF.sdiff
            (t := {(D.strand r s).2.1})).isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl))]
        with s' hs' h1 h2
      obtain ⟨h3, h4⟩ := hmem s' hs' h1
      exact ⟨h3, by_contra fun h5 => h2 ⟨h4, h5⟩⟩
    have hd := ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
    have hu := uniqueDiffOn_Icc_zero_one s hs
    have hd₁ : HasDerivAt (fun s' => (D.strand r s').1) (deriv (D.strand r) s).1 s := hd.fst
    have hd₂ : HasDerivAt (fun s' => (D.strand r s').2.1) (deriv (D.strand r) s).2.1 s := hd.snd.fst
    have h1 : (deriv (D.strand r) s).1 = 0 := hu.eq_deriv _ hd₁.hasDerivWithinAt
      ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (1 / 2 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun _ h' => h'.1) (hmem s hs hzI).1)
    have h2 : (deriv (D.strand r) s).2.1 = 0 := hu.eq_deriv _ hd₂.hasDerivWithinAt
      ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (D.strand r s).2.1).congr_of_eventuallyEq
        (hev.mono fun _ h' => h'.2) rfl)
    simp [h1, h2]
  refine ⟨key.1, key.2, fun h0 => (D.ne_of_mem_figure hz).1 ?_⟩
  exact Prod.ext key.1 (Prod.ext key.2 h0)

/-- **Cutting at a height with vertical ribbons.** -/
theorem exists_isCut (D : Diagram A B) {X : C} (hX : ∀ z ∈ D.figure.1, z.2.2.2 = X) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {F : Set ℝ} (hF : F.Finite)
    (h : ∀ᶠ u in 𝓝 t, ∀ z ∈ D.figure.1, z.1.2.2 = u → z.1.1 = 1 / 2 ∧ z.1.2.1 ∈ F ∧
      ∃ b > (0 : ℝ), ∃ k : ℝ, z.2.2.1 = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + k • z.2.1)
    (hw : ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2.2 ≠ t) :
    ∃ Z : Boundary C, Z.IsCentred ∧ (∀ a ∈ Z.pts, a.2.2.1 = X) ∧
      (∀ y, (∃ a ∈ Z.pts, a.1.2 = y) ↔ (1 / 2, y, t) ∈ D.support) ∧
      D.toSurface.IsCut t ∧ Z.toSurface.IsSection D.toSurface.figure t := by
  classical
  obtain ⟨η₀, hη₀, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hvert := fun z hz (hzt : z.1.2.2 ∈ Metric.ball t η₀) => vertical_of_finite D hF
    Metric.isOpen_ball (fun z hz hzt => ⟨(h _ hzt z hz rfl).1, (h _ hzt z hz rfl).2.1⟩)
      (z := z) hz hzt
  let Y : Set ℝ := {y | (1 / 2, y, t) ∈ D.support}
  have hYF : Y ⊆ F := fun y hy => by
    obtain ⟨z, hz, e⟩ | ⟨w, hw', q, e⟩ := D.mem_support_iff_figure.1 hy
    · have h1 := (h t (Metric.mem_ball_self hη₀) z hz (by rw [e])).2.1
      rwa [e] at h1
    · exact absurd (by rw [e]) (hw w hw' q)
  -- over a point of the cut a ribbon goes on, and over the other points there is nothing
  have hon : ∀ᶠ u in 𝓝 t, ∀ y ∈ Y, ∃ z ∈ D.figure.1, z.1 = (1 / 2, y, u) := by
    refine (Filter.eventually_all_finite (hF.subset hYF)).2 fun y hy => ?_
    obtain ⟨z, hz, e⟩ | ⟨w, hw', q, e⟩ := D.mem_support_iff_figure.1 hy
    · have hzt : z.1.2.2 = t := by rw [e]
      have hne := (hvert z hz (hzt ▸ Metric.mem_ball_self hη₀)).2.2
      obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
      have hg := (D.strand_contDiff r).continuous
      have e : D.strand r s = (1 / 2, y, t) := e
      have hd : HasStrictDerivAt (fun s' => (D.strand r s').2.2) (deriv (D.strand r) s).2.2 s :=
        ((D.strand_contDiff r).contDiffAt.hasStrictDerivAt (by simp)).snd.snd
      have hd0 : (deriv (D.strand r) s).2.2 ≠ 0 := fun h0 => hne (by
        show a * outward (D.graph.dir r) * (deriv (D.strand r) s).2.2 = 0
        rw [h0, mul_zero])
      have hP : ∀ᶠ s' in 𝓝 s, ∃ z ∈ D.figure.1, z.1 = (1 / 2, y, (D.strand r s').2.2) := by
        filter_upwards [eventually_exists_strand_eq D hs (by rwa [e]) (by rwa [e]),
          hg.snd.snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (show (D.strand r s).2.2 ∈ Metric.ball t η₀ by rw [e]; exact Metric.mem_ball_self hη₀)),
          hg.snd.fst.continuousAt.preimage_mem_nhds ((hF.sdiff
            (t := {y})).isClosed.isOpen_compl.mem_nhds fun h' => h'.2 (by rw [e]; rfl))]
          with s' h1 h2 h3
        obtain ⟨s'', hs'', e'⟩ := h1
        have hz' : (D.strand r s'', _) ∈ D.figure.1 :=
          ⟨r, s'', hs'', 1, one_pos, 1, one_pos, 0, rfl⟩
        have h4 := h _ h2 _ hz' (by rw [e'])
        rw [e'] at h4
        refine ⟨_, hz', e'.trans (Prod.ext h4.1 (Prod.ext ?_ rfl))⟩
        exact by_contra fun h5 => h3 ⟨h4.2.1, h5⟩
      have h1 := Filter.image_mem_map (m := fun s' => (D.strand r s').2.2) hP
      rw [hd.map_nhds_eq hd0, e] at h1
      filter_upwards [h1]
      rintro _ ⟨s', h2, rfl⟩
      exact h2
    · exact absurd (by rw [e]) (hw w hw' q)
  have hoff : ∀ᶠ u in 𝓝 t, ∀ y ∈ F \ Y, (1 / 2, y, u) ∉ D.support := by
    refine (Filter.eventually_all_finite hF.sdiff).2 fun y hy => ?_
    have hc : Continuous fun u : ℝ => ((1 / 2 : ℝ), y, u) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds
      (D.isCompact_support.isClosed.isOpen_compl.mem_nhds hy.2)
  have hcoupon : ∀ᶠ u in 𝓝 t, ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2.2 ≠ u := by
    have hK : IsCompact (⋃ c, (fun q => (D.plaque c q).2.2) '' unitSquare) :=
      isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous.snd.snd
    have h1 : t ∉ ⋃ c, (fun q => (D.plaque c q).2.2) '' unitSquare := fun h' => by
      obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 h'
      exact hw _ ⟨c, rfl⟩ ⟨q, hq⟩ e
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h1] with u hu
    rintro _ ⟨c, rfl⟩ q e
    exact hu (mem_iUnion.2 ⟨c, q, q.2, e⟩)
  have hball : ∀ᶠ u in 𝓝 t, u ∈ Metric.ball t η₀ := Metric.ball_mem_nhds t hη₀
  have hunit : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
  obtain ⟨η₁, hη₁, hall⟩ := Metric.eventually_nhds_iff_ball.1
    (hon.and (hoff.and (hcoupon.and (hball.and hunit))))
  obtain ⟨η, hη, hηη⟩ : ∃ η > 0, η < η₁ := ⟨η₁ / 2, half_pos hη₁, half_lt_self hη₁⟩
  have hall := fun u (hu : |u - t| ≤ η) => hall u (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hu.trans_lt hηη)
  have h0 : |t - t| ≤ η := by simpa using hη.le
  let σ (y : ℝ) : Bool := decide (∃ z ∈ D.figure.1, z.1 = (1 / 2, y, t) ∧ 0 < z.2.1.2.2)
  have hsign : ∀ y ∈ Y, ∀ z ∈ D.figure.1, |z.1.2.2 - t| ≤ η → z.1 = (1 / 2, y, z.1.2.2) →
      0 < z.2.1.2.2 * outward (σ y) := by
    intro y hy z hz hzt e
    have hI : _root_.IsPreconnected (Icc (t - η) (t + η)) := isPreconnected_Icc
    have hIη : ∀ u ∈ Icc (t - η) (t + η), |u - t| ≤ η := fun u hu =>
      abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have key := fun {t₀ t₁ : ℝ} => pos_of_pos_of_isPreconnected D
      (γ := fun u => ((1 / 2 : ℝ), y, u)) (by fun_prop) hI (fun u hu => (hall u (hIη u hu)).1 y hy)
      (fun u hu z hz e => (hvert z hz (by
        rw [show z.1.2.2 = u by rw [e]]
        exact (hall u (hIη u hu)).2.2.2.1)).2.2) (t₀ := t₀) (t₁ := t₁)
    have hzI : z.1.2.2 ∈ Icc (t - η) (t + η) := by
      obtain ⟨h1, h2⟩ := abs_le.1 hzt
      constructor <;> linarith
    have htI : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
    have hz0 : z.2.1.2.2 ≠ 0 := (hvert z hz (hall _ hzt).2.2.2.1).2.2
    by_cases hσ : ∃ z ∈ D.figure.1, z.1 = (1 / 2, y, t) ∧ 0 < z.2.1.2.2
    · obtain ⟨z', hz', e', h'⟩ := hσ
      have hσ' : σ y = true := decide_eq_true ⟨z', hz', e', h'⟩
      rw [hσ']
      simpa [outward] using key htI hzI hz' hz e' e h'
    · have hσ' : σ y = false := decide_eq_false hσ
      have h1 : ¬ 0 < z.2.1.2.2 := fun h1 => by
        obtain ⟨z', hz', e'⟩ := (hall t h0).1 y hy
        exact hσ ⟨z', hz', e', key hzI htI hz hz' e e' h1⟩
      have h2 := lt_of_le_of_ne (not_lt.1 h1) hz0
      rw [hσ']
      simpa [outward] using h2
  let Z : Boundary C :=
    { pts := (fun y => ((1 / 2, y), (1, 0), X, σ y)) '' Y
      finite := (hF.subset hYF).image _
      mem_openSquare := by
        rintro _ ⟨y, hy, rfl⟩
        exact (D.mem_openSquare_and_mem_Icc_of_mem_support hy).1
      framing_ne_zero := by
        rintro _ ⟨y, hy, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
        obtain rfl : y = y' := congrArg Prod.snd e
        rfl }
  have hsub : ∀ z ∈ D.figure.1, |z.1.2.2 - t| ≤ η → z ∈ Z.column := fun z hz hzt => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hall _ hzt
    obtain ⟨hx, hyF, b, hb, k, hν⟩ := h _ h4 z hz rfl
    obtain ⟨hv₁, hv₂, -⟩ := hvert z hz h4
    have e : z.1 = (1 / 2, z.1.2.1, z.1.2.2) := Prod.ext hx rfl
    have hy : z.1.2.1 ∈ Y := by_contra fun hy =>
      h2 _ ⟨hyF, hy⟩ (e ▸ D.fst_mem_support_of_mem_figure hz)
    have hs := hsign _ hy z hz hzt e
    refine ⟨_, mem_image_of_mem _ hy, z.2.1.2.2 * outward (σ z.1.2.1), hs, b, hb, hx, rfl, hv₁, hv₂,
      ?_, ?_, ?_, hX z hz⟩
    · rw [mul_assoc, outward_mul_self, mul_one]
    · rw [hν]
      simp [hv₁]
    · rw [hν]
      simp [hv₂]
  have hsup : ∀ z ∈ Z.column, |z.1.2.2 - t| ≤ η → z ∈ D.figure.1 := fun z hz hzt => by
    obtain ⟨_, ⟨y, hy, rfl⟩, x, hx, b, hb, e1, e2, v1, v2, v3, n1, n2, hc⟩ := hz
    obtain ⟨z', hz', e'⟩ := (hall _ hzt).1 y hy
    obtain ⟨_, ⟨y', hy', rfl⟩, x', hx', b', hb', e1', e2', v1', v2', v3', n1', n2', hc'⟩ :=
      hsub z' hz' (by rwa [e'])
    obtain rfl : y' = y := by
      rw [e'] at e2'
      exact e2'.symm
    have hσ := outward_ne_zero (σ y')
    have h2 := D.mem_figure_rescale hz' (div_pos hx hx') (div_pos hb hb')
      ((z.2.2.1.2.2 - b / b' * z'.2.2.1.2.2) / (x' * outward (σ y')))
    convert h2 using 1
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · rw [e']
      exact Prod.ext e1 (Prod.ext e2 rfl)
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [v1, v1']
      · simp [v2, v2']
      · simp only [Prod.smul_snd, smul_eq_mul, v3, v3']
        field_simp
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, n1, n1', v1', mul_zero, add_zero]
        field_simp
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, n2, n2',
          v2', mul_zero, add_zero]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, v3']
        field_simp
        ring
    · rw [hc, hc']
  obtain ⟨hcut, hsec⟩ := D.isCut_of_column Z hη
    (by linarith [(hall (t - η) (by simp [abs_of_pos hη])).2.2.2.2.1])
    (by linarith [(hall (t + η) (by simp [abs_of_pos hη])).2.2.2.2.2]) (fun z hzt =>
      ⟨fun hz => hsub z hz hzt, fun hz => hsup z hz hzt⟩) fun w hw' q => by
        by_contra hle
        exact (hall _ (not_lt.1 hle)).2.2.1 w hw' q rfl
  refine ⟨Z, ?_, ?_, fun y => ?_, hcut, hsec⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨y, -, rfl⟩
    rfl
  · constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact hy
    · exact fun hy => ⟨_, mem_image_of_mem _ hy, rfl⟩

end FurtherNotions.KirbyStack

end
