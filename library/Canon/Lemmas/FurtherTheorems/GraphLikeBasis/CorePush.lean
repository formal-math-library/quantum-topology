/-
Pushing the centre line of a band off the frontier of a surface made of discs.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.PeriodicExtend
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.DiscSide
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a centre line into the surface

A surface in the plane is the union of closed discs, its cells.  The centre line of a band runs in
the surface and may touch its frontier.  Next to such a point one of the two sides of the centre
line lies in the cell, so the line can be pushed to this side, in the band, without leaving its
cell.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_periodic_forall_mem_convex`: periodic smooth sections of a
  family of convex sets.
* `FurtherTheorems.GraphLikeBasis.IsCellCore.exists_push`,
  `FurtherTheorems.GraphLikeBasis.IsCellCore.exists_periodic_push`: the push.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A family of convex sets with a smooth section near every point has one. -/
theorem exists_forall_mem_convex {t : ℝ → Set ℝ} (ht : ∀ s, Convex ℝ (t s))
    (h : ∀ s, ∃ c, ∀ᶠ s' in 𝓝 s, c ∈ t s') : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ s, g s ∈ t s := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := ⊤) ht h
  exact ⟨g, g.contMDiff.contDiff, hg⟩

/-- **Periodic sections.** A periodic family of convex sets with a smooth section near every point
has a periodic one. -/
theorem exists_periodic_forall_mem_convex {t : ℝ → Set ℝ} (ht : ∀ s, Convex ℝ (t s))
    (hper : ∀ s, t (s + 1) = t s) (h : ∀ s, ∃ c, ∀ᶠ s' in 𝓝 s, c ∈ t s') :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, g (s + 1) = g s) ∧ ∀ s, g s ∈ t s := by
  obtain ⟨g, hg, hgt⟩ := exists_forall_mem_convex ht h
  have hz : ∀ s (z : ℤ), t (s - z) = t s := fun s z => by
    simpa using (show Function.Periodic t 1 from hper).sub_int_mul_eq (x := s) z
  let θ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1 / 2)
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let f : ℝ → ℝ := fun s => (1 - θ s) * g s + θ s * g (s - 1)
  have hf : ContDiff ℝ ∞ f := ((contDiff_const.sub hθ).mul hg).add
    (hθ.mul (hg.comp (contDiff_id.sub contDiff_const)))
  have hf0 : ∀ s ≤ 1 / 4, f s = g s := fun s hs => by
    simp only [f, θ, Real.smoothTransition.zero_of_nonpos (show 2 * s - 1 / 2 ≤ 0 by linarith)]
    ring
  have hf1 : ∀ s, 3 / 4 ≤ s → f s = g (s - 1) := fun s hs => by
    simp only [f, θ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 1 / 2 by linarith)]
    ring
  refine ⟨fun s => f (Int.fract s), contDiff_iff_contDiffAt.2 fun s => ?_, fun s => by simp,
    fun s => ?_⟩
  · rcases FurtherTheory.ColouredRelUnique.eventually_fract s (η := 1 / 4) (by norm_num)
      (by norm_num) with h | ⟨z, -, h⟩
    · refine ((hf.comp (contDiff_id.sub (contDiff_const (c := (⌊s⌋ : ℝ))))).contDiffAt
        (x := s)).congr_of_eventuallyEq ?_
      filter_upwards [h] with r hr
      simp [hr.2]
    · refine ((hg.comp (contDiff_id.sub (contDiff_const (c := (z : ℝ))))).contDiffAt
        (x := s)).congr_of_eventuallyEq ?_
      filter_upwards [h] with r hr
      rcases hr.2 with ⟨he, hlt⟩ | ⟨he, hlt⟩ <;> rw [he]
      · exact hf0 _ hlt.le
      · rw [hf1 _ (by linarith), add_sub_cancel_right]
        rfl
  · have h1 : g (Int.fract s) ∈ t s := by
      rw [← hz s ⌊s⌋]
      exact hgt _
    have h2 : g (Int.fract s - 1) ∈ t s := by
      have h3 := hgt (s - ((⌊s⌋ + 1 : ℤ) : ℝ))
      rw [hz] at h3
      rwa [show Int.fract s - 1 = s - ((⌊s⌋ + 1 : ℤ) : ℝ) by
        rw [← Int.self_sub_floor]; push_cast; ring]
    exact ht s h1 h2 (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (by ring)

variable {F ι : Type*} [TopologicalSpace F] {cell : ι → Set F} {P : Set F} {f : ℝ × ℝ → F}
  {R : Set ℝ}

/-- The point `(s, t)` of the band lies inside the surface `P`, in the cells of the point `(s, 0)`
of the centre line. -/
def IsInside (cell : ι → Set F) (P : Set F) (f : ℝ × ℝ → F) (q : ℝ × ℝ) : Prop :=
  f q ∈ interior P ∧ ∀ c, f q ∈ cell c ↔ f (q.1, 0) ∈ cell c

/-- The places to which the point `s` of the centre line can be pushed: it rests in `R`, and
elsewhere the neighbouring points can be pushed alike. -/
def pushSet (cell : ι → Set F) (P : Set F) (f : ℝ × ℝ → F) (R : Set ℝ) (ε s : ℝ) : Set ℝ :=
  {c | |c| < ε ∧ (s ∈ R → c = 0) ∧
    (s ∉ R → ∀ᶠ s' in 𝓝 s, ∀ r ∈ Ioc (0 : ℝ) 1, IsInside cell P f (s', r * c))}

/-- The places to which a point can be pushed form a convex set. -/
theorem convex_pushSet (hR : IsClosed R)
    (hf : ∀ s ∉ R, ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) F, (s, 0) ∈ Φ.source ∧ EqOn f Φ Φ.source)
    (hm : ∀ s ∉ R, f (s, 0) ∈ P) (ε s : ℝ) : Convex ℝ (pushSet cell P f R ε s) := by
  refine convex_iff_ordConnected.2 ⟨fun c₁ h₁ c₂ h₂ c hc => ⟨?_, fun hs => ?_, fun hs => ?_⟩⟩
  · exact abs_lt.2 ⟨(abs_lt.1 h₁.1).1.trans_le hc.1, hc.2.trans_lt (abs_lt.1 h₂.1).2⟩
  · exact le_antisymm (hc.2.trans_eq (h₂.2.1 hs)) ((h₁.2.1 hs).symm.trans_le hc.1)
  have e₁ := h₁.2.2 hs
  have e₂ := h₂.2.2 hs
  rcases lt_trichotomy c 0 with h0 | rfl | h0
  · have h1 : c₁ < 0 := hc.1.trans_lt h0
    filter_upwards [e₁] with s' h r hr
    rw [show r * c = r * (c / c₁) * c₁ by rw [mul_assoc, div_mul_cancel₀ _ h1.ne]]
    exact h _ ⟨mul_pos hr.1 (div_pos_of_neg_of_neg h0 h1),
      mul_le_one₀ hr.2 (div_nonneg_of_nonpos h0.le h1.le) ((div_le_one_of_neg h1).2 hc.1)⟩
  · rcases hc.1.eq_or_lt with rfl | h1
    · exact e₁
    rcases hc.2.eq_or_lt with rfl | h2
    · exact e₂
    obtain ⟨Φ, hΦ, hfΦ⟩ := hf s hs
    have hopen : ∀ᶠ s' in 𝓝 s, s' ∉ R ∧ ((s', 0) : ℝ × ℝ) ∈ Φ.source :=
      (hR.isOpen_compl.eventually_mem hs).and
        ((Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually_mem (Φ.open_source.mem_nhds hΦ))
    have key : ∀ᶠ s' in 𝓝 s, f (s', 0) ∈ interior P := by
      filter_upwards [(e₁.and (e₂.and hopen)).eventually_nhds] with s' h
      obtain ⟨V, hVs, hV, hsV⟩ := _root_.mem_nhds_iff.1 h
      have hsΦ : ((s', 0) : ℝ × ℝ) ∈ Φ.source := (hVs hsV).2.2.2
      have hO : IsOpen (Φ.source ∩ V ×ˢ Ioo c₁ c₂) :=
        Φ.open_source.inter (hV.prod isOpen_Ioo)
      refine mem_interior.2 ⟨Φ '' (Φ.source ∩ V ×ˢ Ioo c₁ c₂), ?_,
        Φ.isOpen_image_of_subset_source hO inter_subset_left,
        ⟨(s', 0), ⟨hsΦ, hsV, h1, h2⟩, (hfΦ hsΦ).symm⟩⟩
      rintro _ ⟨⟨x, y⟩, ⟨hq, hx, hy⟩, rfl⟩
      rw [← hfΦ hq]
      obtain ⟨k₁, k₂, k₃, -⟩ := hVs hx
      rcases lt_trichotomy y 0 with h0 | rfl | h0
      · refine interior_subset ?_
        have h3 := (k₁ (y / c₁) ⟨div_pos_of_neg_of_neg h0 h1, (div_le_one_of_neg h1).2 hy.1.le⟩).1
        rwa [div_mul_cancel₀ _ h1.ne] at h3
      · exact hm x k₃
      · refine interior_subset ?_
        have h3 := (k₂ (y / c₂) ⟨div_pos h0 h2, (div_le_one h2).2 hy.2.le⟩).1
        rwa [div_mul_cancel₀ _ h2.ne'] at h3
    filter_upwards [key] with s' h r _
    rw [mul_zero]
    exact ⟨h, fun c => Iff.rfl⟩
  · have h2 : 0 < c₂ := h0.trans_le hc.2
    filter_upwards [e₂] with s' h r hr
    rw [show r * c = r * (c / c₂) * c₂ by rw [mul_assoc, div_mul_cancel₀ _ h2.ne']]
    exact h _ ⟨mul_pos hr.1 (div_pos h0 h2),
      mul_le_one₀ hr.2 (div_pos h0 h2).le ((div_le_one h2).2 hc.2)⟩

/-- Near every point of the centre line there is a common place for a push. -/
theorem exists_eventually_mem_pushSet [Finite ι] {U : Set ℂ} (e : F ≃ₜ U)
    (hR : IsClosed R) (hcl : ∀ c, IsClosed (cell c)) {S : Set ι} (hSP : ∀ c ∈ S, cell c ⊆ P)
    (hdisc : ∀ c ∈ S, Nonempty (cell c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hf : ∀ s ∉ R, ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) F, (s, 0) ∈ Φ.source ∧ EqOn f Φ Φ.source)
    (hm : ∀ s ∉ R, ∃ c ∈ S, ∀ c', f (s, 0) ∈ cell c' ↔ c' = c)
    (hr : ∀ s ∈ R, ∀ᶠ s' in 𝓝 s, s' ∉ R → f (s', 0) ∈ interior P) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∃ c, ∀ᶠ s' in 𝓝 s, c ∈ pushSet cell P f R ε s' := by
  by_cases hs : s ∈ R
  · refine ⟨0, ?_⟩
    filter_upwards [(hr s hs).eventually_nhds] with s' h
    refine ⟨by simpa using hε, fun _ => rfl, fun hs' => ?_⟩
    filter_upwards [h, hR.isOpen_compl.eventually_mem hs'] with s'' h1 h2 r _
    rw [mul_zero]
    exact ⟨h1 h2, fun c => Iff.rfl⟩
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf s hs
  obtain ⟨c₀, hc₀, hc⟩ := hm s hs
  have hfc : ContinuousOn f Φ.source := Φ.continuousOn.congr hfΦ
  have hother : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), ∀ c, c ≠ c₀ → f q ∉ cell c := by
    refine eventually_all.2 fun c => ?_
    by_cases h : c = c₀
    · exact Eventually.of_forall fun q h' => absurd h h'
    · filter_upwards [(hfc.continuousAt (Φ.open_source.mem_nhds hΦ)).eventually_mem
        ((hcl c).isOpen_compl.mem_nhds fun h' => h ((hc c).1 h'))] with q hq _ using hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hother.and
    (Φ.open_source.eventually_mem hΦ)).and
      (continuousAt_fst.eventually (hR.isOpen_compl.eventually_mem hs)))
  have hcore : ∀ s', |s' - s| < δ → f (s', 0) ∈ cell c₀ := fun s' h => by
    obtain ⟨⟨h1, -⟩, h2⟩ := hball (s', 0) (by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt h hδ)
    obtain ⟨c, -, h3⟩ := hm s' h2
    by_cases h4 : c = c₀
    · exact (h3 c₀).2 h4.symm
    · exact absurd ((h3 c).2 rfl) (h1 c h4)
  obtain ⟨η, hη, σ, hσ, hside⟩ := exists_side_mem e (hdisc c₀ hc₀) hδ
    (hfc.mono fun q hq => (hball q hq).1.2)
    (fun q hq q' hq' h => Φ.injOn (hball q hq).1.2 (hball q' hq').1.2 (by
      rwa [← hfΦ (hball q hq).1.2, ← hfΦ (hball q' hq').1.2])) hcore
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set a := min (min ε δ) η / 2 with ha
  have ha0 : 0 < a := half_pos (lt_min (lt_min hε hδ) hη)
  have ha1 : a < ε := (half_lt_self (by linarith)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : a < δ := (half_lt_self (by linarith)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a < η := (half_lt_self (by linarith)).trans_le (min_le_right _ _)
  have hin : ∀ s' y, |s' - s| < min δ η → 0 < y → y ≤ a → IsInside cell P f (s', σ * y) := by
    intro s' y hs' hy hya
    have hmem : ∀ s' y, |s' - s| < min δ η → 0 < y → y < min δ η →
        ((s', σ * y) : ℝ × ℝ) ∈ ball ((s, 0) : ℝ × ℝ) δ := fun s' y hs' hy hyδ => by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_mul, hσa, one_mul,
        abs_of_pos hy]
      exact max_lt (hs'.trans_le (min_le_left _ _)) (hyδ.trans_le (min_le_left _ _))
    have hya' : y < min δ η := hya.trans_lt (lt_min ha2 ha3)
    refine ⟨?_, fun c => ?_⟩
    · let O : Set (ℝ × ℝ) := Φ.source ∩ {q | |q.1 - s| < min δ η ∧ 0 < σ * q.2 ∧ σ * q.2 < min δ η}
      have h1 : Continuous fun q : ℝ × ℝ => |q.1 - s| := by fun_prop
      have h2 : Continuous fun q : ℝ × ℝ => σ * q.2 := by fun_prop
      have hO : IsOpen O := Φ.open_source.inter ((isOpen_lt h1 continuous_const).and
        ((isOpen_lt continuous_const h2).and (isOpen_lt h2 continuous_const)))
      have hq := (hball _ (hmem s' y hs' hy hya')).1.2
      refine mem_interior.2 ⟨Φ '' O, ?_, Φ.isOpen_image_of_subset_source hO inter_subset_left,
        ⟨(s', σ * y), ⟨hq, hs', ?_⟩, (hfΦ hq).symm⟩⟩
      · rintro _ ⟨⟨x, z⟩, ⟨hq, h1, h2, h3⟩, rfl⟩
        rw [← hfΦ hq]
        refine hSP c₀ hc₀ ?_
        have h4 := hside x (σ * z) (h1.trans_le (min_le_right _ _)) h2.le
          (h3.trans_le (min_le_right _ _))
        rwa [← mul_assoc, hσσ, one_mul] at h4
      · show 0 < σ * (σ * y) ∧ σ * (σ * y) < min δ η
        rw [← mul_assoc, hσσ, one_mul]
        exact ⟨hy, hya'⟩
    · by_cases h : c = c₀
      · subst h
        exact iff_of_true (hside s' y (hs'.trans_le (min_le_right _ _)) hy.le
          (hya'.trans_le (min_le_right _ _))) (hcore s' (hs'.trans_le (min_le_left _ _)))
      · exact iff_of_false ((hball _ (hmem s' y hs' hy hya')).1.1 c h)
          ((hball (s', 0) (by
            rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
            exact max_lt (hs'.trans_le (min_le_left _ _)) hδ)).1.1 c h)
  refine ⟨σ * a, ?_⟩
  have hnear : ∀ᶠ s' in 𝓝 s, |s' - s| < min δ η :=
    Metric.eventually_nhds_iff.2 ⟨min δ η, lt_min hδ hη, fun s' h => by rwa [Real.dist_eq] at h⟩
  filter_upwards [hnear.eventually_nhds, hR.isOpen_compl.eventually_mem hs] with s' h h'
  refine ⟨by rwa [abs_mul, hσa, one_mul, abs_of_pos ha0], fun hs' => absurd hs' h', fun _ => ?_⟩
  filter_upwards [h] with s'' h'' r hr
  rw [mul_left_comm]
  exact hin s'' _ h'' (mul_pos hr.1 ha0) (mul_le_of_le_one_left ha0.le hr.2)

/-- What a section of the places for a push does. -/
theorem isInside_of_mem_pushSet {ε s c : ℝ} (h : c ∈ pushSet cell P f R ε s) (hs : s ∉ R) :
    IsInside cell P f (s, c) := by
  simpa using (h.2.2 hs).self_of_nhds 1 ⟨one_pos, le_rfl⟩

/-- The centre line of the band `f` runs in the surface `P` with the closed discs `cell c`,
`c ∈ S`: outside the set `R` of times the band is embedded and the line is in one cell at a time,
and next to `R` it lies inside. -/
structure IsCellCore (cell : ι → Set F) (S : Set ι) (P : Set F) (f : ℝ × ℝ → F) (R : Set ℝ) :
    Prop where
  /-- The set of times is closed. -/
  isClosed : IsClosed R
  /-- The band is embedded near the other times. -/
  embedded : ∀ s ∉ R, ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) F, (s, 0) ∈ Φ.source ∧ EqOn f Φ Φ.source
  /-- At the other times the line is in one cell. -/
  one_cell : ∀ s ∉ R, ∃ c ∈ S, ∀ c', f (s, 0) ∈ cell c' ↔ c' = c
  /-- Next to the set the line lies inside. -/
  inside : ∀ s ∈ R, ∀ᶠ s' in 𝓝 s, s' ∉ R → f (s', 0) ∈ interior P

variable [Finite ι] {U : Set ℂ} {S : Set ι}

/-- **A centre line can be pushed into the surface**, in its band and without leaving its cells. -/
theorem IsCellCore.exists_push (h : IsCellCore cell S P f R) (e : F ≃ₜ U)
    (hcl : ∀ c, IsClosed (cell c)) (hSP : ∀ c ∈ S, cell c ⊆ P)
    (hdisc : ∀ c ∈ S, Nonempty (cell c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, |g s| < ε) ∧ (∀ s ∈ R, g s = 0) ∧
      ∀ s ∉ R, IsInside cell P f (s, g s) := by
  obtain ⟨g, hg, hgt⟩ := exists_forall_mem_convex
    (convex_pushSet h.isClosed h.embedded (fun s hs => by
      obtain ⟨c, hc, h'⟩ := h.one_cell s hs
      exact hSP c hc ((h' c).2 rfl)) ε)
    (exists_eventually_mem_pushSet e h.isClosed hcl hSP hdisc h.embedded h.one_cell h.inside hε)
  exact ⟨g, hg, fun s => (hgt s).1, fun s => (hgt s).2.1, fun s => isInside_of_mem_pushSet (hgt s)⟩

/-- **A closed centre line can be pushed into the surface.** -/
theorem IsCellCore.exists_periodic_push (h : IsCellCore cell S P f R) (e : F ≃ₜ U)
    (hcl : ∀ c, IsClosed (cell c)) (hSP : ∀ c ∈ S, cell c ⊆ P)
    (hdisc : ∀ c ∈ S, Nonempty (cell c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ s t, f (s + 1, t) = f (s, t)) (hR : ∀ s, s + 1 ∈ R ↔ s ∈ R) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, g (s + 1) = g s) ∧ (∀ s, |g s| < ε) ∧
      (∀ s ∈ R, g s = 0) ∧ ∀ s ∉ R, IsInside cell P f (s, g s) := by
  have hin : ∀ s t, IsInside cell P f (s + 1, t) ↔ IsInside cell P f (s, t) := fun s t => by
    simp only [IsInside, hf]
  obtain ⟨g, hg, hgp, hgt⟩ := exists_periodic_forall_mem_convex
    (convex_pushSet h.isClosed h.embedded (fun s hs => by
      obtain ⟨c, hc, h'⟩ := h.one_cell s hs
      exact hSP c hc ((h' c).2 rfl)) ε)
    (fun s => by
      ext c
      simp only [pushSet, hR, mem_ofPred_eq]
      refine and_congr_right fun _ => and_congr_right fun _ => imp_congr_right fun _ => ?_
      rw [← map_add_right_nhds, eventually_map]
      simp only [hin])
    (exists_eventually_mem_pushSet e h.isClosed hcl hSP hdisc h.embedded h.one_cell h.inside hε)
  exact ⟨g, hg, hgp, fun s => (hgt s).1, fun s => (hgt s).2.1,
    fun s => isInside_of_mem_pushSet (hgt s)⟩

end FurtherTheorems.GraphLikeBasis
