/-
The complement of the sheet and the two discs of the plumbing model.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.FirstMeridian
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.SheetComplement

/-!
# The complement of the sheet and the two discs

The complement of the sheet and of the two discs at the positive times is path connected and has
cyclic fundamental groups, and in it all closed curves at the times after `1` are contractible.

## Main results

* `isPathConnected_compl_discs`
* `isCyclic_fundamentalGroup_compl_discs`
* `nullhomotopic_of_one_lt_time`
-/

open Set VanKampen Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The place seen from the first rectangle varies openly. -/
private theorem isOpenMap_firstCoord : IsOpenMap firstCoord := by
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun p := (firstCoord p, p.2)
      invFun q := (turn q.2 * q.1, q.2)
      left_inv p := Prod.ext (turn_mul_firstCoord p) rfl
      right_inv q := Prod.ext (firstCoord_turn_mul q.2 q.1) rfl }
  exact isOpenMap_fst.comp e.isOpenMap

/-- Almost all places have nothing above them. -/
private theorem dense_generic : Dense {q : ℂ × ℝ | q.1.re ≠ 0 ∧ |q.1.im| ≠ 4 ∧
    (firstCoord q).im ≠ 0 ∧ |(firstCoord q).re| ≠ 2 ∧ q.2 ≠ 0 ∧ q.2 ≠ 2 ∧ q.2 ≠ 3} := by
  have h : ∀ (f : ℂ × ℝ → ℝ), IsOpenMap f → Continuous f → ∀ F : Set ℝ, F.Finite →
      Dense (f ⁻¹' Fᶜ) ∧ IsOpen (f ⁻¹' Fᶜ) := fun f hf hfc F hF =>
    ⟨(hF.countable.dense_compl ℝ).preimage hf, hF.isClosed.isOpen_compl.preimage hfc⟩
  have h1 := h _ (Complex.isOpenMap_re.comp isOpenMap_fst) (by fun_prop) {0} (toFinite _)
  have h2 := h _ (Complex.isOpenMap_im.comp isOpenMap_fst) (by fun_prop) {4, -4} (toFinite _)
  have h3 := h _ (Complex.isOpenMap_im.comp isOpenMap_firstCoord) (by fun_prop) {0} (toFinite _)
  have h4 := h _ (Complex.isOpenMap_re.comp isOpenMap_firstCoord) (by fun_prop) {2, -2} (toFinite _)
  have h5 := h _ isOpenMap_snd continuous_snd {0, 2, 3} (toFinite _)
  refine (h1.1.inter_of_isOpen_left (h2.1.inter_of_isOpen_left (h3.1.inter_of_isOpen_left
    (h4.1.inter_of_isOpen_left h5.1 h4.2) h3.2) h2.2) h1.2).mono ?_
  rintro q ⟨hq1, hq2, hq3, hq4, hq5⟩
  simp only [mem_preimage, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hq5
  refine ⟨hq1, fun h => hq2 ((abs_eq (by norm_num)).1 h), hq3, fun h =>
    hq4 ((abs_eq (by norm_num)).1 h), hq5⟩

/-- **The complement is path connected.** -/
theorem isPathConnected_compl_discs :
    IsPathConnected ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) := by
  set S := {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc) with hS
  have hSo : IsOpen S := (isOpen_lt continuous_const (by fun_prop)).sdiff
    ((isClosed_sheet.union isClosed_firstDisc).union isClosed_secondDisc)
  have hlate : {p : ℂ × ℝ × ℝ | 2 < p.2.2} ⊆ S := fun p hp => by
    have hp' : 2 < p.2.2 := hp
    refine ⟨(by linarith : 0 < p.2.2), ?_⟩
    rintro ((h | h) | h)
    · linarith [time_le_one_of_mem_sheet h]
    · have h1 : firstDepth (p.1, p.2.1) ≤ 3 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [h.2.2]
    · have h1 : secondDepth (p.1, p.2.1) ≤ p.2.1 * (2 - p.2.1) := min_le_left _ _
      nlinarith [h.2.2, sq_nonneg (p.2.1 - 1)]
  refine ⟨(0, 0, 3), hlate (by norm_num : (2 : ℝ) < 3), fun {x} hx => JoinedIn.symm ?_⟩
  -- a small move to a place with nothing above it
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hSo x hx
  obtain ⟨q, hq, h1, h2, h3, h4, h5, h6, h7⟩ := dense_generic.inter_open_nonempty
    (Metric.ball (x.1, x.2.1) r) Metric.isOpen_ball ⟨_, Metric.mem_ball_self hr⟩
  have hy : (q.1, q.2, x.2.2) ∈ Metric.ball x r := by
    obtain ⟨h8, h9⟩ := max_lt_iff.1 (Metric.mem_ball.1 hq)
    exact Metric.mem_ball.2 (max_lt h8 (max_lt h9 (by rwa [dist_self])))
  refine (JoinedIn.of_segment_subset (((convex_ball x r).segment_subset (Metric.mem_ball_self hr)
    hy).trans hball)).trans (.trans (y := (q.1, q.2, x.2.2 + 2)) ?_ ?_)
  · refine JoinedIn.ofLine (f := fun u => (q.1, q.2, x.2.2 + u * 2)) (by fun_prop) (by simp)
      (by simp) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(by linarith [hx.1.out, hu.1] : 0 < x.2.2 + u * 2), ?_⟩
    rintro ((h | h) | h)
    · rcases mem_bands_of_mem_sheet h with h8 | h8
      · rcases firstDepth_eq_zero h8.1 with h9 | h9 | h9
        exacts [h5 h9, h7 h9, h4 h9]
      · rcases secondDepth_eq_zero h8.1 with h9 | h9 | h9
        exacts [h5 h9, h6 h9, h2 h9]
    · exact h3 h.1
    · exact h1 h.1
  · have hc : Convex ℝ {p : ℂ × ℝ × ℝ | 2 < p.2.2} := (convex_Ioi (2 : ℝ)).is_linear_preimage
      (f := fun p : ℂ × ℝ × ℝ => p.2.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact JoinedIn.of_segment_subset ((hc.segment_subset
      (by linarith [hx.1.out] : 2 < x.2.2 + 2) (by norm_num : (2 : ℝ) < 3)).trans hlate)

/-- A cocycle on the complement of the sheet and the two discs extends over the discs. -/
private theorem exists_extension {H : Type*} [Group H] {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H}
    (hΦ : IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) Φ) :
    ∃ Ψ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H, IsCocycleOn ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet) Ψ ∧
      ∀ {a b : ℂ × ℝ × ℝ} (p : Path a b),
        (∀ t, p t ∈ {p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) →
          Ψ _ _ p = Φ _ _ p := by
  obtain ⟨Ψ, hΨ, h⟩ := exists_extension_secondDisc hΦ
  obtain ⟨Θ, hΘ, h'⟩ := exists_extension_firstDisc hΨ
  exact ⟨Θ, hΘ, fun p hp => (h' p fun t => ⟨(hp t).1, fun h => (hp t).2 (.inl h)⟩).trans (h p hp)⟩

/-- **The complement has cyclic fundamental groups.** -/
theorem isCyclic_fundamentalGroup_compl_discs
    (x : ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc) : Set _)) :
    IsCyclic (FundamentalGroup _ x) := by
  refine ⟨exists_forall_mem_zpowers isPathConnected_compl_discs (fun Φ hΦ => ?_) x⟩
  obtain ⟨Ψ, hΨ, h⟩ := exists_extension hΦ
  obtain ⟨m, φ, hφ⟩ := exists_isPotentialMod_sheet hΨ
  refine ⟨m, φ, fun a b p hp => ?_⟩
  rw [← h p hp]
  exact hφ p fun t => ⟨(hp t).1, fun h => (hp t).2 (.inl (.inl h))⟩

/-- **Late closed curves are contractible**: the sheet ends at the time `1`, and the discs do not
count. -/
theorem nullhomotopic_of_one_lt_time (c : C(Circle,
    ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc) : Set (ℂ × ℝ × ℝ))))
    (hc : ∀ θ, 1 < (c θ : ℂ × ℝ × ℝ).2.2) : c.Nullhomotopic := by
  obtain ⟨Φ, hΦ, hl⟩ := exists_isCocycleOn_of_hom isPathConnected_compl_discs (c 1).2
    (MonoidHom.id (FundamentalGroup _ (c 1)))
  obtain ⟨Ψ, hΨ, h⟩ := exists_extension hΦ
  let l := (FundamentalGroup.circleLoop c).map continuous_subtype_val
  have hlS := fun t => (FundamentalGroup.circleLoop c t).2
  obtain ⟨φ, hφ⟩ := hΨ.exists_isPotentialMod_convex (K := {p : ℂ × ℝ × ℝ | 1 < p.2.2})
    ((convex_Ioi (1 : ℝ)).is_linear_preimage (f := fun p : ℂ × ℝ × ℝ => p.2.2)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩) fun p hp => ⟨(zero_lt_one.trans hp : 0 < p.2.2), fun h =>
        (time_le_one_of_mem_sheet h).not_gt hp⟩
  have h1 := Subgroup.mem_bot.1 (hφ l fun t => hc _)
  rw [mul_inv_eq_one, mul_eq_left, h l hlS, hl l hlS, inv_eq_one] at h1
  exact (FundamentalGroup.circleLoop_homotopic_refl_iff c).1 (Quotient.exact h1)

end FurtherProofs.HaydenSundberg.Plumbing
