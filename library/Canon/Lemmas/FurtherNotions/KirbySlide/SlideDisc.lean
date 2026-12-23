/-
The disc with two holes of a slide, made wider.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.FurtherNotions.KirbySlide.Piece
import Canon.Lemmas.Skein.BallExistence

/-!
# The disc of a slide, made wider

A slide of framed links takes place in an embedded disc with two holes.  The embedding extends to a
slightly wider open disc with two holes, which still does not meet the other components.

## Main definitions and results

* `FurtherNotions.KirbySlide.wideDisc ε`: the open disc with two holes.
* `FurtherNotions.KirbySlide.exists_isPiece`: a slide takes place in such a disc.
-/

open Set Function Metric Filter Topology TopologicalSpace Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The open disc of radius `7 + ε` about the origin with two holes, the closed discs of radius
`1 - ε` about `-3` and `3`. -/
def wideDisc (ε : ℝ) : Opens ℂ where
  carrier := {z | ‖z‖ < 7 + ε ∧ 1 - ε < ‖z + 3‖ ∧ 1 - ε < ‖z - 3‖}
  is_open' := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_id.add continuous_const).norm).inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))

/-- The open disc with two holes grows with `ε`. -/
theorem wideDisc_mono {ε ε' : ℝ} (h : ε ≤ ε') : wideDisc ε ≤ wideDisc ε' := fun _ hz =>
  ⟨hz.1.trans_le (by linarith), (by linarith : 1 - ε' ≤ 1 - ε).trans_lt hz.2.1,
    (by linarith : 1 - ε' ≤ 1 - ε).trans_lt hz.2.2⟩

/-- The ring consists of the points at distance between `r` and `r + 1` from its centre. -/
theorem ring_eq (c : ℂ) (r : ℝ) : ring c r = {z | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r + 1} := by
  ext z
  rw [ring, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt, dist_eq_norm, and_comm]
  rfl

/-- The disc with two holes, by the distances from the origin and from the centres of the holes. -/
theorem mem_discWithHoles_iff {z : ℂ} :
    z ∈ discWithHoles ↔ ‖z‖ ≤ 7 ∧ 1 ≤ ‖z + 3‖ ∧ 1 ≤ ‖z - 3‖ := by
  rw [discWithHoles, Set.mem_sdiff, mem_union, not_or, mem_closedBall, mem_ball, mem_ball, not_lt,
    not_lt, dist_zero_right, dist_eq_norm, dist_eq_norm, sub_neg_eq_add]

/-- The disc with two holes is compact. -/
theorem isCompact_discWithHoles : IsCompact discWithHoles :=
  (isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)

/-- An open set that contains the disc with two holes contains a wider one. -/
theorem exists_wideDisc_subset {O : Set ℂ} (hO : IsOpen O) (h : discWithHoles ⊆ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (wideDisc ε : Set ℂ) ⊆ O := by
  let V : Ioo (0 : ℝ) 1 → Set ℂ := fun ε =>
    {z | ‖z‖ ≤ 7 + ε ∧ 1 ≤ ‖z + 3‖ + ε ∧ 1 ≤ ‖z - 3‖ + ε}
  have hV : ∀ ε, IsClosed (V ε) := fun ε => (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const
      ((continuous_id.add continuous_const).norm.add continuous_const)).inter
      (isClosed_le continuous_const
        ((continuous_id.sub continuous_const).norm.add continuous_const)))
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hmono : ∀ ε ε' : Ioo (0 : ℝ) 1, (ε : ℝ) ≤ ε' → V ε ⊆ V ε' := fun ε ε' hle z hz =>
    ⟨hz.1.trans (add_le_add_right hle _), hz.2.1.trans (add_le_add_right hle _),
      hz.2.2.trans (add_le_add_right hle _)⟩
  have hsub : ⋂ ε, V ε ⊆ discWithHoles := fun z hz => by
    have hlim : ∀ {a b : ℝ}, (∀ ε : Ioo (0 : ℝ) 1, a ≤ b + ε) → a ≤ b := fun {a b} h' => by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h1 : 0 < min ε 1 := lt_min hε one_pos
      have := h' ⟨min ε 1 / 2, by positivity, by linarith [min_le_right ε 1]⟩
      linarith [min_le_left ε 1]
    have hz' := fun ε => mem_iInter.1 hz ε
    exact mem_discWithHoles_iff.2
      ⟨hlim fun ε => (hz' ε).1, hlim fun ε => (hz' ε).2.1, hlim fun ε => (hz' ε).2.2⟩
  obtain ⟨ε, hε⟩ := exists_subset_nhds_of_isCompact' (V := V) (U := O)
    (fun ε ε' => ⟨min ε ε', hmono _ _ (min_le_left ε ε'), hmono _ _ (min_le_right ε ε')⟩)
    (fun ε => (isCompact_closedBall (0 : ℂ) (7 + ε)).of_isClosed_subset (hV ε) fun z hz =>
      mem_closedBall_zero_iff.2 hz.1) hV fun z hz => hO.mem_nhds (h (hsub hz))
  exact ⟨ε, ε.2.1, ε.2.2, fun z hz => hε ⟨hz.1.le, sub_le_iff_le_add.1 hz.2.1.le,
    sub_le_iff_le_add.1 hz.2.2.le⟩⟩

/-- A slide takes place in an open disc with two holes. -/
theorem exists_isPiece {L L' : FramedLink I M} (h : IsLinkSlide L L') :
    ∃ (p : ℂ → M) (C : FramedLink I M) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ IsPiece p (wideDisc ε) C ∧
      (L : Set M) = (C : Set M) ∪ p '' (ring (-3) 1 ∪ ring 3 1) ∧
      (L' : Set M) = (C : Set M) ∪ p '' (ring 0 6 ∪ ring 3 1) := by
  obtain ⟨p, U, C, hU, hdU, hp, hpd, hpi, hC, hL, hL'⟩ := h
  have := C.isManifold
  have := C.t2Space
  have hcont : ∀ z ∈ discWithHoles, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z := fun z hz =>
    hp.contMDiffAt (hU.mem_nhds (hdU hz))
  obtain ⟨t, hto, ht, hti⟩ := hpi.exists_isOpen_superset isCompact_discWithHoles
    (fun z hz => (hcont z hz).continuousAt) fun z hz =>
      Manifold.exists_mem_nhds_injOn_of_injective_mfderiv ((hcont z hz).of_le (by simp)) (hpd z hz)
  obtain ⟨ε, h0, h1, hε⟩ := exists_wideDisc_subset
    (((isOpen_setOf_injective_mfderiv hU hp).inter hto).inter
      (hp.continuousOn.isOpen_inter_preimage hU C.isClosed_coe.isOpen_compl)) fun z hz =>
        ⟨⟨⟨hdU hz, hpd z hz⟩, ht hz⟩, hdU hz, fun hz' =>
          disjoint_left.1 hC hz' (mem_image_of_mem p hz)⟩
  refine ⟨p, C, ε, h0, h1, ⟨hp.mono fun z hz => (hε hz).1.1.1, fun z hz => (hε hz).1.1.2,
    hti.mono fun z hz => (hε hz).1.2, disjoint_left.2 ?_⟩, hL, hL'⟩
  rintro _ hx ⟨z, hz, rfl⟩
  exact (hε hz).2.2 hx

end FurtherNotions.KirbySlide

end
