/-
Charts of a space glued from squares, made of functions on pieces of the squares.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Charts from pieces

Finitely many pieces, each the part of a square in a closed disc, with functions on them that
agree exactly at glued points and map the open pieces onto an open disc, make a chart.  The
coordinates of a square at one of its corners turn it into the square between `0` and `1 + i`.

## Main definitions

* `FloerTheory.BorderedUniqueness.cornerCoord`: the coordinate at a corner.
* `FloerTheory.BorderedUniqueness.SquareGluing.IsPieceSystem`: pieces that make a chart.

## Main results

* `FloerTheory.BorderedUniqueness.SquareGluing.IsPieceSystem.exists_chart`: the chart.
-/

noncomputable section

open Set Metric Complex Topology

namespace FloerTheory.BorderedUniqueness

/-- The coordinate of the square at the corner `k`, in which the side `k` is the segment from `0`
to `1` and the square lies above it. -/
def cornerCoord (k : ZMod 4) (z : ℂ) : ℂ :=
  (z - vertex k) / turn k

theorem cornerCoord_sidePoint (k : ZMod 4) (t : ℝ) : cornerCoord k (sidePoint k t) = t := by
  rw [cornerCoord, vertex, sidePoint, sidePoint, div_eq_iff (turn_ne_zero k)]
  push_cast
  ring

theorem cornerCoord_vertex (k : ZMod 4) : cornerCoord k (vertex k) = 0 := by simp [cornerCoord]

theorem vertex_add_mul_cornerCoord (k : ZMod 4) (z : ℂ) :
    vertex k + turn k * cornerCoord k z = z := by
  rw [cornerCoord, mul_div_cancel₀ _ (turn_ne_zero k), add_sub_cancel]

theorem cornerCoord_injective (k : ZMod 4) : Function.Injective (cornerCoord k) := fun z z' h => by
  rw [← vertex_add_mul_cornerCoord k z, h, vertex_add_mul_cornerCoord]

theorem norm_cornerCoord_sub (k : ZMod 4) (z z' : ℂ) :
    ‖cornerCoord k z - cornerCoord k z'‖ = dist z z' := by
  rw [cornerCoord, cornerCoord, ← sub_div, sub_sub_sub_cancel_right, norm_div, norm_turn, div_one,
    dist_eq]

theorem norm_cornerCoord (k : ZMod 4) (z : ℂ) : ‖cornerCoord k z‖ = dist z (vertex k) := by
  rw [← norm_cornerCoord_sub k z (vertex k), cornerCoord_vertex, sub_zero]

/-- The point at a given coordinate at the previous side of a corner. -/
theorem cornerCoord_sidePoint_sub_one (k : ZMod 4) (t : ℝ) :
    cornerCoord k (sidePoint (k - 1) t) = I * (1 - t) := by
  have h : turn k = turn (k - 1) * I := by rw [← turn_one, ← turn_add, sub_add_cancel]
  rw [cornerCoord, vertex, sidePoint, sidePoint, h,
    div_eq_iff (mul_ne_zero (turn_ne_zero _) I_ne_zero)]
  push_cast
  linear_combination (turn (k - 1) * ((t : ℂ) - 1 / 2)) * I_sq

theorem cornerCoord_re_im (k : ZMod 4) (z : ℂ) :
    (z ∈ square ↔ (cornerCoord k z).re ∈ Icc (0 : ℝ) 1 ∧ (cornerCoord k z).im ∈ Icc (0 : ℝ) 1) ∧
      (z ∈ openSquare ↔
        (cornerCoord k z).re ∈ Ioo (0 : ℝ) 1 ∧ (cornerCoord k z).im ∈ Ioo (0 : ℝ) 1) := by
  rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
    simp [square, openSquare, cornerCoord, vertex, sidePoint, turn_zero, turn_one, turn_two,
      turn_three, abs_le, abs_lt, div_I, div_neg, mem_Icc, mem_Ioo] <;>
    constructor <;> constructor <;> intro h <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

namespace SquareGluing

variable {Q : Type} (S : SquareGluing Q)

/-- The part of the square `q` in the closed disc of radius `r` at `z`. -/
def disc (q : Q) (z : ℂ) (r : ℝ) : Set S.Point :=
  {p | p.1 = q ∧ dist p.2.1 z ≤ r}

/-- The part of the square `q` in the open disc of radius `r` at `z`. -/
def openDisc (q : Q) (z : ℂ) (r : ℝ) : Set S.Point :=
  {p | p.1 = q ∧ dist p.2.1 z < r}

theorem openDisc_subset_disc (q : Q) (z : ℂ) (r : ℝ) : S.openDisc q z r ⊆ S.disc q z r :=
  fun _ h => ⟨h.1, h.2.le⟩

theorem isOpen_openDisc (q : Q) (z : ℂ) (r : ℝ) : IsOpen (S.openDisc q z r) := by
  refine isOpen_sigma_iff.2 fun q' => ?_
  by_cases h : q' = q
  · have e : Sigma.mk q' ⁻¹' S.openDisc q z r = {w : square | dist w.1 z < r} := by
      ext w
      simp [openDisc, h]
    rw [e]
    exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  · have e : Sigma.mk q' ⁻¹' S.openDisc q z r = ∅ := by
      ext w
      simp [openDisc, h]
    rw [e]
    exact isOpen_empty

theorem isClosed_disc (q : Q) (z : ℂ) (r : ℝ) : IsClosed (S.disc q z r) := by
  refine isClosed_sigma_iff.2 fun q' => ?_
  by_cases h : q' = q
  · have e : Sigma.mk q' ⁻¹' S.disc q z r = {w : square | dist w.1 z ≤ r} := by
      ext w
      simp [disc, h]
    rw [e]
    exact isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const
  · have e : Sigma.mk q' ⁻¹' S.disc q z r = ∅ := by
      ext w
      simp [disc, h]
    rw [e]
    exact isClosed_empty

/-- The functions `f i` on the discs of radius `r` at `z i` in the squares `q i` agree exactly at
glued points, and the open discs, which are saturated, go onto the disc of radius `ρ`. -/
structure IsPieceSystem {ι : Type*} (q : ι → Q) (z : ι → ℂ) (r : ℝ) (f : ι → ℂ → ℂ) (ρ : ℝ) :
    Prop where
  continuousOn : ∀ i, ContinuousOn (f i) (square ∩ closedBall (z i) r)
  agree : ∀ i j, ∀ p ∈ S.disc (q i) (z i) r, ∀ p' ∈ S.disc (q j) (z j) r,
    f i p.2.1 = f j p'.2.1 ↔ S.pt p = S.pt p'
  norm_iff : ∀ i, ∀ p ∈ S.disc (q i) (z i) r, ‖f i p.2.1‖ < ρ ↔ dist p.2.1 (z i) < r
  surj : ∀ w ∈ ball (0 : ℂ) ρ, ∃ i, ∃ p ∈ S.openDisc (q i) (z i) r, f i p.2.1 = w
  saturated : ∀ i, ∀ p ∈ S.openDisc (q i) (z i) r, ∀ p', S.pt p' = S.pt p →
    ∃ j, p' ∈ S.openDisc (q j) (z j) r

variable {S} {ι : Type*} {q : ι → Q} {z : ι → ℂ} {r : ℝ} {f : ι → ℂ → ℂ} {ρ : ℝ}

/-- The points of the open discs. -/
theorem IsPieceSystem.isOpen_source (h : S.IsPieceSystem q z r f ρ) :
    IsOpen (S.pt '' ⋃ i, S.openDisc (q i) (z i) r) := by
  refine S.isQuotientMap_pt.isOpen_preimage.1 ?_
  have e : S.pt ⁻¹' (S.pt '' ⋃ i, S.openDisc (q i) (z i) r) = ⋃ i, S.openDisc (q i) (z i) r := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro p ⟨p', hp', he⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
    exact mem_iUnion.2 (h.saturated i p' hi p he.symm)
  rw [e]
  exact isOpen_iUnion fun i => S.isOpen_openDisc _ _ _

variable [Finite Q] [Finite ι]

/-- **The chart of the pieces.** -/
theorem IsPieceSystem.exists_chart (h : S.IsPieceSystem q z r f ρ) (hρ : 0 < ρ) :
    ∃ e : OpenPartialHomeomorph S.Space ℂ, e.source = S.pt '' (⋃ i, S.openDisc (q i) (z i) r) ∧
      e.target = ball 0 ρ ∧ ∀ i, ∀ p ∈ S.disc (q i) (z i) r, e (S.pt p) = f i p.2.1 := by
  classical
  set K : Set S.Point := ⋃ i, S.disc (q i) (z i) r with hK
  have hKc : IsCompact K :=
    (isClosed_iUnion_of_finite fun i => S.isClosed_disc _ _ _).isCompact
  let G : S.Space → ℂ := fun x =>
    if hx : ∃ i, ∃ p ∈ S.disc (q i) (z i) r, S.pt p = x then
      f hx.choose hx.choose_spec.choose.2.1 else 0
  have hG : ∀ i, ∀ p ∈ S.disc (q i) (z i) r, G (S.pt p) = f i p.2.1 := fun i p hp => by
    have hx : ∃ j, ∃ p' ∈ S.disc (q j) (z j) r, S.pt p' = S.pt p := ⟨i, p, hp, rfl⟩
    simp only [G, dif_pos hx]
    exact (h.agree _ _ _ hx.choose_spec.choose_spec.1 p hp).2 hx.choose_spec.choose_spec.2
  have hmem : ∀ {x}, x ∈ S.pt '' K → ∃ i, ∃ p ∈ S.disc (q i) (z i) r, S.pt p = x := by
    rintro x ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨i, p, hi, rfl⟩
  have hcont : ContinuousOn G (S.pt '' K) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨S.pt '' ⋃ i, (S.disc (q i) (z i) r ∩ {p | f i p.2.1 ∈ C}), ?_, ?_⟩
    · refine (IsCompact.image ?_ S.continuous_pt).isClosed
      refine (isClosed_iUnion_of_finite fun i => ?_).isCompact
      have hv : Continuous fun p : S.Point => p.2.1 := continuous_sigma fun _ => continuous_subtype_val
      exact ((h.continuousOn i).comp hv.continuousOn
        fun p hp => ⟨p.2.2, mem_closedBall.2 hp.2⟩).preimage_isClosed_of_isClosed
          (S.isClosed_disc _ _ _) hC
    · ext x
      constructor
      · rintro ⟨hx, hxK⟩
        obtain ⟨i, p, hp, rfl⟩ := hmem hxK
        exact ⟨⟨p, mem_iUnion.2 ⟨i, hp, show f i p.2.1 ∈ C from hG i p hp ▸ hx⟩, rfl⟩, hxK⟩
      · rintro ⟨⟨p, hp, rfl⟩, hxK⟩
        obtain ⟨i, hp, hC'⟩ := mem_iUnion.1 hp
        exact ⟨show G (S.pt p) ∈ C from (hG i p hp).symm ▸ hC', hxK⟩
  have hinj : InjOn G (S.pt '' K) := by
    intro x hx x' hx' he
    obtain ⟨i, p, hp, rfl⟩ := hmem hx
    obtain ⟨j, p', hp', rfl⟩ := hmem hx'
    rw [hG i p hp, hG j p' hp'] at he
    exact (h.agree i j p hp p' hp').1 he
  set U : Set S.Space := S.pt '' ⋃ i, S.openDisc (q i) (z i) r
  have hUK : U ⊆ S.pt '' K := image_mono (iUnion_mono fun i => S.openDisc_subset_disc _ _ _)
  have hiff : ∀ x ∈ S.pt '' K, x ∈ U ↔ G x ∈ ball (0 : ℂ) ρ := by
    intro x hx
    obtain ⟨i, p, hp, rfl⟩ := hmem hx
    rw [hG i p hp, mem_ball_zero_iff, h.norm_iff i p hp]
    refine ⟨?_, fun hlt => ⟨p, mem_iUnion.2 ⟨i, hp.1, hlt⟩, rfl⟩⟩
    rintro ⟨p', hp', he⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
    have e := (h.agree i j p hp p' (S.openDisc_subset_disc _ _ _ hj)).2 he.symm
    rw [← h.norm_iff i p hp, e, h.norm_iff j p' (S.openDisc_subset_disc _ _ _ hj)]
    exact hj.2
  have hU : IsOpen U := h.isOpen_source
  have himg : G '' U = ball 0 ρ := by
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hiff x (hUK hx)).1 hx
    · obtain ⟨i, p, hp, rfl⟩ := h.surj w hw
      exact ⟨S.pt p, ⟨p, mem_iUnion.2 ⟨i, hp⟩, rfl⟩, hG i p (S.openDisc_subset_disc _ _ _ hp)⟩
  have hopen : ∀ V : Set S.Space, IsOpen V → IsOpen (G '' (U ∩ V)) := by
    intro V hV
    have e : G '' (U ∩ V) = ball 0 ρ \ G '' (S.pt '' K \ V) := by
      ext w
      constructor
      · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
        refine ⟨himg ▸ mem_image_of_mem G hx, ?_⟩
        rintro ⟨x', ⟨hx', hxV'⟩, he⟩
        exact hxV' (hinj hx' (hUK hx) he ▸ hxV)
      · rintro ⟨hw, hwn⟩
        obtain ⟨x, hx, rfl⟩ := himg.symm ▸ hw
        exact ⟨x, ⟨hx, by_contra fun hxV => hwn ⟨x, ⟨hUK hx, hxV⟩, rfl⟩⟩, rfl⟩
    rw [e]
    exact isOpen_ball.sdiff
      (((hKc.image S.continuous_pt).diff hV).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  obtain ⟨i, p, hp, -⟩ := h.surj 0 (mem_ball_self hρ)
  have : Nonempty S.Space := ⟨S.pt p⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinj.mono hUK).toPartialEquiv G U)
    (hcont.mono hUK) ?_ hU, rfl, himg, hG⟩
  intro W hW
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
  convert hopen V hV using 1
  ext w
  constructor
  · rintro ⟨⟨x, hx⟩, hxV, rfl⟩
    exact ⟨x, ⟨hx, hxV⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
    exact ⟨⟨x, hx⟩, hxV, rfl⟩

end SquareGluing

end FloerTheory.BorderedUniqueness

end
