/-
A diagram is drawn wherever the diagram with its segments cut is drawn.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.SameLink.Cut

/-!
# Merging the pieces of a cut drawing

The pieces of a segment of a cut diagram run along consecutive arcs of one component of the link.
Moved by periods, their parameters make one parameter of the segment, so the diagram is drawn on
the link by the placement of its pieces.

## Main results

* `FloerLinks.SameLink.draws_of_cut`: the statement.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ} {n : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The place of a parameter of an interval between its ends, read back. -/
theorem exists_lineMap_eq {a b s : ℝ} (hab : a < b) (hs : s ∈ Icc a b) :
    (s - a) / (b - a) ∈ Icc (0 : ℝ) 1 ∧ lineMap a b ((s - a) / (b - a)) = s := by
  refine ⟨⟨div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 hab).le,
    (div_le_one (sub_pos.2 hab)).2 (by linarith [hs.2])⟩, ?_⟩
  simp [lineMap_apply_module', div_mul_cancel₀ _ (sub_pos.2 hab).ne']

/-- The parameters of the pieces of a segment, moved by periods, glue to one parameter along one
component. -/
theorem exists_glued_param (hS : IsCuts D S) {comp : Fin (cutPieces D S).card → Fin n}
    {u : Fin (cutPieces D S).card → ℝ → ℝ}
    (hu : ∀ q, ContinuousOn (u q) (Icc 0 1) ∧ StrictMonoOn (u q) (Icc 0 1))
    (hjoin : ∀ q q', point D (parent q') (start q') = point D (parent q) (stop q) →
      L (comp q') (u q' 0) = L (comp q) (u q 1))
    (e : Fin D.numEdges) :
    ∃ (i : Fin n) (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
      ∀ q, parent q = e → ∀ r ∈ Icc (0 : ℝ) 1,
        L i (f (lineMap (start q) (stop q) r)) = L (comp q) (u q r) := by
  suffices key : ∀ (m : ℕ) (y : ℝ), y ∈ S e → ((S e).filter (· < y)).card ≤ m →
      ∃ (i : Fin n) (f : ℝ → ℝ), ContinuousOn f (Icc 0 y) ∧ StrictMonoOn f (Icc 0 y) ∧
        (∀ q, parent q = e → stop q ≤ y → ∀ r ∈ Icc (0 : ℝ) 1,
          L i (f (lineMap (start q) (stop q) r)) = L (comp q) (u q r)) ∧
        ∀ q, parent q = e → start q = y → L i (f y) = L (comp q) (u q 0) by
    obtain ⟨i, f, hf, hm, hval, -⟩ := key _ 1 (hS.one_mem e) le_rfl
    exact ⟨i, f, hf, hm, fun q hq => hval q hq (hS.piece_spec q).2.2.2.2.2.1⟩
  intro m
  induction m with
  | zero =>
    intro y hy hcard
    obtain rfl : y = 0 := le_antisymm (not_lt.1 fun h => by
      have : (0 : ℝ) ∈ (S e).filter (· < y) := Finset.mem_filter.2 ⟨hS.zero_mem e, h⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
      exact Finset.notMem_empty _ this) (hS.subset e y hy).1
    set q₀ := pieceFrom e 0 (hS.zero_mem e) zero_ne_one with hq₀
    refine ⟨comp q₀, fun _ => u q₀ 0, continuousOn_const, fun s hs t ht h => absurd h ?_,
      fun q _ hle => ?_, fun q hp hq => ?_⟩
    · rw [Icc_self, mem_singleton_iff] at hs ht
      simp [hs, ht]
    · obtain ⟨-, h0, -, -, hl, -, -⟩ := hS.piece_spec q
      exact absurd (hl.trans_le hle) (not_lt.2 h0)
    · rw [piece_ext (hp.trans (parent_pieceFrom e 0 _ _).symm)
        (hq.trans (start_pieceFrom e 0 _ _).symm)]
  | succ m ih =>
    intro y hy hcard
    rcases (hS.subset e y hy).1.eq_or_lt with rfl | hy0
    · exact ih 0 hy (by
        rw [Finset.filter_eq_empty_iff.2 fun z hz => not_lt.2 (hS.subset e z hz).1]
        simp)
    obtain ⟨hx, hxy, hbet⟩ := lastCut_spec (hS.zero_mem e) hy0
    set x := lastCut (S e) y
    have hx1 : x < 1 := hxy.trans_le (hS.subset e y hy).2
    have hcard' : ((S e).filter (· < x)).card ≤ m := by
      have hlt : ((S e).filter (· < x)).card < ((S e).filter (· < y)).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
          ⟨x, Finset.mem_filter.2 ⟨hx, hxy⟩, by simp⟩)
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans hxy⟩
      omega
    obtain ⟨i, f, hf, hm, hval, hstart⟩ := ih x hx hcard'
    set q₀ := pieceFrom e x hx hx1.ne with hq₀
    have hp₀ : parent q₀ = e := parent_pieceFrom ..
    have hs₀ : start q₀ = x := start_pieceFrom ..
    have ht₀ : stop q₀ = y := by
      rw [stop, hp₀, hs₀]
      exact nextCut_eq (hS.one_mem e) hy hxy hx1 hbet
    obtain ⟨hi, k, hk⟩ := L.injective' _ _ _ _ (hstart q₀ hp₀ hs₀)
    obtain rfl : i = comp q₀ := hi
    have h0x : 0 ≤ x := (hS.subset e x hx).1
    have hyx : (0 : ℝ) < y - x := sub_pos.2 hxy
    let f' : ℝ → ℝ := fun s => f (min s x) + (u q₀ ((max s x - x) / (y - x)) - u q₀ 0)
    have hmin : MapsTo (fun s => min s x) (Icc 0 y) (Icc 0 x) := fun s hs =>
      ⟨le_min hs.1 h0x, min_le_right _ _⟩
    have hmax : MapsTo (fun s => (max s x - x) / (y - x)) (Icc 0 y) (Icc 0 1) := fun s hs =>
      (exists_lineMap_eq hxy ⟨le_max_right s x, max_le hs.2 hxy.le⟩).1
    have hleft : ∀ s, s ≤ x → f' s = f s := fun s hs => by simp [f', hs]
    have hright : ∀ r ∈ Icc (0 : ℝ) 1,
        L (comp q₀) (f' (lineMap x y r)) = L (comp q₀) (u q₀ r) := by
      intro r hr
      have hge : x ≤ lineMap x y r := by
        simp only [lineMap_apply_module', smul_eq_mul]
        nlinarith [hr.1]
      have he : (lineMap x y r - x) / (y - x) = r := by
        simp [lineMap_apply_module', mul_div_assoc, div_self hyx.ne']
      simp only [f', min_eq_right hge, max_eq_left hge, he]
      rw [show f x + (u q₀ r - u q₀ 0) = u q₀ r + k * (2 * Real.pi) by linarith]
      exact (L.periodic' (comp q₀)).int_mul k _
    refine ⟨comp q₀, f', ?_, ?_, fun q hp hle r hr => ?_, fun q hp hq => ?_⟩
    · exact (hf.comp (by fun_prop) hmin).add
        (((hu q₀).1.comp (by fun_prop) hmax).sub continuousOn_const)
    · intro s hs t ht hst
      have h1 : f (min s x) ≤ f (min t x) :=
        hm.monotoneOn (hmin hs) (hmin ht) (min_le_min hst.le le_rfl)
      have hd : (max s x - x) / (y - x) ≤ (max t x - x) / (y - x) :=
        div_le_div_of_nonneg_right (by linarith [max_le_max hst.le (le_refl x)]) hyx.le
      have h2 := (hu q₀).2.monotoneOn (hmax hs) (hmax ht) hd
      show f (min s x) + _ < f (min t x) + _
      rcases lt_or_ge s x with h | h
      · have := hm (hmin hs) (hmin ht) (show min s x < min t x by
          rw [min_eq_left h.le]
          exact lt_min hst h)
        simp only at h2
        linarith
      · have := (hu q₀).2 (hmax hs) (hmax ht)
          (show (max s x - x) / (y - x) < (max t x - x) / (y - x) by
            rw [max_eq_left h, max_eq_left (h.trans hst.le)]
            exact div_lt_div_of_pos_right (by linarith) hyx)
        simp only at this
        linarith
    · obtain ⟨hm₀, h0, -, hst, hl, -, hb⟩ := hS.piece_spec q
      rcases le_or_gt (stop q) x with h | h
      · rw [hleft _ (le_trans ((convex_Icc (start q) (stop q)).lineMap_mem
          (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) hr).2 h)]
        exact hval q hp h r hr
      · have hle' : start q ≤ x := ((hbet _ (hp ▸ hm₀)).resolve_right
          (not_le.2 (hl.trans_le hle)))
        obtain rfl : q = q₀ := piece_ext (hp.trans hp₀.symm) (by
          rw [hs₀]
          exact le_antisymm hle' ((hb x (hp ▸ hx)).resolve_right (not_le.2 h)))
        rw [hs₀, ht₀]
        exact hright r hr
    · have h := hright 1 (right_mem_Icc.2 zero_le_one)
      rw [lineMap_apply_one] at h
      rw [h, ← hjoin q₀ q (by rw [hp, hp₀, ht₀, hq])]

/-- **Merging.**  If the diagram with its segments cut is drawn on a link by a placement, so is
the diagram. -/
theorem draws_of_cut (hS : IsCuts D S) {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hd : Draws (cutDiagram D S hS) L k) : Draws D L k := by
  obtain ⟨hψ, hP, comp, u, hu, hjoin, hall, hcross⟩ := hd
  choose I f hf hm hval using exists_glued_param (L := L) hS
    (comp := comp) (u := u) (fun q => ⟨(hu q).1, (hu q).2.1⟩) hjoin
  have hpoint : ∀ (q : Fin (cutPieces D S).card) (r : ℝ),
      lineMap (point D (parent q) (start q)) (point D (parent q) (stop q)) r =
        point D (parent q) (lineMap (start q) (stop q) r) := fun q r => by
    simp only [point, AffineMap.apply_lineMap]
  refine ⟨hψ, hP, I, f, fun e => ⟨hf e, hm e, fun s hs => ?_⟩, fun e e' he => ?_, fun i θ => ?_,
    fun c s _ s' _ he => ?_⟩
  · obtain ⟨q, rfl, hq⟩ := exists_piece hS e hs
    obtain ⟨hr, hrs⟩ := exists_lineMap_eq (hS.piece_spec q).2.2.2.2.1 hq
    have h := (hu q).2.2 _ hr
    rw [← hval _ q rfl _ hr, hrs] at h
    refine h.trans (congrArg k ?_)
    show lineMap (point D (parent q) (start q)) (point D (parent q) (stop q)) _ = _
    rw [hpoint, hrs]
    rfl
  · obtain ⟨q, hp, hq⟩ := exists_piece hS e (right_mem_Icc.2 (zero_le_one' ℝ))
    have h1 : stop q = 1 := le_antisymm (hS.piece_spec q).2.2.2.2.2.1 hq.2
    have h' := hjoin q (pieceFrom e' 0 (hS.zero_mem e') zero_ne_one) (by
      show point D _ _ = point D _ _
      rw [parent_pieceFrom, start_pieceFrom, hp, h1, point_zero, point_one, he])
    rw [← hval e' _ (parent_pieceFrom ..) 0 (left_mem_Icc.2 zero_le_one),
      ← hval e q hp 1 (right_mem_Icc.2 zero_le_one), lineMap_apply_zero, lineMap_apply_one,
      start_pieceFrom, h1] at h'
    exact h'
  · obtain ⟨q, r, hr, he⟩ := hall i θ
    exact ⟨parent q, lineMap (start q) (stop q) r,
      (convex_Icc _ _).lineMap_mem (hS.Icc_subset q (left_mem_Icc.2 (hS.piece_spec q).2.2.2.2.1.le))
        (hS.Icc_subset q (right_mem_Icc.2 (hS.piece_spec q).2.2.2.2.1.le)) hr,
      he.trans (hval _ q rfl r hr).symm⟩
  · obtain ⟨rfl, rfl⟩ := eq_params_of_crossesAt (D := D) he
    have ho := Ioo_subset_Icc_self (hS.overParam_mem_Ioo c)
    have hu' := Ioo_subset_Icc_self (hS.underParam_mem_Ioo c)
    obtain ⟨hr, hrs⟩ := exists_lineMap_eq (hS.piece_spec _).2.2.2.2.1 ho
    obtain ⟨hr', hrs'⟩ := exists_lineMap_eq (hS.piece_spec _).2.2.2.2.1 hu'
    have h := hcross c _ hr _ hr' (by
      refine (hpoint (hS.overPiece c) _).trans (Eq.trans ?_ (hpoint (hS.underPiece c) _).symm)
      rw [hrs, hrs', hS.parent_overPiece, hS.parent_underPiece]
      exact point_overParam c)
    have eo := hval _ _ (hS.parent_overPiece c) _ hr
    have eu := hval _ _ (hS.parent_underPiece c) _ hr'
    rw [hrs] at eo
    rw [hrs'] at eu
    rw [eo, eu]
    exact h

end FloerLinks.SameLink
