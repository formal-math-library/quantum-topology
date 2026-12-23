/-
The germs of both parts of the edge are onto along a sheet of class zero.
-/
import Canon.KnotFloer.Proofs.Fibred.ProductStep
import Canon.Lemmas.FloerApplications.FibredDetection.Stack
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.NullSheetChild

/-!
# The germs along a sheet of class zero

A sheet of class zero cuts the piece into layers, one upon the other.  If the germs of `R₋` of the
children are equivalences, the bottom of each slab is one in its layer, and the layers climb to the
whole piece from below, where there is nothing but the germ.

## Main results

* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isNullSheet`
-/

noncomputable section

open Set Filter Function Topology Real Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {P : Piece N} {φ : N → ℂ} {ε : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A sheet of class zero turns with a continuous function. -/
theorem exists_turns (hn : IsNullSheet P φ) :
    ∃ t : C(N, ℝ), ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x := by
  obtain ⟨θ, hθ, he⟩ := hn
  obtain ⟨t, ht⟩ := ContinuousMap.exists_restrict_eq P.isCompact_side.isClosed
    ⟨_, (hθ.div_const (2 * π)).domRestrict⟩
  refine ⟨t, fun x hx => ?_⟩
  have h : t x = θ x / (2 * π) := DFunLike.congr_fun ht ⟨x, hx⟩
  rw [h, mul_div_cancel₀ _ two_pi_pos.ne', Circle.coe_exp]
  exact he x hx

/-- **The germ of `R₋` along a sheet of class zero** is an equivalence into the open piece if those
of the children of one width are. -/
theorem eventually_isGroupoidEquiv_sideGerm_of_isNullSheet (hφ : P.IsSheet φ)
    (hn : IsNullSheet P φ) (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidEquiv (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  have hπ := pi_pos
  obtain ⟨t, ht⟩ := exists_turns hn
  obtain ⟨e, he, hhalf⟩ := exists_isGroupoidEquiv_half_openTube hφ
  obtain ⟨c, hc⟩ := P.isCompact_side.bddBelow_image t.continuous.continuousOn
  filter_upwards [eventually_isGroupoidEquiv_slabBottom hφ hε H, Ioc_mem_nhdsGT he] with η hη hηe
  obtain ⟨s, hslab, hs0, hs⟩ := (hη.and (Ioo_mem_nhdsGT (lt_min he one_pos))).exists
  obtain ⟨hse, hs1⟩ := lt_min_iff.1 hs
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ Ioo (0 : ℝ) (1 / 4), sin (2 * π * a) = s := by
    refine ⟨arcsin s / (2 * π), ⟨div_pos (arcsin_pos.2 hs0) two_pi_pos, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ two_pi_pos]
      linarith [arcsin_lt_pi_div_two.2 hs1]
    · rw [mul_div_cancel₀ _ two_pi_pos.ne', sin_arcsin (by linarith) hs1.le]
  set U := sideGerm P.height P.sign η
  have hUo : IsOpen U := isOpen_sideGerm P.continuous_height P.continuous_sign η
  have hsub : U ⊆ {x | 0 < P.height x} := sideGerm_subset _ _ _
  have key := isGroupoidEquiv_stack (A := {x | 0 < P.height x}) (T := ∅) (n := ⌊c⌋ - 1)
    (V := fun k => {x | 0 < P.height x ∧ |t x - k| < a}) t.continuous ha.1 hUo isOpen_empty
    (isOpen_lt continuous_const P.continuous_height) (by linarith [ha.2]) (fun k => ?_)
    (fun k x hx => ?_) (fun k => ?_) (fun k x hx => hx.1.1.elim) (fun k => ?_)
    (fun k x hx => hx.1.elim) (fun k x hx => ?_) fun x hx => ?_
  · rwa [empty_union, union_eq_left.2 hsub] at key
  · exact (isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt (t.continuous.sub continuous_const).abs continuous_const)
  · exact ⟨hx.1, show t x < k + a by linarith [(abs_lt.1 hx.2).2]⟩
  · -- the slab
    convert hslab.inter_saturated (W := {x | t x ∈ Ioo (k : ℝ) (k + 1)}) fun p hp hx u =>
      mem_Ioo_of_path_cutInterior t.continuous ht p hp hx u using 1
    · ext x
      refine ⟨fun ⟨⟨hx, hk⟩, h⟩ => ⟨⟨h.imp_left fun h => ⟨hx, ?_⟩,
        mem_cutInterior_of_turns ht hx hk.1 hk.2⟩, hk⟩, fun ⟨⟨h, hx⟩, hk⟩ => ⟨⟨hx.1, hk⟩,
          h.imp_left fun h => lt_add_of_mem_collarAbove ht ha h hk⟩⟩
      have hk' : t x < k + a := h
      obtain ⟨h1, h2⟩ := re_im_of_turns ht (le_of_lt hx) k
      rw [h1, h2]
      exact ⟨cos_pos_of_mem_Ioo ⟨by nlinarith [hk.1], by nlinarith [hk.1, ha.2]⟩,
        sin_pos_of_pos_of_lt_pi (by nlinarith [hk.1]) (by nlinarith [ha.2]),
        sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [hk.1]) (by nlinarith [ha.2])
          (by nlinarith)⟩
    · exact Set.ext fun x => ⟨fun ⟨hx, hk⟩ => ⟨mem_cutInterior_of_turns ht hx hk.1 hk.2, hk⟩,
        fun ⟨hx, hk⟩ => ⟨hx.1, hk⟩⟩
  · -- the tube
    have hmem (x) (hx : 0 < P.height x) (hk : |t x - k| < 1 / 4) :
        (x ∈ openTube P φ (sin (2 * π * a)) ↔ |t x - k| < a) ∧ ((φ x).im < 0 ↔ t x < k) := by
      obtain ⟨h1, h2⟩ := re_im_of_turns ht hx.le k
      obtain ⟨h3, h4⟩ := abs_lt.1 hk
      have h5 : |2 * π * (t x - k)| = 2 * π * |t x - k| := by rw [abs_mul, abs_of_pos two_pi_pos]
      have h6 := abs_nonneg (t x - k)
      rw [openTube, mem_ofPred_eq, h1, h2, abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h5]; nlinarith),
        h5, strictMonoOn_sin.lt_iff_lt ⟨by nlinarith, by nlinarith⟩
          ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩, mul_lt_mul_iff_right₀ two_pi_pos]
      refine ⟨⟨fun h => h.2.2, fun h => ⟨hx, cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩, h⟩⟩,
        fun h => not_le.1 fun h' => h.not_ge (sin_nonneg_of_nonneg_of_le_pi ?_ ?_),
        fun h => sin_neg_of_neg_of_neg_pi_lt ?_ ?_⟩ <;> nlinarith
    convert (hhalf (sin (2 * π * a)) ⟨hs0, hse.le⟩ η hηe.2 _ (.inl rfl)).1.inter_saturated
      (W := {x | |t x - k| < 1 / 4}) fun p hp hx u => ?_ using 1
    · ext x
      constructor
      · rintro ⟨⟨hx, hk⟩, h⟩
        have hk' := lt_trans hk ha.2
        exact ⟨⟨(hmem x hx hk').1.2 hk, h.imp_left (hmem x hx hk').2.2⟩, hk'⟩
      · rintro ⟨⟨hx, h⟩, hk⟩
        exact ⟨⟨hx.1, (hmem x hx.1 hk).1.1 hx⟩, h.imp_left (hmem x hx.1 hk).2.1⟩
    · exact Set.ext fun x => ⟨fun ⟨hx, hk⟩ => ⟨(hmem x hx (lt_trans hk ha.2)).1.2 hk,
        lt_trans hk ha.2⟩, fun ⟨hx, hk⟩ => ⟨hx.1, (hmem x hx.1 hk).1.1 hx⟩⟩
    · by_contra! hle
      obtain ⟨v, hv⟩ : ∃ v : I, |t (p v) - k| = 1 / 4 := by
        refine mem_range_of_exists_le_of_exists_ge (f := fun v : I => |t (p v) - k|) (by fun_prop)
          ⟨0, ?_⟩ ⟨u, not_lt.1 hle⟩
        rw [p.source]
        exact le_of_lt hx
      have h := (hp v).2.1
      rw [(re_im_of_turns ht (hp v).1.le k).1, ← cos_abs, abs_mul, hv, abs_of_pos two_pi_pos,
        show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two] at h
      exact h.false
  · exact .inl ⟨hx.1, abs_lt.2 ⟨by linarith [hx.2.1, ha.1], by linarith [hx.2.2]⟩⟩
  · have h1 : c ≤ t x := hc (mem_image_of_mem t (show 0 ≤ P.height x from le_of_lt hx.1))
    have h2 : t x < ((⌊c⌋ - 1 : ℤ) : ℝ) + a := hx.2
    push_cast at h2
    linarith [Int.floor_le c, ha.2]

/-- **A sheet of class zero passes the property back.**  The germs of both parts of the edge are
onto if both germs of each child of one width are equivalences into the open child. -/
theorem isGermOnto_of_isNullSheet (hφ : P.IsSheet φ) (hn : IsNullSheet P φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} ∧
        IsGroupoidEquiv (sideGerm P'.height (-P'.sign) η) {x | 0 < P'.height x}) :
    IsGermOnto P.height P.sign := by
  have h₁ := eventually_isGroupoidEquiv_sideGerm_of_isNullSheet hφ hn hε fun P' hP' =>
    (H P' hP').mono fun _ h => h.1
  have h₂ := eventually_isGroupoidEquiv_sideGerm_of_isNullSheet (P := P.neg) hφ.neg ?_ (hε.neg hφ)
    fun P' hP' => by
      have hc := hP'.neg hφ.neg
      rw [P.neg_neg, conj_conj_comp] at hc
      filter_upwards [H _ hc] with η hη
      have he : -P'.neg.sign = P'.sign := funext fun x => _root_.neg_neg (P'.sign x)
      rw [← he]
      exact hη.2
  · filter_upwards [h₁, h₂] with η h₁ h₂ using ⟨h₁.toIsGroupoidOnto, h₂.toIsGroupoidOnto⟩
  · obtain ⟨θ, hθ, he⟩ := hn
    refine ⟨fun x => -θ x, hθ.neg, fun x hx => ?_⟩
    rw [comp_apply, ← he x hx, ← Complex.exp_conj]
    simp

end FurtherTheorems.ZeroSurgery
