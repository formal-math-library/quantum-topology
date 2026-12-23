/-
The layers between the levels of a sheet of class zero carry the fundamental groupoid.
-/
import Canon.KnotFloer.Proofs.Fibred.Inclusions
import Canon.KnotFloer.Proofs.Fibred.OpenSide
import Canon.Lemmas.FloerApplications.FibredDetection.Stack
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.GroupoidMeet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerSutures
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.OuterPart
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnPaths

/-!
# The layers between the levels of a sheet

Let a sheet of class zero turn from a part of the edge on which the turns are constant to another
one, both onto in the piece on fundamental groupoids.  Then the layers between the levels of the
turns are onto in the open piece, and so are thin layers above the levels.  When discs retreat from
the piece into what is left off the sheet, the children are equivalences.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isGroupoidOnto_layers`
* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_layer`
* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_child_of_layers`
-/

noncomputable section

open Set Filter Function Topology Real Metric Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Below a level the piece is onto if the turns do not rise from `R₋` to a part of the edge that is
onto and lies below the level; and no point lies more than a turn below that part. -/
private theorem exists_isGroupoidOnto_below (hφ : P.IsSheet φ) {t : N → ℝ} (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {K : Set N} {r : ℝ}
    (hK : IsGroupoidOnto K P.side) (hr : ∀ w ∈ K, t w = r)
    (hd : ∀ y ∈ P.edge, P.sign y < 0 → ∃ w ∈ K, JoinedIn {z | z ∈ P.side ∧ t z ≤ t y} y w)
    (hne : ∀ P', P.IsChild φ P' → ∃ y ∈ P'.edge, P'.sign y < 0) :
    (∃ a₀ > (0 : ℝ), ∀ a ∈ Ico 0 a₀, ∀ k : ℤ, r < k + a →
      IsGroupoidOnto ({x | 0 < P.height x} ∩ {x | t x < k + a}) {x | 0 < P.height x}) ∧
    ∀ x ∈ P.side, ∀ k : ℤ, (k : ℝ) < r → k < t x := by
  obtain ⟨a₀, ha₀, h⟩ := exists_joinedIn_edge_of_turns hφ htc ht hd hne
  refine ⟨⟨a₀, ha₀, fun a ha k hk => ?_⟩, fun x hx k hk => ?_⟩
  · refine isGroupoidOnto_open_of_side P (isOpen_lt htc continuous_const)
      (hK.of_between (fun w hw => ⟨hK.subset hw, (hr w hw).trans_lt hk⟩) inter_subset_left
        fun x hx => ?_)
    obtain ⟨w, hw, hxw⟩ := h a ha k x hx.1 hx.2
    exact ⟨w, hw, hxw.somePath, hxw.somePath_mem⟩
  · obtain ⟨a, ha, hak⟩ := exists_between (lt_min ha₀ (sub_pos.2 hk))
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hak
    by_contra! hle
    obtain ⟨w, hw, hxw⟩ := h a ⟨ha.le, h1⟩ k x hx (by linarith)
    linarith [hr w hw, hxw.target_mem.2]

variable [CompactSpace N]

/-- **The layers of the turns.**  Let the turns not rise from `R₋` to one part of the edge and not
fall from `R₊` to another one, both onto in the piece and on levels `r` and `s`.  Then the layers
between levels below `s` and lines above `r` that lie on or just above levels are onto. -/
theorem exists_isGroupoidOnto_layers (hφ : P.IsSheet φ) {t : N → ℝ} (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {K K' : Set N} {r s : ℝ}
    (hK : IsGroupoidOnto K P.side) (hK' : IsGroupoidOnto K' P.side) (hr : ∀ w ∈ K, t w = r)
    (hs : ∀ w ∈ K', t w = s)
    (hd : ∀ y ∈ P.edge, P.sign y < 0 → ∃ w ∈ K, JoinedIn {z | z ∈ P.side ∧ t z ≤ t y} y w)
    (hu : ∀ y ∈ P.edge, 0 < P.sign y → ∃ w ∈ K', JoinedIn {z | z ∈ P.side ∧ t y ≤ t z} y w)
    (hne : ∀ P', P.IsChild φ P' → (∃ y ∈ P'.edge, P'.sign y < 0) ∧ ∃ y ∈ P'.edge, 0 < P'.sign y) :
    (∃ a₀ > (0 : ℝ), ∀ a ∈ Ico 0 a₀, ∀ j k : ℤ, (j : ℝ) < s → r < k + a → (j : ℝ) < k + a →
      IsGroupoidOnto {x | 0 < P.height x ∧ t x ∈ Ioo (j : ℝ) (k + a)} {x | 0 < P.height x}) ∧
    ∀ x ∈ P.side, ∀ k : ℤ, ((k : ℝ) < r → k < t x) ∧ (s < k → t x < k) := by
  obtain ⟨⟨a₀, ha₀, h1⟩, h2⟩ := exists_isGroupoidOnto_below hφ htc ht hK hr hd
    fun P' h => (hne P' h).1
  -- the same with the parts of the edge exchanged
  obtain ⟨⟨b₀, hb₀, h3⟩, h4⟩ := exists_isGroupoidOnto_below (P := P.neg) (t := fun x => -t x)
    (r := -s) hφ.neg htc.neg (fun x hx => by
      rw [mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj, ht x hx, comp_apply]) hK'
    (fun w hw => congrArg Neg.neg (hs w hw))
    (fun y hy hy0 => by
      obtain ⟨w, hw, h⟩ := hu y hy (neg_lt_zero.1 hy0)
      exact ⟨w, hw, h.mono fun z hz => ⟨hz.1, neg_le_neg hz.2⟩⟩) (by
      rintro P' ⟨ε, h⟩
      have hc := h.neg hφ.neg
      rw [P.neg_neg, conj_conj_comp] at hc
      obtain ⟨y, hy, hys⟩ := (hne _ ⟨ε, hc⟩).2
      exact ⟨y, hy, neg_pos.1 hys⟩)
  refine ⟨⟨a₀, ha₀, fun a ha j k hj hk hjk => ?_⟩, fun x hx k => ⟨h2 x hx k, fun hk => ?_⟩⟩
  · have hA := h1 a ha k hk
    have hB : IsGroupoidOnto ({x | 0 < P.height x} ∩ {x | (j : ℝ) < t x}) {x | 0 < P.height x} := by
      have h5 : {x | (j : ℝ) < t x} = {x | -t x < ((-j : ℤ) : ℝ) + 0} := Set.ext fun x => by simp
      exact h5 ▸ h3 0 ⟨le_rfl, hb₀⟩ (-j) (by push_cast; linarith)
    have hpos : IsOpen {x | 0 < P.height x} := isOpen_lt continuous_const P.continuous_height
    have hU : {x | 0 < P.height x} ∩ {x | t x < k + a} ∪
        {x | 0 < P.height x} ∩ {x | (j : ℝ) < t x} = {x | 0 < P.height x} := Set.ext fun x =>
      ⟨fun h => h.elim And.left And.left, fun h => (lt_or_ge (t x) (k + a)).imp (⟨h, ·⟩)
        fun h' => ⟨h, hjk.trans_le h'⟩⟩
    have h6 := isGroupoidOnto_inter (hpos.inter (isOpen_lt htc continuous_const))
      (hpos.inter (isOpen_lt continuous_const htc)) (by rw [hU]; exact isPathConnected_openSide P)
      (by rw [hU]; exact hA) (by rw [hU]; exact hB)
    rw [hU] at h6
    convert h6 using 1
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.1, h.2.1⟩, fun h => ⟨h.1.1, h.2.2, h.1.2⟩⟩
  · have h5 := h4 x hx (-k) (by push_cast; linarith)
    push_cast at h5
    linarith

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- A connected set off the sheet stays in its layer of the turns. -/
private theorem mem_Ioo_of_isPreconnected {t : N → ℝ} (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {A : Set N} (hA : IsPreconnected A)
    (hAφ : A ⊆ cutInterior P φ) {k : ℤ} {x y : N} (hx : x ∈ A) (hxk : t x ∈ Ioo (k : ℝ) (k + 1))
    (hy : y ∈ A) : t y ∈ Ioo (k : ℝ) (k + 1) := by
  have hne : ∀ j : ℤ, (j : ℝ) ∉ t '' A := by
    rintro j ⟨z, hz, hzj⟩
    exact (hAφ hz).2 (eq_one_of_turns ht (hAφ hz).1.le hzj)
  have hc := (hA.image t htc.continuousOn).ordConnected
  constructor <;> by_contra! h
  · exact hne k (hc.out (mem_image_of_mem t hy) (mem_image_of_mem t hx) ⟨h, hxk.1.le⟩)
  · exact hne (k + 1) (hc.out (mem_image_of_mem t hx) (mem_image_of_mem t hy)
      (by push_cast; exact ⟨hxk.2.le, h⟩))

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- If discs retreat from the piece into what is left off the sheet, a layer of the turns that is
onto in the open piece is an equivalence. -/
theorem isGroupoidEquiv_layer {t : N → ℝ} (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x)
    (hr : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ)) {k : ℤ}
    (hL : IsGroupoidOnto {y | 0 < P.height y ∧ t y ∈ Ioo (k : ℝ) (k + 1)} {y | 0 < P.height y}) :
    IsGroupoidEquiv {y | 0 < P.height y ∧ t y ∈ Ioo (k : ℝ) (k + 1)} {y | 0 < P.height y} := by
  refine hL.isGroupoidEquiv_of_injective fun x =>
    injective_map_inclusion_of_discsRetreat (fun f hf hfO hfL => ?_) hL.subset x
  obtain ⟨f', hf', hfm, he⟩ := hr f hf hfO fun z hz =>
    mem_cutInterior_of_turns ht (hfL hz).1 (hfL hz).2.1 (hfL hz).2.2
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  refine ⟨f', hf', fun z hz => ⟨(hfm hz).1, ?_⟩, he⟩
  exact mem_Ioo_of_isPreconnected htc ht ((convex_closedBall 0 1).isPreconnected.image f' hf')
    hfm.image_subset (mem_image_of_mem f' (sphere_subset_closedBall h1s))
    (by rw [he h1s]; exact (hfL h1s).2) (mem_image_of_mem f' hz)

/-- **The children in the layers.**  If discs retreat from the piece into what is left off the sheet
and the layers of the turns are onto in the open piece, the open children are equivalences. -/
theorem isGroupoidEquiv_child_of_layers {P' : Piece N} (hφ : P.IsSheet φ) {t : N → ℝ}
    (htc : Continuous t) (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x)
    (hr : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ))
    (hlayer : ∀ x ∈ cutInterior P φ, ∀ k : ℤ, t x ∈ Ioo (k : ℝ) (k + 1) →
      IsGroupoidOnto {y | 0 < P.height y ∧ t y ∈ Ioo (k : ℝ) (k + 1)} {y | 0 < P.height y})
    (hP' : P.IsChild φ P') : IsGroupoidEquiv {x | 0 < P'.height x} {x | 0 < P.height x} := by
  obtain ⟨ε, h⟩ := hP'
  have hsub : P'.side ⊆ cutInterior P φ := fun x hx =>
    ⟨(h.side_subset hx).1, fun h1 => (h.side_subset hx).2 ⟨(h.side_subset hx).1.le, h1⟩⟩
  obtain ⟨x₀, hx₀⟩ := P'.isConnected.nonempty
  have hx₀i := hsub hx₀
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t x₀ ∈ Ioo (k : ℝ) (k + 1) :=
    ⟨⌊t x₀⌋, (Int.floor_le _).lt_of_ne fun h => hx₀i.2 (eq_one_of_turns ht hx₀i.1.le h.symm),
      Int.lt_floor_add_one _⟩
  have hL := hlayer x₀ hx₀i k hk
  set L := {y | 0 < P.height y ∧ t y ∈ Ioo (k : ℝ) (k + 1)}
  have hLsub : L ⊆ cutInterior P φ := fun x hx => mem_cutInterior_of_turns ht hx.1 hx.2.1 hx.2.2
  have hLc := hL.isPathConnected (isPathConnected_openSide P)
  have hLo : IsOpen L := (isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_Ioo.preimage htc)
  -- the open child is what the layer has in the open cut
  have heq : {x | 0 < P'.height x} =
      {x | ε < cutGauge φ x * P.height x} ∩ {x | t x ∈ Ioo (k : ℝ) (k + 1)} := by
    refine Set.ext fun x => ⟨fun (hx : 0 < P'.height x) => ?_, fun hx => ?_⟩
    · have hxs : x ∈ P'.side := hx.le
      rw [h.height_eq hxs] at hx
      exact ⟨sub_pos.1 hx,
        mem_Ioo_of_isPreconnected htc ht P'.isConnected.isPreconnected hsub hx₀ hk hxs⟩
    · have hx1 : 0 < P.cutHeight φ ε x := sub_pos.2 hx.1
      have hx2 : 0 < P.height x :=
        pos_of_mul_pos_right (h.1.1.trans hx.1) (Complex.normSq_nonneg _)
      have hxs := inter_subset_child h hφ hLo hLc.isConnected.isPreconnected hLsub ⟨hx₀i.1, hk⟩ hx₀
        ⟨⟨hx2, hx.2⟩, hx1.le⟩
      exact hx1.trans_eq (h.height_eq hxs).symm
  have hLeq : cutInterior P φ ∩ {x | t x ∈ Ioo (k : ℝ) (k + 1)} = L :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨hLsub hx, hx.2⟩⟩
  have h1 := (isGroupoidEquiv_levelSup hφ h.1).inter_saturated
    (W := {x | t x ∈ Ioo (k : ℝ) (k + 1)}) fun p hp ha u =>
      mem_Ioo_of_path_cutInterior htc ht p hp ha u
  rw [← heq, hLeq] at h1
  exact h1.trans (isGroupoidEquiv_layer htc ht hr hL)

end FurtherTheorems.ZeroSurgery

end
