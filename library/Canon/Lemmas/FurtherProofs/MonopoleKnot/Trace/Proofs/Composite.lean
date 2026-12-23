/-
The halves of the join of a cylinder make it up, and so does the part outside the tubes with a ring.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.LinedJoin
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ring
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RingCut
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LineComposite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LineStructures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Isomorphism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Joined

/-!
# Composites which are traces

The join of the cylinder over a three-manifold consists of its halves.  It also consists of the part
of the cylinder outside two tubes and of a cylinder which joins the boundaries of the tubes.

## Main results

* `FurtherProofs.MonopoleKnot.Trace.exists_isComposite`: the halves make up the trace.
* `FurtherProofs.MonopoleKnot.TubeCut.exists_isClosure_ring`: the rest of the cylinder, closed by
  a ring, is the trace.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

/-- The line as an interval of length `4`.  The ends are the halves of necks. -/
private theorem exists_time : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    (∀ t < -1, φ t = -2 - (2 * t)⁻¹) ∧ (∀ t, 1 < t → φ t = 2 - (2 * t)⁻¹) ∧
      range φ = Ioo (-2) 2 := by
  have h1 (c : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (fun t => c - (2 * t)⁻¹) (2 / (2 * t) ^ 2) t :=
    ((((hasDerivAt_id t).const_mul 2).inv (mul_ne_zero two_ne_zero ht)).const_sub c).congr_deriv
      (by simp [neg_div])
  have h2 (c : ℝ) {U : Set ℝ} (hU : ∀ t ∈ U, t ≠ 0) : ContDiffOn ℝ ∞ (fun t => c - (2 * t)⁻¹) U :=
    contDiffOn_const.sub ((contDiff_const.mul contDiff_id).contDiffOn.inv fun t ht =>
      mul_ne_zero two_ne_zero (hU t ht))
  have h3 (c : ℝ) {t : ℝ} (ht : t ≠ 0) : 0 < deriv (fun t => c - (2 * t)⁻¹) t := by
    rw [(h1 c ht).deriv]
    positivity
  obtain ⟨ψ, hψ, hψd, hψl, hψr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -1) (b := -2⁻¹) (by norm_num) isOpen_Iio isOpen_univ (Iic_subset_Iio.2 (by norm_num))
    (subset_univ _) (h2 (-2) fun t (ht : t < 0) => ht.ne) contDiff_id.contDiffOn
    (fun t ht => h3 _ (ne_of_lt ht)) (fun t _ => by simp) fun t ht => by
      have h4 := inv_le_one_of_one_le₀ (show 1 ≤ -(2 * t) by linarith [ht.2])
      rw [inv_neg] at h4
      show -2 - (2 * t)⁻¹ ≤ t
      linarith [ht.1]
  obtain ⟨φ, hφ, hφd, hφl, hφr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 2⁻¹) (b := 1) (by norm_num) isOpen_univ isOpen_Ioi (subset_univ _)
    (Ici_subset_Ioi.2 (by norm_num)) hψ.contDiffOn (h2 2 fun t (ht : 0 < t) => ht.ne')
    (fun t _ => hψd t) (fun t ht => h3 _ (ne_of_gt ht)) fun t ht => by
      have h4 := inv_le_one_of_one_le₀ (show 1 ≤ 2 * t by linarith [ht.1])
      rw [hψr t (by linarith [ht.1]), id]
      linarith [ht.2]
  have hl (t : ℝ) (ht : t < -1) : φ t = -2 - (2 * t)⁻¹ := by
    rw [hφl t (by linarith), hψl t ht.le]
  have hr (t : ℝ) (ht : 1 < t) : φ t = 2 - (2 * t)⁻¹ := hφr t ht.le
  refine ⟨φ, hφ, hφd, hl, hr, Subset.antisymm (range_subset_iff.2 fun t => ?_) fun s hs => ?_⟩
  · have hm := strictMono_of_deriv_pos hφd
    constructor
    · have h4 : min t (-1) - 1 < -1 := (sub_one_lt _).trans_le (min_le_right _ _)
      refine lt_trans ?_ (hm ((sub_one_lt _).trans_le (min_le_left t (-1))))
      rw [hl _ h4]
      linarith [inv_lt_zero.2 (show 2 * (min t (-1) - 1) < 0 by linarith)]
    · have h4 : 1 < max t 1 + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
      refine (hm ((le_max_left t 1).trans_lt (lt_add_one _))).trans ?_
      rw [hr _ h4]
      linarith [inv_pos.2 (show 0 < 2 * (max t 1 + 1) by linarith)]
  · have h4 : 0 < s + 2 := by linarith [hs.1]
    have h5 : 0 < 2 - s := by linarith [hs.2]
    have h6 := inv_pos.2 h4
    have h7 := inv_pos.2 h5
    refine mem_range_of_exists_le_of_exists_ge hφ.continuous ⟨-(s + 2)⁻¹ - 1, ?_⟩
      ⟨(2 - s)⁻¹ + 1, ?_⟩
    · have h8 := inv_le_of_inv_le₀ h4 (show (s + 2)⁻¹ ≤ -(2 * (-(s + 2)⁻¹ - 1)) by linarith)
      rw [inv_neg] at h8
      rw [hl _ (by linarith)]
      linarith
    · have h8 := inv_le_of_inv_le₀ h5 (show (2 - s)⁻¹ ≤ 2 * ((2 - s)⁻¹ + 1) by linarith)
      rw [hr _ (by linarith)]
      linarith

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  (hΨ : IsCrossing oS o o' u v Ψ)
  {K : FramedSlice} {oK : Manifold.Orientation (𝓡 3) K.Slice} (hK : K.metric.IsOriented oK)
  {q : S × ℝ → K.Slice} (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
  {e : K.Slice ≃ₜ S × Circle}
  (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x))))
  {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}
  {a : ∀ i, (N i).Slice → Y} (ha : IsDivision o a)
  {a' : ∀ i, (N' i).Slice → Y'} (ha' : IsDivision o' a')
  {J : Trace o o' u Ψ} {t : TubeCut o u K e}

include hΨ ha in
/-- Each component of the trace has an end. -/
theorem Trace.exists_mem_connectedComponent (J : Trace o o' u Ψ) (z : J.Space) :
    ∃ z' ∈ connectedComponent z,
      (∃ i, ∃ p : ℝ × (N i).Slice, p.1 < 0 ∧ J.left (p.1 - far - 2, a i p.2) = z') ∨
        ∃ i, ∃ p : ℝ × (N i).Slice, 0 < p.1 ∧ J.left (p.1 + far + 2, a i p.2) = z' := by
  obtain ⟨z', hz', h1⟩ := J.isCylinderJoin.exists_mem_connectedComponent z (far + 2)
  refine ⟨z', hz', ?_⟩
  have h2 : z' ∈ J.left.target := by
    by_contra h
    obtain ⟨⟨s, w⟩, hw, rfl⟩ := J.isCylinderJoin.compl_target.subset h
    have hw : ‖w‖ = 1 := hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
    rw [J.isCylinderJoin.time_right hΨ.isReglued.isOpenEmbedding_source.injective s hw0] at h1
    linarith [((fold_mem_slit_iff hw0).2 hw).2, SliceCrossing.Join.one_lt_far]
  obtain ⟨⟨s, y⟩, hs, rfl⟩ := J.left.image_source_eq_target.superset h2
  rw [J.isCylinderJoin.time_left _ hs] at h1
  obtain ⟨⟨i, y⟩, rfl⟩ := ha.bijective.2 y
  rcases lt_abs.1 h1 with h1 | h1
  · exact .inr ⟨i, (s - far - 2, y), by linarith, by ring_nf⟩
  · exact .inl ⟨i, (s + far + 2, y), by linarith, by ring_nf⟩

include hΨ ha ha' in
/-- **The halves make up the trace.** -/
theorem Trace.exists_isComposite [Nonempty S] {W : Bordism N N'} {W' : Bordism N' N}
    (hW : J.IsPast a a' W) (hW' : J.IsFuture a a' W') :
    ∃ (X : Bordism N N) (j : _) (j' : _) (f : _), X.IsComposite W W' j j' ∧
      X.IsEmbedded J.frame univ (fun i p => J.left (p.1 - far - 2, a i p.2))
        (fun i p => J.left (p.1 + far + 2, a i p.2)) f := by
  obtain ⟨f, hf⟩ := hW
  obtain ⟨f', hf'⟩ := hW'
  have h0 (y : Y') : ((0 : ℝ), y) ∈ J.neck.source := J.source_neck.ge ⟨by simp, trivial⟩
  obtain ⟨x⟩ := ‹Nonempty S›
  have hW : Nonempty W.Space := ⟨f.symm (J.neck (0, v (.inl x, 0)))⟩
  have hW' : Nonempty W'.Space := ⟨f'.symm (J.neck (0, v (.inl x, 0)))⟩
  refine exists_isComposite_of_halves (c := fun k p => J.neck (p.1, a' k p.2)) hf hf' ?_
    (fun k y => ?_) (fun p p' h => ?_) ?_ (Trace.exists_mem_connectedComponent hΨ ha J)
  · exact disjoint_left.2 fun z (h3 : J.time z < 0) => h3.not_gt
  · exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap (ha'.isLocalDiffeomorph k y))
      (isLocalDiffeomorphAt_of_symm_contMDiffOn J.neck J.contMDiffOn_neck J.contMDiffOn_symm_neck
        (h0 _))
  · exact ha'.bijective.1 (congrArg Prod.snd (J.neck.injOn (h0 _) (h0 _) h))
  · ext z
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, mem_iUnion, mem_range]
    constructor
    · intro h3
      have h4 : J.time z = 0 := le_antisymm h3.2 h3.1
      have h5 : z ∈ J.neck.target := J.target_neck.ge (show |J.time z| < 1 by simp [h4])
      obtain ⟨⟨s, y⟩, hs, rfl⟩ := J.neck.image_source_eq_target.superset h5
      obtain rfl : s = 0 := (J.time_neck _ hs).symm.trans h4
      obtain ⟨⟨k, y⟩, rfl⟩ := ha'.bijective.2 y
      exact ⟨k, y, rfl⟩
    · rintro ⟨k, y, rfl⟩
      rw [J.time_neck _ (h0 _)]
      exact ⟨le_rfl, le_rfl⟩

include hΨ hK hq he ha in
/-- **The rest of the cylinder, closed by a ring, is the trace.** -/
theorem TubeCut.exists_isClosure_ring {L : Bordism (Fin.cons K N) (Fin.cons K N)}
    (hL : t.IsOuter a L) (J : Trace o o' u Ψ) :
    ∃ (C : Bordism N N) (R : Bordism (fun _ : Fin 1 => K) fun _ => K) (l : _) (l' : _) (c : _)
      (f : _), C.IsClosure L R l l' ∧ R.IsCylinder c ∧ C.IsEmbedded J.frame univ
        (fun i p => J.left (p.1 - far - 2, a i p.2)) (fun i p => J.left (p.1 + far + 2, a i p.2))
          f := by
  obtain ⟨f, hf⟩ := hL
  obtain ⟨r, hrs, hr1, hr2, hro, hr⟩ := J.isCylinderJoin.exists_ring hΨ hq he
  have hrp : K.metric.cylinder.IsPositive J.frame r :=
    hK.cylinder.isPositive J.isOriented hr1 hr2 fun p _ => hro p
  have hj : t.frame.IsPositive J.frame J.left := t.isOriented.isPositive J.isOriented
    J.isCylinderJoin.contMDiffOn_left J.isCylinderJoin.contMDiffOn_symm_left
      J.isCylinderJoin.preservesAt_left
  have hw (s : ℝ) (z : Circle) : ‖((Real.exp (2 * Real.pi * s) : ℝ) * z : ℂ)‖ =
      Real.exp (2 * Real.pi * s) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
  have hexit (p) (hp : p ∈ t.exit.source) : t.exit p ∈ J.left.source ∧
      J.left (t.exit p) = r (p.1 + 2, p.2) := by
    have h1 : 1 < ‖((Real.exp (2 * Real.pi * (p.1 + 2)) : ℝ) * (e p.2).2 : ℂ)‖ := by
      rw [hw, Real.one_lt_exp_iff]
      exact mul_pos Real.two_pi_pos (by linarith [((t.isCut.source_eq ()).le hp).1.1])
    rw [t.exit_apply p hp]
    exact ⟨hΨ.mem_source J.isCylinderJoin (norm_pos_iff.1 (one_pos.trans h1)) h1.ne',
      (J.isCylinderJoin.apply_eq_inl _ _ h1).symm.trans (hr (p.1 + 2, p.2)).symm⟩
  have hentry (p) (hp : p ∈ t.entry.source) : t.entry p ∈ J.left.source ∧
      J.left (t.entry p) = r (p.1 - 2, p.2) := by
    have h1 : ‖((Real.exp (2 * Real.pi * (p.1 - 2)) : ℝ) * (e p.2).2 : ℂ)‖ < 1 := by
      rw [hw, Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg Real.two_pi_pos
        (by linarith [((t.isCut.source_eq' ()).le hp).1.2])
    have h2 : ((Real.exp (2 * Real.pi * (p.1 - 2)) : ℝ) * (e p.2).2 : ℂ) ≠ 0 :=
      norm_pos_iff.1 ((hw _ _).ge.trans_lt' (Real.exp_pos _))
    rw [t.entry_apply p hp]
    exact ⟨hΨ.mem_source J.isCylinderJoin h2 h1.ne,
      (J.isCylinderJoin.apply_eq_inr _ _ h2 h1).symm.trans (hr (p.1 - 2, p.2)).symm⟩
  have hcut := J.isCylinderJoin.isCut hΨ t.isCut t.mem_inner_iff
    (fun _ x hx => t.exit.right_inv hx ▸ (hexit _ (t.exit.map_target hx)).1)
    fun _ x hx => t.entry.right_inv hx ▸ (hentry _ (t.entry.map_target hx)).1
  have hs : t.outer ⊆ J.left.source := fun x hx => J.isCylinderJoin.source_left.superset fun h1 =>
    disjoint_left.1 t.isCut.disjoint ((t.mem_inner_iff x).2 (.inl h1)) hx
  obtain ⟨φ, hφ, hφd, hφl, hφr, hφt⟩ := exists_time
  obtain ⟨b, hb, hbs, hbt, hbf⟩ := Bordism.exists_isPositive_prodMap K.metric hφ hφd
  have hbr : (b.trans r).source = univ :=
    eq_univ_of_forall fun p => ⟨hbs.ge trivial, hrs.ge trivial⟩
  have hR : (Bordism.line K).IsEmbedded J.frame
      (J.right '' {p | Real.exp (-(4 * Real.pi)) < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (4 * Real.pi)})
      (fun _ => halfEarly (t.entry.trans J.left)) (fun _ => halfLate (t.exit.trans J.left))
      (b.trans r) := by
    refine ⟨hb.trans hrp, hbr, ?_, fun i p hp => ?_, fun i p hp => ?_⟩
    · rw [← (b.trans r).image_source_eq_target, hbr, OpenPartialHomeomorph.coe_trans, image_comp,
        ← hbs, b.image_source_eq_target, hbt, hφt]
      ext z
      constructor
      · rintro ⟨⟨s, y⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        have h1 : -2 < s := h1
        have h2 : s < 2 := h2
        refine ⟨_, ⟨(Real.exp_lt_exp.2 ?_).trans_eq (hw s _).symm,
          (hw s _).trans_lt (Real.exp_lt_exp.2 ?_)⟩, (hr (s, y)).symm⟩ <;> nlinarith [Real.pi_pos]
      · rintro ⟨⟨x, w⟩, ⟨h1, h2⟩, rfl⟩
        have h0 : 0 < ‖w‖ := (Real.exp_pos _).trans h1
        refine ⟨(Real.log ‖w‖ / (2 * Real.pi), e.symm (x, direction w)), ⟨⟨?_, ?_⟩, trivial⟩, ?_⟩
        · rw [lt_div_iff₀ Real.two_pi_pos, Real.lt_log_iff_exp_lt h0]
          exact lt_of_eq_of_lt (by ring_nf) h1
        · rw [div_lt_iff₀ Real.two_pi_pos, Real.log_lt_iff_lt_exp h0]
          exact lt_of_lt_of_eq h2 (by ring_nf)
        · rw [hr, e.apply_symm_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.exp_log h0,
            norm_mul_direction]
    · have h1 := halfEarlyTime.map_source (show p.1 < 2⁻¹ by linarith)
      refine Eq.trans ?_ (hentry (halfEarlyTime p.1, p.2) ((t.isCut.source_eq' ()).ge
        ⟨⟨(neg_lt_zero.2 one_pos).trans h1.1, h1.2⟩, trivial⟩)).2.symm
      show r (b (p.1 - 1, p.2)) = _
      rw [hbf, Prod.map_apply, hφl _ (by linarith)]
      refine congrArg (fun s => r (s, p.2))
        (show -2 - (2 * (p.1 - 1))⁻¹ = (1 - p.1)⁻¹ / 2 - 2 from ?_)
      rw [mul_inv, ← neg_sub 1 p.1, inv_neg]
      ring
    · have h1 := halfLateTime.map_source (show -2⁻¹ < p.1 by linarith)
      refine Eq.trans ?_ (hexit (halfLateTime p.1, p.2) ((t.isCut.source_eq ()).ge
        ⟨⟨h1.1, h1.2.trans one_pos⟩, trivial⟩)).2.symm
      show r (b (p.1 + 1, p.2)) = _
      rw [hbf, Prod.map_apply, hφr _ (by linarith)]
      refine congrArg (fun s => r (s, p.2))
        (show 2 - (2 * (p.1 + 1))⁻¹ = -(1 + p.1)⁻¹ / 2 + 2 from ?_)
      rw [mul_inv, add_comm p.1]
      ring
  have hL : L.IsEmbedded J.frame (J.left '' t.outer)
      (consEnd (halfEarly (t.exit.trans J.left)) fun i p => J.left (p.1 - far - 2, a i p.2))
      (consEnd (halfLate (t.entry.trans J.left)) fun i p => J.left (p.1 + far + 2, a i p.2))
      (f.trans J.left) := by
    convert hf.trans hj hs using 1 <;> exact funext (Fin.cases rfl fun _ => rfl)
  obtain ⟨C, l, l', g, hC, hg⟩ := exists_isClosure_of_isCut hcut (t.isPositive_exit.trans hj)
    (t.isPositive_entry.trans hj) (fun y y' h => by
      have h1 := (hexit (0, y) ((t.isCut.source_eq ()).ge ⟨by simp, trivial⟩)).2.symm.trans
        (h.trans (hentry (0, y') ((t.isCut.source_eq' ()).ge ⟨by simp, trivial⟩)).2)
      have h2 := congrArg Prod.fst (r.injOn (hrs.ge trivial) (hrs.ge trivial) h1)
      norm_num at h2) hL hR (Trace.exists_mem_connectedComponent hΨ ha J)
  exact ⟨C, .line K, l, l', _, g, hC, Bordism.isCylinder_line K, hg⟩

end FurtherProofs.MonopoleKnot
