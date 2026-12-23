/-
The cylinder over slices and its join, cut along the boundaries of the tubes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Cuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RingCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TwoTubes

/-!
# The cuts along the tubes

The slits in the cylinder over the slices lie in two tubes.  The part outside these tubes is the
same in the cylinder and in its join, with its ends and with the line.

## Main result

* `FurtherProofs.InstantonKnot.SliceCrossing.nonempty_tubeCut`: the cuts.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

open InstantonKnot.Join

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice}

/-- The empty family may be added to the slices. -/
private theorem isDivision_rec (C : SliceCrossing N N') : IsDivision (N := Sum.elim noSlice N)
    C.sourceOrientation (Sum.rec (fun k => k.elim) C.slice) where
  isLocalDiffeomorph := Sum.rec (fun k => k.elim) C.isDivision.isLocalDiffeomorph
  preserves := Sum.rec (fun k => k.elim) C.isDivision.preserves
  bijective := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨k | i, x⟩ ⟨k' | i', x'⟩ h
      · exact k.elim
      · exact k.elim
      · exact k'.elim
      · have h1 := @C.isDivision.bijective.1 ⟨i, x⟩ ⟨i', x'⟩ h
        cases h1
        rfl
    · obtain ⟨⟨i, x⟩, rfl⟩ := C.isDivision.bijective.2 y
      exact ⟨⟨.inr i, x⟩, rfl⟩

/-- Sets at early and late times are disjoint from sets between them. -/
private theorem pairwise_disjoint {M η κ : Type*} {A : η → Set M} {B : κ → Set M} (t : M → ℝ)
    (hA : Pairwise (onFun Disjoint A)) (hB : Pairwise (onFun Disjoint B))
    (h : ∀ i, ∀ x ∈ A i, |t x| < far) (h' : ∀ k, ∀ x ∈ B k, far < |t x|) :
    Pairwise (onFun Disjoint (Sum.elim A B)) := by
  rintro (i | i) (j | j) hij
  · exact hA (ne_of_apply_ne _ hij)
  · exact disjoint_left.2 fun x hx hx' => (h i x hx).not_gt (h' j x hx')
  · exact disjoint_right.2 fun x hx hx' => (h j x hx).not_gt (h' i x hx')
  · exact hB (ne_of_apply_ne _ hij)

private theorem norm_fold_lt {w : ℂ} (h : 1 < ‖w‖) (h' : ‖w‖ < far) : ‖fold w‖ < far := by
  have h1 : ‖fold w‖ = ‖w - w⁻¹‖ / 2 := by rw [fold, norm_div, Complex.norm_ofNat]
  have h2 := norm_sub_le w w⁻¹
  rw [norm_inv] at h2
  linarith [inv_le_one_of_one_le₀ h.le]

/-- **The cylinder and the join are cut along the boundaries of the tubes.** -/
theorem nonempty_tubeCut {C : SliceCrossing N N'} (J : C.Join) : Nonempty (TubeCut J) := by
  obtain ⟨s₀⟩ := C.nonempty_surface
  have h0 : 0 ≤ far := (Real.exp_pos _).le
  obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented (realLine.prod C.sourceOrientation) (n := 4)
    (by simp) four_pos
  obtain ⟨n, U, V, hc, hd, hU, hn⟩ := C.isCrossing.exists_isCut C.isMappingTorusMap
    C.productEquiv_apply
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) (ℝ × C.Source))
  have hN : ∀ i, (Sum.elim noSlice N i).bundle.IsOfLine fun y =>
      C.line (Sum.rec (motive := fun i => (Sum.elim noSlice N i).Space → C.Source)
        (fun k => k.elim) C.slice i y) := Sum.rec (fun k => k.elim) C.isOfLine
  obtain ⟨e, e', he, hin, hout⟩ := (isTimed_refl C.sourceOrientation far).exists_isLineSpace h0
    C.isDivision_rec C.isDivision_rec hT (P := fun p => C.line p.2)
    ⟨fun a b => (C.isLineField.contMDiff a b).comp contMDiff_snd,
      fun p => C.isLineField.exists_projectsOnto p.2⟩ (L := C.line) (fun _ _ => rfl) hN hN
  obtain ⟨f, f', hf, hin', hout'⟩ := J.isTimed.exists_isLineSpace h0 C.isDivision_rec
    C.isDivision_rec J.isOriented J.isLineField (L := C.line)
    (fun p hp => J.line_left p (J.isTimed.mem_source p hp)) hN hN
  -- the necks in the coordinates of the tubes
  have h4 : Real.exp (4 * Real.pi) < far := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
  have hw (b : Bool) (p) (hp : p ∈ (n b).source) :
      1 < ‖((Real.exp (2 * Real.pi * (p.1 + 2)) : ℝ) * (C.productEquiv p.2).2 : ℂ)‖ ∧
        ‖((Real.exp (2 * Real.pi * (p.1 + 2)) : ℝ) * (C.productEquiv p.2).2 : ℂ)‖ < far := by
    have h1 : p.1 ∈ Ioo (-1) 1 := ((hc.source_eq b).subset hp).1
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_lt_exp_iff, far, Real.exp_lt_exp]
    constructor <;> nlinarith [h1.1, h1.2, Real.pi_pos]
  have hns (b : Bool) : (n b).target ⊆ J.left.source := fun q hq => by
    have h1 := (n b).map_target hq
    rw [← (n b).right_inv hq, ((hn b).2.2.2 _ h1).2]
    exact C.isCrossing.mem_source J.isCylinderJoin (norm_pos_iff.1 (one_pos.trans (hw b _ h1).1))
      (hw b _ h1).1.ne'
  have hline (b : Bool) (p) (hp : p ∈ (n b).source) :
      C.line (n b p).2 = C.surfaceLine (C.productEquiv p.2).1 := by
    rw [((hn b).2.2.2 p hp).2]
    exact C.line_collar b _ _ ((Complex.abs_re_le_norm _).trans
      (norm_fold_lt (hw b p hp).1 (hw b p hp).2).le)
  have hm (b : Bool) : IsLineMark T (fun p => C.line p.2) C.product (n b) :=
    ⟨(MetricFrame.IsOriented.cylinder C.product.isOriented).isPositive hT (hn b).2.1 (hn b).2.2.1
      fun p hp => ((hn b).2.2.2 p hp).1, _, C.isOfLine_product, hline b⟩
  have hJ : T.IsPositive J.frame J.left := hT.isPositive J.isOriented
    J.isCylinderJoin.contMDiffOn_left J.isCylinderJoin.contMDiffOn_symm_left
    J.isCylinderJoin.preservesAt_left
  -- the part outside the tubes
  have hV (p : ℝ × C.Source) (hp : far < |p.1|) : p ∈ V := by
    rcases hc.mem_or p with h | h | ⟨b, y, rfl⟩ | ⟨k, -⟩
    · rcases (hU p).1 h with ⟨q, hq, rfl⟩ | ⟨b, s, w, h1, h2, rfl⟩
      · exact absurd (hp.trans_le hq.2) Join.one_lt_far.not_gt
      · exact absurd (hp.trans_le (Complex.abs_im_le_norm _)) (norm_fold_lt h1 (h2.trans h4)).not_gt
    · exact h
    · exact absurd ((hn b).1 _ ((n b).map_source ((hc.source_eq b).superset ⟨by simp, trivial⟩)))
        hp.not_gt
    · exact k.elim
  have hVs : V ⊆ J.left.source := fun q hq => J.isCylinderJoin.source_left.superset fun h1 =>
    disjoint_left.1 hc.disjoint ((hU q).2 (.inl h1)) hq
  have hmem (b : Bool) (s : C.Surface) (w : ℂ) (h : Real.exp (4 * Real.pi) < ‖w‖) :
      collarTube C.collar (copy b s, fold w) ∈ V := by
    have hinj := (isTubePair_collarTube C.isCrossing.isReglued.isOpenEmbedding_source
      C.isCrossing.source_inl C.isCrossing.source_inr).isOpenEmbedding.injective
    have h1 : 1 < ‖w‖ := (Real.one_lt_exp_iff.2 (by positivity)).trans h
    have h2 {q : C.Surface ⊕ C.Surface} {w' : ℂ} (hw' : 1 < ‖w'‖)
        (hq : collarTube C.collar (q, fold w') = collarTube C.collar (copy b s, fold w)) :
        w' = w := by
      refine ((fold_eq_fold_iff (norm_pos_iff.1 (one_pos.trans hw')) (norm_pos_iff.1
        (one_pos.trans h1))).1 (congrArg Prod.snd (hinj hq))).resolve_right fun h3 => ?_
      rw [h3, norm_neg, norm_inv] at hw'
      exact hw'.not_ge (inv_le_one_of_one_le₀ h1.le)
    rcases hc.mem_or (collarTube C.collar (copy b s, fold w)) with h' | h' | ⟨b', y, h'⟩ | ⟨k, -⟩
    · rcases (hU _).1 h' with ⟨q, hq, h3⟩ | ⟨b', s', w', h3, h5, h6⟩
      · rw [hinj h3] at hq
        exact absurd ((fold_mem_slit_iff (norm_pos_iff.1 (one_pos.trans h1))).1 hq) h1.ne'
      · exact absurd (h2 h3 h6 ▸ h5) h.not_gt
    · exact h'
    · have h3 : ((0 : ℝ), y) ∈ (n b').source := (hc.source_eq b').superset ⟨by simp, trivial⟩
      rw [((hn b').2.2.2 _ h3).2] at h'
      have h5 := congrArg norm (h2 (hw b' _ h3).1 h')
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h5
      refine absurd h5 (ne_of_lt (lt_of_eq_of_lt ?_ h))
      ring_nf
    · exact k.elim
  -- the ends
  have hearly {x : ℝ} (hx : x < 0) : far < |x - far| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hlate {x : ℝ} (hx : 0 < x) : far < |x + far| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hend (i : Empty ⊕ ι) (x) (hx : x ∈ (e i).target) : far < |x.1| := by
    rw [← (e i).right_inv hx, hin]
    exact hearly ((he.source_incoming i).subset ((e i).map_target hx))
  have hend' (i : Empty ⊕ ι) (x) (hx : x ∈ (e' i).target) : far < |x.1| := by
    rw [← (e' i).right_inv hx, hout]
    exact hlate ((he.source_outgoing i).subset ((e' i).map_target hx))
  have hjoin (i : Empty ⊕ ι) (z) (hz : z ∈ (f i).target) : ∃ q, far < |q.1| ∧ J.left q = z :=
    ⟨_, hearly ((hf.source_incoming i).subset ((f i).map_target hz)),
      (hin' i _).symm.trans ((f i).right_inv hz)⟩
  have hjoin' (i : Empty ⊕ ι) (z) (hz : z ∈ (f' i).target) : ∃ q, far < |q.1| ∧ J.left q = z :=
    ⟨_, hlate ((hf.source_outgoing i).subset ((f' i).map_target hz)),
      (hout' i _).symm.trans ((f' i).right_inv hz)⟩
  have htime {z : J.Space} (h : ∃ q, far < |q.1| ∧ J.left q = z) : far < |J.time z| := by
    obtain ⟨q, hq, rfl⟩ := h
    rwa [J.isCylinderJoin.time_left q (J.isTimed.mem_source q hq)]
  have hVn : V.Nonempty := ⟨(far + 1, C.collar (copy true s₀, 0)), hV _ (by
    rw [add_comm]
    exact hlate one_pos)⟩
  refine ⟨⟨T, hT, n, U, V, e, e', f, f', ⟨he, hc, ⟨_, (hU _).2 (.inl ⟨(copy true s₀, 0), ⟨rfl, by
      simp⟩, rfl⟩)⟩, hVn, hm, pairwise_disjoint Prod.fst hd he.disjoint (fun b => (hn b).1)
        (Sum.rec hend hend'), nofun, fun i x hx => hV x (hend _ x hx), nofun,
      fun i x hx => hV x (hend' _ x hx)⟩,
    ⟨hf, ?_, ⟨_, (s₀, 1), ⟨?_, ?_⟩, rfl⟩, hVn.image _,
      fun b => ⟨(hm b).isPositive.trans hJ, _, C.isOfLine_product, fun p hp =>
        (J.line_left _ hp.2).trans (hline b p hp.1)⟩, pairwise_disjoint J.time ?_ hf.disjoint ?_
        (Sum.rec (fun i z hz => htime (hjoin i z hz)) fun i z hz => htime (hjoin' i z hz)), nofun,
      fun i z hz => (hjoin _ z hz).imp fun q hq => ⟨hV q hq.1, hq.2⟩, nofun,
      fun i z hz => (hjoin' _ z hz).imp fun q hq => ⟨hV q hq.1, hq.2⟩⟩,
    fun i => hin (.inr i), fun i => hout (.inr i), fun i => hin' (.inr i), fun i => hout' (.inr i),
    fun b p hp => ((hn b).2.2.2 p hp).2, hVs, hV, hmem⟩⟩
  · convert J.isCylinderJoin.isCut C.isCrossing hc hU hns nofun using 1
    rfl
  · exact (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])).trans_eq norm_one.symm
  · exact norm_one.trans_lt (Real.one_lt_exp_iff.2 (by positivity))
  · exact fun b b' hb => disjoint_left.2 fun z hz hz' => disjoint_left.1 (hd hb) hz.2 hz'.2
  · intro b z hz
    rw [← J.left.right_inv hz.1, J.isCylinderJoin.time_left _ (J.left.map_target hz.1)]
    exact (hn b).1 _ hz.2

end FurtherProofs.InstantonKnot.SliceCrossing
