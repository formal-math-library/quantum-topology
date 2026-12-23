/-
Moves of space that straighten one arc without twist.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.FramingTurn
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.LooseArc
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.Thin
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.Transport

/-!
# Straightening one arc

An arc of a loose graph braid without twist is made thin, moved onto the thinned drawn arc about
its middle line, where the two differ by a map that straightens, and made thick again.  The first
move rests on the link, the coupons and the other arcs, the second also on the other drawn arcs,
the last on the link, the coupons and the other drawn arcs.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.restSet`: the link and the coupons.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.otherArcs`, `GraphBraid.otherDrawn`: the other boxes.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_arcMoves`: the three moves.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.GraphBraid

open Exact Braid Braid.ClosedBraid

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : GraphBraid P)

/-- The link and the boxes of the coupons. -/
def restSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ c, range (Q.link c)) ∪
    ⋃ c, drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) '' box

/-- The boxes of the arcs other than `a`. -/
def otherArcs (a : P.graph.Arc) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ a', ⋃ (_ : a' ≠ a), Q.arc a' '' box

/-- The boxes of the drawn arcs other than `a`. -/
def otherDrawn (a : P.graph.Arc) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ a', ⋃ (_ : a' ≠ a), drawnArc Q.word (Q.slot a') (Q.turns a') '' box

/-- A drawn coupon is continuous. -/
theorem continuous_drawnCoupon (p r : ℕ) : Continuous (drawnCoupon Q.slots p r) := by
  unfold drawnCoupon spacePoint pagePos
  exact (contDiff_cyl (f := fun q : ℝ × ℝ × ℝ => _) (by
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    fun_prop) (by fun_prop)).continuous

/-- The rest is compact. -/
theorem isCompact_restSet : IsCompact Q.restSet :=
  (isCompact_iUnion fun c => (Q.link.periodic c).compact_of_continuous Real.two_pi_pos.ne'
    (Q.link.contDiff c).continuous).union
    (isCompact_iUnion fun _ => Exact.isCompact_box.image (Q.continuous_drawnCoupon _ _))

/-- The other arcs form a closed set. -/
theorem isClosed_otherArcs (a : P.graph.Arc) : IsClosed (Q.otherArcs a) := by
  refine isClosed_iUnion_of_finite fun a' => isClosed_iUnion_of_finite fun _ => ?_
  obtain ⟨U, -, hbU, hs, -⟩ := Q.isSpaceBox_arc a'
  exact (Exact.isCompact_box.image_of_continuousOn (hs.continuousOn.mono hbU)).isClosed

/-- The other drawn arcs form a closed set. -/
theorem isClosed_otherDrawn (a : P.graph.Arc) : IsClosed (Q.otherDrawn a) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    (Exact.isCompact_box.image (contDiff_drawnArc _ _ _).continuous).isClosed

/-- Between its ends an arc is off the rest. -/
theorem arc_notMem_restSet (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (h0 : 0 < q.2.1)
    (h1 : q.2.1 < 1) : Q.arc a q ∉ Q.restSet := by
  rintro (h | h) <;> obtain ⟨c, hc⟩ := mem_iUnion.1 h
  · obtain ⟨t, ht⟩ := hc
    exact ((Q.arc_eq a).self_of_nhdsSet q hq).1 c t ht
  · obtain ⟨q', hq', e⟩ := hc
    exact Q.arc_ne_drawnCoupon hq h0 h1 hq' e.symm

/-- Between its ends a drawn arc is off the rest. -/
theorem drawnArc_notMem_restSet (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (h0 : 0 < q.2.1)
    (h1 : q.2.1 < 1) : drawnArc Q.word (Q.slot a) (Q.turns a) q ∉ Q.restSet := by
  rintro (h | h) <;> obtain ⟨c, hc⟩ := mem_iUnion.1 h
  · obtain ⟨t, ht⟩ := hc
    rw [Q.link_eq] at ht
    exact drawnArc_ne_drawnLoop Q.word (Q.componentSlot_off c a) _ (box_subset_arcDomain hq) t
      ht.symm
  · obtain ⟨q', hq', e⟩ := hc
    have hp := portStart_add_size_le P c
    have hs := Q.first_add_ports
    exact drawnArc_ne_drawnCoupon Q.word Q.turns_pos Q.turns_between (P.graph.size_pos c)
      (by omega) (fun m hm1 hm2 => Q.exists_slot_eq (by omega) (by omega)) a hq h0 h1 hq' e.symm

/-- An arc is off the boxes of the others. -/
theorem arc_notMem_otherArcs (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    Q.arc a q ∉ Q.otherArcs a := by
  intro h
  simp only [otherArcs, mem_iUnion] at h
  obtain ⟨a', ha', q', hq', e⟩ := h
  exact ha' (Q.arc_eq_imp hq' hq e)

/-- A drawn arc is off the boxes of the others. -/
theorem drawnArc_notMem_otherDrawn (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    drawnArc Q.word (Q.slot a) (Q.turns a) q ∉ Q.otherDrawn a := by
  intro h
  simp only [otherDrawn, mem_iUnion] at h
  obtain ⟨a', ha', q', hq', e⟩ := h
  exact ha' (drawnArc_eq_imp Q.word Q.slot_injective Q.turns_pos Q.turns_between
    (box_subset_arcDomain hq') (box_subset_arcDomain hq) e).1

/-- The dimensions agree. -/
theorem finrank_box_eq : Module.finrank ℝ (ℝ × ℝ × ℝ) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  simp [Module.finrank_prod]

/-- The coordinates of an arc in those of the drawn arc, about the middle line. -/
theorem exists_relativeMap (a : P.graph.Arc) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτd : ∀ t, 0 < deriv τ t) (hτm : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1)
    (hτe : ∀ t ∈ Icc (0 : ℝ) 1,
      Q.arc a (1 / 2, t, 0) = drawnArc Q.word (Q.slot a) (Q.turns a) (1 / 2, τ t, 0))
    {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2.2 ∈ Icc (-1 : ℝ) 1 →
      (|q.2.1| < δ ∨ |q.2.1 - 1| < δ) → Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) q)
    (hδ2 : δ ≤ 1 / 16) (htw : Q.HasTwist a 0) :
    ∃ (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (N : Set (ℝ × ℝ × ℝ)), IsOpen N ∧
      (∀ t ∈ Icc (0 : ℝ) 1, midLine t ∈ N) ∧ ContDiffOn ℝ ∞ G N ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (midLine t) = midLine (τ t)) ∧
      (∀ q ∈ N, q.2.1 ∉ Icc δ (1 - δ) → G q = q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ G (midLine t))) ∧
      IsTurnNumber (fun t => framingPart (fderiv ℝ G (midLine t))) 0 ∧
      ∀ q ∈ N, Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) (G q) := by
  obtain ⟨U, hU, hbU, hs, -, hd⟩ := exists_domain_spaceBox (Q.isSpaceBox_arc a)
  set D := drawnArc Q.word (Q.slot a) (Q.turns a) with hDdef
  have hDs : ContDiff ℝ ∞ D := contDiff_drawnArc _ _ _
  have hDi : InjOn D arcDomain := fun x hx y hy e => (drawnArc_eq_imp Q.word Q.slot_injective
    Q.turns_pos Q.turns_between (a := a) (a' := a) hx hy e).2
  obtain ⟨hDo, g, hg, hgD⟩ := exists_inverse_of_injective_fderiv finrank_box_eq isOpen_arcDomain
    hDs.contDiffOn hDi fun x hx => injective_fderiv_drawnArc _ _ (Q.turns_pos a) hx
  set V := Ioo (0 : ℝ) 1 ×ˢ Ioo (-δ) (1 + δ) ×ˢ Ioo (-1 : ℝ) 1
  have hUV : IsOpen (U ∩ V) := hU.inter (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  set N := (U ∩ V) ∩ Q.arc a ⁻¹' (D '' arcDomain) with hN
  have hNo : IsOpen N :=
    (hs.continuousOn.mono inter_subset_left).isOpen_inter_preimage hUV hDo
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, midLine t ∈ box := fun t ht =>
    ⟨by norm_num [midLine], ht, by norm_num [midLine]⟩
  have hNl : ∀ t ∈ Icc (0 : ℝ) 1, midLine t ∈ N := fun t ht =>
    ⟨⟨hbU (hmid t ht), by norm_num [midLine], ⟨by simp [midLine]; linarith [ht.1],
      by simp [midLine]; linarith [ht.2]⟩, by norm_num [midLine]⟩,
      ⟨_, box_subset_arcDomain (hmid _ (hτm t ht)), (hτe t ht).symm⟩⟩
  let G := fun q => g (Q.arc a q)
  have hG : ContDiffOn ℝ ∞ G N :=
    hg.comp (hs.mono (inter_subset_left.trans inter_subset_left)) fun q hq => hq.2
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, G (midLine t) = midLine (τ t) := fun t ht => by
    show g (Q.arc a (1 / 2, t, 0)) = _
    rw [hτe t ht]
    exact hgD _ (box_subset_arcDomain (hmid _ (hτm t ht)))
  have hGend : ∀ q ∈ N, q.2.1 ∉ Icc δ (1 - δ) → G q = q := fun q hq hout => by
    obtain ⟨⟨-, hs1, ⟨ht1, ht2⟩, hz1⟩, -⟩ := hq
    have hor : |q.2.1| < δ ∨ |q.2.1 - 1| < δ := by
      rcases not_and_or.1 hout with h | h <;> rw [not_le] at h
      · exact Or.inl (abs_lt.2 ⟨ht1, h⟩)
      · exact Or.inr (abs_lt.2 ⟨by linarith, by linarith⟩)
    show g (Q.arc a q) = q
    rw [hend q (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self hz1) hor]
    exact hgD _ ⟨⟨by linarith [hs1.1], by linarith [hs1.2]⟩, ⟨by linarith, by linarith⟩,
      by linarith [hz1.1], by linarith [hz1.2]⟩
  have hAG : ∀ q ∈ N, Q.arc a q = D (G q) := fun q hq => by
    obtain ⟨y, hy, e⟩ := hq.2
    show _ = D (g (Q.arc a q))
    rw [← e, hgD y hy]
  have hGd : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt G (fderiv ℝ G (midLine t)) (midLine t) := fun t ht =>
    ((hG.contDiffAt (hNo.mem_nhds (hNl t ht))).differentiableAt (by simp)).hasFDerivAt
  have hchain : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (Q.arc a) (midLine t) =
      (fderiv ℝ D (midLine (τ t))).comp (fderiv ℝ G (midLine t)) := fun t ht => by
    refine HasFDerivAt.fderiv ?_
    have h := ((hDs.differentiable (by simp)) (G (midLine t))).hasFDerivAt.comp _ (hGd t ht)
    rw [hline t ht] at h
    exact h.congr_of_eventuallyEq (eventually_of_mem (hNo.mem_nhds (hNl t ht)) hAG)
  refine ⟨G, N, hNo, hNl, hG, hline, hGend, fun t ht x y e => hd _ (hbU (hmid t ht))
    (by rw [hchain t ht]; simp [e]), ?_, hAG⟩
  -- the turn number
  have hid : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc δ (1 - δ) →
      fderiv ℝ G (midLine t) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun t ht hout => by
    have hev : G =ᶠ[𝓝 (midLine t)] id := eventually_of_mem
      ((hNo.inter ((isClosed_Icc (a := δ) (b := 1 - δ)).isOpen_compl.preimage
        (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop))).mem_nhds ⟨hNl t ht, hout⟩)
      fun q hq => hGend q hq.1 hq.2
    rw [hev.fderiv_eq, fderiv_id]
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => Q.arc a (1 / 2, s, 0)) t =
      deriv τ t • deriv (fun s => D (midLine s)) (τ t) := fun t ht => by
    have h1 : DifferentiableAt ℝ (fun s => Q.arc a (1 / 2, s, 0)) t :=
      ((hs.contDiffAt (hU.mem_nhds (hbU (hmid t ht)))).differentiableAt (by simp)).comp t
        (hasDerivAt_midLine_comp (hasDerivAt_id t)).differentiableAt
    refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1.hasDerivAt.hasDerivWithinAt ?_
    have h2 : HasDerivAt (fun s => D (midLine s)) (deriv (fun s => D (midLine s)) (τ t)) (τ t) :=
      (((hDs.differentiable (by simp)) _).comp _
        (hasDerivAt_midLine_comp (hasDerivAt_id (τ t))).differentiableAt).hasDerivAt
    exact (h2.scomp t ((hτ.differentiable (by simp)) t).hasDerivAt).hasDerivWithinAt.congr_of_mem
      (fun s hs' => hτe s hs') ht
  refine isTurnNumber_section_of_isTurnNumber Q.word (Q.slot a) (Q.turns_pos a) (σ := τ)
    (s := deriv τ) (u := fun t => fderiv ℝ G (midLine t) (0, 0, 1)) hτ.continuous.continuousOn
    (hτ.continuous_deriv (by simp)).continuousOn
    ((((hG.continuousOn_fderiv_of_isOpen hNo (by simp)).clm_apply continuousOn_const)).comp
      continuous_midLine.continuousOn hNl) (fun t _ => hτd t)
    (by rw [hid 0 (by norm_num) fun h => by linarith [h.1]]; rfl)
    (by rw [hid 1 (by norm_num) fun h => by linarith [h.2]]; rfl)
    (htw.congr (fun _ _ => one_pos) fun t ht => ?_)
  beta_reduce
  rw [Complex.ofReal_one, one_mul, hvel t ht,
    show fderiv ℝ (Q.arc a) (1 / 2, t, 0) = fderiv ℝ (Q.arc a) (midLine t) from rfl, hchain t ht]
  rfl

/-- **The three moves of one arc.** -/
theorem exists_arcMoves (hQ : Q.IsLoose) {a : P.graph.Arc} (htw : Q.HasTwist a 0) :
    ∃ S M E, IsMoveIn (Q.restSet ∪ Q.otherArcs a)ᶜ S ∧
      IsMoveIn (Q.restSet ∪ Q.otherArcs a ∪ Q.otherDrawn a)ᶜ M ∧
      IsMoveIn (Q.restSet ∪ Q.otherDrawn a)ᶜ E ∧
      ∀ q ∈ box, S 1 (Q.arc a q) ∈ Q.arc a '' box ∧
        M 1 (S 1 (Q.arc a q)) ∈ drawnArc Q.word (Q.slot a) (Q.turns a) '' box ∧
        E 1 (M 1 (S 1 (Q.arc a q))) = drawnArc Q.word (Q.slot a) (Q.turns a) q := by
  obtain ⟨δ₀, hδ₀, hend⟩ := Q.exists_arc_eq_drawnArc
  set δ := min δ₀ (1 / 16) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 16 := min_le_right _ _
  have hend' : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2.2 ∈ Icc (-1 : ℝ) 1 →
      (|q.2.1| < δ ∨ |q.2.1 - 1| < δ) → Q.arc a q = drawnArc Q.word (Q.slot a) (Q.turns a) q :=
    fun q h1 h2 h => hend a q h1 h2
      (h.imp (fun h => h.trans_le (min_le_left _ _)) fun h => h.trans_le (min_le_left _ _))
  obtain ⟨τ, hτ, hτd, hτ0, hτ1, hτe⟩ := hQ a
  have hτi : StrictMono τ := strictMono_of_deriv_pos hτd
  have hτm : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hτ0 ▸ hτi.monotone ht.1, hτ1 ▸ hτi.monotone ht.2⟩
  obtain ⟨G, N, hN, hNl, hG, hline, hGend, hGinj, hGtw, hAG⟩ :=
    Q.exists_relativeMap a hτ hτd hτm hτe hδ hend' hδ2 htw
  obtain ⟨U, hU, hbU, hs, hi, hd⟩ := exists_domain_spaceBox (Q.isSpaceBox_arc a)
  set D := drawnArc Q.word (Q.slot a) (Q.turns a) with hDdef
  have hDs : ContDiff ℝ ∞ D := contDiff_drawnArc _ _ _
  have hDi : InjOn D arcDomain := fun x hx y hy e => (drawnArc_eq_imp Q.word Q.slot_injective
    Q.turns_pos Q.turns_between (a := a) (a' := a) hx hy e).2
  have hDd : ∀ x ∈ arcDomain, Injective (fderiv ℝ D x) := fun x hx =>
    injective_fderiv_drawnArc _ _ (Q.turns_pos a) hx
  -- the middle
  set Zm := Q.restSet ∪ Q.otherArcs a ∪ Q.otherDrawn a with hZm
  have hZmc : IsClosed Zm := (Q.isCompact_restSet.isClosed.union (Q.isClosed_otherArcs a)).union
    (Q.isClosed_otherDrawn a)
  set Om := (arcDomain ∩ D ⁻¹' Zmᶜ) ∩ {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo (δ / 8) (1 - δ / 8)} with hOm
  have hOmo : IsOpen Om := (isOpen_arcDomain.inter
    (hZmc.isOpen_compl.preimage hDs.continuous)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hOml : ∀ t ∈ Icc (δ / 4) (1 - δ / 4), midLine t ∈ Om := fun t ht => by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb : midLine t ∈ box :=
      ⟨by norm_num [midLine], Ioo_subset_Icc_self ht', by norm_num [midLine]⟩
    refine ⟨⟨box_subset_arcDomain hb, ?_⟩, ⟨by simp [midLine]; linarith [ht.1],
      by simp [midLine]; linarith [ht.2]⟩⟩
    obtain ⟨s, hs', hst⟩ := intermediate_value_Icc zero_le_one hτ.continuous.continuousOn
      (show t ∈ Icc (τ 0) (τ 1) by rw [hτ0, hτ1]; exact Ioo_subset_Icc_self ht')
    have hA : Q.arc a (midLine s) = D (midLine t) := by
      rw [show Q.arc a (midLine s) = _ from hτe s hs', hst]; rfl
    rintro ((h | h) | h)
    · exact Q.drawnArc_notMem_restSet a hb ht'.1 ht'.2 h
    · exact Q.arc_notMem_otherArcs a (q := midLine s)
        ⟨by norm_num [midLine], hs', by norm_num [midLine]⟩ (hA ▸ h)
    · exact Q.drawnArc_notMem_otherDrawn a hb h
  obtain ⟨Φm, hΦm, hΦm1⟩ :=
    exists_isMoveIn_eq hδ hN hNl hG hτ hτd hline hGend hGinj hGtw hOmo hOml
  obtain ⟨Hm, hHm, hHmD⟩ := hΦm.exists_transport finrank_box_eq
    (inter_subset_left.trans inter_subset_left) isOpen_arcDomain hDs.contDiffOn hDi hDd
  obtain ⟨M, hM, hMl, -⟩ := hHm.exists_reverse
  obtain ⟨V, hV, hlV, hVp⟩ := mem_nhdsSet_iff_exists.1 hΦm1
  obtain ⟨ρ, hρ, hρV⟩ := exists_lineTube_subset ((hV.inter hN).inter isOpen_arcDomain)
    (a := 0) (b := 1) fun t ht => ⟨⟨hlV (mem_image_of_mem _ ht), hNl t ht⟩,
      box_subset_arcDomain ⟨by norm_num [midLine], ht, by norm_num [midLine]⟩⟩
  -- thin
  set Zs := Q.restSet ∪ Q.otherArcs a with hZs
  set Ze := Q.restSet ∪ Q.otherDrawn a with hZe
  have hZsc : IsClosed Zs := Q.isCompact_restSet.isClosed.union (Q.isClosed_otherArcs a)
  have hZec : IsClosed Ze := Q.isCompact_restSet.isClosed.union (Q.isClosed_otherDrawn a)
  set Os := ((U ∩ arcDomain) ∩ Q.arc a ⁻¹' Zsᶜ) ∩ D ⁻¹' Zeᶜ with hOs
  have hOso : IsOpen Os := ((hs.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hU.inter isOpen_arcDomain) hZsc.isOpen_compl).inter
    (hZec.isOpen_compl.preimage hDs.continuous)
  have hOsb : ∀ q ∈ box, q.2.1 ∈ Icc (δ / 8 / 2) (1 - δ / 8 / 2) → q ∈ Os := fun q hq ht => by
    have h0 : 0 < q.2.1 := by linarith [ht.1]
    have h1 : q.2.1 < 1 := by linarith [ht.2]
    refine ⟨⟨⟨hbU hq, box_subset_arcDomain hq⟩, ?_⟩, ?_⟩
    · rintro (h | h)
      exacts [Q.arc_notMem_restSet a hq h0 h1 h, Q.arc_notMem_otherArcs a hq h]
    · rintro (h | h)
      exacts [Q.drawnArc_notMem_restSet a hq h0 h1 h, Q.drawnArc_notMem_otherDrawn a hq h]
  obtain ⟨Φs, hΦs, hΦst, hΦsb, hΦsρ⟩ :=
    exists_isMoveIn_thin (δ := δ / 8) (by positivity) (by linarith) hρ hOso hOsb
  obtain ⟨S, hS, hSA⟩ := hΦs.exists_transport finrank_box_eq
    (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)) hU hs hi hd
  obtain ⟨He, hHe, hHeD⟩ := hΦs.exists_transport finrank_box_eq
    (inter_subset_left.trans (inter_subset_left.trans inter_subset_right)) isOpen_arcDomain
    hDs.contDiffOn hDi hDd
  obtain ⟨E, hE, hEl, -⟩ := hHe.exists_reverse
  refine ⟨S, M, E, hS.mono ?_, hM.mono ?_, hE.mono ?_, fun q hq => ?_⟩
  · exact image_subset_iff.2 fun x hx => hx.1.2
  · exact image_subset_iff.2 fun x hx => hx.1.2
  · exact image_subset_iff.2 fun x hx => hx.2
  have hp : Φs 1 q ∈ box := hΦsb 1 hq
  have hM1 : M 1 (Q.arc a (Φs 1 q)) = D (Φs 1 q) := by
    set p := Φs 1 q with hpdef
    have hpt : p.2.1 = q.2.1 := hΦst 1 q
    have hpd := box_subset_arcDomain hp
    by_cases ht : q.2.1 ∈ Icc (δ / 8) (1 - δ / 8)
    · obtain ⟨⟨hpV, hpN⟩, -⟩ := hρV (show p ∈ lineTube ρ 0 1 from
        ⟨(hΦsρ q hq ht).le, by rw [hpt]; exact hq.2.1⟩)
      rw [hAG p hpN, ← show Φm 1 p = G p from hVp hpV, ← hHmD 1 p hpd, hMl]
    · have hor : |q.2.1| < δ ∨ |q.2.1 - 1| < δ := by
        obtain ⟨h0, h1⟩ := hq.2.1
        rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
        · exact Or.inl (abs_lt.2 ⟨by linarith, by linarith⟩)
        · exact Or.inr (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hend' p hp.1 hp.2.2 (by rw [hpt]; exact hor)]
      have hfix : Hm 1 (D p) = D p := by
        rw [hHmD 1 p hpd, hΦm.eq_self (fun h => ht ⟨?_, ?_⟩) 1]
        · have := h.2.1; rw [hpt] at this; exact this.le
        · have := h.2.2; rw [hpt] at this; exact this.le
      conv_lhs => rw [← hfix]
      exact hMl _
  rw [hSA 1 q (hbU hq)]
  refine ⟨mem_image_of_mem _ hp, by rw [hM1]; exact mem_image_of_mem _ hp, ?_⟩
  rw [hM1, ← hHeD 1 q (box_subset_arcDomain hq), hEl]

end FieldTheoryResults.SurgeryHQFT.GraphBraid

end
