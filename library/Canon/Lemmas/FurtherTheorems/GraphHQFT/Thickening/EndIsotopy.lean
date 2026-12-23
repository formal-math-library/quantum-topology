/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.EndPatch
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.GraphIsotopy

/-!
# Isotopies of an end of a coloured graph

An isotopy of a coloured surface that keeps the marks is extended to the manifold of which the
surface is an end.  The extension is an automorphism of the coloured graph that carries every track
to itself.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_iso_moved`: the automorphism.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory TensorCat Clasper Manifold HQFT
  RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredSurface.EndIso

open FurtherTheorems.GraphHQFT.Thickening
open FurtherTheorems.GraphHQFT (isClosed_image_of_isThick isCompact_box box_subset_within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {ψ : SupportedIsotopy (𝓡 2) M.M}
  (r : M.EndIso P o)

/-- A family of diffeomorphisms that extends an isotopy of an end. -/
theorem exists_family (h : M.KeepsMarks ψ) :
    ∃ Φ : ℝ → P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P.space.W,
      (∀ u, P.space.orientation.IsPreserving P.space.orientation (Φ u)) ∧
      Continuous (fun p : ℝ × P.space.W => Φ p.1 p.2) ∧ (∀ w, Φ 0 w = w) ∧
      (∀ u m, Φ u (r.toFun m) = r.toFun (ψ.toFun u m)) ∧
      (∀ u m, Φ u (endIncl P.space (!o) m) = endIncl P.space (!o) m) ∧
      (∀ u, ∀ w ∈ P.points, Φ u w = w) ∧
      (∀ u e, ∀ z ∈ Icc (0 : ℝ) 1,
        Φ u (P.graph.rise e (1 / 2, 1 / 2) z) = P.graph.rise e (1 / 2, 1 / 2) z) ∧
      ∀ u e, ∀ p ∈ P.graph.face e, Φ u (P.graph.rise e p 0) = P.graph.rise e p 0 ∧
        SameRay ℝ (velocity (P.graph.rise e p)) (velocity fun z => Φ u (P.graph.rise e p z)) := by
  have := M.finite_marks.to_subtype
  let A : M.marks → ℝ × ℝ × ℝ → P.space.W := fun a => P.graph.arc (r.tip a).1 ∘ endHalf (r.tip a).2
  have hA : ∀ a, IsThick P.space {(r.tip a).2} (A a) := fun a =>
    isThick_endHalf (P.graph.isThick_arc _) (r.tip_notMem a)
  have hAd : Pairwise fun a b => Disjoint (face (A a) (r.tip a).2 '' tile)
      (face (A b) (r.tip b).2 '' tile) := fun a b hab =>
    disjoint_endHalf P.graph (r.injective_tip.ne hab)
  obtain ⟨c, ε, hε, hc, hci, hc₀, hcA⟩ := exists_collar_faces hA hAd r.contMDiff r.injective
    r.mem_boundary r.injective_mfderiv
  -- the part that stays
  set S : Fin P.graph.arcs → Set (ℝ × ℝ × ℝ) := fun b => box ∩ {p | p.1 = 1 / 2 ∧ (p.2.2 = 0 ∨
    p.2.1 = 1 / 2) ∧ ∀ e, (b, e) ∈ range r.tip → min ε 1 / 2 ≤ |p.2.1 - level e|} with hS
  set K : Set P.space.W := range (endIncl P.space (!o)) ∪
    ((⋃ c, P.graph.coupon c '' box) ∪ ⋃ b, P.graph.arc b '' S b) with hK
  have hKc : IsClosed K := by
    refine .union ?_ (.union (isClosed_iUnion_of_finite fun b => isClosed_image_of_isThick
      (P.graph.isThick_coupon b) isCompact_box.isClosed subset_rfl)
        (isClosed_iUnion_of_finite fun b => isClosed_image_of_isThick (P.graph.isThick_arc b) ?_
          inter_subset_left))
    · cases o
      exacts [P.space.isClosedEmbedding₁.isClosed_range, P.space.isClosedEmbedding₀.isClosed_range]
    · refine isCompact_box.isClosed.inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (((isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop)
          (by fun_prop))).inter ?_))
      show IsClosed {p : ℝ × ℝ × ℝ | ∀ e, (b, e) ∈ range r.tip → min ε 1 / 2 ≤ |p.2.1 - level e|}
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  have hKr : ∀ m, r.toFun m ∉ K := by
    rintro m (⟨m', h'⟩ | h' | h')
    · have h₁ := P.space.disjoint_range
      cases o
      exacts [h₁.ne_of_mem (mem_range_self _) (mem_range_self _) h'.symm,
        h₁.ne_of_mem (mem_range_self _) (mem_range_self _) h']
    · obtain ⟨b, p, hp, h'⟩ := mem_iUnion.1 h'
      obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon b
      obtain ⟨_, h₁, -⟩ := (H p ⟨hU hp, box_subset_within _ hp⟩).2.1.1 (h' ▸ r.mem_boundary m)
      exact h₁
    · obtain ⟨b, ⟨s, t, z⟩, ⟨hp, rfl, hz, hpe⟩, h'⟩ := mem_iUnion.1 h'
      obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_arc b
      obtain ⟨e, -, h₁⟩ := (H _ ⟨hU hp, box_subset_within _ hp⟩).2.1.1 (h' ▸ r.mem_boundary m)
      obtain rfl : t = level e := h₁
      obtain rfl : z = 0 := hz.resolve_right fun h₂ => by cases e <;> norm_num [level] at h₂
      have h₂ := hpe e (r.exists_tip_eq (a := (b, e)) h'.symm)
      rw [sub_self, abs_zero] at h₂
      have h₃ : 0 < min ε 1 := lt_min hε one_pos
      linarith
  obtain ⟨δ, hδ, hδK⟩ := exists_forall_halfLineCoord_lt_mem
    (hKc.isOpen_compl.preimage hc.contMDiff.continuous) fun m => by
      rw [mem_preimage, hc₀]
      exact hKr m
  obtain ⟨Φ, s, hΦ, hΦc, hs₀, hΦs, hoff⟩ := exists_diffeo_of_isotopy hc hci ψ (half_pos hδ)
  have hΦK : ∀ u, ∀ w ∈ K, ∀ᶠ w' in 𝓝 w, Φ u w' = w' := fun u w hw =>
    mem_of_superset ((isClosed_image_halfLineCoord_le hc.contMDiff.continuous
      (δ / 2)).isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ =>
        hδK p (lt_of_le_of_lt hp (half_lt_self hδ)) (h ▸ hw)) (hoff u)
  have hmid : ∀ e, ∀ z ∈ Icc (0 : ℝ) 1, P.graph.rise e (1 / 2, 1 / 2) z ∈ K := by
    intro e z hz
    have hb : ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨by norm_num, by norm_num, by linarith [hz.1], hz.2⟩
    rcases e with b | b
    · refine .inr (.inr (mem_iUnion.2 ⟨b, _, ⟨hb, rfl, .inr rfl, fun e _ => ?_⟩, rfl⟩))
      have h₁ : min ε 1 ≤ 1 := min_le_right _ _
      cases e <;> norm_num [level] <;> linarith
    · exact .inr (.inl (mem_iUnion.2 ⟨b, _, hb, rfl⟩))
  refine ⟨Φ, hΦ, hΦc, fun w => ?_, fun u m => ?_,
    fun u m => (hΦK u _ (.inl (mem_range_self m))).self_of_nhds, fun u w hw => hoff u w ?_,
    fun u e z hz => (hΦK u _ (hmid e z hz)).self_of_nhds, ?_⟩
  · by_cases hw : w ∈ range c
    · obtain ⟨⟨t, m⟩, rfl⟩ := hw
      rw [hΦs, zero_mul, ψ.map_zero]
    · exact hoff 0 w fun ⟨p, _, h⟩ => hw ⟨p, h⟩
  · rw [← hc₀, hΦs, halfLineCoord_mk_of_nonneg le_rfl, hs₀, mul_one, hc₀]
  · rintro ⟨⟨t, m⟩, -, rfl⟩
    refine disjoint_left.1 (P.point_mem _ hw).2.1 ?_ (r.mem_boundary m)
    have h₁ : Continuous fun s : ℝ => c (halfLineMk s, m) :=
      hc.contMDiff.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
    exact (isPreconnected_range h₁).subset_connectedComponent
      ⟨halfLineCoord t, by simp only [halfLineMk_coord]⟩ ⟨0, hc₀ m⟩
  rintro u (b | b) ⟨s', t⟩ hp
  · obtain rfl : s' = 1 / 2 := hp.1
    have ht : t ∈ Icc (0 : ℝ) 1 := hp.2
    by_cases H : ∀ e, (b, e) ∈ range r.tip → min ε 1 / 2 ≤ |t - level e|
    · have h₁ := hΦK u (P.graph.arc b (1 / 2, t, 0))
        (.inr (.inr (mem_iUnion.2 ⟨b, _, ⟨mid_mem_box ht, rfl, .inl rfl, H⟩, rfl⟩)))
      refine ⟨h₁.self_of_nhds, ?_⟩
      show SameRay ℝ (speed fun z => P.graph.arc b (1 / 2, t, z))
        (speed fun z => Φ u (P.graph.arc b (1 / 2, t, z)))
      rw [speed_congr (P.graph.isThick_arc b) (mid_mem_box ht) h₁]
    · push Not at H
      obtain ⟨e, ⟨a, ha⟩, H⟩ := H
      obtain rfl : (r.tip a).1 = b := congrArg Prod.fst ha
      obtain rfl : (r.tip a).2 = e := congrArg Prod.snd ha
      have hA' : ∀ z, A a (1 / 2, 2 * t - level (r.tip a).2, z) =
          P.graph.arc (r.tip a).1 (1 / 2, t, z) := fun z =>
        congrArg (P.graph.arc _) (Prod.ext (by simp [endHalf, subBox])
          (Prod.ext (by simp only [endHalf, subBox]; ring) rfl))
      obtain ⟨Q, U, D, hQ, hU, hQm, hQU, hD, ⟨l, hl, hv⟩, -⟩ := r.exists_isPatch a
      have h₁ := line_of_collar (t := 2 * t - level (r.tip a).2) hc.contMDiff (hcA a)
        (eventually_of_mem (hQ.isOpen.mem_nhds (hU tileMid_mem)) fun q hq =>
          (hQU q hq).trans (congrArg (P.graph.arc _) (endHalf_level _ _ _)).symm)
        (hD _ (hU tileMid_mem)) (Φ := Φ u) (σ := fun d => ψ.toFun (u * s d)) (hΦs u) (fun d => by
          rw [hQm]
          exact .of_smul hl.ne' ((congrArg (KeepsRay (𝓡 2) _ (a : M.M)) hv).mp (h.mark _ a))) ?_ ?_
      · simp only [mid, hA'] at h₁
        exact h₁
      · have h₂ : min ε 1 ≤ 1 := min_le_right _ _
        obtain ⟨h₃, h₄⟩ := abs_lt.1 H
        obtain ⟨h₅, h₆⟩ := ht
        cases he : (r.tip a).2 <;> simp only [he, level_false, level_true] at h₃ h₄ ⊢ <;>
          constructor <;> linarith
      · have h₂ : min ε 1 ≤ ε := min_le_left _ _
        have h₃ : 2 * t - level (r.tip a).2 - level (r.tip a).2 = 2 * (t - level (r.tip a).2) := by
          ring
        rw [h₃, abs_mul, abs_two]
        linarith
  · have hb : ((s', t, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨hp.1, hp.2, by norm_num⟩
    have h₁ := hΦK u (P.graph.coupon b (s', t, 0)) (.inr (.inl (mem_iUnion.2 ⟨b, _, hb, rfl⟩)))
    refine ⟨h₁.self_of_nhds, ?_⟩
    show SameRay ℝ (speed fun z => P.graph.coupon b (s', t, z))
      (speed fun z => Φ u (P.graph.coupon b (s', t, z)))
    rw [speed_congr (P.graph.isThick_coupon b) hb h₁]

/-- **An isotopy of an end** of a coloured graph that keeps the marks is induced by an automorphism.
It carries every track to itself, with the identity of its colour, and keeps the other end. -/
theorem exists_iso_moved (h : M.KeepsMarks ψ) :
    ∃ F : P.Iso P, F.arc = .refl _ ∧ F.coupon = .refl _ ∧
      (∀ {p e} (γ : P.Track p e), F.MapsTrack γ γ) ∧
      (∀ {p q : P.Point} {b b' : Fin P.graph.arcs} (γ : P.Track p (.inl b))
        (γ' : P.Track q (.inl b')) hb H, ∃ e, F.colourIso hb γ γ' H = eqToIso e) ∧
      (∀ m, F.toDiffeomorph (r.toFun m) = (r.moved h).toFun m) ∧
      ∀ m, F.toDiffeomorph (endIncl P.space (!o) m) = endIncl P.space (!o) m := by
  obtain ⟨Φ, hΦ, hΦc, hΦ₀, hΦr, hΦo, hΦp, hΦm, hΦf⟩ := r.exists_family h
  have hs : ∀ u, ∀ w ∈ P.graph.support, Φ u w = w := fun u w hw => by
    obtain ⟨e, p, hp, rfl⟩ := P.graph.mem_support_iff.1 hw
    exact (hΦf u e p hp).1
  have hs' : ∀ u w, w ∉ P.graph.support → Φ u w ∉ P.graph.support := fun u w hw h₁ =>
    hw ((Φ u).injective (hs u _ h₁) ▸ h₁)
  have hb : ∀ u o', ∀ m ∈ (endSurface P.space o').basepoints,
      Φ u (endIncl P.space o' m) = endIncl P.space o' m := fun u o' m hm => by
    obtain rfl | rfl : o' = o ∨ o' = !o := by cases o <;> cases o' <;> simp
    · rw [← r.image_basepoints] at hm
      obtain ⟨m, hm, rfl⟩ := hm
      exact (hΦr u m).trans (congrArg r.toFun (h.basepoint u m hm))
    · exact hΦo u m
  let h₁ : C(↥P.graph.supportᶜ, ↥P.graph.supportᶜ) :=
    ⟨fun w => ⟨Φ 1 w, hs' 1 w w.2⟩, ((Φ 1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have H : (ContinuousMap.id _).HomotopicRel h₁ P.fixed := by
    refine ⟨⟨⟨⟨fun z => ⟨Φ z.1 z.2, hs' z.1 z.2 z.2.2⟩, (hΦc.comp
      (f := fun z : unitInterval × ↥P.graph.supportᶜ => ((z.1 : ℝ), (z.2 : P.space.W)))
        (by fun_prop)).subtype_mk _⟩, fun w => Subtype.ext (hΦ₀ w), fun _ => rfl⟩, ?_⟩⟩
    rintro u w (hw | ⟨e, rfl⟩)
    · refine Subtype.ext ?_
      rcases hw with (⟨m, hm, hw⟩ | ⟨m, hm, hw⟩) | hw
      · exact (congrArg (Φ u) hw).symm.trans ((hb u false m hm).trans hw)
      · exact (congrArg (Φ u) hw).symm.trans ((hb u true m hm).trans hw)
      · exact hΦp u _ hw
    · exact Subtype.ext (hΦm u e 1 (by norm_num))
  obtain ⟨F, hF, ha, hc, ht, hi⟩ := P.exists_iso_of_homotopicRel (hΦ 1) (h := h₁) (fun _ => rfl) H
    (hΦf 1) fun e z hz => hΦm 1 e z ⟨hz.1.le, hz.2⟩
  exact ⟨F, ha, hc, ht, hi, fun m => hF ▸ hΦr 1 m, fun m => hF ▸ hΦo 1 m⟩

end FurtherTheory.GraphHQFT.ColouredSurface.EndIso

end
