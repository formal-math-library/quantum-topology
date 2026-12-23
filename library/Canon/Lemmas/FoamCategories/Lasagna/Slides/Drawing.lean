/-
A diagram carried onto another one is drawn on the same link.
-/
import Canon.Lemmas.FloerLinks.SameLink.CutDraws
import Canon.Lemmas.FloerLinks.SameLink.Merge
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Drawings carried by an isotopy

An isotopy of the plane that carries a diagram onto a second one, the segments of crossings onto
those of crossings, places the second diagram on every link on which the first one is drawn.  The
plain segments of the second diagram are cut where corners of the first one arrive; then every piece
lies forwards in one segment of the first.

## Main results

* `FoamCat.CarriesDiagram.draws`: the statement.
-/

open Set AffineMap GlFoam FloerLinks.SameLink
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

variable {D D' : DrawnDiagram} {ψ : PlaneIsotopy} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- The parameter of a point of a segment. -/
private def param (D : DrawnDiagram) (e : Fin D.numEdges) (x : ℝ × ℝ) : ℝ :=
  dist x (D.tail e) / dist (D.tail e) (D.head e)

private theorem param_point (e : Fin D.numEdges) {s : ℝ} (hs : 0 ≤ s) :
    param D e (point D e s) = s := by
  rw [param, point, dist_lineMap_left, Real.norm_of_nonneg hs,
    mul_div_cancel_right₀ _ (dist_pos.2 (D.tail_ne_head e)).ne']

private theorem param_spec {e : Fin D.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) :
    param D e x ∈ Icc (0 : ℝ) 1 ∧ point D e (param D e x) = x := by
  obtain ⟨s, hs, rfl⟩ := mem_segment_iff.1 hx
  rw [param_point e hs.1]
  exact ⟨hs, rfl⟩

private theorem continuous_param (e : Fin D.numEdges) : Continuous (param D e) := by
  unfold param
  fun_prop

open Classical in
/-- The cuts of the plain segments at the images of corners. -/
private def cornerCuts (D D' : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (e : Fin D'.numEdges) :
    Finset ℝ :=
  insert 0 (insert 1 (if D'.IsPlain e then
    (((finite_range fun a => g (D.tail a)).preimage
      (point_injective e).injOn).inter_of_left (Icc (0 : ℝ) 1)).toFinset else ∅))

private theorem isCuts_cornerCuts (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : IsCuts D' (cornerCuts D D' g) where
  zero_mem e := by simp [cornerCuts]
  one_mem e := by simp [cornerCuts]
  subset e x hx := by
    rw [cornerCuts, Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
    · split_ifs at hx
      · exact ((Set.Finite.mem_toFinset _).1 hx).2
      · simp at hx
  over_notMem c := by
    have h := overParam_mem (D := D') c
    have hp : ¬ D'.IsPlain (D'.overEdge c) := fun hp => (hp c).1 rfl
    simp [cornerCuts, hp, h.1.ne', h.2.ne]
  under_notMem c := by
    have h := underParam_mem (D := D') c
    have hp : ¬ D'.IsPlain (D'.underEdge c) := fun hp => (hp c).2 rfl
    simp [cornerCuts, hp, h.1.ne', h.2.ne]

/-- A segment that is not plain is the over or the under segment of a crossing. -/
private theorem exists_crossing {e : Fin D'.numEdges} (he : ¬ D'.IsPlain e)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) :
    ∃ c, e = D'.overEdge (σ c) ∨ e = D'.underEdge (σ c) := by
  simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
  obtain ⟨c, hc⟩ := he
  obtain ⟨c, rfl⟩ := σ.surjective c
  exact ⟨c, hc.imp Eq.symm Eq.symm⟩

/-- Every piece comes from one segment. -/
private theorem exists_source (hp : ψ.toFun 1 '' plainSupport D = plainSupport D')
    (ho : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) =
      segment ℝ (D'.tail (D'.overEdge (σ c))) (D'.head (D'.overEdge (σ c))))
    (hu : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) =
      segment ℝ (D'.tail (D'.underEdge (σ c))) (D'.head (D'.underEdge (σ c))))
    (q : Fin (cutPieces D' (cornerCuts D D' (ψ.toFun 1))).card) :
    ∃ a : Fin D.numEdges, (D.IsPlain a ↔ D'.IsPlain (parent q)) ∧
      (∀ c, parent q = D'.overEdge (σ c) → a = D.overEdge c) ∧
      (∀ c, parent q = D'.underEdge (σ c) → a = D.underEdge c) ∧
      ∀ t ∈ Icc (start q) (stop q),
        (ψ.toFun 1).symm (point D' (parent q) t) ∈ segment ℝ (D.tail a) (D.head a) := by
  have hS := isCuts_cornerCuts (D := D) (D' := D') (ψ.toFun 1)
  by_cases hplain : D'.IsPlain (parent q)
  · obtain ⟨-, h0, -, -, hlt, h1, hb⟩ := hS.piece_spec q
    set γ : ℝ → ℝ × ℝ := fun t => (ψ.toFun 1).symm (point D' (parent q) t) with hγ
    have hγc : Continuous γ := (ψ.toFun 1).symm.continuous.comp lineMap_continuous
    have hmem : ∀ t ∈ Icc (start q) (stop q), γ t ∈ plainSupport D := fun t ht => by
      obtain ⟨x, hx, e⟩ := hp.superset (mem_iUnion₂.2 ⟨parent q, hplain,
        mem_segment_iff.2 ⟨t, hS.Icc_subset q ht, rfl⟩⟩)
      rwa [show γ t = x from (Homeomorph.symm_apply_eq _).2 e.symm]
    have hfree : ∀ t ∈ Ioo (start q) (stop q), ∀ b, γ t ≠ D.tail b := fun t ht b hb' => by
      have hmt : t ∈ cornerCuts D D' (ψ.toFun 1) (parent q) := by
        rw [cornerCuts, Finset.mem_insert, Finset.mem_insert, if_pos hplain]
        refine .inr (.inr ((Set.Finite.mem_toFinset _).2
          ⟨⟨b, ?_⟩, hS.Icc_subset q (Ioo_subset_Icc_self ht)⟩))
        show ψ.toFun 1 (D.tail b) = point D' (parent q) t
        rw [← hb', hγ, Homeomorph.apply_symm_apply]
      rcases hb t hmt with h | h
      exacts [h.not_gt ht.1, h.not_gt ht.2]
    have hm : (start q + stop q) / 2 ∈ Ioo (start q) (stop q) := ⟨by linarith, by linarith⟩
    obtain ⟨a, ha, hma⟩ := mem_iUnion₂.1 (hmem _ (Ioo_subset_Icc_self hm))
    have hcl : ∀ b, IsClosed (segment ℝ (D.tail b) (D.head b)) := fun b => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image lineMap_continuous).isClosed
    have hdisj : ∀ t ∈ Ioo (start q) (stop q), γ t ∈ segment ℝ (D.tail a) (D.head a) →
        γ t ∉ ⋃ b ∈ {b | D.IsPlain b ∧ b ≠ a}, segment ℝ (D.tail b) (D.head b) := by
      intro t ht h h'
      obtain ⟨b, ⟨-, hba⟩, hb'⟩ := mem_iUnion₂.1 h'
      obtain ⟨h1, -⟩ := D.meet a b hba.symm
        (fun c => ⟨fun e => (ha c).1 e.1, fun e => (ha c).2 e.2⟩) ⟨h, hb'⟩
      rcases h1 with h1 | h1
      · exact hfree t ht a h1
      · exact hfree t ht (D.succEdge a) (h1.trans (D.tail_succEdge a).symm)
    have hsub := (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image γ hγc.continuousOn) _ _ (hcl a)
      ((toFinite {b | D.IsPlain b ∧ b ≠ a}).isClosed_biUnion fun b _ => hcl b)
      (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨b, hb', htb⟩ := mem_iUnion₂.1 (hmem t (Ioo_subset_Icc_self ht))
        rcases eq_or_ne b a with rfl | hne
        exacts [.inl htb, .inr (mem_biUnion (show b ∈ {b | _} from ⟨hb', hne⟩) htb)])
      (eq_empty_of_forall_notMem (by
        rintro _ ⟨⟨t, ht, rfl⟩, h, h'⟩
        exact hdisj t ht h h'))).resolve_right fun hsub => hdisj _ hm hma (hsub ⟨_, hm, rfl⟩)
    refine ⟨a, iff_of_true ha hplain, fun c hc => absurd hc.symm (hplain (σ c)).1,
      fun c hc => absurd hc.symm (hplain (σ c)).2, fun t ht => ?_⟩
    have : Icc (start q) (stop q) ⊆ γ ⁻¹' segment ℝ (D.tail a) (D.head a) := by
      rw [← closure_Ioo hlt.ne]
      exact closure_minimal (image_subset_iff.1 hsub) ((hcl a).preimage hγc)
    exact this ht
  · obtain ⟨c, hc⟩ := exists_crossing hplain σ
    have hin : ∀ {s : Set (ℝ × ℝ)} {e : Fin D'.numEdges},
        ψ.toFun 1 '' s = segment ℝ (D'.tail e) (D'.head e) → ∀ t ∈ Icc (0 : ℝ) 1,
        (ψ.toFun 1).symm (point D' e t) ∈ s := fun {s e} h t ht => by
      obtain ⟨x, hx, e'⟩ := h.superset (mem_segment_iff.2 ⟨t, ht, rfl⟩)
      rwa [(Homeomorph.symm_apply_eq _).2 e'.symm]
    have hinj := D'.crossing_injective
    rcases hc with hc | hc
    · refine ⟨D.overEdge c, iff_of_false (fun h => (h c).1 rfl) hplain, fun d hd => ?_,
        fun d hd => ?_, fun t ht => ?_⟩
      · have := hinj (a₁ := .inl (σ c)) (a₂ := .inl (σ d)) (hc.symm.trans hd)
        rw [σ.injective (Sum.inl_injective this)]
      · exact absurd (hinj (a₁ := .inl (σ c)) (a₂ := .inr (σ d)) (hc.symm.trans hd)) Sum.inl_ne_inr
      · rw [hc]
        exact hin (ho c) t (hS.Icc_subset q ht)
    · refine ⟨D.underEdge c, iff_of_false (fun h => (h c).2 rfl) hplain, fun d hd => ?_,
        fun d hd => ?_, fun t ht => ?_⟩
      · exact absurd (hinj (a₁ := .inr (σ c)) (a₂ := .inl (σ d)) (hc.symm.trans hd)) Sum.inr_ne_inl
      · have := hinj (a₁ := .inr (σ c)) (a₂ := .inr (σ d)) (hc.symm.trans hd)
        rw [σ.injective (Sum.inr_injective this)]
      · rw [hc]
        exact hin (hu c) t (hS.Icc_subset q ht)

/-- Segments of crossings are not cut. -/
private theorem start_stop_of_not_isPlain (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    {q : Fin (cutPieces D' (cornerCuts D D' g)).card} (hq : ¬ D'.IsPlain (parent q)) :
    start q = 0 ∧ stop q = 1 := by
  have hmem : ∀ x ∈ cornerCuts D D' g (parent q), x = 0 ∨ x = 1 := fun x hx => by
    simpa [cornerCuts, hq] using hx
  obtain ⟨h1, -, h2, h3, h4, -, -⟩ := (isCuts_cornerCuts (D := D) g).piece_spec q
  have h0 := (hmem _ h1).resolve_right h2.ne
  exact ⟨h0, (hmem _ h3).resolve_left (h0 ▸ h4).ne'⟩

/-- **The second diagram is drawn on the same link.** -/
theorem CarriesDiagram.draws (h : CarriesDiagram D D' ψ σ)
    (ho : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) =
      segment ℝ (D'.tail (D'.overEdge (σ c))) (D'.head (D'.overEdge (σ c))))
    (hu : ∀ c, ψ.toFun 1 '' segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) =
      segment ℝ (D'.tail (D'.underEdge (σ c))) (D'.head (D'.underEdge (σ c)))) {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L k) : Draws D' L ((ψ.toFun 1).symm.trans k) := by
  set g := ψ.toFun 1 with hg
  have hS := isCuts_cornerCuts (D := D) (D' := D') g
  choose a hplain hover hunder hmem using exists_source h.2.2.1 ho hu
  set φ : Fin (cutPieces D' (cornerCuts D D' g)).card → ℝ → ℝ := fun q s =>
    param D (a q) (g.symm (point D' (parent q) (lineMap (start q) (stop q) s))) with hφ
  have hval : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, φ q s ∈ Icc (0 : ℝ) 1 ∧ point D (a q) (φ q s) =
      g.symm (point D' (parent q) (lineMap (start q) (stop q) s)) := fun q s hs =>
    param_spec (hmem q _ (hS.lineMap_mem q hs))
  have hcont : ∀ q, Continuous (φ q) := fun q =>
    (continuous_param _).comp (g.symm.continuous.comp
      (lineMap_continuous.comp lineMap_continuous))
  have hinj : ∀ q, InjOn (φ q) (Icc 0 1) := fun q s hs t ht hst => by
    have h1 := (hval q s hs).2
    rw [hst, (hval q t ht).2] at h1
    exact (lineMap_injective ℝ (hS.piece_spec q).2.2.2.2.1.ne
      (point_injective _ (g.symm.injective h1))).symm
  -- the segments of crossings are carried from end to end
  have hends : ∀ q, ¬ D'.IsPlain (parent q) → φ q 0 = 0 ∧ φ q 1 = 1 := by
    intro q hq
    obtain ⟨h0, h1⟩ := start_stop_of_not_isPlain g hq
    have key : ∀ {e : Fin D.numEdges}, g (D.tail e) = D'.tail (parent q) →
        g (D.head e) = D'.head (parent q) → a q = e → φ q 0 = 0 ∧ φ q 1 = 1 := by
      intro e ht hh he
      simp only [hφ, lineMap_apply_zero, lineMap_apply_one, h0, h1, he, point_zero, point_one]
      rw [← ht, ← hh, g.symm_apply_apply, g.symm_apply_apply]
      have e0 := param_point e (le_refl (0 : ℝ))
      have e1 := param_point e (zero_le_one' ℝ)
      rw [point_zero] at e0
      rw [point_one] at e1
      exact ⟨e0, e1⟩
    obtain ⟨c, hc | hc⟩ := exists_crossing hq σ
    · exact key (hc ▸ (h.1 c).1) (hc ▸ (h.1 c).2.1) (hover q c hc)
    · exact key (hc ▸ (h.1 c).2.2.1) (hc ▸ (h.1 c).2.2.2) (hunder q c hc)
  have hmono : ∀ q, StrictMonoOn (φ q) (Icc 0 1) := by
    intro q
    by_cases hq : D'.IsPlain (parent q)
    · intro s hs t ht hst
      rcases lt_trichotomy (φ q s) (φ q t) with h' | h' | h'
      · exact h'
      · exact absurd (hinj q hs ht h') hst.ne
      · have hlt := h.2.2.2 (a q) (parent q) ((hplain q).2 hq) hq (φ q t) (φ q s)
          (lineMap (start q) (stop q) t) (lineMap (start q) (stop q) s) (hval q t ht).1
          (hval q s hs).1 (hS.Icc_subset q (hS.lineMap_mem q ht))
          (hS.Icc_subset q (hS.lineMap_mem q hs))
          ((congrArg g (hval q t ht).2).trans (g.apply_symm_apply _))
          ((congrArg g (hval q s hs).2).trans (g.apply_symm_apply _)) h'
        simp only [lineMap_apply_module', smul_eq_mul] at hlt
        linarith [mul_lt_mul_of_pos_right hst (sub_pos.2 (hS.piece_spec q).2.2.2.2.1)]
    · refine (hcont q).continuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ (hinj q)
      rw [(hends q hq).1, (hends q hq).2]
      exact zero_le_one
  refine draws_of_cut hS (IsCarriedInto.draws (D := D) (E := cutDiagram D' _ hS) (h := k) (p := a)
    (φ := φ) (σ := σ) ⟨fun q => (hcont q).continuousOn, hmono, fun q s hs => (hval q s hs).1,
      fun q s hs => ?_, fun q q' hqq' => ?_, fun e s hs => ?_, fun c => hover _ c ?_,
      fun c => hunder _ c ?_⟩ ?_ hd)
  · show k (g.symm (lineMap (point D' (parent q) (start q)) (point D' (parent q) (stop q)) s)) =
      k (point D (a q) (φ q s))
    rw [lineMap_point, (hval q s hs).2]
  · have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
    have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
    have e : point D (a q') (φ q' 0) = point D (a q) (φ q 1) := by
      rw [(hval q' 0 h0).2, (hval q 1 h1).2, lineMap_apply_zero, lineMap_apply_one]
      exact congrArg g.symm hqq'
    rcases eq_or_ne (a q') (a q) with hne | hne
    · exact .inl ⟨hne, point_injective (a q) (hne ▸ e)⟩
    right
    have hlt' : φ q' 0 < 1 := (hmono q' h0 h1 one_pos).trans_le (hval q' 1 h1).1.2
    have hlt : 0 < φ q 1 := (hval q 0 h0).1.1.trans_lt (hmono q h0 h1 one_pos)
    have hends' : φ q' 0 = 0 ∧ φ q 1 = 1 := by
      rcases point_eq_cases hne (hval q' 0 h0).1 (hval q 1 h1).1 e with ⟨e0, e1⟩ | ⟨c, hc⟩
      · exact ⟨e0.resolve_right hlt'.ne, e1.resolve_left hlt.ne'⟩
      · have hp : ¬ D.IsPlain (a q') ∧ ¬ D.IsPlain (a q) := by
          rcases hc with ⟨e₁, e₂, -, -⟩ | ⟨e₁, e₂, -, -⟩
          · exact ⟨fun hp => (hp c).1 e₁.symm, fun hp => (hp c).2 e₂.symm⟩
          · exact ⟨fun hp => (hp c).2 e₁.symm, fun hp => (hp c).1 e₂.symm⟩
        exact ⟨(hends q' (mt (hplain q').2 hp.1)).1, (hends q (mt (hplain q).2 hp.2)).2⟩
    refine ⟨?_, hends'.2, hends'.1⟩
    rwa [hends'.1, hends'.2, point_zero, point_one] at e
  · -- the piece at the image of a point
    have hat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e', g (point D e s) ∈ segment ℝ (D'.tail e') (D'.head e') →
        ∃ q, parent q = e' ∧ ∃ r ∈ Icc (0 : ℝ) 1, point D (a q) (φ q r) = point D e s := by
      intro s hs e' hx
      obtain ⟨t, ht, het⟩ := mem_segment_iff.1 hx
      obtain ⟨q, hq, htq⟩ := exists_piece hS e' ht
      obtain ⟨hr, hrt⟩ := exists_lineMap_eq (hS.piece_spec q).2.2.2.2.1 htq
      refine ⟨q, hq, _, hr, ?_⟩
      rw [(hval q _ hr).2, hrt, hq, het, g.symm_apply_apply]
    by_cases he : D.IsPlain e
    · have hsub : Icc (0 : ℝ) 1 ⊆ ⋃ q ∈ {q | a q = e}, φ q '' Icc 0 1 := by
        refine (closure_Ioo (zero_ne_one' ℝ)).superset.trans (closure_minimal (fun s hs => ?_)
          ((toFinite _).isClosed_biUnion fun q _ => (isCompact_Icc.image (hcont q)).isClosed))
        have hs' := Ioo_subset_Icc_self hs
        obtain ⟨e', he', hx⟩ := mem_iUnion₂.1 (h.2.2.1.subset ⟨point D e s,
          mem_iUnion₂.2 ⟨e, he, mem_segment_iff.2 ⟨s, hs', rfl⟩⟩, rfl⟩)
        obtain ⟨q, hq, r, hr, hqr⟩ := hat s hs' e' hx
        rcases eq_or_ne (a q) e with hae | hae
        · exact mem_biUnion (show q ∈ {q | a q = e} from hae)
            ⟨r, hr, point_injective e (hae ▸ hqr)⟩
        · rcases point_eq_cases hae (hval q r hr).1 hs' hqr with ⟨-, e1 | e1⟩ | ⟨c, hc⟩
          · exact absurd e1 hs.1.ne'
          · exact absurd e1 hs.2.ne
          · rcases hc with ⟨-, e₂, -, -⟩ | ⟨-, e₂, -, -⟩
            exacts [absurd e₂.symm (he c).2, absurd e₂.symm (he c).1]
      obtain ⟨q, hq, r, hr, hqr⟩ := mem_iUnion₂.1 (hsub hs)
      exact ⟨q, r, hr, hq, hqr⟩
    · obtain ⟨c, rfl | rfl⟩ := exists_crossing he (Equiv.refl _)
      · obtain ⟨q, hq, r, hr, hqr⟩ := hat s hs (D'.overEdge (σ c))
          (ho c ▸ mem_image_of_mem g (mem_segment_iff.2 ⟨s, hs, rfl⟩))
        exact ⟨q, r, hr, hover q c hq, point_injective _ (hover q c hq ▸ hqr)⟩
      · obtain ⟨q, hq, r, hr, hqr⟩ := hat s hs (D'.underEdge (σ c))
          (hu c ▸ mem_image_of_mem g (mem_segment_iff.2 ⟨s, hs, rfl⟩))
        exact ⟨q, r, hr, hunder q c hq, point_injective _ (hunder q c hq ▸ hqr)⟩
  · exact hS.parent_overPiece _
  · exact hS.parent_underPiece _
  · exact exists_isotopy_trans_symm hd.1 ψ

end FoamCat
