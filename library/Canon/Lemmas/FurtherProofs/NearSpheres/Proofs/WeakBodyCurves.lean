/-
The circles and one loop of a weak compression body do not separate its surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Connected
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Slab
import Canon.Lemmas.Surface.DualCurveComplement

/-!
# The surface of a weak compression body off its curves

A weak compression body cut along a slab at its first circle has one circle less.  Its surface off
the other circles stays connected when the two faces of the slab are taken out, as their rims are
connected, and each point of the band of the slab off the first circle is joined to a rim by a
segment.  So the surface off all circles is connected, by induction on their number.  The first loop
does not separate it either, since the second one crosses it once.

## Main results

* `FurtherProofs.NearSpheres.isPreconnected_sdiff_circles`: the surface off the circles.
* `FurtherProofs.NearSpheres.isConnected_sdiff_of_isWeakCompressionBody`: the surface off the
  circles and the first loop.
-/

open Set Metric Topology BorderedFloer FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff

namespace FurtherProofs.NearSpheres

/-- A connected set less a disc with connected rim is connected. -/
theorem isPreconnected_inter_of_disc {X : Type*} [TopologicalSpace X] {Y P D : Set X}
    (hY : IsPreconnected Y) (hP : IsClosed P) (hD : IsClosed D) (hYD : Y ⊆ P ∪ D)
    (hr : IsPreconnected (P ∩ D)) (hne : (P ∩ D).Nonempty) (hrY : P ∩ D ⊆ Y) :
    IsPreconnected (P ∩ Y) := by
  have key : ∀ t t' : Set X, IsClosed t → IsClosed t' → P ∩ Y ⊆ t ∪ t' → P ∩ D ⊆ t →
      (P ∩ Y ∩ t').Nonempty → (P ∩ Y ∩ (t ∩ t')).Nonempty := by
    rintro t t' ht ht' hsub hrt ⟨x', ⟨hx'P, hx'Y⟩, hx'⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hyY, hy | hy, hyt', hyP⟩ := isPreconnected_closed_iff.1 hY (t ∩ P ∪ D) (t' ∩ P)
      ((ht.inter hP).union hD) (ht'.inter hP)
      (fun y hy => by
        by_cases hyP : y ∈ P
        · exact (hsub ⟨hyP, hy⟩).imp (fun h => .inl ⟨h, hyP⟩) fun h => ⟨h, hyP⟩
        · exact .inl (.inr ((hYD hy).resolve_left hyP)))
      ⟨x, hrY hx, .inr hx.2⟩ ⟨x', hx'Y, hx', hx'P⟩
    exacts [⟨y, ⟨hyP, hyY⟩, hy.1, hyt'⟩, ⟨y, ⟨hyP, hyY⟩, hrt ⟨hyP, hy⟩, hyt'⟩]
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hsub hnt hnt' => ?_
  by_cases h : P ∩ D ⊆ t
  · exact key t t' ht ht' hsub h hnt'
  by_cases h' : P ∩ D ⊆ t'
  · rw [inter_comm t]
    exact key t' t ht' ht (union_comm t t' ▸ hsub) h' hnt
  have hrs : P ∩ D ⊆ t ∪ t' := fun x hx => hsub ⟨hx.1, hrY hx⟩
  obtain ⟨x, hx, hxt⟩ := not_subset.1 h
  obtain ⟨x', hx', hxt'⟩ := not_subset.1 h'
  obtain ⟨y, hy, hyt⟩ := isPreconnected_closed_iff.1 hr t t' ht ht' hrs
    ⟨x', hx', (hrs hx').resolve_right hxt'⟩ ⟨x, hx, (hrs hx).resolve_left hxt⟩
  exact ⟨y, ⟨hy.1, hrY hy⟩, hyt⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {n : ℕ} {W S : Set M} {a : Fin n → Circle → M}
  {l : Fin 2 → Circle → M}

/-- **The circles of a weak compression body do not separate its surface.** -/
theorem isPreconnected_sdiff_circles (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) :
    IsPreconnected (S \ ⋃ i, range (a i)) := by
  induction n generalizing W S with
  | zero =>
    have := h.isOfType.connectedSpace
    simpa using (isConnected_iff_connectedSpace.2 this).isPreconnected
  | succ n ih =>
    have hac : ∀ i, IsClosed (range (a i)) := fun i =>
      (isCompact_range (h.curve_isEmbedding.1 i).1.continuous).isClosed
    have hlc : ∀ s, IsClosed (range (l s)) := fun s =>
      (isCompact_range (h.curve_isEmbedding.2 s).1.continuous).isClosed
    have := h.isOfType.compactSpace
    have hS : IsClosed S := (isCompact_iff_compactSpace.2 this).isClosed
    set K := ⋃ i : Fin n, range (a i.succ) with hK
    obtain ⟨e, he, -, -, heS, heO, he0, h'⟩ := h.exists_slab hφ (h.isConnected_compl hφ)
      (O := (K ∪ ⋃ s, range (l s))ᶜ)
      ((isClosed_iUnion_of_finite fun i => hac _).union
        (isClosed_iUnion_of_finite hlc)).isOpen_compl
      (subset_compl_iff_disjoint_right.2 (disjoint_union_right.2
        ⟨disjoint_iUnion_right.2 fun i => h.curve_disjoint.1 (Fin.succ_ne_zero i).symm,
          disjoint_iUnion_right.2 fun s => h.curve_disjoint.2.1 0 s⟩))
      (fun i => (disjoint_compl_left_iff_subset.2
        ((subset_iUnion (fun i : Fin n => range (a i.succ)) i).trans subset_union_left)))
      fun s => disjoint_compl_left_iff_subset.2
        ((subset_iUnion (fun s => range (l s)) s).trans subset_union_right)
    -- the two faces of the slab and their rims
    let F : Icc (-1 : ℝ) 1 → Set M := fun s => range fun z : closedBall (0 : ℂ) 1 => e (z, s)
    let s₁ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    let s₂ : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
    have hF : ∀ s, IsClosed (F s) := fun s =>
      (isCompact_range (he.continuous.comp (by fun_prop))).isClosed
    have heK : ∀ w, ‖(w.1 : ℂ)‖ = 1 → e w ∉ K := fun w hw hk => heO w hw (.inl hk)
    have hrim : ∀ s, S ∩ F s = range fun u : Circle => e (u.toClosedBall, s) := fun s => by
      ext x
      constructor
      · rintro ⟨hx, z, rfl⟩
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 ((heS _).1 hx)⟩, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨(heS _).2 (Circle.norm_coe u), _, rfl⟩
    have hrimc : ∀ s, IsPreconnected (S ∩ F s) ∧ (S ∩ F s).Nonempty := fun s => by
      rw [hrim]
      exact ⟨isPreconnected_range (he.continuous.comp (by fun_prop)), range_nonempty _⟩
    have hrimY : ∀ s : Icc (-1 : ℝ) 1, |(s : ℝ)| = 1 → S ∩ F s ⊆ cutSurface S e \ K := by
      rintro s hs _ ⟨hx, z, rfl⟩
      exact ⟨.inr ⟨_, hs, rfl⟩, heK _ ((heS _).1 hx)⟩
    have hdisj : F s₁ ∩ F s₂ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      have := congrArg Subtype.val (Prod.ext_iff.1 (he.injective hw)).2
      norm_num [s₁, s₂] at this
    -- the surface off the band
    have hB := isPreconnected_inter_of_disc (D := F s₂) (ih h') (hS.union (hF s₁)) (hF s₂)
      (by
        rintro x ⟨hx | ⟨w, hw, rfl⟩, -⟩
        · exact .inl (.inl hx.1)
        · rcases eq_or_eq_neg_of_abs_eq hw with hw | hw
          · exact .inl (.inr ⟨w.1, congrArg e (Prod.ext rfl (Subtype.ext hw.symm))⟩)
          · exact .inr ⟨w.1, congrArg e (Prod.ext rfl (Subtype.ext hw.symm))⟩)
      (by rw [union_inter_distrib_right, hdisj, union_empty]; exact (hrimc _).1)
      (by rw [union_inter_distrib_right, hdisj, union_empty]; exact (hrimc _).2)
      (by rw [union_inter_distrib_right, hdisj, union_empty]; exact hrimY _ (by simp [s₂]))
    have hB := isPreconnected_inter_of_disc (D := F s₁) hB hS (hF s₁) (fun x hx => hx.1)
      (hrimc _).1 (hrimc _).2 fun x hx => ⟨.inr hx.2, hrimY _ (by simp [s₁]) hx⟩
    set B := S ∩ ((S ∪ F s₁) ∩ (cutSurface S e \ K))
    have hBS : ∀ x, x ∈ B ↔ x ∈ S ∧ x ∉ K ∧ ∀ w, |(w.2 : ℝ)| < 1 → e w ≠ x := fun x => by
      constructor
      · rintro ⟨hx, -, hx' | ⟨w, hw, rfl⟩, hxK⟩
        · exact ⟨hx, hxK, fun w hw he => hx'.2 ⟨w, hw, he⟩⟩
        · exact ⟨hx, hxK, fun w' hw' hww => hw'.ne (he.injective hww ▸ hw)⟩
      · rintro ⟨hx, hxK, hw⟩
        exact ⟨hx, .inl hx, .inl ⟨hx, fun ⟨w, hw', he⟩ => hw w hw' he⟩, hxK⟩
    have ha : ∀ x, x ∈ S \ ⋃ i, range (a i) ↔ x ∈ S ∧ x ∉ K ∧ x ∉ range (a 0) := fun x => by
      rw [mem_sdiff, mem_iUnion, Fin.exists_fin_succ, hK, mem_iUnion, not_or, and_comm (a := x ∉ _)]
    have hslab : ∀ w, ‖(w.1 : ℂ)‖ = 1 → (w.2 : ℝ) ≠ 0 → e w ∈ S \ ⋃ i, range (a i) :=
      fun w hw hw2 => (ha _).2 ⟨(heS w).2 hw, heK w hw, fun h0 => by
        obtain ⟨w', ⟨-, hw'⟩, hww⟩ := he0.ge h0
        exact hw2 (he.injective hww ▸ hw')⟩
    have hBsub : B ⊆ S \ ⋃ i, range (a i) := fun x hx => by
      obtain ⟨hxS, hxK, hx⟩ := (hBS x).1 hx
      refine (ha x).2 ⟨hxS, hxK, fun h0 => ?_⟩
      obtain ⟨w, ⟨-, hw⟩, rfl⟩ := he0.ge h0
      exact hx w (by simp [hw]) rfl
    have hBrim : ∀ w, ‖(w.1 : ℂ)‖ = 1 → |(w.2 : ℝ)| = 1 → e w ∈ B := fun w hw hw2 =>
      (hBS _).2 ⟨(heS w).2 hw, heK w hw, fun w' hw' hww => hw'.ne (he.injective hww ▸ hw2)⟩
    refine isPreconnected_of_forall (e (Circle.toClosedBall 1, s₁)) fun x hx => ?_
    have h₁ := hBrim (Circle.toClosedBall 1, s₁) (Circle.norm_coe 1) (by simp [s₁])
    by_cases hxB : x ∈ B
    · exact ⟨B, hBsub, h₁, hxB, hB⟩
    obtain ⟨hxS, hxK, hx0⟩ := (ha x).1 hx
    rw [hBS] at hxB
    push Not at hxB
    obtain ⟨⟨z, r⟩, hr, rfl⟩ := hxB hxS hxK
    have hz := (heS _).1 hxS
    -- a segment to the rim
    have hr0 : (r : ℝ) ≠ 0 := fun h0 => hx0 (he0.le ⟨_, ⟨hz, h0⟩, rfl⟩)
    obtain ⟨s, hs, hrs⟩ : ∃ s : Icc (-1 : ℝ) 1, |(s : ℝ)| = 1 ∧ ∀ t ∈ uIcc (r : ℝ) s, t ≠ 0 := by
      rcases hr0.lt_or_gt with h0 | h0
      · exact ⟨s₂, by simp [s₂], fun t ht => (ht.2.trans_lt (max_lt h0 (by norm_num [s₂]))).ne⟩
      · exact ⟨s₁, by simp [s₁], fun t ht => ((lt_min h0 (by norm_num [s₁])).trans_le ht.1).ne'⟩
    set L := (fun t : ℝ => e (z, projIcc (-1) 1 (by norm_num) t)) '' uIcc (r : ℝ) s
    have hL : IsPreconnected L :=
      isPreconnected_uIcc.image _ (he.continuous.comp (by fun_prop)).continuousOn
    refine ⟨B ∪ L, union_subset hBsub ?_, .inl h₁, .inr ⟨r, left_mem_uIcc, by simp⟩,
      hB.union (e (z, s)) (hBrim _ hz hs) ⟨s, right_mem_uIcc, by simp⟩ hL⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hslab _ hz (by
      rw [projIcc_of_mem _ (uIcc_subset_Icc r.2 s.2 ht)]
      exact hrs t ht)

/-- The curves of a crossing chart cross once. -/
theorem crossOnce_of_isCrossingChart {M : Type*} [TopologicalSpace M] {S A B : Set M} {p : M}
    (hp : A ∩ B = {p}) {c : OpenPartialHomeomorph S ℂ} (hc : Manifold3.IsCrossingChart S A B p c) :
    Surface.CrossOnce (Subtype.val ⁻¹' A : Set S) (Subtype.val ⁻¹' B) := by
  obtain ⟨ht, hc0, hcz⟩ := hc
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hg := Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
    (Surface.isOpenEmbedding_planeShrink h2)
  have hb : ∀ q, Complex.equivRealProdCLM.symm (Surface.planeShrink (1 / 2) q) ∈
      ball (0 : ℂ) 1 := fun q => by
    have hq := mem_ball_zero_iff.1 (Surface.planeShrink_mem_ball h2 q)
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 := norm_fst_le (Surface.planeShrink (1 / 2) q)
    have h2 := norm_snd_le (Surface.planeShrink (1 / 2) q)
    rw [Real.norm_eq_abs] at h1 h2
    simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    linarith
  let E := (hg.toOpenPartialHomeomorph _).trans c.symm
  have hE : ∀ q, E q = c.symm (Complex.equivRealProdCLM.symm (Surface.planeShrink (1 / 2) q)) :=
    fun q => rfl
  refine ⟨E, E.isOpenEmbedding (eq_univ_of_forall fun q => ⟨mem_univ _, ht.ge (hb q)⟩), ?_, ?_, ?_⟩
  · rw [← preimage_inter, hp, hE, Prod.mk_zero_zero, Surface.planeShrink_zero, map_zero]
    ext x
    exact (show (x : M) = p ↔ _ by rw [← hc0, ← Subtype.ext_iff]; rfl)
  · ext q
    exact (hcz _ (hb q)).1.trans (Surface.planeShrink_snd_eq_zero h2 q)
  · ext q
    exact (hcz _ (hb q)).2.trans (Surface.planeShrink_fst_eq_zero h2 q)

/-- **The circles and one loop of a weak compression body do not separate its surface.** -/
theorem isConnected_sdiff_of_isWeakCompressionBody
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n W S a l) :
    IsConnected (S \ ((⋃ i, range (a i)) ∪ range (l 0))) := by
  have := h.isOfType.compactSpace
  obtain ⟨c, hc⟩ := h.crossing
  have hac : ∀ i, IsClosed (range (a i)) := fun i =>
    (isCompact_range (h.curve_isEmbedding.1 i).1.continuous).isClosed
  have hcurve (s) : Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' range (l s) : Set S) := by
    obtain ⟨hl, hlS⟩ := h.curve_isEmbedding.2 s
    refine ⟨_, hl.codRestrict S fun u => hlS (mem_range_self u), ?_⟩
    ext x
    exact exists_congr fun u => Subtype.ext_iff
  have himg : ∀ K : Set M, Subtype.val '' (Subtype.val ⁻¹' K : Set S)ᶜ = S \ K := fun K => by
    rw [← preimage_compl, Subtype.image_preimage_coe]
    rfl
  have hdisj : ∀ s, Disjoint (⋃ i, range (a i)) (range (l s)) := fun s =>
    disjoint_iUnion_left.2 fun i => h.curve_disjoint.2.1 i s
  have hmain := Surface.isPreconnected_compl_union_of_crossOnce
    (fun x => by
      obtain ⟨e, he⟩ := h.isOfType.isPlanarAt_of_closed x
      exact ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, he⟩)
    ((isClosed_iUnion_of_finite hac).preimage continuous_subtype_val)
    (IsInducing.subtypeVal.isPreconnected_image.1
      ((himg _).symm ▸ isPreconnected_sdiff_circles hφ h)) (hcurve 0) (hcurve 1)
    ((hdisj 0).preimage _) ((hdisj 1).symm.preimage _)
    (crossOnce_of_isCrossingChart h.curve_disjoint.2.2.1 hc)
  refine ⟨⟨l 1 (-1), (h.curve_isEmbedding.2 1).2 (mem_range_self _), ?_⟩, ?_⟩
  · rintro (hx | hx)
    · exact disjoint_left.1 (hdisj 1) hx (mem_range_self _)
    · have := h.curve_disjoint.2.2.1.le ⟨hx, mem_range_self _⟩
      rw [mem_singleton_iff, ← h.curve_disjoint.2.2.2] at this
      have := congrArg Subtype.val ((h.curve_isEmbedding.2 1).1.injective this)
      norm_num at this
  · rw [← himg, preimage_union]
    exact hmain.image _ continuous_subtype_val.continuousOn

end FurtherProofs.NearSpheres
