/-
Compact sets of a surface that run through given points and shrink to one of them.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerAnalysis.LINK.FreePair
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Segment

/-!
# Shrinking sets through given points

Finitely many points of a connected open set of a surface lie on a compact connected part of it
that shrinks to any one of them: a diffeomorphism carries the points into a small disc.  Inside a
closed set such a part can be prolonged along a segment until it touches the complement.

## Main results

* `FurtherProofs.ContactClass.exists_isCompact_shrinksTo_of_isOpen`: a part through given points.
* `FurtherProofs.ContactClass.exists_isCompact_shrinksTo`: one that touches the complement.
-/

open Set Function Metric FloerAnalysis
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- A path along a segment that ends in a closed set meets the set for a first time. -/
theorem exists_segment_first {S : Type*} [TopologicalSpace S] {f : ℂ → S} {a b : ℂ}
    (hf : ContinuousOn f (segment ℝ a b)) {L : Set S} (hL : IsClosed L) (hb : f b ∈ L) :
    ∃ c ∈ segment ℝ a b, f c ∈ L ∧ ∀ z ∈ segment ℝ a c, f z ∈ L → z = c := by
  have hs : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨c, hc, hmin⟩ := (hs.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hs.isClosed hL) inter_subset_left).exists_isMinOn
    ⟨b, right_mem_segment ℝ a b, hb⟩ (f := dist a) (by fun_prop)
  refine ⟨c, hc.1, hc.2, fun z hz hzL => dist_le_zero.1 ?_⟩
  have h : dist a c ≤ dist a z :=
    hmin ⟨(convex_segment a b).segment_subset (left_mem_segment ℝ a b) hc.1 hz, hzL⟩
  linarith [dist_add_dist_of_mem_segment hz]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Diffeomorphisms carry sets that shrink to sets that shrink. -/
theorem ShrinksTo.image {K L : Set S} (h : ShrinksTo K L) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :
    ShrinksTo (φ '' K) (φ '' L) := by
  intro V hV hK U hU hL
  obtain ⟨ψ, hψ, hψK⟩ := h (φ ⁻¹' V) (hV.preimage φ.continuous) (image_subset_iff.1 hK) (φ ⁻¹' U)
    (hU.preimage φ.continuous) (image_subset_iff.1 hL)
  refine ⟨(φ.symm.trans ψ).trans φ, fun x hx => ?_, ?_⟩
  · have := hψ (φ.symm x) (by simpa using hx)
    simp [this]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hψK (mem_image_of_mem ψ hx)

variable [RiemannSurface S]

/-- A closed round part of a disc shrinks to its centre. -/
theorem shrinksTo_closedBall {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O) {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : closedBall c r ⊆ O) : ShrinksTo (ψ '' closedBall c r) {ψ c} := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  intro V hV hK U hU hc
  have hopen : ∀ {W : Set S}, IsOpen W → IsOpen (O ∩ ψ ⁻¹' W) := fun hW =>
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hW
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open (hopen hV)
    fun z hz => ⟨h hz, hK (mem_image_of_mem ψ hz)⟩
  rw [cthickening_closedBall hδ.le hr] at hsub
  have hi := interior_closedBall c (r := δ + r) (by positivity)
  obtain ⟨Θ, hΘ, hmaps⟩ := FarFloer.Signs.exists_supportedFamily_mapsTo
    (isCompact_closedBall c (δ + r)) (convex_closedBall c (δ + r)) (isCompact_closedBall c r)
    (hi ▸ closedBall_subset_ball (by linarith)) (hopen hU) (z := c)
    (hi ▸ mem_ball_self (by positivity)) ⟨h (mem_closedBall_self hr), hc rfl⟩
  obtain ⟨φ, -, hφ, hfix⟩ := BP.exists_diffeomorph_of_supportedFamily hψ
    (interior_subset.trans (hsub.trans inter_subset_left)) hΘ
  refine ⟨φ, fun x hx => hfix x ?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hx (hsub (interior_subset hz)).2
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hφ z (h hz)]
    exact (hmaps hz).2

/-- **Finitely many points of a connected open set** lie on a compact connected part of it that
shrinks to a given one of its points. -/
theorem exists_isCompact_shrinksTo_of_isOpen {N : Set S} (hN : IsOpen N) (hNc : IsPreconnected N)
    {w : S} (hw : w ∈ N) {F : Set S} (hF : F.Finite) (hFN : F ⊆ N) :
    ∃ Z, IsCompact Z ∧ IsPathConnected Z ∧ w ∈ Z ∧ F ⊆ Z ∧ Z ⊆ N ∧ ShrinksTo Z {w} := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  -- a small closed disc about `w`
  have hψ := Link.isDisc_chart_symm (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) w) 0
    one_ne_zero
  simp only [zero_add, one_mul, Set.ofPred_mem_eq] at hψ
  set ψ := (chartAt ℂ w).symm
  set c := chartAt ℂ w w
  have hc : c ∈ (chartAt ℂ w).target := mem_chart_target ℂ w
  have hψc : ψ c = w := (chartAt ℂ w).left_inv (mem_chart_source ℂ w)
  obtain ⟨r, hr, hrN⟩ := nhds_basis_closedBall.mem_iff.1
    (((chartAt ℂ w).isOpen_inter_preimage_symm hN).mem_nhds ⟨hc, show ψ c ∈ N from hψc ▸ hw⟩)
  -- the points are moved into it
  have hNw : IsPreconnected (N \ {w}) := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) hN hNc
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w)
  set B : Set S := ψ '' closedBall c r
  have hBN : B ⊆ N := image_subset_iff.2 fun z hz => (hrN hz).2
  have hψB : ContinuousOn ψ (closedBall c r) :=
    hψ.contMDiffOn.continuousOn.mono fun z hz => (hrN hz).1
  have : Infinite ↥(B \ {w}) := by
    refine (Infinite.sdiff ?_ (finite_singleton w)).to_subtype
    exact (infinite_of_mem_nhds c (closedBall_mem_nhds c hr)).image
      (hψ.injOn.mono fun z hz => (hrN hz).1)
  have := (hF.subset (sdiff_subset (t := {w}))).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(F \ {w})
  let y : ↥(F \ {w}) ↪ ↥(B \ {w}) :=
    (e.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding _)
  obtain ⟨φ, hφ, hfix, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (by simp) (hN.sdiff isClosed_singleton) hNw
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (x := fun i : ↥(F \ {w}) => (i : S))
    (y := fun i => y i) Subtype.val_injective (Subtype.val_injective.comp y.injective)
    (fun i => ⟨hFN i.2.1, i.2.2⟩) (fun i => ⟨hBN (y i).2.1, (y i).2.2⟩)
  have hφw : φ.symm w = w := φ.toEquiv.symm_apply_eq.2 (hfix w fun h => h.2 rfl).symm
  have hcr : c ∈ closedBall c r := mem_closedBall_self hr.le
  refine ⟨φ.symm '' B, ?_, ?_, ⟨w, ⟨c, hcr, hψc⟩, hφw⟩, fun x hx => ?_, ?_, ?_⟩
  · exact ((isCompact_closedBall c r).image_of_continuousOn hψB).image φ.symm.continuous
  · exact (((convex_closedBall c r).isPathConnected ⟨c, hcr⟩).image' hψB).image φ.symm.continuous
  · by_cases hxw : x = w
    · exact ⟨w, ⟨c, hcr, hψc⟩, hφw.trans hxw.symm⟩
    · exact ⟨φ x, hφ ⟨x, hx, hxw⟩ ▸ (y _).2.1, φ.symm_apply_apply x⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_contra h
    have h' := hfix _ fun h' => h h'.1
    rw [φ.apply_symm_apply] at h'
    exact h (h' ▸ hBN hx)
  · have h := (shrinksTo_closedBall hψ hr.le fun z hz => (hrN hz).1).image φ.symm
    rwa [image_singleton, hψc, hφw] at h

/-- **A shrinking set that touches the complement.**  Let `C` and `E` be closed sets of a surface,
and let `w` be an inner point of `C` off `E`.  If `w` is joined off `E` to finitely many points
through the interior of `C`, and to some point of the closure of the complement of `C` through `C`,
then a compact connected part of `C` off `E` contains all these points, touches the closure of the
complement of `C` and shrinks to `w`. -/
theorem exists_isCompact_shrinksTo {C E : Set S} (hC : IsClosed C) (hE : IsClosed E) {w : S}
    (hw : w ∈ interior C \ E) {F : Set S} (hF : F.Finite)
    (hFw : ∀ x ∈ F, JoinedIn (interior C \ E) w x)
    (hq : ∃ q ∈ closure Cᶜ, JoinedIn (C \ E) w q) :
    ∃ Z, IsCompact Z ∧ IsPathConnected Z ∧ w ∈ Z ∧ F ⊆ Z ∧ Z ⊆ C \ E ∧
      (Z ∩ closure Cᶜ).Nonempty ∧ ShrinksTo Z {w} := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hG : IsOpen (interior C \ E) := isOpen_interior.sdiff hE
  set N := pathComponentIn (interior C \ E) w
  have hN : IsOpen N := hG.pathComponentIn w
  have hNG : N ⊆ interior C \ E := pathComponentIn_subset
  have hwN : w ∈ N := mem_pathComponentIn_self hw
  -- a point where a path leaves the component
  obtain ⟨x, hxN, hxE, hxC⟩ : ∃ x ∈ closure N, x ∉ E ∧ x ∈ closure Cᶜ := by
    obtain ⟨q, hqC, γ, hγ⟩ := hq
    by_contra! h
    refine (closure_compl (s := C) ▸ hqC : q ∈ (interior C)ᶜ) (hNG ?_).1
    refine (isPreconnected_range γ.continuous).subset_of_closure_inter_subset hN
      ⟨w, ⟨0, γ.source⟩, hwN⟩ ?_ ⟨1, γ.target⟩
    rintro _ ⟨hx, t, rfl⟩
    have hxG : γ t ∈ interior C \ E :=
      ⟨by simpa [closure_compl] using h _ hx (hγ t).2, (hγ t).2⟩
    obtain ⟨y, hy, hyN⟩ := mem_closure_iff_nhds.1 hx _ ((hG.pathComponentIn _).mem_nhds
      (mem_pathComponentIn_self hxG))
    exact JoinedIn.trans hyN (JoinedIn.symm hy)
  -- a disc about it
  have hψ := Link.isDisc_chart_symm (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x) 0
    one_ne_zero
  simp only [zero_add, one_mul, Set.ofPred_mem_eq] at hψ
  set ψ := (chartAt ℂ x).symm
  obtain ⟨r, hr, hrE⟩ := isOpen_iff.1 ((chartAt ℂ x).isOpen_inter_preimage_symm hE.isOpen_compl)
    (chartAt ℂ x x) ⟨mem_chart_target ℂ x, by
      rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  have hD : ψ '' ball (chartAt ℂ x x) r ∈ nhds x :=
    ((chartAt ℂ x).isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (hrE hz).1).mem_nhds
      ⟨_, mem_ball_self hr, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, haN⟩ := mem_closure_iff_nhds.1 hxN _ hD
  obtain ⟨_, ⟨b, hb, rfl⟩, hbC⟩ := mem_closure_iff_nhds.1 hxC _ hD
  have hab : segment ℝ a b ⊆ ball (chartAt ℂ x x) r := (convex_ball _ r).segment_subset ha hb
  have hψc : ContinuousOn ψ (ball (chartAt ℂ x x) r) :=
    hψ.contMDiffOn.continuousOn.mono fun z hz => (hrE hz).1
  obtain ⟨c, hc, hcC, hcmin⟩ := exists_segment_first (hψc.mono hab) isClosed_closure
    (subset_closure hbC)
  have hac : segment ℝ a c ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hc
  obtain ⟨Y, hY, hYp, hwY, hFY, hYN, hYs⟩ := exists_isCompact_shrinksTo_of_isOpen hN
    (isPathConnected_pathComponentIn hw).isConnected.isPreconnected hwN (hF.insert (ψ a))
    (insert_subset haN hFw)
  obtain ⟨p, hp, hpY, hpmin⟩ := exists_segment_first (a := c) (b := a) (f := ψ)
    (hψc.mono (segment_symm ℝ a c ▸ hac.trans hab)) hY.isClosed (hFY (mem_insert _ _))
  have hpc : segment ℝ p c ⊆ segment ℝ a c := (convex_segment a c).segment_subset
    (segment_symm ℝ c a ▸ hp) (right_mem_segment ℝ a c)
  have hCac : MapsTo ψ (segment ℝ a c) C := by
    have hne : a ≠ c := by
      rintro rfl
      exact (closure_compl (s := C) ▸ hcC : ψ a ∈ (interior C)ᶜ) (hNG haN).1
    rw [← closure_openSegment, ← hC.closure_eq]
    refine MapsTo.closure_of_continuousOn (fun z hz => ?_) (hψc.mono ?_)
    · by_contra h
      exact hne (right_mem_openSegment_iff.1
        (hcmin z (openSegment_subset_segment ℝ a c hz) (subset_closure h) ▸ hz))
    · rw [closure_openSegment]
      exact hac.trans hab
  have hsub : segment ℝ p c ⊆ ball (chartAt ℂ x x) r := hpc.trans (hac.trans hab)
  have hpath : IsPathConnected (ψ '' segment ℝ p c) :=
    ((convex_segment p c).isPathConnected ⟨p, left_mem_segment ℝ p c⟩).image' (hψc.mono hsub)
  have hcomp : IsCompact (ψ '' segment ℝ p c) := by
    refine IsCompact.image_of_continuousOn ?_ (hψc.mono hsub)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hpp : ψ p ∈ ψ '' segment ℝ p c := mem_image_of_mem ψ (left_mem_segment ℝ p c)
  refine ⟨Y ∪ ψ '' segment ℝ p c, hY.union hcomp, hYp.union hpath ⟨ψ p, hpY, hpp⟩, .inl hwY,
    (subset_insert _ F).trans (hFY.trans subset_union_left), union_subset ?_ ?_,
    ⟨ψ c, .inr (mem_image_of_mem ψ (right_mem_segment ℝ p c)), hcC⟩, ?_⟩
  · exact (hYN.trans hNG).trans (sdiff_subset_sdiff_left interior_subset)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hCac (hpc hz), (hrE (hsub hz)).2⟩
  · refine (shrinksTo_union_segment hY.isClosed hψ (hsub.trans fun z hz => (hrE hz).1) ?_).trans hYs
      subset_union_left
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hpY, hpp⟩)
    rintro _ ⟨hzY, z, hz, rfl⟩
    exact congrArg ψ (hpmin z (segment_symm ℝ p c ▸ hz) hzY)

end FurtherProofs.ContactClass
