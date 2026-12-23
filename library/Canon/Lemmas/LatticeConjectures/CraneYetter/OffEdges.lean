/-
A property of the tetrahedra that passes through triangles is constant on the star of a simplex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.TopFaces
import Canon.Lemmas.Triangulation.Linearisation
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The star of a simplex away from the edges

In a `C¹` triangulation of a closed three-manifold, a small ball of a chart at the barycentre of
a simplex meets the edges in finitely many `C¹` curves, and the ball without these curves is
connected: from each point the segments that meet a given curve sweep a set of dimension at most
two. Two tetrahedra meet there only in a triangle at the simplex, so a property of the tetrahedra
that is kept across these triangles is constant on the tetrahedra at the simplex.

## Main results

* `LatticeConjectures.isPreconnected_diff_iUnion_curve`: an open convex set of dimension at least
  three without finitely many `C¹` curves.
* `LatticeConjectures.eq_of_eq_across_triangles`: constancy on the star of a simplex.
-/

open Set Filter Topology Module AbstractSimplicialComplex
open scoped Manifold

namespace LatticeConjectures

/-- An open convex set of dimension at least three stays connected without countably many `C¹`
curves. -/
theorem isPreconnected_diff_iUnion_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 2 < finrank ℝ E) {ι : Type*} [Countable ι] {B : Set E}
    (hB : Convex ℝ B) (hBo : IsOpen B) {S : ι → Set ℝ} {g : ι → ℝ → E}
    (hS : ∀ i, Convex ℝ (S i)) (hg : ∀ i, ContDiffOn ℝ 1 (g i) (S i)) :
    IsPreconnected (B \ ⋃ i, g i '' S i) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  -- the points seen from `a` or `b` through one of the curves
  let cone : E → Set E := fun a =>
    ⋃ i, (fun p : ℝ × ℝ => a + p.1 • (g i p.2 - a)) '' (univ ×ˢ S i)
  have hcone : ∀ a, dimH (cone a) ≤ 2 := fun a => by
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    have hd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => a + p.1 • (g i p.2 - a)) (univ ×ˢ S i) :=
      contDiffOn_const.add (contDiff_fst.contDiffOn.smul
        (((hg i).comp contDiff_snd.contDiffOn fun p hp => hp.2).sub contDiffOn_const))
    refine (hd.dimH_image_le (convex_univ.prod (hS i)) Subset.rfl).trans
      ((dimH_mono (subset_univ _)).trans_eq ?_)
    rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_self]
    norm_num
  have hlt : dimH (cone a ∪ cone b) < finrank ℝ E := by
    rw [dimH_union]
    exact (max_le (hcone a) (hcone b)).trans_lt (by exact_mod_cast hE)
  obtain ⟨c, hc, hcB⟩ := (dense_compl_of_dimH_lt_finrank hlt).exists_mem_open hBo ⟨a, ha.1⟩
  rw [mem_compl_iff, mem_union, not_or] at hc
  have hseg : ∀ a ∈ B \ ⋃ i, g i '' S i, c ∉ cone a → segment ℝ a c ⊆ B \ ⋃ i, g i '' S i := by
    intro a ha hca q hq
    refine ⟨hB.segment_subset ha.1 hcB hq, fun hq' => ?_⟩
    obtain ⟨i, μ, hμ, rfl⟩ := mem_iUnion.1 hq'
    rw [segment_eq_image'] at hq
    obtain ⟨θ, -, hθ⟩ := hq
    rcases eq_or_ne θ 0 with rfl | hne
    · exact ha.2 (mem_iUnion.2 ⟨i, μ, hμ, by simpa using hθ.symm⟩)
    · refine hca (mem_iUnion.2 ⟨i, (θ⁻¹, μ), ⟨trivial, hμ⟩, ?_⟩)
      simp [← hθ, smul_smul, inv_mul_cancel₀ hne]
  exact ⟨segment ℝ a c ∪ segment ℝ b c, union_subset (hseg a ha hc.1) (hseg b hb hc.2),
    Or.inl (left_mem_segment ℝ a c), Or.inr (left_mem_segment ℝ b c),
    (convex_segment a c).isPreconnected.union c (right_mem_segment ℝ a c)
      (right_mem_segment ℝ b c) (convex_segment b c).isPreconnected⟩

variable {Y : Type*} [TopologicalSpace Y] {τ : TriangulationB Y}

open TriangulationB

/-- A simplex with at most two vertices is a segment. -/
theorem exists_segment_cover {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty) (hs : s.card ≤ 2) :
    ∃ γ : ℝ →ᵃ[ℝ] (Fin n → ℝ), closedFace s ⊆ Set.range γ := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ s, ∀ i ∈ s, i = a ∨ i = b := by
    by_cases h : ∃ b ∈ s, b ≠ a
    · obtain ⟨b, hb, hba⟩ := h
      refine ⟨b, hb, fun i hi => by_contra fun h => ?_⟩
      rw [not_or] at h
      have := Finset.card_le_card
        (show ({i, a, b} : Finset (Fin n)) ⊆ s by simp [Finset.insert_subset_iff, hi, ha, hb])
      rw [Finset.card_eq_three.2 ⟨i, a, b, h.1, h.2, hba.symm, rfl⟩] at this
      omega
    · push Not at h
      exact ⟨a, ha, fun i hi => Or.inl (h i hi)⟩
  refine ⟨AffineMap.lineMap (Pi.single a 1) (Pi.single b 1), fun y hy => ?_⟩
  rcases eq_or_ne a b with rfl | hne
  · refine ⟨0, ?_⟩
    have h1 : y a = 1 := by
      rw [← hy.1.2, Finset.sum_eq_single a (fun i _ hia => hy.2 i fun hi =>
        hia (by simpa using hab i hi)) (by simp)]
    funext i
    rcases eq_or_ne i a with rfl | hia
    · simp [h1]
    · simp [hia, hy.2 i fun hi => hia (by simpa using hab i hi)]
  · refine ⟨y b, funext fun i => ?_⟩
    have h1 : y a + y b = 1 := by
      rw [← hy.1.2, Finset.sum_eq_add a b hne (fun i _ hi => hy.2 i fun hi' =>
        (hab i hi').elim hi.1 hi.2) (by simp) (by simp)]
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i a with rfl | hia
    · simp [hne, show 1 - y b = y i by linarith]
    rcases eq_or_ne i b with rfl | hib
    · simp [hne.symm]
    · simp [hia, hib, hy.2 i fun hi => (hab i hi).elim hia hib]

variable [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) 1 Y]

omit [T2Space Y] [CompactSpace Y] in
/-- In a `C¹` triangulation of a three-manifold, every neighbourhood of a point holds a connected
set that meets none of the edges and vertices through the point and contains all the nearby points
on no edge or vertex. -/
theorem exists_ball_off_edges (hτ : τ.IsOfClass (𝓡 3) 1) (x : τ.complex.stdRealization)
    {W : Set τ.complex.stdRealization} (hW : W ∈ 𝓝 x) :
    ∃ U : Set τ.complex.stdRealization, IsPreconnected U ∧ U ⊆ W ∧
      (∀ z ∈ U, ∀ s ∈ τ.complex.faces, s.card ≤ 2 → (x : Fin τ.numVertices → ℝ) ∈ closedFace s →
        (z : Fin τ.numVertices → ℝ) ∉ closedFace s) ∧
      ∀ᶠ z : τ.complex.stdRealization in 𝓝 x, (∀ s ∈ τ.complex.faces, s.card ≤ 2 →
        (z : Fin τ.numVertices → ℝ) ∉ closedFace s) → z ∈ U := by
  classical
  let ι := {s : Finset (Fin τ.numVertices) //
    s ∈ τ.complex.faces ∧ s.card ≤ 2 ∧ (x : Fin τ.numVertices → ℝ) ∈ closedFace s}
  choose G L δ hδ hsrc hG hsm using fun s : ι => hτ.exists_chartFun x s.2.1 s.2.2.2
  choose γ hγ using fun s : ι => exists_segment_cover (τ.nonempty_of_mem _ s.2.1) s.2.2.1
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (τ.toHomeomorph x) with hφ
  -- a ball of the chart over `W` and the balls of the edges
  have hN : ∀ᶠ z : τ.complex.stdRealization in 𝓝 x, z ∈ W ∧
      τ.toHomeomorph z ∈ φ.source ∧
      ∀ s : ι, (z : Fin τ.numVertices → ℝ) ∈ Metric.ball (x : Fin τ.numVertices → ℝ) (δ s) := by
    have h1 : ∀ᶠ z in 𝓝 x, τ.toHomeomorph z ∈ φ.source :=
      τ.toHomeomorph.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (mem_chart_source _ _))
    exact (Filter.eventually_of_mem hW fun z hz => hz).and (h1.and (eventually_all.2 fun s =>
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (hδ s))))
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 hN
  have himg : IsOpen (φ '' (τ.toHomeomorph '' N)) :=
    φ.isOpen_image_of_subset_source (τ.toHomeomorph.isOpen_image.2 hNo)
      (image_subset_iff.2 fun z hz => (hN hz).2.1)
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 himg _ (mem_image_of_mem φ (mem_image_of_mem τ.toHomeomorph hxN))
  set B := Metric.ball (φ (τ.toHomeomorph x)) r
  set S : ι → Set ℝ := fun s =>
    γ s ⁻¹' (closedFace s.1 ∩ Metric.ball (x : Fin τ.numVertices → ℝ) (δ s))
  have hconn : IsPreconnected (B \ ⋃ s, (G s ∘ γ s) '' S s) :=
    isPreconnected_diff_iUnion_curve (by simp) (convex_ball _ _) Metric.isOpen_ball
      (fun s => ((convex_closedFace _).inter (convex_ball _ _)).affine_preimage _)
      fun s => (hsm s).1.comp (⟨γ s, (γ s).continuous_of_finiteDimensional⟩ :
        ℝ →ᴬ[ℝ] (Fin τ.numVertices → ℝ)).contDiff.contDiffOn fun μ hμ => hμ
  set f : EuclideanSpace ℝ (Fin 3) → τ.complex.stdRealization :=
    fun y => τ.toHomeomorph.symm (φ.symm y)
  have hf : ∀ y ∈ B, f y ∈ N ∧ φ (τ.toHomeomorph (f y)) = y := fun y hy => by
    obtain ⟨-, ⟨z, hz, rfl⟩, rfl⟩ := hball hy
    have : f (φ (τ.toHomeomorph z)) = z := by
      simp only [f, φ.left_inv (hN hz).2.1, Homeomorph.symm_apply_apply]
    rw [this]
    exact ⟨hz, rfl⟩
  have hfc : ContinuousOn f B := τ.toHomeomorph.symm.continuous.comp_continuousOn
    (φ.continuousOn_symm.mono fun y hy => (hf y hy).2 ▸ φ.map_source (hN (hf y hy).1).2.1)
  refine ⟨f '' (B \ ⋃ s, (G s ∘ γ s) '' S s), hconn.image f (hfc.mono sdiff_subset), ?_, ?_, ?_⟩
  · rintro - ⟨y, hy, rfl⟩
    exact (hN (hf y hy.1).1).1
  · rintro - ⟨y, hy, rfl⟩ s hs h2 hxs hys
    obtain ⟨μ, hμ⟩ := hγ ⟨s, hs, h2, hxs⟩ hys
    refine hy.2 (mem_iUnion.2 ⟨⟨s, hs, h2, hxs⟩, μ,
      ⟨hμ.symm ▸ hys, hμ.symm ▸ (hN (hf y hy.1).1).2.2 _⟩, ?_⟩)
    rw [Function.comp_apply, hμ, hG _ (f y) hys]
    simpa [hφ] using (hf y hy.1).2
  · have hcont : ∀ᶠ z in 𝓝 x, φ (τ.toHomeomorph z) ∈ B :=
      (ContinuousAt.comp (φ.continuousAt (mem_chart_source _ _))
        τ.toHomeomorph.continuous.continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    filter_upwards [hcont, hNo.mem_nhds hxN] with z hzB hzN hz
    refine ⟨φ (τ.toHomeomorph z), ⟨hzB, fun h => ?_⟩, ?_⟩
    · obtain ⟨s, μ, hμ, he⟩ := mem_iUnion.1 h
      let w : τ.complex.stdRealization := ⟨γ s μ, mem_iUnion₂.2 ⟨s.1, s.2.1, hμ.1⟩⟩
      rw [Function.comp_apply, hG s w hμ.1] at he
      have hw : w = z := τ.toHomeomorph.injective
        (φ.injOn (hsrc s w hμ) (hN hzN).2.1 (by simpa [hφ] using he))
      exact hz s.1 s.2.1 s.2.2.1 (hw ▸ hμ.1)
    · simp only [f, φ.left_inv (hN hzN).2.1, Homeomorph.symm_apply_apply]

omit [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) 1 Y] in
/-- Near a point of a tetrahedron there are points of it on no simplex with fewer vertices. -/
theorem exists_inner_mem_of_mem_nhds (s : τ.Simplex 3) {x : τ.complex.stdRealization}
    (hx : (x : Fin τ.numVertices → ℝ) ∈ closedFace s.1) {V : Set τ.complex.stdRealization}
    (hV : V ∈ 𝓝 x) :
    ∃ z ∈ V, (z : Fin τ.numVertices → ℝ) ∈ closedFace s.1 ∧
      ∀ u : Finset (Fin τ.numVertices), u.card ≤ 2 →
        (z : Fin τ.numVertices → ℝ) ∉ closedFace u := by
  classical
  have hb : (fun i => if i ∈ s.1 then (4 : ℝ)⁻¹ else 0) ∈ closedFace s.1 := by
    refine ⟨⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩, fun i hi => if_neg hi⟩
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, s.2.2]
    norm_num
  set b : Fin τ.numVertices → ℝ := fun i => if i ∈ s.1 then (4 : ℝ)⁻¹ else 0
  obtain ⟨ε, hε, hV⟩ := Metric.mem_nhds_iff.1 hV
  set θ := min 1 (ε / (‖b - x‖ + 1))
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hz : (x : Fin τ.numVertices → ℝ) + θ • (b - x) ∈ closedFace s.1 :=
    (convex_closedFace _).add_smul_sub_mem hx hb ⟨hθ.le, min_le_left _ _⟩
  refine ⟨⟨_, mem_iUnion₂.2 ⟨s.1, s.2.1, hz⟩⟩, hV ?_, hz, fun u hu hzu => ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hθ]
    have h1 : θ * (‖b - x‖ + 1) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    linarith
  · have : s.1 ⊆ u := fun i hi => mem_of_mem_closedFace_of_ne_zero hzu <| by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have h0 := hx.1.1 i
      have h1 : 0 < θ * b i := mul_pos hθ (by simp [b, hi])
      nlinarith [min_le_left (1 : ℝ) (ε / (‖b - x‖ + 1))]
    have := (Finset.card_le_card this).trans hu
    rw [s.2.2] at this
    omega

omit [T2Space Y] in
/-- **A property of tetrahedra that is kept across triangles is constant on a star.** In a
triangulation of class `C¹` of a closed three-manifold it is the same at all tetrahedra at a
simplex as soon as it is the same at the two sides of each triangle at the simplex. -/
theorem eq_of_eq_across_triangles (hτ : τ.IsOfClass (𝓡 3) 1) {k : ℕ} (t : τ.Simplex k)
    (χ : τ.Simplex 3 → Prop)
    (hχ : ∀ s s' i i', s.face i = s'.face i' → t.1 ⊆ (s.face i).1 → χ s = χ s')
    (s₁ s₂ : τ.Simplex 3) (h₁ : t.1 ⊆ s₁.1) (h₂ : t.1 ⊆ s₂.1) : χ s₁ = χ s₂ := by
  classical
  have hpos : (0 : ℝ) < (t.1.card : ℝ)⁻¹ := by
    rw [t.2.2]
    positivity
  have hxt : (fun i => if i ∈ t.1 then (t.1.card : ℝ)⁻¹ else 0) ∈ closedFace t.1 := by
    refine ⟨⟨fun i => by dsimp only; split_ifs <;> first | exact hpos.le | exact le_rfl, ?_⟩,
      fun i hi => if_neg hi⟩
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (by rw [t.2.2]; positivity)]
  let x : τ.complex.stdRealization := ⟨_, mem_iUnion₂.2 ⟨t.1, t.2.1, hxt⟩⟩
  -- the points with the simplex in the carrier
  let W : Set τ.complex.stdRealization := ⋂ i ∈ t.1, τ.complex.openStarB i
  have hW : W ∈ 𝓝 x := (isOpen_biInter_finset fun i _ => τ.complex.isOpen_openStar i).mem_nhds
    (mem_iInter₂.2 fun i hi => show (0 : ℝ) < ite _ _ _ by rwa [if_pos hi])
  have hsub : ∀ z ∈ W, ∀ u : Finset (Fin τ.numVertices),
      (z : Fin τ.numVertices → ℝ) ∈ closedFace u → t.1 ⊆ u := fun z hz u hu i hi =>
    mem_of_mem_closedFace_of_ne_zero hu (mem_iInter₂.1 hz i hi).ne'
  obtain ⟨U, hU, hUW, hedge, hnear⟩ := exists_ball_off_edges hτ x hW
  let C : Prop → Set τ.complex.stdRealization := fun b =>
    ⋃ s : {s : τ.Simplex 3 // (χ s = χ s₁) = b}, Subtype.val ⁻¹' closedFace s.1.1
  have hclosed : ∀ b, IsClosed (C b) := fun b => isClosed_iUnion_of_finite fun s =>
    (isClosed_closedFace _).preimage continuous_subtype_val
  have hcover : U ⊆ C True ∪ C False := fun z _ => by
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 z.2
    obtain ⟨s, hs⟩ := exists_tetrahedron_superset τ
      (⟨u, hu, (Nat.succ_pred_eq_of_pos (τ.nonempty_of_mem u hu).card_pos).symm⟩ :
        τ.Simplex (u.card - 1))
    by_cases h : χ s = χ s₁
    · exact Or.inl (mem_iUnion.2 ⟨⟨s, eq_true h⟩, closedFace_mono hs hzu⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨s, eq_false h⟩, closedFace_mono hs hzu⟩)
  have hmeet : ∀ s : τ.Simplex 3, t.1 ⊆ s.1 → (U ∩ C (χ s = χ s₁)).Nonempty := fun s hs => by
    obtain ⟨z, hz, hzs, hne⟩ := exists_inner_mem_of_mem_nhds s (x := x)
      (closedFace_mono hs hxt) hnear
    exact ⟨z, hz fun u _ hu => hne u hu, mem_iUnion.2 ⟨⟨s, rfl⟩, hzs⟩⟩
  by_contra hne
  obtain ⟨z, hzU, hz, hz'⟩ := isPreconnected_closed_iff.1 hU _ _ (hclosed True) (hclosed False)
    hcover (by simpa using hmeet s₁ h₁) (by simpa [eq_false (Ne.symm hne)] using hmeet s₂ h₂)
  obtain ⟨⟨s, hs⟩, hzs⟩ := mem_iUnion.1 hz
  obtain ⟨⟨s', hs'⟩, hzs'⟩ := mem_iUnion.1 hz'
  refine of_eq_false hs' ?_
  have hm : (z : Fin τ.numVertices → ℝ) ∈ closedFace (s.1 ∩ s'.1) :=
    ⟨hzs.1, fun i hi => by
      by_cases h : i ∈ s.1
      · exact hzs'.2 i fun h' => hi (Finset.mem_inter.2 ⟨h, h'⟩)
      · exact hzs.2 i h⟩
  have htm := hsub z (hUW hzU) _ hm
  have hne' : (s.1 ∩ s'.1).Nonempty := (Finset.card_pos.1 (by rw [t.2.2]; omega)).mono htm
  have hface := τ.down_closed _ s.2.1 _ Finset.inter_subset_left hne'
  have hcard : 2 < (s.1 ∩ s'.1).card := lt_of_not_ge fun h =>
    hedge z hzU _ hface h (closedFace_mono htm hxt) hm
  rcases (Finset.card_le_card (Finset.inter_subset_left (s₁ := s.1) (s₂ := s'.1))).lt_or_eq with
    h | h
  · rw [s.2.2] at h
    have h3 : (s.1 ∩ s'.1).card = 2 + 1 := by omega
    obtain ⟨i, hi⟩ := exists_face_eq_of_subset (t := ⟨_, hface, h3⟩) (s := s)
      Finset.inter_subset_left
    obtain ⟨i', hi'⟩ := exists_face_eq_of_subset (t := ⟨_, hface, h3⟩) (s := s')
      Finset.inter_subset_right
    rw [← hχ s s' i i' (hi.trans hi'.symm) (by rw [hi]; exact htm)]
    exact of_eq_true hs
  · have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge
    have : s = s' := Subtype.ext <| Finset.eq_of_subset_of_card_le
      (h1 ▸ Finset.inter_subset_right) (by rw [s.2.2, s'.2.2])
    exact this ▸ of_eq_true hs

end LatticeConjectures
