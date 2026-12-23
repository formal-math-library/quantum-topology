/-
Spheres off a family and the faces on their sides.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Data
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Round

/-!
# Splittings of a picture

A sphere off a family of spheres is a sphere of the picture, and its sides there hold the balls
of the faces which look into them.

## Main results

* `HandleCalculus.Calculus.IsSphereFamily.exists_side_band`: a band of a face is on one side.
* `HandleCalculus.Calculus.HasSide.exists_split`: the sides in the picture.
* `HandleCalculus.Calculus.IsCut c X J U V`: `U` and `V` witness that `X` has the faces `J` on
  one side.
* `HandleCalculus.Calculus.isCut_of_areSides`: the converse.
* `HandleCalculus.Calculus.exists_isSphereChart_picture`: the sphere in the picture.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree}

/-- The sets `U` and `V` are the two sides by which `X` separates the faces in `J` from the
others. -/
structure IsCut (c : Fin k → S2 × ℝ → N) (X : Set N) (J : Set (Fin k × Bool)) (U V : Set N) :
    Prop where
  /-- The first side is open. -/
  isOpen_left : IsOpen U
  /-- The second side is open. -/
  isOpen_right : IsOpen V
  /-- The sides are disjoint. -/
  disjoint : Disjoint U V
  /-- They fill the complement. -/
  union_eq : U ∪ V = (X ∪ ⋃ l, core (c l))ᶜ
  /-- The chosen faces look into the first side. -/
  faceIn_left : ∀ q ∈ J, FaceIn c q U
  /-- The other faces look into the second side. -/
  faceIn_right : ∀ q ∉ J, FaceIn c q V

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- Sides with their faces give a splitting. -/
theorem IsCut.hasSide {X U V : Set N} {J : Set (Fin k × Bool)} (h : IsCut c X J U V) :
    HasSide c X J :=
  ⟨U, V, h.isOpen_left, h.isOpen_right, h.disjoint, h.union_eq, h.faceIn_left, h.faceIn_right⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A point of a collar off its middle is off all spheres. -/
theorem IsSphereFamily.mem_compl (hc : IsSphereFamily c) (l : Fin k) (v : S2) {t : ℝ}
    (ht : t ≠ 0) : c l (v, t) ∈ (⋃ l, core (c l))ᶜ := fun h => by
  obtain ⟨l', hl'⟩ := mem_iUnion.1 h
  by_cases he : l' = l
  · subst he; exact notMem_core (hc.isSphereChart _).injective ht hl'
  · obtain ⟨u, hu⟩ := hl'
    exact disjoint_left.1 (hc.disjoint he) (mem_range_self (u, (0 : ℝ))) ⟨(v, t), hu.symm⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The complement of the spheres is open. -/
theorem IsSphereFamily.isOpen_compl [T2Space N] (hc : IsSphereFamily c) :
    IsOpen (⋃ l, core (c l))ᶜ :=
  (isClosed_iUnion_of_finite fun l => (hc.isSphereChart l).isCompact_core.isClosed).isOpen_compl

omit [IsManifold (𝓡 3) ∞ N] in
/-- A band of a sphere misses a closed set off the sphere. -/
theorem IsSphereFamily.exists_band (hc : IsSphereFamily c) (l : Fin k) {L : Set N}
    (hL : IsClosed L) (hd : Disjoint L (core (c l))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ v t, |t| < δ → c l (v, t) ∉ L := by
  obtain ⟨u, w, -, hw, hu1, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : ℝ)))
    (hL.isOpen_compl.preimage (hc.isSphereChart l).isOpenEmbedding.continuous) (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact fun h => disjoint_left.1 hd h (mem_core (c l) v))
  obtain ⟨δ, hδ, hδw⟩ := nhds_basis_ball.mem_iff.1 (hw.mem_nhds (hw0 rfl))
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun v t ht => ?_⟩
  exact huw (⟨hu1 (mem_univ v), hδw (by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_left _ _))⟩ : (v, t) ∈ u ×ˢ w)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A face with a band in a set looks into it. -/
theorem faceIn_of_band {q : Fin k × Bool} {U : Set N} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v, ∀ t ∈ Ioo 0 δ, c q.1 (v, faceSign q.2 * t) ∈ U) : FaceIn c q U := fun v =>
  eventually_of_mem (Ioo_mem_nhdsGT hδ) (h v)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A face does not look into two disjoint sets. -/
theorem FaceIn.not_disjoint {q : Fin k × Bool} {U V : Set N} (hU : FaceIn c q U)
    (hV : FaceIn c q V) : ¬Disjoint U V := fun hd => by
  obtain ⟨t, h1, h2⟩ := ((hU ⟨EuclideanSpace.single 0 1, by simp⟩).and
    (hV ⟨EuclideanSpace.single 0 1, by simp⟩)).exists
  exact disjoint_left.1 hd h1 h2

omit [IsManifold (𝓡 3) ∞ N] in
/-- **A band of a face is on one side.** -/
theorem IsSphereFamily.exists_side_band (hc : IsSphereFamily c) {X U V : Set N} (hX : IsClosed X)
    (hd : ∀ l, Disjoint X (core (c l))) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hu : U ∪ V = (X ∪ ⋃ l, core (c l))ᶜ) (q : Fin k × Bool) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ((∀ v, ∀ t ∈ Ioo 0 δ, c q.1 (v, faceSign q.2 * t) ∈ U) ∨
      ∀ v, ∀ t ∈ Ioo 0 δ, c q.1 (v, faceSign q.2 * t) ∈ V) := by
  obtain ⟨δ, hδ, hδ', hband⟩ := hc.exists_band q.1 hX (hd q.1)
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have hcont : Continuous fun p : S2 × ℝ => c q.1 (p.1, faceSign q.2 * p.2) :=
    (hc.isSphereChart q.1).isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hsub : (fun p : S2 × ℝ => c q.1 (p.1, faceSign q.2 * p.2)) '' univ ×ˢ Ioo 0 δ ⊆ U ∪ V := by
    rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩
    have habs : |faceSign q.2 * t| = t := by
      cases q.2 <;> simp [faceSign, abs_of_pos ht.1]
    rw [hu, mem_compl_iff, mem_union, not_or]
    refine ⟨hband v _ (habs.symm ▸ ht.2), hc.mem_compl q.1 v ?_⟩
    exact mul_ne_zero (by cases q.2 <;> simp [faceSign]) ht.1.ne'
  refine ⟨δ, hδ, hδ', ?_⟩
  rcases ((isPreconnected_univ.prod isPreconnected_Ioo).image _
    hcont.continuousOn).subset_or_subset hU hV hUV hsub with h | h
  · exact Or.inl fun v t ht => h ⟨(v, t), ⟨mem_univ v, ht⟩, rfl⟩
  · exact Or.inr fun v t ht => h ⟨(v, t), ⟨mem_univ v, ht⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A face looking into a side has a band in it. -/
theorem FaceIn.exists_band (hc : IsSphereFamily c) {X U V : Set N} (hX : IsClosed X)
    (hd : ∀ l, Disjoint X (core (c l))) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hu : U ∪ V = (X ∪ ⋃ l, core (c l))ᶜ) {q : Fin k × Bool} (h : FaceIn c q U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ v, ∀ t ∈ Ioo 0 δ, c q.1 (v, faceSign q.2 * t) ∈ U := by
  obtain ⟨δ, hδ, hδ', hside⟩ := hc.exists_side_band hX hd hU hV hUV hu q
  exact ⟨δ, hδ, hδ', hside.resolve_right fun h' => h.not_disjoint (faceIn_of_band hδ h') hUV⟩

/-- **The sides in the picture.** The sides of a sphere hold the balls of the faces looking into
them. -/
theorem HasSide.exists_split (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e) {X : Set N}
    (hX : IsClosed X) (hd : ∀ l, Disjoint X (core (c l))) {J : Set (Fin k × Bool)}
    (hs : HasSide c X J) :
    ∃ (R : ℝ) (P Q : Set SphereThree), 1 / 2 < R ∧ R ≤ 1 ∧ AreSides (ι '' X) P Q ∧
      (∀ q ∈ J, e q '' closedBall 0 R ⊆ P) ∧ ∀ q ∉ J, e q '' closedBall 0 R ⊆ Q := by
  obtain ⟨U, V, hU, hV, hUV, hu, hJU, hJV⟩ := hs
  set C := (⋃ l, core (c l))ᶜ
  have hUC : U ⊆ C := fun x hx h => (hu.subset (Or.inl hx)) (Or.inr h)
  have hVC : V ⊆ C := fun x hx h => (hu.subset (Or.inr hx)) (Or.inr h)
  have hXC : X ⊆ C := fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl
  classical
  have hband : ∀ q : Fin k × Bool, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ v, ∀ t ∈ Ioo 0 δ,
      c q.1 (v, faceSign q.2 * t) ∈ if q ∈ J then U else V := fun q => by
    by_cases hq : q ∈ J
    · simpa only [if_pos hq] using (hJU q hq).exists_band hc hX hd hU hV hUV hu
    · simpa only [if_neg hq] using
        (hJV q hq).exists_band hc hX hd hV hU hUV.symm (union_comm U V ▸ hu)
  choose δ hδ hδ' hδband using hband
  obtain ⟨η, ⟨hηδ, hη'⟩, hη⟩ : ∃ η : ℝ, ((∀ q, η < δ q) ∧ η < 1 / 2) ∧ 0 < η :=
    ((((eventually_all.2 fun q => (eventually_lt_nhds (hδ q) :)).and
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  set S : Set (Fin k × Bool) → Set SphereThree := fun K =>
    ⋃ q ∈ K, e q '' ball 0 (1 / 2 + η)
  have hball : ∀ q, ∀ u ∈ ball (0 : E3) (1 / 2 + η), e q u ∈ e q '' closedBall 0 (1 / 2) ∨
      e q u ∈ ι '' if q ∈ J then U else V := fun q u hu => by
    rcases le_or_gt ‖u‖ (1 / 2) with h | h
    · exact Or.inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h))
    · have hu' : ‖u‖ - 1 / 2 < δ q := by linarith [mem_ball_zero_iff.1 hu, hηδ q]
      have hne : ‖u‖ ≠ 0 := by linarith
      refine Or.inr ⟨_, hδband q ⟨‖u‖⁻¹ • u, ?_⟩ (‖u‖ - 1 / 2) ⟨by linarith, hu'⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
      · rw [hι.apply_face q.1 q.2 _ ‖u‖ h (by linarith [hδ' q]), smul_smul, mul_inv_cancel₀ hne,
          one_smul]
  have hoff : ∀ x ∈ C, ∀ q, ι x ∉ e q '' closedBall 0 (1 / 2) := fun x hx q h =>
    hι.image_eq.subset (mem_image_of_mem ι hx) (mem_iUnion.2 ⟨q, h⟩)
  have himage : ∀ {A B : Set N}, A ⊆ C → B ⊆ C → Disjoint A B → Disjoint (ι '' A) (ι '' B) :=
    fun hA hB hAB => disjoint_left.2 fun y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ =>
      disjoint_left.1 hAB ha (hι.injOn (hB hb) (hA ha) (hby.trans hay.symm) ▸ hb)
  refine ⟨1 / 2 + η / 2, ι '' U ∪ S J, ι '' V ∪ S Jᶜ, by linarith, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith
  · refine (isOpen_image_of_isLocalDiffeomorphAt hU fun x hx =>
      hι.isLocalDiffeomorphAt x (hUC hx)).union (isOpen_biUnion fun q _ => ?_)
    exact (hι.isLocalDiffeomorph_ball q).isLocalHomeomorph.isOpenMap _ isOpen_ball
  · refine (isOpen_image_of_isLocalDiffeomorphAt hV fun x hx =>
      hι.isLocalDiffeomorphAt x (hVC hx)).union (isOpen_biUnion fun q _ => ?_)
    exact (hι.isLocalDiffeomorph_ball q).isLocalHomeomorph.isOpenMap _ isOpen_ball
  · have hcase : ∀ y ∈ ι '' U ∪ S J, y ∈ ι '' U ∨ ∃ q ∈ J, y ∈ e q '' closedBall 0 (1 / 2) := by
      rintro y (hy | hy)
      · exact Or.inl hy
      · obtain ⟨q, hq, u, hu, rfl⟩ := mem_iUnion₂.1 hy
        rcases hball q u hu with h | h
        · exact Or.inr ⟨q, hq, h⟩
        · exact Or.inl (by simpa only [if_pos hq] using h)
    have hcase' : ∀ y ∈ ι '' V ∪ S Jᶜ, y ∈ ι '' V ∨ ∃ q ∉ J, y ∈ e q '' closedBall 0 (1 / 2) := by
      rintro y (hy | hy)
      · exact Or.inl hy
      · obtain ⟨q, hq, u, hu, rfl⟩ := mem_iUnion₂.1 hy
        rcases hball q u hu with h | h
        · exact Or.inr ⟨q, hq, h⟩
        · exact Or.inl (by simpa only [if_neg hq] using h)
    refine disjoint_left.2 fun y hy hy' => ?_
    rcases hcase y hy with h1 | ⟨q, hq, h1⟩ <;> rcases hcase' y hy' with h2 | ⟨q', hq', h2⟩
    · exact disjoint_left.1 (himage hUC hVC hUV) h1 h2
    · obtain ⟨x, hx, rfl⟩ := h1
      exact hoff x (hUC hx) q' h2
    · obtain ⟨x, hx, rfl⟩ := h2
      exact hoff x (hVC hx) q h1
    · exact disjoint_left.1 ((hι.disjoint_ball (show q ≠ q' by rintro rfl; exact hq' hq)).mono (image_subset_range _ _)
        (image_subset_range _ _)) h1 h2
  · ext y
    constructor
    · intro hy hyX
      obtain ⟨x, hx, rfl⟩ := hyX
      have hxUV : x ∉ U ∧ x ∉ V :=
        ⟨fun h => hu.subset (Or.inl h) (Or.inl hx), fun h => hu.subset (Or.inr h) (Or.inl hx)⟩
      have hmem : ∀ A ⊆ C, x ∉ A → ι x ∉ ι '' A := fun A hA hxA ⟨a, ha, hax⟩ =>
        hxA (hι.injOn (hA ha) (hXC hx) hax ▸ ha)
      rcases hy with (hy | hy) | (hy | hy)
      · exact hmem U hUC hxUV.1 hy
      · obtain ⟨q, hq, u, hu, he⟩ := mem_iUnion₂.1 hy
        rcases hball q u hu with h | h
        · exact hoff x (hXC hx) q (he ▸ h)
        · exact hmem U hUC hxUV.1 (he ▸ by simpa only [if_pos hq] using h)
      · exact hmem V hVC hxUV.2 hy
      · obtain ⟨q, hq, u, hu, he⟩ := mem_iUnion₂.1 hy
        rcases hball q u hu with h | h
        · exact hoff x (hXC hx) q (he ▸ h)
        · exact hmem V hVC hxUV.2 (he ▸ by simpa only [if_neg hq] using h)
    · intro hy
      by_cases hy' : y ∈ ⋃ q, e q '' closedBall 0 (1 / 2)
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hy'
        have hb : y ∈ e q '' ball 0 (1 / 2 + η) :=
          image_mono (closedBall_subset_ball (by linarith)) hq
        by_cases hqJ : q ∈ J
        · exact Or.inl (Or.inr (mem_biUnion hqJ hb))
        · exact Or.inr (Or.inr (mem_biUnion hqJ hb))
      · obtain ⟨x, hx, rfl⟩ : y ∈ ι '' C := hι.image_eq.symm.subset hy'
        rcases (hu.symm.subset (fun h => h.elim (fun h' => hy ⟨x, h', rfl⟩) hx) : x ∈ U ∪ V) with
          h | h
        · exact Or.inl (Or.inl ⟨x, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨x, h, rfl⟩)
  · exact fun q hq => subset_trans (image_mono (closedBall_subset_ball (by linarith)))
      ((subset_biUnion_of_mem (u := fun q => e q '' ball 0 (1 / 2 + η)) hq).trans
        subset_union_right)
  · exact fun q hq => subset_trans (image_mono (closedBall_subset_ball (by linarith)))
      ((subset_biUnion_of_mem (u := fun q => e q '' ball 0 (1 / 2 + η))
        (show q ∈ Jᶜ from hq)).trans subset_union_right)

variable [T2Space N]

/-- A sphere with the balls of some faces on one of its sides has these faces on a side. -/
theorem isCut_of_areSides (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e) {X : Set N}
    (hX : X ⊆ (⋃ l, core (c l))ᶜ) {P Q : Set SphereThree} (h : AreSides (ι '' X) P Q)
    {J : Set (Fin k × Bool)} (hJ : ∀ q ∈ J, e q '' closedBall 0 (1 / 2) ⊆ P)
    (hJ' : ∀ q ∉ J, e q '' closedBall 0 (1 / 2) ⊆ Q) :
    IsCut c X J ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' P) ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' Q) := by
  set C := (⋃ l, core (c l))ᶜ
  have hcont : ContinuousOn ι C := fun x hx =>
    (hι.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hface : ∀ q : Fin k × Bool, ∀ A, IsOpen A → e q '' closedBall 0 (1 / 2) ⊆ A →
      FaceIn c q (C ∩ ι ⁻¹' A) := fun q A hA hqA v => by
    have htend : Tendsto (fun t : ℝ => e q ((1 / 2 + t) • (v : E3))) (𝓝[>] 0)
        (𝓝 (e q ((1 / 2 : ℝ) • (v : E3)))) :=
      (((hι.isLocalDiffeomorph_ball q).contMDiff.continuous.comp
        ((continuous_const.add continuous_id).smul continuous_const)).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
    have hmem : e q ((1 / 2 : ℝ) • (v : E3)) ∈ A := hqA (mem_image_of_mem _ (by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]))
    filter_upwards [htend.eventually (hA.mem_nhds hmem),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht ht'
    refine ⟨hc.mem_compl q.1 v (mul_ne_zero (by cases q.2 <;> simp [faceSign]) ht'.1.ne'), ?_⟩
    have := hι.apply_face q.1 q.2 v (1 / 2 + t) (by linarith [ht'.1]) (by linarith [ht'.2])
    rw [add_sub_cancel_left] at this
    show ι _ ∈ A
    rw [this]
    exact ht
  refine ⟨hcont.isOpen_inter_preimage hc.isOpen_compl h.isOpen_left,
    hcont.isOpen_inter_preimage hc.isOpen_compl h.isOpen_right,
    (h.disjoint.preimage ι).mono inter_subset_right inter_subset_right, ?_,
    fun q hq => hface q P h.isOpen_left (hJ q hq), fun q hq => hface q Q h.isOpen_right (hJ' q hq)⟩
  rw [← inter_union_distrib_left, ← preimage_union, h.union_eq, compl_union, inter_comm]
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff]
  exact and_congr_left fun hx => not_congr
    ⟨fun ⟨y, hy, hxy⟩ => hι.injOn (hX hy) hx hxy ▸ hy, fun h => mem_image_of_mem ι h⟩

/-- **The sphere in the picture.** -/
theorem exists_isSphereChart_picture (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    {cX : S2 × ℝ → N} (hcX : IsSphereChart cX) (hd : ∀ l, Disjoint (core cX) (core (c l))) :
    ∃ d : S2 × ℝ → SphereThree, IsSphereChart d ∧ core d = ι '' core cX := by
  obtain ⟨c', hc', hcore, hr, -⟩ := hcX.exists_squeeze_into hc.isOpen_compl fun x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd l) hx hl
  refine ⟨ι ∘ c', hc'.comp hι.injOn (fun x hx => (hr hx).1) hι.isLocalDiffeomorphAt, ?_⟩
  rw [← hcore, core, core, ← range_comp]
  rfl

end HandleCalculus.Calculus

end
