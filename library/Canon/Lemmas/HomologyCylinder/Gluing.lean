/-
The space obtained by gluing two homology cylinders is a manifold.
-/
import Canon.Lemmas.HomologyCylinder.BoundaryPair
import Canon.Lemmas.HomologyCylinder.MappingCylinder

/-!
# Gluing two homology cylinders

A compact Hausdorff space covered by embedded copies of two homology cylinders `M`, `N`, which
meet exactly in the identified points `i₊^M(x) = i₋^N(x)`, is a 3-manifold whose boundary consists
of the bottom of `M` and the top of `N`.  Away from the seam the charts are those of `M` and `N`,
over the interior of the seam two product collars are put face to face, and along the circle two
corner coordinate systems fill a half-space.

## Main definitions and results

* `HomologyCylinder.IsGlued M N jM jN`: the hypotheses.
* `HomologyCylinder.IsGlued.isTopologicalManifold`: the manifold and its boundary.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

/-- A chart of a space is carried by an embedding to the target, around a point which has a
neighbourhood with open image. -/
theorem exists_chart_of_isOpen_image {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] {j : X → Y} (hj : IsEmbedding j) (Φ : OpenPartialHomeomorph X E)
    {O : Set X} (hO : IsOpen O) (hjO : IsOpen (j '' O)) {x : X} (hxO : x ∈ O) (hx : x ∈ Φ.source) :
    ∃ Ψ : OpenPartialHomeomorph Y E, j x ∈ Ψ.source ∧ Ψ (j x) = Φ x := by
  have : Nonempty O := ⟨⟨x, hxO⟩⟩
  have h : IsOpenEmbedding fun p : O => j p :=
    ⟨hj.comp IsEmbedding.subtypeVal, by
      rw [show range (fun p : O => j p) = j '' O by rw [← image_eq_range]]; exact hjO⟩
  let e := h.toOpenPartialHomeomorph
  let v := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  refine ⟨e.symm.trans (v.trans Φ), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨⟨x, hxO⟩, trivial, rfl⟩, ?_⟩
    rw [mem_preimage, show e.symm (j x) = ⟨x, hxO⟩ from
      h.toOpenPartialHomeomorph_left_inv (x := ⟨x, hxO⟩)]
    exact ⟨trivial, hx⟩
  · rw [OpenPartialHomeomorph.trans_apply, show e.symm (j x) = ⟨x, hxO⟩ from
      h.toOpenPartialHomeomorph_left_inv (x := ⟨x, hxO⟩)]
    rfl

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {P : Type} [TopologicalSpace P]

/-- A space covered by embedded copies of `M` and `N` which meet exactly in the identified points
of the top of `M` and the bottom of `N`. -/
structure IsGlued (M N : HomologyCylinder S) (jM : C(M.carrier, P)) (jN : C(N.carrier, P)) :
    Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space P
  /-- `M` is embedded. -/
  injective_left : Function.Injective jM
  /-- `N` is embedded. -/
  injective_right : Function.Injective jN
  /-- The copies cover. -/
  range_union : range jM ∪ range jN = univ
  /-- The identified points agree. -/
  glue : ∀ x, jM (M.plus x) = jN (N.minus x)
  /-- There are no other common points. -/
  meet : ∀ a b, jM a = jN b → ∃ x, a = M.plus x ∧ b = N.minus x

namespace IsGlued

variable {M N : HomologyCylinder S} {jM : C(M.carrier, P)} {jN : C(N.carrier, P)}
  (h : IsGlued M N jM jN)

include h

/-- The copy of `M` is closed and embedded. -/
theorem isClosedEmbedding_left : IsClosedEmbedding jM :=
  have := h.t2Space
  jM.continuous.isClosedEmbedding h.injective_left

/-- The copy of `N` is closed and embedded. -/
theorem isClosedEmbedding_right : IsClosedEmbedding jN :=
  have := h.t2Space
  jN.continuous.isClosedEmbedding h.injective_right

/-- The space is compact. -/
theorem compactSpace : CompactSpace P :=
  ⟨h.range_union ▸ (isCompact_range jM.continuous).union (isCompact_range jN.continuous)⟩

/-- A set is open when its traces on both copies are. -/
theorem isOpen_of_preimage {O : Set P} (hM : IsOpen (jM ⁻¹' O)) (hN : IsOpen (jN ⁻¹' O)) :
    IsOpen O := by
  have e : Oᶜ = jM '' (jM ⁻¹' O)ᶜ ∪ jN '' (jN ⁻¹' O)ᶜ := by
    rw [← preimage_compl, ← preimage_compl, image_preimage_eq_inter_range,
      image_preimage_eq_inter_range, ← inter_union_distrib_left, h.range_union, inter_univ]
  rw [← isClosed_compl_iff, e]
  exact (h.isClosedEmbedding_left.isClosedMap _ hM.isClosed_compl).union
    (h.isClosedEmbedding_right.isClosedMap _ hN.isClosed_compl)

/-- A union of images of open sets is open when they contain the same seam points. -/
theorem isOpen_union_image {U : Set M.carrier} {V : Set N.carrier} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x, M.plus x ∈ U ↔ N.minus x ∈ V) : IsOpen (jM '' U ∪ jN '' V) := by
  refine h.isOpen_of_preimage ?_ ?_
  · convert hU using 1
    ext a
    refine ⟨?_, fun ha => Or.inl ⟨a, ha, rfl⟩⟩
    rintro (⟨a', ha', e⟩ | ⟨b, hb, e⟩)
    · exact h.injective_left e ▸ ha'
    · obtain ⟨x, rfl, rfl⟩ := h.meet a b e.symm
      exact (hUV x).2 hb
  · convert hV using 1
    ext b
    refine ⟨?_, fun hb => Or.inr ⟨b, hb, rfl⟩⟩
    rintro (⟨a, ha, e⟩ | ⟨b', hb', e⟩)
    · obtain ⟨x, rfl, rfl⟩ := h.meet a b e
      exact (hUV x).1 ha
    · exact h.injective_right e ▸ hb'

/-- The bottom of `M` and the top of `N`. -/
theorem bottom_or_top_left_iff (a : M.carrier) (ha : a ∉ range M.plus) :
    jM a ∈ range (jM ∘ M.minus) ∪ range (jN ∘ N.plus) ↔ a ∈ manifoldBoundary 3 M.carrier := by
  rw [← M.range_union_range]
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact Or.inr ⟨x, h.injective_left hx⟩
    · obtain ⟨y, rfl, -⟩ := h.meet a _ hx.symm
      exact absurd ⟨y, rfl⟩ ha
  · rintro (h' | ⟨x, rfl⟩)
    · exact absurd h' ha
    · exact Or.inl ⟨x, rfl⟩

/-- The bottom of `M` and the top of `N`, seen in `N`. -/
theorem bottom_or_top_right_iff (b : N.carrier) (hb : b ∉ range N.minus) :
    jN b ∈ range (jM ∘ M.minus) ∪ range (jN ∘ N.plus) ↔ b ∈ manifoldBoundary 3 N.carrier := by
  rw [← N.range_union_range]
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · obtain ⟨y, -, rfl⟩ := h.meet _ b hx
      exact absurd ⟨y, rfl⟩ hb
    · exact Or.inl ⟨x, h.injective_right hx⟩
  · rintro (⟨x, rfl⟩ | h')
    · exact Or.inr ⟨x, rfl⟩
    · exact absurd h' hb

/-- A point of the seam over the interior of the surface has a chart avoiding the bounding
plane. -/
theorem exists_chart_seam {x : S.carrier} (hx : x ∉ S.boundary) :
    ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3),
      jM (M.plus x) ∈ Φ.source ∧ (Φ (jM (M.plus x))).1 0 ≠ 0 := by
  classical
  have := h.t2Space
  obtain ⟨H, hH, hH0, hHi, hHo⟩ := M.isBoundaryPair.exists_sideCollar
  obtain ⟨H', hH', hH'0, hH'i, hH'o⟩ := N.isBoundaryPair.symm.exists_sideCollar
  let pos : Icc (-1 / 2 : ℝ) (1 / 2) → I := fun t => projIcc 0 1 zero_le_one |(t : ℝ)|
  have hposc : Continuous pos :=
    continuous_projIcc.comp (continuous_abs.comp continuous_subtype_val)
  have hpos : ∀ t, (pos t : ℝ) = |(t : ℝ)| := fun t => by
    show ((projIcc 0 1 zero_le_one |(t : ℝ)| : I) : ℝ) = _
    rw [projIcc_of_mem _ ⟨abs_nonneg _, abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩]
  let E : C(S.carrier × Icc (-1 / 2 : ℝ) (1 / 2), P) :=
    ⟨fun p => if (p.2 : ℝ) ≤ 0 then jM (H (p.1, pos p.2)) else jN (H' (p.1, pos p.2)),
      continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        fun p hp => by
          have : pos p.2 = 0 := Subtype.ext (by rw [hpos, hp, abs_zero]; rfl)
          rw [this, hH0, hH'0]
          exact h.glue p.1⟩
  have hEi : Function.Injective E := by
    have hcross : ∀ (p q : S.carrier × Icc (-1 / 2 : ℝ) (1 / 2)), (p.2 : ℝ) ≤ 0 →
        ¬(q.2 : ℝ) ≤ 0 → E p ≠ E q := fun p q hp hq e => by
      simp only [E, ContinuousMap.coe_mk, if_pos hp, if_neg hq] at e
      obtain ⟨y, -, e₂⟩ := h.meet _ _ e
      have := congrArg Subtype.val (hH'i _ y e₂)
      simp only [hpos, Icc.coe_zero, abs_eq_zero] at this
      exact hq this.le
    intro p q e
    by_cases hp : (p.2 : ℝ) ≤ 0 <;> by_cases hq : (q.2 : ℝ) ≤ 0
    · simp only [E, ContinuousMap.coe_mk, if_pos hp, if_pos hq] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 (hH.injective (h.injective_left e))
      have e₃ := congrArg Subtype.val e₂
      rw [hpos, hpos, abs_of_nonpos hp, abs_of_nonpos hq, neg_inj] at e₃
      exact Prod.ext e₁ (Subtype.ext e₃)
    · exact absurd e (hcross p q hp hq)
    · exact absurd e.symm (hcross q p hq hp)
    · simp only [E, ContinuousMap.coe_mk, if_neg hp, if_neg hq] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 (hH'.injective (h.injective_right e))
      have e₃ := congrArg Subtype.val e₂
      rw [hpos, hpos, abs_of_pos (not_le.1 hp), abs_of_pos (not_le.1 hq)] at e₃
      exact Prod.ext e₁ (Subtype.ext e₃)
  let W : Set (S.carrier × ℝ) := {p | p.1 ∉ S.boundary ∧ |p.2| < 1 / 2}
  let ι : W → S.carrier × Icc (-1 / 2 : ℝ) (1 / 2) := fun p =>
    (p.1.1, ⟨p.1.2, by linarith [(abs_lt.1 p.2.2).1], (abs_lt.1 p.2.2).2.le⟩)
  have hι : IsEmbedding ι := by
    refine IsEmbedding.of_comp (g := fun q => (q.1, (q.2 : ℝ))) ?_ (by fun_prop)
      IsEmbedding.subtypeVal
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have he : IsOpenEmbedding (E ∘ ι) := by
    refine ⟨(E.continuous.isClosedEmbedding hEi).isEmbedding.comp hι, ?_⟩
    let A : Set (S.carrier × I) := {q | q.1 ∉ S.boundary ∧ (q.2 : ℝ) < 1 / 2}
    have hA : IsOpen A := (S.isClosed_boundary.isOpen_compl.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hsub : A ⊆ {q | q.1 ∉ S.boundary ∧ (q.2 : ℝ) < 1} := fun q hq =>
      ⟨hq.1, hq.2.trans (by norm_num)⟩
    have key := h.isOpen_union_image (isOpen_image_of_subset_of_isClosedEmbedding hH hHo hA hsub)
      (isOpen_image_of_subset_of_isClosedEmbedding hH' hH'o hA hsub) fun y => by
        constructor <;> rintro ⟨⟨z, t⟩, ht, e⟩
        · obtain rfl : t = 0 := hHi (z, t) y e
          rw [hH0] at e
          exact ⟨(z, 0), ht, (hH'0 z).trans (M.isEmbedding_plus.injective e ▸ rfl)⟩
        · obtain rfl : t = 0 := hH'i (z, t) y e
          rw [hH'0] at e
          exact ⟨(z, 0), ht, (hH0 z).trans (N.isEmbedding_minus.injective e ▸ rfl)⟩
    convert key using 1
    ext z
    constructor
    · rintro ⟨⟨⟨y, t⟩, hy, ht⟩, rfl⟩
      have hm : (y, pos (ι ⟨(y, t), hy, ht⟩).2) ∈ A := ⟨hy, by rw [hpos]; exact ht⟩
      by_cases h0 : t ≤ 0
      · exact Or.inl ⟨_, ⟨_, hm, rfl⟩, (if_pos h0).symm⟩
      · exact Or.inr ⟨_, ⟨_, hm, rfl⟩, (if_neg h0).symm⟩
    · rintro (⟨_, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, rfl⟩)
      · refine ⟨⟨(y, -(t : ℝ)), hy, by rwa [abs_neg, abs_of_nonneg t.2.1]⟩, ?_⟩
        refine (if_pos (neg_nonpos.2 t.2.1)).trans ?_
        exact congrArg (fun r => jM (H (y, r))) (Subtype.ext (by
          rw [hpos]; exact (abs_neg _).trans (abs_of_nonneg t.2.1)))
      · refine ⟨⟨(y, (t : ℝ)), hy, by rwa [abs_of_nonneg t.2.1]⟩, ?_⟩
        rcases t.2.1.lt_or_eq with ht0 | ht0
        · refine (if_neg (not_le.2 ht0)).trans ?_
          exact congrArg (fun r => jN (H' (y, r))) (Subtype.ext (by
            rw [hpos]; exact abs_of_nonneg t.2.1))
        · obtain rfl : t = 0 := Subtype.ext ht0.symm
          refine (if_pos le_rfl).trans ?_
          rw [hH'0, ← h.glue, ← hH0]
          exact congrArg (fun r => jM (H (y, r))) (Subtype.ext (by
            rw [hpos]; exact abs_zero))
  let w₀ : W := ⟨(x, 0), hx, by norm_num⟩
  have hw₀ : E (ι w₀) = jM (M.plus x) := by
    refine (if_pos le_rfl).trans ?_
    rw [show pos (ι w₀).2 = 0 from Subtype.ext (by rw [hpos]; exact abs_zero), hH0]
  obtain ⟨Θ, hΘ, hΘ0⟩ := S.exists_productChart hx
  let T : (S.carrier × ℝ) ≃ₜ (S.carrier × ℝ) :=
    (Homeomorph.refl _).prodCongr (Homeomorph.addRight 1)
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient
    ((T.toOpenPartialHomeomorph.trans Θ).restrOpen {p | |p.2| < 1 / 2}
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)) W
    (fun p hp => by
      have h0 := hΘ0 (p.1, p.2 + 1) hp.1.2
      show p ∈ W ↔ 0 ≤ Θ (p.1, p.2 + 1) 0
      rw [h0.2]
      exact ⟨fun _ => by linarith [(abs_lt.1 (show |p.2| < 1 / 2 from hp.2)).1], fun _ => ⟨h0.1, hp.2⟩⟩) w₀
    ⟨⟨trivial, hΘ 1 |> fun a => by simpa [T, w₀] using a⟩, show |(0 : ℝ)| < 1 / 2 by norm_num⟩
  have : Nonempty W := ⟨w₀⟩
  refine ⟨(he.toOpenPartialHomeomorph _).symm.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨w₀, trivial, hw₀⟩, ?_⟩
    rw [mem_preimage, ← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl,
      he.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · rw [← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl, OpenPartialHomeomorph.trans_apply,
      he.toOpenPartialHomeomorph_left_inv, hΦ0]
    show Θ (x, (0 : ℝ) + 1) 0 ≠ 0
    rw [(hΘ0 _ (hΘ _)).2, zero_add]
    exact one_ne_zero

/-- A point of the common circle has a chart sending it to the bounding plane. -/
theorem exists_chart_corner {x : S.carrier} (hx : x ∈ S.boundary) :
    ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3),
      jM (M.plus x) ∈ Φ.source ∧ (Φ (jM (M.plus x))).1 0 = 0 := by
  classical
  have := h.t2Space
  obtain ⟨c, hc, hc0, hcY, hcop⟩ := exists_boundaryCollar S.isTopologicalManifold
  obtain ⟨G, hG, hG0, hGi, hGo⟩ := M.isBoundaryPair.exists_cornerCollar hc hcY hcop hc0
  obtain ⟨G', hG', hG'0, hG'i, hG'o⟩ := N.isBoundaryPair.symm.exists_cornerCollar hc hcY hcop hc0
  let K : Type := S.boundary × (Icc (-1 / 2 : ℝ) (1 / 2) × Icc (0 : ℝ) (1 / 2))
  have : CompactSpace S.boundary := isCompact_iff_compactSpace.1 S.isClosed_boundary.isCompact
  -- corner coordinates of the point with abscissa `s` and height `u`
  let co : K → (S.boundary × Icc (-1 : ℝ) 1) × I := fun p =>
    ((p.1, projIcc (-1 : ℝ) 1 (by norm_num) ((p.2.2 : ℝ) - |(p.2.1 : ℝ)|)),
      projIcc 0 1 zero_le_one (min (p.2.2 : ℝ) |(p.2.1 : ℝ)|))
  have hcoc : Continuous co := by
    refine (continuous_fst.prodMk ?_).prodMk ?_ <;>
      exact continuous_projIcc.comp (by fun_prop)
  have hcob : ∀ p : K, ((co p).1.2 : ℝ) = (p.2.2 : ℝ) - |(p.2.1 : ℝ)| ∧
      ((co p).2 : ℝ) = min (p.2.2 : ℝ) |(p.2.1 : ℝ)| := fun p => by
    have h1 : |(p.2.1 : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [p.2.1.2.1], p.2.1.2.2⟩
    constructor
    · simp only [co]
      rw [projIcc_of_mem _ ⟨by linarith [p.2.2.2.1], by linarith [p.2.2.2.2, abs_nonneg (p.2.1 : ℝ)]⟩]
    · simp only [co]
      rw [projIcc_of_mem _ ⟨le_min p.2.2.2.1 (abs_nonneg _),
        (min_le_left _ _).trans (by linarith [p.2.2.2.2])⟩]
  let E : C(K, P) :=
    ⟨fun p => if (p.2.1 : ℝ) ≤ 0 then jM (G (co p)) else jN (G' (co p)),
      continuous_if_le (by fun_prop) continuous_const
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
        fun p hp => by
          have h2 : (co p).2 = 0 := Subtype.ext (by
            rw [(hcob p).2, hp, abs_zero, min_eq_right p.2.2.2.1]; rfl)
          have h1 : (0 : ℝ) ≤ (co p).1.2 := by rw [(hcob p).1, hp, abs_zero, sub_zero]; exact p.2.2.2.1
          rw [show co p = (((co p).1.1, (co p).1.2), 0) from Prod.ext rfl h2, hG0 _ _ h1,
            hG'0 _ _ h1]
          exact h.glue _⟩
  have hsame : ∀ p q : K, co p = co q → p.1 = q.1 ∧ (p.2.2 : ℝ) = q.2.2 ∧
      |(p.2.1 : ℝ)| = |(q.2.1 : ℝ)| := fun p q e => by
    have e1 : ((co p).1.2 : ℝ) = (co q).1.2 := by rw [e]
    have e2 : ((co p).2 : ℝ) = (co q).2 := by rw [e]
    rw [(hcob p).1, (hcob q).1] at e1
    rw [(hcob p).2, (hcob q).2] at e2
    have hu : (p.2.2 : ℝ) = q.2.2 := by
      rcases le_total (p.2.2 : ℝ) |(p.2.1 : ℝ)| with a | a <;>
        rcases le_total (q.2.2 : ℝ) |(q.2.1 : ℝ)| with b | b <;>
        simp only [min_eq_left, min_eq_right, a, b] at e2 <;> linarith
    exact ⟨congrArg (fun z => z.1.1) e, hu, by linarith⟩
  have hEi : Function.Injective E := by
    have hcross : ∀ p q : K, (p.2.1 : ℝ) ≤ 0 → ¬(q.2.1 : ℝ) ≤ 0 → E p ≠ E q := fun p q hp hq e => by
      simp only [E, ContinuousMap.coe_mk, if_pos hp, if_neg hq] at e
      obtain ⟨y, -, e₂⟩ := h.meet _ _ e
      obtain ⟨ht, hb⟩ := hG'i _ y e₂
      have ht' : ((co q).2 : ℝ) = 0 := by rw [ht]; rfl
      rw [(hcob q).2] at ht'
      rw [(hcob q).1] at hb
      rw [min_eq_right (by linarith), abs_eq_zero] at ht'
      exact hq ht'.le
    intro p q e
    by_cases hp : (p.2.1 : ℝ) ≤ 0 <;> by_cases hq : (q.2.1 : ℝ) ≤ 0
    · simp only [E, ContinuousMap.coe_mk, if_pos hp, if_pos hq] at e
      obtain ⟨e₁, e₂, e₃⟩ := hsame p q (hG.injective (h.injective_left e))
      rw [abs_of_nonpos hp, abs_of_nonpos hq, neg_inj] at e₃
      exact Prod.ext e₁ (Prod.ext (Subtype.ext e₃) (Subtype.ext e₂))
    · exact absurd e (hcross p q hp hq)
    · exact absurd e.symm (hcross q p hq hp)
    · simp only [E, ContinuousMap.coe_mk, if_neg hp, if_neg hq] at e
      obtain ⟨e₁, e₂, e₃⟩ := hsame p q (hG'.injective (h.injective_right e))
      rw [abs_of_pos (not_le.1 hp), abs_of_pos (not_le.1 hq)] at e₃
      exact Prod.ext e₁ (Prod.ext (Subtype.ext e₃) (Subtype.ext e₂))
  let W : Set (S.boundary × (ℝ × ℝ)) := {p | |p.2.1| < 1 / 2 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 / 2}
  let ι : W → K := fun p =>
    (p.1.1, (⟨p.1.2.1, by linarith [(abs_lt.1 p.2.1).1], (abs_lt.1 p.2.1).2.le⟩,
      ⟨p.1.2.2, p.2.2.1, p.2.2.2.le⟩))
  have hι : IsEmbedding ι := by
    refine IsEmbedding.of_comp (g := fun q : K => (q.1, ((q.2.1 : ℝ), (q.2.2 : ℝ)))) ?_ ?_
      IsEmbedding.subtypeVal
    · exact (continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    · exact continuous_fst.prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have he : IsOpenEmbedding (E ∘ ι) := by
    refine ⟨(E.continuous.isClosedEmbedding hEi).isEmbedding.comp hι, ?_⟩
    let A : Set ((S.boundary × Icc (-1 : ℝ) 1) × I) :=
      {q | max (q.1.2 : ℝ) 0 + q.2 < 1 / 2 ∧ (q.2 : ℝ) - min (q.1.2 : ℝ) 0 < 1 / 2}
    have hA : IsOpen A :=
      IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
    have hsub : A ⊆ {q | |(q.1.2 : ℝ)| < 1 ∧ (q.2 : ℝ) < 1} := fun q hq => by
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;>
        linarith [hq.1, hq.2, q.2.2.1, le_max_left (q.1.2 : ℝ) 0, le_max_right (q.1.2 : ℝ) 0,
          min_le_left (q.1.2 : ℝ) 0, min_le_right (q.1.2 : ℝ) 0]
    have key := h.isOpen_union_image (isOpen_image_of_subset_of_isClosedEmbedding hG hGo hA hsub)
      (isOpen_image_of_subset_of_isClosedEmbedding hG' hG'o hA hsub) fun y => by
        constructor <;> rintro ⟨⟨⟨z, b⟩, t⟩, ht, e⟩
        · obtain ⟨ht0, hb⟩ := hGi _ y e
          obtain rfl : t = 0 := ht0
          rw [hG0 z b hb] at e
          exact ⟨((z, b), 0), ht, (hG'0 z b hb).trans (M.isEmbedding_plus.injective e ▸ rfl)⟩
        · obtain ⟨ht0, hb⟩ := hG'i _ y e
          obtain rfl : t = 0 := ht0
          rw [hG'0 z b hb] at e
          exact ⟨((z, b), 0), ht, (hG0 z b hb).trans (N.isEmbedding_minus.injective e ▸ rfl)⟩
    convert key using 1
    ext z
    constructor
    · rintro ⟨⟨⟨y, s, u⟩, hs, hu0, hu⟩, rfl⟩
      have hm : co (ι ⟨(y, s, u), hs, hu0, hu⟩) ∈ A := by
        obtain ⟨e1, e2⟩ := hcob (ι ⟨(y, s, u), hs, hu0, hu⟩)
        show max _ 0 + _ < _ ∧ _ - min _ 0 < _
        rw [e1, e2]
        show max (u - |s|) 0 + min u |s| < 1 / 2 ∧ min u |s| - min (u - |s|) 0 < 1 / 2
        rcases le_total u |s| with a | a
        · rw [min_eq_left a, max_eq_right (sub_nonpos.2 a), min_eq_left (sub_nonpos.2 a)]
          exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right a, max_eq_left (sub_nonneg.2 a), min_eq_right (sub_nonneg.2 a)]
          exact ⟨by linarith, by linarith⟩
      by_cases h0 : s ≤ 0
      · exact Or.inl ⟨_, ⟨_, hm, rfl⟩, (if_pos h0).symm⟩
      · exact Or.inr ⟨_, ⟨_, hm, rfl⟩, (if_neg h0).symm⟩
    · have mk : ∀ q ∈ A, ∀ s : ℝ, |s| = (q.2 : ℝ) - min (q.1.2 : ℝ) 0 →
          ∃ w : W, co (ι w) = q ∧ w.1.2.1 = s := by
        rintro ⟨⟨y, b⟩, t⟩ ⟨hq1, hq2⟩ s hs
        dsimp only at hq1 hq2 hs
        have hu : (0 : ℝ) ≤ max (b : ℝ) 0 + t := add_nonneg (le_max_right _ _) t.2.1
        refine ⟨⟨(y, s, max (b : ℝ) 0 + t), hs ▸ hq2, hu, hq1⟩, ?_, rfl⟩
        obtain ⟨e1, e2⟩ := hcob (ι ⟨(y, s, max (b : ℝ) 0 + t), hs ▸ hq2, hu, hq1⟩)
        refine Prod.ext (Prod.ext rfl (Subtype.ext (e1.trans ?_))) (Subtype.ext (e2.trans ?_))
        · show max (b : ℝ) 0 + t - |s| = b
          rw [hs]; linarith [max_add_min (b : ℝ) 0]
        · show min (max (b : ℝ) 0 + t) |s| = t
          rw [hs]
          rcases le_total (b : ℝ) 0 with a | a
          · rw [max_eq_right a, min_eq_left a, zero_add, min_eq_left (by linarith)]
          · rw [max_eq_left a, min_eq_right a, sub_zero, min_eq_right (by linarith)]
      have hd : ∀ q : (S.boundary × Icc (-1 : ℝ) 1) × I, 0 ≤ (q.2 : ℝ) - min (q.1.2 : ℝ) 0 :=
        fun q => sub_nonneg.2 ((min_le_right _ _).trans q.2.2.1)
      rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
      · obtain ⟨w, hw, hws⟩ := mk q hq (-((q.2 : ℝ) - min (q.1.2 : ℝ) 0))
          (by rw [abs_neg, abs_of_nonneg (hd q)])
        refine ⟨w, (if_pos ?_).trans (by rw [hw])⟩
        show w.1.2.1 ≤ 0
        rw [hws]; linarith [hd q]
      · obtain ⟨w, hw, hws⟩ := mk q hq _ (abs_of_nonneg (hd q))
        refine ⟨w, ?_⟩
        by_cases hs0 : w.1.2.1 ≤ 0
        · refine (if_pos hs0).trans ?_
          rw [hw]
          have hz : (q.2 : ℝ) - min (q.1.2 : ℝ) 0 = 0 := le_antisymm (hws ▸ hs0) (hd q)
          have ht : q.2 = 0 := Subtype.ext (by
            show (q.2 : ℝ) = 0
            linarith [q.2.2.1, min_le_right (q.1.2 : ℝ) 0])
          have hb : (0 : ℝ) ≤ q.1.2 := by
            linarith [q.2.2.1, min_le_left (q.1.2 : ℝ) 0]
          rw [show q = ((q.1.1, q.1.2), 0) from Prod.ext rfl ht, hG0 _ _ hb, hG'0 _ _ hb]
          exact h.glue _
        · exact (if_neg hs0).trans (by rw [hw])
  let w₀ : W := ⟨(⟨x, hx⟩, 0, 0), by norm_num, le_rfl, by norm_num⟩
  have hw₀ : E (ι w₀) = jM (M.plus x) := by
    refine (if_pos le_rfl).trans ?_
    obtain ⟨e1, e2⟩ := hcob (ι w₀)
    have e1' : ((co (ι w₀)).1.2 : ℝ) = 0 := e1.trans (by simp [ι, w₀])
    have e2' : (co (ι w₀)).2 = 0 := Subtype.ext (e2.trans (by simp [ι, w₀]))
    rw [show co (ι w₀) = (((⟨x, hx⟩ : S.boundary), (co (ι w₀)).1.2), 0) from Prod.ext rfl e2',
      hG0 _ _ e1'.ge, e1', projIcc_left]
    exact congrArg (fun z => jM (M.plus z)) (hc0 ⟨x, hx⟩)
  obtain ⟨χ, hχ⟩ := exists_chart_boundary (n := 1) (X := S.carrier) (⟨x, hx⟩ : S.boundary)
  let Θ : OpenPartialHomeomorph (S.boundary × (ℝ × ℝ)) (EuclideanSpace ℝ (Fin 3)) :=
    (((χ.prod (OpenPartialHomeomorph.refl (ℝ × ℝ))).restrOpen
      {p | |p.2.1| < 1 / 2 ∧ p.2.2 < 1 / 2}
      (IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
        (isOpen_lt (by fun_prop) continuous_const))).transHomeomorph
      ((Homeomorph.prodAssoc _ _ _).symm.trans
        (((consCoord 1).prodCongr (Homeomorph.refl ℝ)).trans (consCoord 2))))
  have hΘ0 : ∀ p, Θ p 0 = p.2.2 := fun p => consCoord_apply_zero 2 _
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpace_chart_of_ambient Θ W (fun p hp => by
      rw [hΘ0]
      exact ⟨fun a => a.2.1, fun a => ⟨hp.2.1, a, hp.2.2⟩⟩) w₀
    ⟨⟨hχ, trivial⟩, show |(0 : ℝ)| < 1 / 2 by norm_num, show (0 : ℝ) < 1 / 2 by norm_num⟩
  have : Nonempty W := ⟨w₀⟩
  refine ⟨(he.toOpenPartialHomeomorph _).symm.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨w₀, trivial, hw₀⟩, ?_⟩
    rw [mem_preimage, ← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl,
      he.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · rw [← hw₀, show E (ι w₀) = (E ∘ ι) w₀ from rfl, OpenPartialHomeomorph.trans_apply,
      he.toOpenPartialHomeomorph_left_inv, hΦ0, hΘ0]

/-- **Two glued cylinders form a 3-manifold** bounded by the bottom of the first and the top of
the second. -/
theorem isTopologicalManifold : IsTopologicalManifold 3 P ∧
    manifoldBoundary 3 P = range (jM ∘ M.minus) ∪ range (jN ∘ N.plus) := by
  have := h.t2Space
  have := h.compactSpace
  have hchart : ∀ z : P, ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 3), z ∈ Φ.source ∧
      ((Φ z).1 0 = 0 ↔ z ∈ range (jM ∘ M.minus) ∪ range (jN ∘ N.plus)) := by
    intro z
    rcases (h.range_union.symm.subset (mem_univ z)) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ range M.plus
      · obtain ⟨x, rfl⟩ := ha
        by_cases hx : x ∈ S.boundary
        · obtain ⟨Φ, hΦ, h0⟩ := h.exists_chart_corner hx
          exact ⟨Φ, hΦ, iff_of_true h0 (Or.inl ⟨x, congrArg jM (M.eq_on_boundary x hx).symm⟩)⟩
        · obtain ⟨Φ, hΦ, h0⟩ := h.exists_chart_seam hx
          refine ⟨Φ, hΦ, iff_of_false h0 ?_⟩
          rintro (⟨y, e⟩ | ⟨y, e⟩)
          · exact hx (M.isBoundaryPair.eq_of_apply_eq (h.injective_left e).symm).2
          · obtain ⟨w, hw, hw'⟩ := h.meet _ _ e.symm
            obtain ⟨rfl, hy⟩ := N.isBoundaryPair.eq_of_apply_eq hw'
            exact hx (M.isEmbedding_plus.injective hw ▸ hy)
      · have : T2Space M.carrier := M.isTopologicalManifold.t2Space
        obtain ⟨Φ, hΦ⟩ := M.isTopologicalManifold.exists_halfSpace_chart a
        have hO : IsOpen (range M.plus)ᶜ := (isCompact_range M.plus.continuous).isClosed.isOpen_compl
        have hjO : IsOpen (jM '' (range M.plus)ᶜ) := by
          have := h.isOpen_union_image hO (isOpen_empty (X := N.carrier)) fun x =>
            iff_of_false (fun a => a ⟨x, rfl⟩) (notMem_empty _)
          rwa [image_empty, union_empty] at this
        obtain ⟨Ψ, hΨ, hΨ0⟩ :=
          exists_chart_of_isOpen_image h.isClosedEmbedding_left.isEmbedding Φ hO hjO ha hΦ
        refine ⟨Ψ, hΨ, ?_⟩
        rw [hΨ0, h.bottom_or_top_left_iff a ha]
        exact (mem_boundary_iff_of_mem_source Φ hΦ).symm
    · by_cases hb : b ∈ range N.minus
      · obtain ⟨x, rfl⟩ := hb
        rw [← h.glue x]
        by_cases hx : x ∈ S.boundary
        · obtain ⟨Φ, hΦ, h0⟩ := h.exists_chart_corner hx
          exact ⟨Φ, hΦ, iff_of_true h0 (Or.inl ⟨x, congrArg jM (M.eq_on_boundary x hx).symm⟩)⟩
        · obtain ⟨Φ, hΦ, h0⟩ := h.exists_chart_seam hx
          refine ⟨Φ, hΦ, iff_of_false h0 ?_⟩
          rintro (⟨y, e⟩ | ⟨y, e⟩)
          · exact hx (M.isBoundaryPair.eq_of_apply_eq (h.injective_left e).symm).2
          · obtain ⟨w, hw, hw'⟩ := h.meet _ _ e.symm
            obtain ⟨rfl, hy⟩ := N.isBoundaryPair.eq_of_apply_eq hw'
            exact hx (M.isEmbedding_plus.injective hw ▸ hy)
      · have : T2Space N.carrier := N.isTopologicalManifold.t2Space
        obtain ⟨Φ, hΦ⟩ := N.isTopologicalManifold.exists_halfSpace_chart b
        have hO : IsOpen (range N.minus)ᶜ :=
          (isCompact_range N.minus.continuous).isClosed.isOpen_compl
        have hjO : IsOpen (jN '' (range N.minus)ᶜ) := by
          have := h.isOpen_union_image (isOpen_empty (X := M.carrier)) hO fun x =>
            iff_of_false (notMem_empty _) (fun a => a ⟨x, rfl⟩)
          rwa [image_empty, empty_union] at this
        obtain ⟨Ψ, hΨ, hΨ0⟩ :=
          exists_chart_of_isOpen_image h.isClosedEmbedding_right.isEmbedding Φ hO hjO hb hΦ
        refine ⟨Ψ, hΨ, ?_⟩
        rw [hΨ0, h.bottom_or_top_right_iff b hb]
        exact (mem_boundary_iff_of_mem_source Φ hΦ).symm
  refine ⟨isTopologicalManifold_of_compactSpace fun z =>
    ⟨(hchart z).choose, (hchart z).choose_spec.1⟩, Set.ext fun z => ?_⟩
  obtain ⟨Φ, hΦ, hΦ0⟩ := hchart z
  exact (mem_boundary_iff_of_mem_source Φ hΦ).trans hΦ0

end IsGlued

end HomologyCylinder
