import Canon.Lemmas.DiscEmbedding.Endgame.Assembly
import Canon.Published3.DiscEmbedding.Design

/-!
# The design in the proofs

The proofs of the disc embedding theorem take the solid tori of the design from a structure
`DiscEmbedding.LevelTori`, which has a family of tori for each binary word, with the last letter of
the word first. The unions of these families are the sets `T w` of the official design. With them
the design, its ends and the design in the handle are the official ones, except that the handle of
the proofs has a collar, which lies in the design.

## Main results

* `Published3.Links.Design.design_tori`: the design.
* `Published3.Links.Design.designEnds_tori`: the ends of the design.
* `Published3.Links.Design.handleDesign_eq`: the design in the handle.
-/

noncomputable section

open DiscEmbedding Metric Set Topology

namespace Published3.Links.Design

/-! ### Levels -/

/-- The interval of a word lies in those of its beginnings. -/
theorem cantorMap_append (w v : List Bool) (t : ℝ) :
    cantorMap (w ++ v) t = cantorMap w (cantorMap v t) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, cantorMap, ih]

/-- The proofs write the letters of a word in the opposite order. -/
theorem levelAt_eq_cantorMap (w : List Bool) (t : ℝ) : levelAt w t = cantorMap w.reverse t := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih =>
    rw [levelAt, ih, List.reverse_cons, cantorMap_append, cantorMap, cantorMap, add_comm]

/-- The middle third of the interval of a word. -/
theorem cantorMap_image_Ioo (w : List Bool) :
    cantorMap w.reverse '' Ioo (1 / 3) (2 / 3) = levelGap w := by
  rw [← funext (levelAt_eq_cantorMap w)]
  refine Subset.antisymm ?_ (intermediate_value_Ioo (by norm_num)
    (continuous_levelAt w).continuousOn)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨levelAt_strictMono w ht.1, levelAt_strictMono w ht.2⟩

/-- The interval of a word. -/
theorem cantorMap_image_Icc (w : List Bool) :
    cantorMap w.reverse '' Icc 0 1 = levelInterval w := by
  rw [← funext (levelAt_eq_cantorMap w)]
  refine Subset.antisymm ?_ fun _ hs => exists_of_mem_levelInterval hs
  rintro _ ⟨t, ht, rfl⟩
  exact mem_levelInterval ht

/-! ### Tori -/

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The interior of the standard solid torus. -/
theorem interior_shell {a b : ℝ} (ha : a < 1) (hb : 0 < b) :
    interior (shell a b : Set (U × ℝ)) = openShell a b := by
  refine Subset.antisymm (fun p hp => ?_)
    (interior_maximal (openShell_subset_shell a b) (isOpen_openShell a b))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (((continuous_id.smul continuous_const).continuousAt
    (x := (1 : ℝ))).preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hp :
      shell a b ∈ 𝓝 ((1 : ℝ) • p)))
  have h0 : 0 < ‖p.1‖ := by linarith [(abs_le.1 (interior_subset hp).1).1]
  have key (s : ℝ) (hs : |s - 1| < ε) : |(|s| * ‖p.1‖) - 1| ≤ a ∧ |s| * |p.2| ≤ b := by
    have := h (mem_ball.2 hs)
    simpa [shell, norm_smul, abs_mul] using this
  have h1 := key (1 + ε / 2) (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith)
  rw [abs_of_pos (show 0 < 1 + ε / 2 by linarith)] at h1
  have h2 := (abs_le.1 h1.1).2
  have h3 := (key (1 - min ε 1 / 2) (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith [min_le_left ε 1])).1
  have h4 : 0 < min ε 1 := lt_min hε one_pos
  rw [abs_of_pos (show 0 < 1 - min ε 1 / 2 by linarith [min_le_right ε 1])] at h3
  have h5 := (abs_le.1 h3).1
  refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rcases (abs_nonneg p.2).eq_or_lt with h6 | h6
  · exact h6 ▸ hb
  · nlinarith [h1.2]

variable {Y : Type*} [MetricSpace Y] (T : LevelTori U Y)

/-- The interior of a torus. -/
theorem interior_torus (w : List Bool) (i : T.Index w) :
    interior (T.torus w i) = T.openTorus w i := by
  refine Subset.antisymm (fun y hy => ?_)
    (interior_maximal (T.openTorus_subset_torus w i) (T.isOpen_openTorus w i))
  obtain ⟨p, -, rfl⟩ := interior_subset hy
  have h := (T.isOpenEmbedding w i).isOpenMap.preimage_interior_eq_interior_preimage
    (T.isOpenEmbedding w i).continuous (T.torus w i)
  refine ⟨p, ?_, rfl⟩
  rw [← interior_shell (T.thick_lt_one w i) (T.width_pos w i),
    ← preimage_image_eq (shell _ _) (T.isOpenEmbedding w i).injective]
  exact h.subset hy

/-- The union of the tori of a word, whose letters are in the official order. -/
def tori (w : List Bool) : Set Y := ⋃ i, T.torus w.reverse i

omit [NormedSpace ℝ U] in
/-- The union of the tori of a word, whose letters are in the order of the proofs. -/
theorem tori_reverse (w : List Bool) : tori T w.reverse = ⋃ i, T.torus w i := by
  rw [tori, List.reverse_reverse]

variable [FiniteDimensional ℝ U]

/-- The interior of the union of the tori of a word. -/
theorem interior_tori (w : List Bool) : interior (tori T w.reverse) = ⋃ i, T.openTorus w i := by
  have := T.finite w
  rw [tori_reverse]
  refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun i =>
    interior_torus T w i ▸ interior_mono (subset_iUnion (T.torus w) i))
  obtain ⟨i, hi⟩ := mem_iUnion.1 (interior_subset hy)
  refine mem_iUnion.2 ⟨i, interior_torus T w i ▸ mem_interior.2 ⟨interior (⋃ i, T.torus w i) \
    ⋃ j ∈ ({i}ᶜ : Set (T.Index w)), T.torus w j, ?_, ?_, hy, ?_⟩⟩
  · rintro z ⟨hz, hz'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (interior_subset hz)
    by_cases hij : j = i
    · exact hij ▸ hj
    · exact absurd (mem_iUnion₂.2 ⟨j, hij, hj⟩) hz'
  · exact isOpen_interior.sdiff ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (T.isCompact_torus w j).isClosed)
  · intro h
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (T.disjoint_torus w i j (Ne.symm hj)) hi h

/-! ### The design -/

/-- A point of a level lies in the official design exactly when it lies in that of the proofs. -/
theorem mem_design_tori_iff (x : Y × unitInterval) :
    (x.1, (x.2 : ℝ)) ∈ design (tori T) ↔ x ∈ T.design := by
  simp only [design, mem_sdiff, mem_prod, mem_univ, true_and, mem_iUnion, not_exists, not_and]
  rw [List.reverse_surjective.forall, and_iff_right x.2.2, T.mem_design_iff]
  simp only [interior_tori, cantorMap_image_Ioo, mem_iUnion, forall_exists_index]

/-- **The design.** The design of the proofs is the official design of the unions of the tori. -/
theorem design_tori : design (tori T) = Prod.map id (↑) '' T.design := by
  ext ⟨y, t⟩
  refine ⟨fun h => ⟨(y, ⟨t, h.1.2⟩), (mem_design_tori_iff T _).1 h, rfl⟩, ?_⟩
  rintro ⟨x, hx, hx'⟩
  exact hx' ▸ (mem_design_tori_iff T x).2 hx

omit [FiniteDimensional ℝ U] [NormedSpace ℝ U] in
/-- The official ends, with the letters of the words in the order of the proofs. -/
theorem mem_designEnds_tori_iff {y : Y} {t : ℝ} : (y, t) ∈ designEnds (tori T) ↔
    ∀ n, ∃ w : List Bool, w.length = n ∧ (∃ i, y ∈ T.torus w i) ∧ t ∈ levelInterval w := by
  refine mem_iInter.trans (forall_congr' fun n => ?_)
  simp only [mem_iUnion]
  rw [List.reverse_surjective.exists]
  simp only [mem_ofPred_eq, List.length_reverse, exists_prop, cantorMap_image_Icc, tori_reverse,
    mem_prod, mem_iUnion]

omit [FiniteDimensional ℝ U] [NormedSpace ℝ U] in
/-- **The ends of the design.** The ends of the design of the proofs are the official ends for the
unions of the tori. -/
theorem designEnds_tori : designEnds (tori T) = Prod.map id (↑) '' T.designEnds := by
  ext ⟨y, t⟩
  rw [mem_designEnds_tori_iff]
  constructor
  · intro h
    obtain ⟨w, hw, -, ht⟩ := h 0
    obtain rfl := List.length_eq_zero_iff.1 hw
    refine ⟨(y, ⟨t, ht⟩), fun n => ?_, rfl⟩
    obtain ⟨_ | ⟨b, w⟩, hw, ⟨i, hi⟩, hl⟩ := h (n + 1)
    · simp at hw
    · obtain ⟨j, hj⟩ := T.nested w b i
      refine ⟨⟨⟨w, by simpa using hw⟩, j⟩, fun v _ _ hg => ?_, hj (image_subset_range _ _ hi),
        levelInterval_append_subset [b] w hl⟩
      obtain ⟨_ | ⟨c, u⟩, hu, -, hu'⟩ := h (v.length + 1)
      · simp at hu
      · obtain rfl := eq_of_mem_levelInterval (by simpa using hu)
          (levelInterval_append_subset [c] u hu') (levelGap_subset_interval v hg)
        exact notMem_levelGap_of_longer (List.cons_ne_nil c []) hu' hg
  · rintro ⟨x, hx, hx'⟩ n
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
    obtain ⟨k, hk⟩ := hx n
    exact ⟨k.1.1, k.1.2, ⟨k.2, T.openTorus_subset_torus _ _ hk.2.1⟩, hk.2.2⟩

/-! ### The handle -/

/-- The solid torus of the proofs is the official one, with the two factors exchanged. -/
def torusEquiv : BingWhitehead.SolidTorus ℂ ≃ₜ TopologicalFour.SolidTorus :=
  (Homeomorph.prodComm _ _).trans ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (.refl _))

/-- The part of the handle of the proofs outside the levels and the central hole. -/
def collar : Set (ℂ × ℂ) :=
  {x | ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 1 ∧ (1 ≤ ‖x.1‖ ∨ 3 / 4 ≤ ‖x.2‖ ∨ 1 / 2 ≤ ‖x.1‖ ∧ ‖x.2‖ ≤ 1 / 4)}

/-- The map that moves the cylinders around the central hole inwards by `1/4`. -/
def inwards (x : ℂ × ℂ) : ℂ × ℂ := (x.1, (1 - 1 / (4 * ‖x.2‖)) • x.2)

/-- The levels of the proofs are those of the official handle, moved inwards. -/
theorem inwards_level (y : BingWhitehead.SolidTorus ℂ) (t : unitInterval) :
    inwards (((torusEquiv y).2 : ℂ), ((1 + t) / 2 : ℝ) * ((torusEquiv y).1 : ℂ)) =
      polar (y, t) := by
  have ht : (0 : ℝ) < 1 + t := by linarith [t.2.1]
  have h1 : ‖((1 + t) / 2 : ℝ) * ((torusEquiv y).1 : ℂ)‖ = (1 + t) / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 : (torusEquiv y).1 = AddCircle.toCircle y.2 :=
    AddCircle.homeomorphCircle_apply one_ne_zero y.2
  rw [inwards, h1, ← Complex.real_smul, smul_smul, h2, polar]
  refine Prod.ext rfl (congrArg (· • (AddCircle.toCircle y.2 : ℂ)) ?_)
  field_simp
  ring

variable (T : LevelTori ℂ (BingWhitehead.SolidTorus ℂ))

/-- The official design of the handle, moved inwards, consists of the levels of the design of the
proofs. -/
theorem inwards_image_handleDesign :
    inwards '' handleDesign (fun w => torusEquiv '' tori T w) = polar '' T.design := by
  have h (y : BingWhitehead.SolidTorus ℂ) (t : unitInterval) :
      (torusEquiv y, (t : ℝ)) ∈ design (fun w => torusEquiv '' tori T w) ↔ (y, t) ∈ T.design := by
    rw [← mem_design_tori_iff]
    simp only [design, mem_sdiff, mem_prod, mem_univ, mem_iUnion, ← torusEquiv.image_interior,
      torusEquiv.injective.mem_set_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨y, t⟩, hp, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := torusEquiv.surjective y
    exact ⟨(y, ⟨t, hp.1.2⟩), (h _ _).1 hp, (inwards_level y ⟨t, hp.1.2⟩).symm⟩
  · rintro _ ⟨⟨y, t⟩, hp, rfl⟩
    exact ⟨_, ⟨_, (h _ _).2 hp, rfl⟩, inwards_level y t⟩

variable {T} in
/-- **The design in the handle.** The design of the handle in the proofs consists of a collar and of
the official design of the handle, moved inwards by `1/4`. -/
theorem handleDesign_eq (hroot : ∀ j, range (T.chart [] j) ⊆ BingWhitehead.torusInterior ℂ) :
    DiscEmbedding.handleDesign T =
      collar ∪ inwards '' handleDesign (fun w => torusEquiv '' tori T w) := by
  rw [inwards_image_handleDesign]
  refine Subset.antisymm (fun x hx => ?_) (union_subset
    (fun x hx => mem_handleDesign hroot hx.1 hx.2.1 hx.2.2) ?_)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    rw [mem_closedBall_zero_iff] at h1 h2
    refine or_iff_not_imp_left.2 fun hc => ?_
    simp only [collar, mem_ofPred_eq, h1, h2, true_and, not_or, not_le, not_and] at hc
    have h4 : 1 / 4 ≤ ‖x.2‖ := not_lt.1 fun h => h3 (.inl ⟨mem_ball_zero_iff.2 (not_le.1 fun h' =>
      (hc.2.2 h').not_gt h), mem_ball_zero_iff.2 h⟩)
    have h5 : x.2 ≠ 0 := norm_pos_iff.1 (by linarith)
    refine by_contra fun h => h3 (.inr ?_)
    let p : BingWhitehead.SolidTorus ℂ × unitInterval := ((⟨x.1, mem_closedBall_zero_iff.2 hc.1.le⟩,
      angleOf x.2), ⟨2 * (‖x.2‖ - 1 / 4), by linarith, by linarith⟩)
    have hp : polar p = x := Prod.ext rfl (by
      rw [polar, toCircle_angleOf h5, smul_smul,
        show (1 / 4 + 2 * (‖x.2‖ - 1 / 4) / 2) * ‖x.2‖⁻¹ = 1 by field_simp; ring, one_smul])
    exact ⟨p, fun hd => h ⟨p, hd, hp⟩, hp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact polar_mem_handleDesign hx

end Published3.Links.Design
