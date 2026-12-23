/-
Flat steps in a disc are flat steps in every larger disc.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Levels
import Canon.Lemmas.FloerLinks.FlatMap.FlatUnique
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle

/-!
# Flat steps in larger discs

A flat step over a disc is the same step over any larger disc outside which the two diagrams agree,
with the same map, whose piece there has the product walls beside the polygon.

## Main results

* `FloerLinks.IsFlatStep.enlarge`: **the step in the larger disc**.
* `FloerLinks.isRelHomeomorph_levelSupport`: levels of two heights are homeomorphic.
* `FloerLinks.IsFlatStep.IsLevelMap.exists_enlarge`: **the same map has a piece over the larger
  disc**, of the shape of the small one with the walls beside it.
-/

noncomputable section

namespace FloerLinks

open GlFoam FoamCat Set

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {U₀ U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ}
  {C : ℝ × ℝ}

/-- The segments in a set are among those in a larger one. -/
theorem discSegments_mono (hsub : U₀ ⊆ U) : discSegments D U₀ ⊆ discSegments D U := by
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, ⟨hsub he.1, hsub he.2⟩, rfl⟩

/-- A diagram has finitely many segments in a set. -/
theorem discSegments_finite : (discSegments D U).Finite :=
  (finite_range fun e => (D.tail e, D.head e)).subset fun _ ⟨e, _, hx⟩ => ⟨e, hx.symm⟩

variable (D U) in
/-- At most two segments of a diagram in a set end at a point. -/
theorem ncard_discNeighbours_le (p : ℝ × ℝ) :
    {q | (p, q) ∈ discSegments D U ∨ (q, p) ∈ discSegments D U}.ncard ≤ 2 := by
  have one : ∀ {s : Set (ℝ × ℝ)}, s.Subsingleton → s.ncard ≤ 1 := fun hs =>
    (ncard_le_one hs.finite).2 fun a ha b hb => hs ha hb
  refine (ncard_union_le {q | (p, q) ∈ discSegments D U} {q | (q, p) ∈ discSegments D U}).trans
    (Nat.add_le_add (one ?_) (one ?_))
  · rintro a ⟨e, -, he⟩ b ⟨e', -, he'⟩
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj he
    obtain ⟨h₂, rfl⟩ := Prod.mk.inj he'
    rw [D.tail_injective (h₁.symm.trans h₂)]
  · rintro a ⟨e, -, he⟩ b ⟨e', -, he'⟩
    obtain ⟨rfl, h₁⟩ := Prod.mk.inj he
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj he'
    rw [D.head_injective (h₁.symm.trans h₂)]

namespace IsFlatStep

variable (h : IsFlatStep D D' U₀ P C) (hA : AgreeOutside D D' U D.numCrossings) (hsub : U₀ ⊆ U)

include h in
/-- A segment of either diagram is in the smaller disc or is in both diagrams, off its interior. -/
theorem discSegments_cases {s : (ℝ × ℝ) × (ℝ × ℝ)}
    (hs : s ∈ discSegments D U ∪ discSegments D' U) :
    s ∈ discSegments D U₀ ∪ discSegments D' U₀ ∨
      s ∈ discSegments D U ∧ s ∈ discSegments D' U ∧
        segment ℝ s.1 s.2 ∩ interior U₀ = ∅ := by
  have key : ∀ {E E' : DrawnDiagram}, AgreeOutside E E' U₀ D.numCrossings →
      s ∈ discSegments E U → s ∈ discSegments E U₀ ∨
        s ∈ discSegments E' U ∧ segment ℝ s.1 s.2 ∩ interior U₀ = ∅ := by
    rintro E E' hag ⟨e, he, rfl⟩
    by_cases hin : InDisc E U₀ e
    · exact .inl ⟨e, hin, rfl⟩
    obtain ⟨e', -, ht, hh⟩ := hag.exists_not_inDisc hin
    exact .inr ⟨⟨e', ⟨ht ▸ he.1, hh ▸ he.2⟩, by simp only [ht, hh]⟩,
      (hag.2.2.2.2.2.1.2.1 e).resolve_left hin⟩
  rcases hs with hs | hs
  · exact (key h.agree hs).imp Or.inl fun e => ⟨hs, e⟩
  · exact (key h.agree.symm hs).imp Or.inr fun e => ⟨e.1, hs, e.2⟩

include h hA hsub in
/-- **A flat step in a disc is one in every larger disc outside which the diagrams agree.** -/
theorem enlarge : IsFlatStep D D' U P C := by
  classical
  have hU := hA.1.convex
  have hint := hA.2.2.1
  have hfit := hA.2.2.2.2.2.1
  have hfit' : FitsDisc D' U D'.numCrossings := h.card.symm ▸ hA.2.2.2.2.2.2.1
  have hint₀ : interior U₀ ⊆ interior U := interior_mono hsub
  refine ⟨hA, h.card, fun j => hint₀ (h.corner_mem j), hsub h.centre_mem, h.convex, h.step, ?_, ?_,
    ?_, ?_, h.exit_first, h.exit_second, h.exit_both⟩
  · intro s hs t ht
    rcases h.discSegments_cases (.inl hs) with hs₀ | ⟨-, hs', -⟩
    · rcases h.discSegments_cases (.inr ht) with ht₀ | ⟨ht', -, -⟩
      · rcases hs₀ with hs₀ | hs₀
        · rcases ht₀ with ht₀ | ht₀
          · exact meet_of_discSegments hU hint hfit hs
              (discSegments_mono hsub ht₀)
          · exact h.meet s hs₀ t ht₀
        · exact meet_of_discSegments hU hint hfit' (discSegments_mono hsub hs₀) ht
      · exact meet_of_discSegments hU hint hfit hs ht'
    · exact meet_of_discSegments hU hint hfit' hs' ht
  · intro s hs
    rcases h.discSegments_cases hs with hs₀ | ⟨-, -, he⟩
    · exact h.polygon s hs₀
    · refine .inr fun z hz => absurd ⟨hz.2, ?_⟩ (eq_empty_iff_forall_notMem.1 he z)
      exact convexHull_min (range_subset_iff.2 h.corner_mem) h.disc.1.interior hz.1
  · intro p hp
    have fin : ∀ q : ℝ × ℝ, {x | (q, x) ∈ discSegments D U₀ ∪
        discSegments D' U₀ ∨ (x, q) ∈ discSegments D U₀ ∪ discSegments D' U₀}.Finite :=
      fun q => ((discSegments_finite.union discSegments_finite).image Prod.snd |>.union
        ((discSegments_finite.union discSegments_finite).image Prod.fst)).subset fun x hx =>
          hx.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
    by_cases hp₀ : p ∈ interior U₀
    · refine le_trans (ncard_le_ncard ?_ (fin p)) (h.valence p hp₀)
      rintro q (hq | hq) <;> rcases h.discSegments_cases hq with hq | ⟨-, -, he⟩
      exacts [.inl hq, absurd ⟨left_mem_segment ℝ _ _, hp₀⟩ (eq_empty_iff_forall_notMem.1 he p),
        .inr hq, absurd ⟨right_mem_segment ℝ _ _, hp₀⟩ (eq_empty_iff_forall_notMem.1 he p)]
    · refine le_trans (ncard_le_ncard (t := {q | (p, q) ∈ discSegments D U ∨
        (q, p) ∈ discSegments D U}) ?_ ?_) ((ncard_discNeighbours_le D U p).trans (by norm_num))
      · rintro q (hq | hq) <;> rcases h.discSegments_cases hq with hq₀ | ⟨hq, -, -⟩
        · exact .inl (discSegments_mono hsub (h.rim _ hq₀ (.inl hp₀)).1)
        · exact .inl hq
        · exact .inr (discSegments_mono hsub (h.rim _ hq₀ (.inr hp₀)).1)
        · exact .inr hq
      · exact (discSegments_finite.image Prod.snd |>.union (discSegments_finite.image
          Prod.fst)).subset fun x hx => hx.imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
  · intro s hs hout
    rcases h.discSegments_cases hs with hs₀ | ⟨h₁, h₂, -⟩
    · obtain ⟨h₁, h₂⟩ := h.rim s hs₀ (hout.imp (mt (@hint₀ _)) (mt (@hint₀ _)))
      exact ⟨discSegments_mono hsub h₁, discSegments_mono hsub h₂⟩
    · exact ⟨h₁, h₂⟩

end IsFlatStep

/-! ### Heights -/

/-- The vertical move that takes the height `f` to the height `f'`, keeping both ends. -/
def heightShift (f f' : ℝ × ℝ → ℝ) (x : Trace.Space) : Trace.Space :=
  (x.1, x.2 + (f' x.1 - f x.1) * min (x.2 / f x.1) ((1 - x.2) / (1 - f x.1)))

/-- Up to the height the move scales from below, from the height on from above. -/
theorem heightShift_eq {f f' : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {t : ℝ} (hf : f q ∈ Ioo (0 : ℝ) 1) :
    (t ≤ f q → (heightShift f f' (q, t)).2 = t / f q * f' q) ∧
      (f q ≤ t → (heightShift f f' (q, t)).2 = 1 - (1 - t) / (1 - f q) * (1 - f' q)) := by
  have h₀ := hf.1.ne'
  have h₁ : 1 - f q ≠ 0 := sub_ne_zero.2 hf.2.ne'
  constructor <;> intro ht
  · have hle : t / f q ≤ (1 - t) / (1 - f q) :=
      ((div_le_one hf.1).2 ht).trans ((one_le_div (sub_pos.2 hf.2)).2 (by linarith))
    simp only [heightShift, min_eq_left hle]
    field_simp
    ring
  · have hle : (1 - t) / (1 - f q) ≤ t / f q :=
      ((div_le_one (sub_pos.2 hf.2)).2 (by linarith)).trans ((one_le_div hf.1).2 ht)
    simp only [heightShift, min_eq_right hle]
    field_simp
    ring

/-- The move takes the levels of one height to those of the other, and the reverse move back. -/
theorem heightShift_mem {S S' Q : Set (ℝ × ℝ)} {f f' : ℝ × ℝ → ℝ}
    (hf : MapsTo f (S ∪ S' ∪ Q) (Ioo 0 1)) (hf' : MapsTo f' (S ∪ S' ∪ Q) (Ioo 0 1))
    {x : Trace.Space} (hx : x ∈ levelSupport S S' Q f) :
    heightShift f f' x ∈ levelSupport S S' Q f' ∧ heightShift f' f (heightShift f f' x) = x := by
  obtain ⟨q, t⟩ := x
  have hq : q ∈ S ∪ S' ∪ Q := by
    rcases hx with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩
    exacts [.inl (.inl h), .inl (.inr h), .inr h]
  obtain ⟨h₀, h₁⟩ := hf hq
  obtain ⟨k₀, k₁⟩ := hf' hq
  rcases hx with (⟨hS, ht₀, ht⟩ | ⟨hS, ht, ht₁⟩) | ⟨hS, ht⟩ <;> simp only at *
  · have e : (heightShift f f' (q, t)).2 = t / f q * f' q := (heightShift_eq (hf hq)).1 ht
    have hle : t / f q * f' q ≤ f' q :=
      mul_le_of_le_one_left k₀.le ((div_le_one h₀).2 ht)
    refine ⟨.inl (.inl ⟨hS, by rw [e]; positivity, e.trans_le hle⟩), Prod.ext rfl ?_⟩
    rw [show heightShift f f' (q, t) = (q, t / f q * f' q) from Prod.ext rfl e,
      (heightShift_eq (hf' hq)).1 hle]
    field_simp
  · have e : (heightShift f f' (q, t)).2 = 1 - (1 - t) / (1 - f q) * (1 - f' q) :=
      (heightShift_eq (hf hq)).2 ht
    have hn : 0 ≤ (1 - t) / (1 - f q) := div_nonneg (by linarith) (by linarith)
    have hle : f' q ≤ 1 - (1 - t) / (1 - f q) * (1 - f' q) := by
      have := mul_le_of_le_one_left (sub_pos.2 k₁).le
        ((div_le_one (sub_pos.2 h₁)).2 (by linarith : 1 - t ≤ 1 - f q))
      linarith
    refine ⟨.inl (.inr ⟨hS, e ▸ hle, e.trans_le ?_⟩), Prod.ext rfl ?_⟩
    · linarith [mul_nonneg hn (sub_pos.2 k₁).le]
    rw [show heightShift f f' (q, t) = (q, 1 - (1 - t) / (1 - f q) * (1 - f' q)) from
        Prod.ext rfl e, (heightShift_eq (hf' hq)).2 hle]
    field_simp [sub_ne_zero.2 h₁.ne', sub_ne_zero.2 k₁.ne']
    ring
  · subst ht
    have e : (heightShift f f' (q, f q)).2 = f' q := by
      rw [(heightShift_eq (hf hq)).1 le_rfl, div_self h₀.ne', one_mul]
    refine ⟨.inr ⟨hS, e⟩, Prod.ext rfl ?_⟩
    rw [show heightShift f f' (q, f q) = (q, f' q) from Prod.ext rfl e,
      (heightShift_eq (hf' hq)).1 le_rfl, div_self k₀.ne', one_mul]

/-- **Levels of two heights are homeomorphic**, fixing the planes and the lines over the points
where the heights agree. -/
theorem isRelHomeomorph_levelSupport {S S' Q Z : Set (ℝ × ℝ)} {f f' : ℝ × ℝ → ℝ}
    (hc : ContinuousOn f (S ∪ S' ∪ Q)) (hc' : ContinuousOn f' (S ∪ S' ∪ Q))
    (hf : MapsTo f (S ∪ S' ∪ Q) (Ioo 0 1)) (hf' : MapsTo f' (S ∪ S' ∪ Q) (Ioo 0 1))
    (hZ : EqOn f f' ((S ∪ S' ∪ Q) ∩ Z)) :
    FlatMap.IsRelHomeomorph (FlatMap.pieceRim Z) (levelSupport S S' Q f)
      (levelSupport S S' Q f') (heightShift f f') (heightShift f' f) := by
  have hdom : ∀ {g : ℝ × ℝ → ℝ}, MapsTo Prod.fst (levelSupport S S' Q g) (S ∪ S' ∪ Q) := by
    rintro g x ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩)
    exacts [.inl (.inl h), .inl (.inr h), .inr h]
  have cont : ∀ {g g' : ℝ × ℝ → ℝ}, ContinuousOn g (S ∪ S' ∪ Q) →
      ContinuousOn g' (S ∪ S' ∪ Q) → MapsTo g (S ∪ S' ∪ Q) (Ioo 0 1) →
      ContinuousOn (heightShift g g') (levelSupport S S' Q g) := fun {g g'} hg hg' hr => by
    have cg := hg.comp continuous_fst.continuousOn (hdom (g := g))
    have cg' := hg'.comp continuous_fst.continuousOn (hdom (g := g))
    refine continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add
      ((cg'.sub cg).mul (ContinuousOn.inf (continuous_snd.continuousOn.div cg fun x hx =>
        (hr (hdom hx)).1.ne') ((continuousOn_const.sub continuous_snd.continuousOn).div
          (continuousOn_const.sub cg) fun x hx => sub_ne_zero.2 (hr (hdom hx)).2.ne'))))
  have fix : ∀ {g g' : ℝ × ℝ → ℝ}, MapsTo g (S ∪ S' ∪ Q) (Ioo 0 1) →
      EqOn g g' ((S ∪ S' ∪ Q) ∩ Z) →
      EqOn (heightShift g g') id (levelSupport S S' Q g ∩ FlatMap.pieceRim Z) := by
    rintro g g' hr he ⟨q, t⟩ ⟨hx, hq | hq | hq⟩ <;> simp only at hq
    · exact Prod.ext rfl (by simp [heightShift, he ⟨hdom hx, hq⟩])
    · subst hq
      refine Prod.ext rfl ?_
      rw [(heightShift_eq (hr (hdom hx))).1 (hr (hdom hx)).1.le]
      simp
    · subst hq
      refine Prod.ext rfl ?_
      rw [(heightShift_eq (hr (hdom hx))).2 (hr (hdom hx)).2.le]
      simp
  exact ⟨cont hc hc' hf, cont hc' hc hf', fun x hx => (heightShift_mem hf hf' hx).1,
    fun x hx => (heightShift_mem hf' hf hx).1, fun x hx => (heightShift_mem hf hf' hx).2,
    fun x hx => (heightShift_mem hf' hf hx).2, fix hf hZ, fix hf' hZ.symm⟩

namespace IsFlatStep

/-- A flat map of a step whose piece is the levels of a height, continuous on the segments and the
fan and equal to five eighths on the rim. -/
structure IsLevelMap (h : IsFlatStep D D' U P C) {N : ℕ} {d : ℤ} (T : LocalTerm N)
    (F : GradedChainMap N D D' d) : Prop where
  /-- It is the flat map of the piece. -/
  isMap : IsFlatMap U T F
  /-- Its components are the maps of the step. -/
  component_eq : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r)
  /-- The height. -/
  exists_height : ∃ f : ℝ × ℝ → ℝ,
    ContinuousOn f (discSupport D U ∪ discSupport D' U ∪ fanRegion P C) ∧
    MapsTo f (discSupport D U ∪ discSupport D' U ∪ fanRegion P C) (Ioo 0 1) ∧
    (∀ q ∈ discSupport D U ∪ discSupport D' U ∪ fanRegion P C, q ∉ interior U → f q = 5 / 8) ∧
    T.support = levelSupport (discSupport D U) (discSupport D' U) (fanRegion P C) f

/-- **The pieces with affine levels are level maps.** -/
theorem isLevelMap_of_levels (h : IsFlatStep D D' U P C) {N : ℕ} {d : ℤ} {T : LocalTerm N}
    {F : GradedChainMap N D D' d} {a : Fin n → ℝ} {s : ℝ} {f : ℝ × ℝ → ℝ} (hF : IsFlatMap U T F)
    (hcomp : ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r))
    (hrange : ∀ q, f q ∈ Ioo (1 / 2 : ℝ) (3 / 4))
    (hseg : ∀ x ∈ discSegments D U ∪ discSegments D' U, ∀ u ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap x.1 x.2 u) =
        5 / 8 + s * ((1 - u) * cornerShift P a x.1 + u * cornerShift P a x.2))
    (hfan : ∀ (i : Fin n) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      f (w 0 • P i + w 1 • P (i + 1) + w 2 • C) = 5 / 8 + s * (w 0 * a i + w 1 * a (i + 1)))
    (hsupp : T.support = levelSupport (discSupport D U) (discSupport D' U) (fanRegion P C) f) :
    h.IsLevelMap T F := by
  classical
  have image : ∀ {A : Type} [TopologicalSpace A] {K : Set A} {g : A → ℝ × ℝ}, IsCompact K →
      Continuous g → ContinuousOn (f ∘ g) K → IsClosed (g '' K) ∧ ContinuousOn f (g '' K) := by
    intro A _ K g hK hg hfg
    refine ⟨(hK.image hg).isClosed, continuousOn_iff_isClosed.2 fun t ht => ?_⟩
    obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.1 hfg t ht
    refine ⟨g '' (u ∩ K), ((hK.inter_left hu).image hg).isClosed, ?_⟩
    ext q
    constructor
    · rintro ⟨hq, x, hx, rfl⟩
      exact ⟨⟨x, he ▸ ⟨hq, hx⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, hx, rfl⟩, -⟩
      exact ⟨(he ▸ hx : x ∈ (f ∘ g) ⁻¹' t ∩ K).1, x, hx.2, rfl⟩
  have seg : ∀ x ∈ discSegments D U ∪ discSegments D' U,
      IsClosed (segment ℝ x.1 x.2) ∧ ContinuousOn f (segment ℝ x.1 x.2) := fun x hx => by
    rw [segment_eq_image_lineMap]
    exact image isCompact_Icc AffineMap.lineMap_continuous
      (ContinuousOn.congr (f := fun u : ℝ =>
        5 / 8 + s * ((1 - u) * cornerShift P a x.1 + u * cornerShift P a x.2)) (by fun_prop)
        fun u hu => hseg x hx u hu)
  have tri : ∀ i, IsClosed (convexHull ℝ (range ![P i, P (i + 1), C])) ∧
      ContinuousOn f (convexHull ℝ (range ![P i, P (i + 1), C])) := fun i => by
    rw [show convexHull ℝ (range ![P i, P (i + 1), C]) =
      (fun w : Fin 3 → ℝ => w 0 • P i + w 1 • P (i + 1) + w 2 • C) '' stdSimplex ℝ (Fin 3) by
        ext q
        rw [mem_convexHull_range_iff]
        simp [stdSimplex, Fin.sum_univ_three, and_assoc]]
    exact image (isCompact_stdSimplex ℝ (Fin 3)) (by fun_prop)
      (ContinuousOn.congr (f := fun w : Fin 3 → ℝ => 5 / 8 + s * (w 0 * a i + w 1 * a (i + 1)))
        (by fun_prop) fun w hw => hfan i w hw.1 hw.2)
  have supp : ∀ E ∈ ({D, D'} : Set DrawnDiagram),
      IsClosed (discSupport E U) ∧ ContinuousOn f (discSupport E U) := by
    intro E hE
    have mem : ∀ x ∈ discSegments E U, x ∈ discSegments D U ∪ discSegments D' U := by
      rcases hE with rfl | rfl
      exacts [fun x => .inl, fun x => .inr]
    have : Finite (discSegments E U) := discSegments_finite.to_subtype
    rw [discSupport, biUnion_eq_iUnion]
    exact ⟨isClosed_iUnion_of_finite fun x => (seg _ (mem _ x.2)).1,
      (locallyFinite_of_finite _).continuousOn_iUnion (fun x => (seg _ (mem _ x.2)).1)
        fun x => (seg _ (mem _ x.2)).2⟩
  obtain ⟨hDc, hD⟩ := supp D (Or.inl rfl)
  obtain ⟨hD'c, hD'⟩ := supp D' (Or.inr rfl)
  refine ⟨hF, hcomp, f, ((hD.union_of_isClosed hD' hDc hD'c).union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun i => (tri i).1) fun i => (tri i).2)
      (hDc.union hD'c) (isClosed_iUnion_of_finite fun i => (tri i).1)),
    fun q _ => ⟨by linarith [(hrange q).1], by linarith [(hrange q).2]⟩, ?_, hsupp⟩
  have hU := h.agree.1
  have zero : ∀ {p : ℝ × ℝ}, p ∉ interior U → cornerShift P a p = 0 := fun {p} hp => by
    classical
    unfold cornerShift
    exact Finset.sum_eq_zero fun j _ => if_neg fun (e : p = P j) => hp (e ▸ h.corner_mem j)
  rintro q hq hout
  rcases hq with hq | hq
  · obtain ⟨x, hx, hqx⟩ : ∃ x ∈ discSegments D U ∪ discSegments D' U,
        q ∈ segment ℝ x.1 x.2 := by
      rcases hq with hq | hq <;> obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hq
      exacts [⟨x, .inl hx, hqx⟩, ⟨x, .inr hx, hqx⟩]
    have hxU : x.1 ∈ U ∧ x.2 ∈ U ∧ x.1 ≠ x.2 := by
      rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      exacts [⟨he.1, he.2, D.tail_ne_head e⟩, ⟨he.1, he.2, D'.tail_ne_head e⟩]
    rw [← insert_endpoints_openSegment] at hqx
    rcases hqx with rfl | rfl | hqx
    · have := hseg x hx 0 (by norm_num)
      simp [AffineMap.lineMap_apply_zero, zero hout] at this
      exact this
    · have := hseg x hx 1 (by norm_num)
      simp [AffineMap.lineMap_apply_one, zero hout] at this
      exact this
    · exact absurd (hU.openSegment_subset hxU.1 hxU.2.1 hxU.2.2 hqx) hout
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hi
    simp only [Fin.sum_univ_three] at hout h₁ ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hout ⊢
    have hz : w 0 = 0 ∧ w 1 = 0 := by
      by_contra hne
      have hpos : 0 < w 0 + w 1 := lt_of_le_of_ne (add_nonneg (h₀ 0) (h₀ 1))
        fun e => hne ⟨by linarith [h₀ 0, h₀ 1], by linarith [h₀ 0, h₀ 1]⟩
      refine hout ?_
      have hv : (w 0 / (w 0 + w 1)) • P i + (w 1 / (w 0 + w 1)) • P (i + 1) ∈ interior U :=
        hU.convex.interior (h.corner_mem i) (h.corner_mem (i + 1)) (div_nonneg (h₀ 0) hpos.le)
          (div_nonneg (h₀ 1) hpos.le) (by field_simp)
      have := hU.convex.combo_interior_self_mem_interior hv h.centre_mem hpos (h₀ 2) h₁
      rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne'] at this
    rw [hfan i w h₀ (by rw [Fin.sum_univ_three]; exact h₁), hz.1, hz.2]
    ring

variable (h : IsFlatStep D D' U₀ P C) (hA : AgreeOutside D D' U D.numCrossings) (hsub : U₀ ⊆ U)

include hA hsub in
/-- **A level map in a small disc is a flat map in a larger one**, whose piece has the shape of the
small one with the walls beside it. -/
theorem IsLevelMap.exists_enlarge {N : ℕ} {d : ℤ} {F : GradedChainMap N D D' d}
    {T₀ : LocalTerm N} (hF : h.IsLevelMap T₀ F)
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1)))) :
    ∃ (T : LocalTerm N) (G : GradedChainMap N D D' d), (h.enlarge hA hsub).IsLevelMap T G ∧
      (∀ i, G.toFun i = F.toFun i) ∧ ∃ φ ψ,
        FlatMap.IsRelHomeomorph (FlatMap.pieceRim (FlatMap.rimPoints D U)) T.support
          (T₀.support ∪ (discSupport D U ∩ FlatMap.rimPoints D U₀) ×ˢ Icc (0 : ℝ) 1) φ ψ := by
  classical
  obtain ⟨hmap, hcomp, f₀, hc₀, hr₀, he₀, hsupp₀⟩ := hF
  obtain ⟨s, T, G, g, -, hG, hG', hrange, hseg, hfan, hsupp⟩ :=
    (h.enlarge hA hsub).exists_isFlatMap_levels hd (fun _ => 0)
  have hlevel := (h.enlarge hA hsub).isLevelMap_of_levels hG hG' hrange hseg hfan hsupp
  refine ⟨T, G, hlevel, Sweep.component_ext fun r r' => ?_, ?_⟩
  · by_cases hr : h.state r = r'
    · subst hr
      exact (hG' r).trans (hcomp r).symm
    · have hne : ¬SameOuter D D' D.numCrossings r r' := fun e => hr ((h.sameOuter_iff r r').1 e)
      obtain ⟨m, -, hm, -, -, -, -, hFc⟩ := hmap
      obtain ⟨m', -, hm', -, -, -, -, hGc⟩ := hG
      subst hm hm'
      rw [(hFc r r').1 hne, (hGc r r').1 hne]
  obtain ⟨-, -, f, hc, hr, he, hsupp'⟩ := hlevel
  set K₀ := discSupport D U₀ ∪ discSupport D' U₀ ∪ fanRegion P C
  set K := discSupport D U ∪ discSupport D' U ∪ fanRegion P C
  set B := discSupport D U ∩ FlatMap.rimPoints D U₀
  have hB₀ : ∀ {q}, q ∈ B → q ∉ interior U₀ := fun hq => FlatMap.rimPoints_subset hq.2
  -- points beside the small disc
  have beside : ∀ {E : DrawnDiagram}, E = D ∨ E = D' → ∀ {q}, q ∈ discSupport E U →
      q ∈ discSupport E U₀ ∨ q ∈ B := by
    intro E hE q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hq
    have hx' : x ∈ discSegments D U ∪ discSegments D' U := by
      rcases hE with rfl | rfl
      exacts [.inl hx, .inr hx]
    obtain ⟨e, he', rfl⟩ := hx
    by_cases hin : InDisc E U₀ e
    · exact .inl (mem_iUnion₂.2 ⟨_, ⟨e, hin, rfl⟩, hqx⟩)
    obtain ⟨g, hg, gt, gh⟩ : ∃ g, ¬InDisc D U₀ g ∧ D.tail g = E.tail e ∧ D.head g = E.head e := by
      rcases hE with rfl | rfl
      · exact ⟨e, hin, rfl, rfl⟩
      · obtain ⟨g, hg, ht, hh⟩ := h.agree.symm.exists_not_inDisc hin
        exact ⟨g, hg, ht.symm, hh.symm⟩
    rw [← gt, ← gh] at hqx
    refine .inr ⟨mem_iUnion₂.2 ⟨_, ⟨g, ⟨gt ▸ he'.1, gh ▸ he'.2⟩, rfl⟩, hqx⟩, ?_⟩
    have hmiss := (h.agree.2.2.2.2.2.1.2.1 g).resolve_left hg
    by_cases hqU : q ∈ U₀
    · obtain ⟨a, ha, haU⟩ : ∃ a ∈ segment ℝ (D.tail g) (D.head g), a ∉ U₀ := by
        rcases not_and_or.1 hg with h' | h'
        exacts [⟨_, left_mem_segment ℝ _ _, h'⟩, ⟨_, right_mem_segment ℝ _ _, h'⟩]
      have hsub' : segment ℝ q a ⊆ segment ℝ (D.tail g) (D.head g) :=
        (convex_segment _ _).segment_subset hqx ha
      refine closure_mono (s := openSegment ℝ q a) (fun y hy => ?_)
        (by rw [closure_openSegment]; exact left_mem_segment ℝ q a)
      have hyseg := hsub' (openSegment_subset_segment ℝ _ _ hy)
      refine ⟨mem_iUnion.2 ⟨g, hyseg⟩, fun hyU => ?_⟩
      have hqy : q ≠ y := by
        rintro rfl
        exact haU (by rwa [← left_mem_openSegment_iff.1 hy])
      exact eq_empty_iff_forall_notMem.1 hmiss (AffineMap.lineMap q y (1 / 2 : ℝ))
        ⟨(convex_segment _ _).lineMap_mem hqx hyseg ⟨by norm_num, by norm_num⟩, by
          rw [AffineMap.lineMap_apply_module]
          exact h.agree.1 hqU hyU hqy (by norm_num) (by norm_num) (by norm_num)⟩
    · exact subset_closure ⟨mem_iUnion.2 ⟨g, hqx⟩, hqU⟩
  have both : ∀ {q}, q ∈ B → q ∈ discSupport D' U := by
    rintro q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hq.1
    rcases h.discSegments_cases (.inl hx) with hx₀ | ⟨-, hx', -⟩
    · have hxU : x.1 ∈ U₀ ∧ x.2 ∈ U₀ ∧ x.1 ≠ x.2 := by
        rcases hx₀ with ⟨e, he', rfl⟩ | ⟨e, he', rfl⟩
        exacts [⟨he'.1, he'.2, D.tail_ne_head e⟩, ⟨he'.1, he'.2, D'.tail_ne_head e⟩]
      have hend : x.1 ∉ interior U₀ ∨ x.2 ∉ interior U₀ := by
        rw [← insert_endpoints_openSegment] at hqx
        rcases hqx with rfl | rfl | hqx
        exacts [.inl (hB₀ hq), .inr (hB₀ hq),
          absurd (h.agree.1.openSegment_subset hxU.1 hxU.2.1 hxU.2.2 hqx) (hB₀ hq)]
      exact mem_iUnion₂.2 ⟨x, discSegments_mono hsub (h.rim x hx₀ hend).2, hqx⟩
    · exact mem_iUnion₂.2 ⟨x, hx', hqx⟩
  have hclosed : ∀ (E : DrawnDiagram) (V : Set (ℝ × ℝ)), IsClosed (discSupport E V) := fun E V =>
    discSegments_finite.isClosed_biUnion fun x _ => by
      rw [← convexHull_pair]; exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  have hK : K ⊆ K₀ ∪ B := by
    rintro q ((hq | hq) | hq)
    · exact (beside (.inl rfl) hq).imp (fun h => .inl (.inl h)) id
    · exact (beside (.inr rfl) hq).imp (fun h => .inl (.inr h)) id
    · exact .inl (.inr hq)
  let f' : ℝ × ℝ → ℝ := K₀.piecewise f₀ fun _ => 5 / 8
  have hf'K : EqOn f' f₀ K₀ := fun q hq => piecewise_eq_of_mem _ _ _ hq
  have hf'B : ∀ q ∈ B, f' q = 5 / 8 := fun q hq => by
    by_cases hq₀ : q ∈ K₀
    · rw [hf'K hq₀, he₀ q hq₀ (hB₀ hq)]
    · exact piecewise_eq_of_notMem _ _ _ hq₀
  have hc' : ContinuousOn f' K := by
    refine ((hc₀.congr hf'K).union_of_isClosed (continuousOn_const.congr hf'B) ?_ ?_).mono hK
    · exact ((hclosed _ _).union (hclosed _ _)).union
        (isClosed_iUnion_of_finite fun j => (finite_range _).isClosed_convexHull (𝕜 := ℝ))
    · exact (hclosed _ _).inter isClosed_closure
  have hr' : MapsTo f' K (Ioo 0 1) := fun q hq => by
    rcases hK hq with hq | hq
    · rw [hf'K hq]; exact hr₀ hq
    · rw [hf'B q hq]; norm_num
  refine ⟨heightShift f f', heightShift f' f, ?_⟩
  have hZ : EqOn f f' (K ∩ FlatMap.rimPoints D U) := fun q ⟨hq, hqZ⟩ => by
    have hq' : q ∉ interior U := FlatMap.rimPoints_subset hqZ
    rw [he q hq hq']
    rcases hK hq with hq₀ | hq₀
    · rw [hf'K hq₀, he₀ q hq₀ fun h' => hq' (interior_mono hsub h')]
    · rw [hf'B q hq₀]
  suffices key : T₀.support ∪ B ×ˢ Icc (0 : ℝ) 1 =
      levelSupport (discSupport D U) (discSupport D' U) (fanRegion P C) f' by
    rw [hsupp', key]
    exact isRelHomeomorph_levelSupport hc hc' hr hr' hZ
  rw [hsupp₀]
  have hmono : ∀ {E : DrawnDiagram}, discSupport E U₀ ⊆ discSupport E U := fun {E} =>
    biUnion_subset_biUnion_left (discSegments_mono hsub)
  ext ⟨q, t⟩
  constructor
  · rintro (((⟨hq, ht₀, ht⟩ | ⟨hq, ht, ht₁⟩) | ⟨hq, ht⟩) | ⟨hq, ht₀, ht₁⟩) <;> simp only at *
    · exact .inl (.inl ⟨hmono hq, ht₀, (hf'K (.inl (.inl hq))).symm ▸ ht⟩)
    · exact .inl (.inr ⟨hmono hq, (hf'K (.inl (.inr hq))).symm ▸ ht, ht₁⟩)
    · exact .inr ⟨hq, (hf'K (.inr hq)).symm ▸ ht⟩
    · rcases le_total t (f' q) with ht | ht
      exacts [.inl (.inl ⟨hq.1, ht₀, ht⟩), .inl (.inr ⟨both hq, ht, ht₁⟩)]
  · rintro ((⟨hq, ht₀, ht⟩ | ⟨hq, ht, ht₁⟩) | ⟨hq, ht⟩) <;> simp only at *
    · rcases beside (.inl rfl) hq with hq | hq
      · exact .inl (.inl (.inl ⟨hq, ht₀, hf'K (.inl (.inl hq)) ▸ ht⟩))
      · exact .inr ⟨hq, ht₀, by rw [hf'B q hq] at ht; linarith⟩
    · rcases beside (.inr rfl) hq with hq | hq
      · exact .inl (.inl (.inr ⟨hq, hf'K (.inl (.inr hq)) ▸ ht, ht₁⟩))
      · exact .inr ⟨hq, by rw [hf'B q hq] at ht; linarith, ht₁⟩
    · exact .inl (.inr ⟨hq, hf'K (.inr hq) ▸ ht⟩)

end IsFlatStep

end FloerLinks
