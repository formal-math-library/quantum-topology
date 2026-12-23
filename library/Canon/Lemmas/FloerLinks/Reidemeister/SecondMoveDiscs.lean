/-
The straight piece of a standard parallel second move is two discs.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveFoams
import Canon.Lemmas.FloerLinks.Reidemeister.StraightPieces

/-!
# The straight piece is two discs

In the standard position each straight strand is the graph of a function of the height in the
plane, one left and one right of the middle line, so the straight piece is two strips.

* `FoamCat.StandardBigon.support_straightTerm`: the points of the straight piece.
* `FoamCat.StandardBigon.isDiscs_straightTerm`: it is two discs from the bottom to the top.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

set_option maxSynthPendingDepth 3

namespace StandardBigon

/-- The distance of the left strand from the left edge at a height. -/
noncomputable def bump (y : ℝ) : ℝ :=
  max 0 (max (min 6 (min (2 * y) (24 - 2 * y))) (min 6 (min (2 * y - 40) (64 - 2 * y))))

/-- The graph of a function of the height over `[0, 32]`. -/
def strandPath (f : ℝ → ℝ) : Set (ℝ × ℝ) := (fun y => (f y, y)) '' Set.Icc (0 : ℝ) 32

/-- A segment upwards over which a function is affine is its graph. -/
theorem segment_eq_image_graph {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : ∀ y ∈ Set.Icc a b, f y = c + d * y) :
    segment ℝ (c + d * a, a) (c + d * b, b) = (fun y => (f y, y)) '' Set.Icc a b := by
  let A : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (c, (0 : ℝ)) (c + d, (1 : ℝ))
  have hA : ∀ y, A y = (c + d * y, y) := fun y => by
    simp [A, AffineMap.lineMap_apply_module', mul_comm, add_comm]
  rw [← hA a, ← hA b, ← image_segment ℝ A, segment_eq_Icc hab]
  refine Set.image_congr fun y hy => ?_
  rw [hA, hf y hy]

/-- The two functions on each of the seven stretches. -/
theorem bump_eq {y : ℝ} :
    (y ∈ Set.Icc (0 : ℝ) 3 → bump y = 0 + 2 * y) ∧ (y ∈ Set.Icc (3 : ℝ) 9 → bump y = 6 + 0 * y) ∧
      (y ∈ Set.Icc (9 : ℝ) 12 → bump y = 24 + -2 * y) ∧
      (y ∈ Set.Icc (12 : ℝ) 20 → bump y = 0 + 0 * y) ∧
      (y ∈ Set.Icc (20 : ℝ) 23 → bump y = -40 + 2 * y) ∧
      (y ∈ Set.Icc (23 : ℝ) 29 → bump y = 6 + 0 * y) ∧
      (y ∈ Set.Icc (29 : ℝ) 32 → bump y = 64 + -2 * y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;>
    refine le_antisymm ?_ ?_ <;>
    simp only [bump, max_le_iff, min_le_iff, le_max_iff, le_min_iff]
  all_goals first
    | exact .inl (by linarith)
    | exact .inr (.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact .inr (.inr ⟨by linarith, by linarith, by linarith⟩)
    | refine ⟨by linarith, ?_, ?_⟩ <;> first
        | exact .inl (by linarith)
        | exact .inr (.inl (by linarith))
        | exact .inr (.inr (by linarith))

/-- The bump stays between the edge and six. -/
theorem bump_le (y : ℝ) : bump y ≤ 6 :=
  max_le (by norm_num) (max_le (min_le_left _ _) (min_le_left _ _))

/-- A graph over `[0, 32]` cut at the heights of the points of a strand. -/
theorem strandPath_eq (f : ℝ → ℝ) : strandPath f =
    (fun y => (f y, y)) '' Set.Icc (0 : ℝ) 3 ∪ (fun y => (f y, y)) '' Set.Icc (3 : ℝ) 9 ∪
      (fun y => (f y, y)) '' Set.Icc (9 : ℝ) 12 ∪ (fun y => (f y, y)) '' Set.Icc (12 : ℝ) 20 ∪
      (fun y => (f y, y)) '' Set.Icc (20 : ℝ) 23 ∪ (fun y => (f y, y)) '' Set.Icc (23 : ℝ) 29 ∪
      (fun y => (f y, y)) '' Set.Icc (29 : ℝ) 32 := by
  simp only [strandPath, ← Set.image_union]
  norm_num [Set.Icc_union_Icc_eq_Icc]

/-- A segment between whole points over a stretch on which the bump is affine is its graph on the
left and, mirrored, on the right. -/
theorem segment_bump {P Q : ℤ × ℤ} {a b c d : ℝ} (hab : a ≤ b) (hP : (P.2 : ℝ) = a)
    (hQ : (Q.2 : ℝ) = b) (hf : ∀ y ∈ Set.Icc a b, bump y = c + d * y) :
    ((P.1 : ℝ) = c + d * a → (Q.1 : ℝ) = c + d * b →
      segment ℝ (intPoint P) (intPoint Q) = (fun y => (bump y, y)) '' Set.Icc a b) ∧
    ((P.1 : ℝ) = 24 - (c + d * a) → (Q.1 : ℝ) = 24 - (c + d * b) →
      segment ℝ (intPoint P) (intPoint Q) = (fun y => (24 - bump y, y)) '' Set.Icc a b) := by
  refine ⟨fun h h' => ?_, fun h h' => ?_⟩
  · rw [← segment_eq_image_graph hab hf, intPoint, intPoint, h, h', hP, hQ]
  · rw [← segment_eq_image_graph (f := fun y => 24 - bump y) (c := 24 - c) (d := -d) hab
      fun y hy => by rw [hf y hy]; ring, intPoint, intPoint, h, h', hP, hQ]
    congr 2 <;> ring

/-- The segments of the straight strands inside make the two graphs. -/
theorem innerSupport_strands :
    innerSupport disc (strands.resolution fun c => c.elim0) =
      strandPath bump ∪ strandPath fun y => 24 - bump y := by
  have hseg : innerSupport disc (strands.resolution fun c => c.elim0) =
      ⋃ s ∈ ({
        ((0, 0), (6, 3), 1), ((6, 3), (6, 9), 1), ((6, 9), (0, 12), 1),
        ((0, 12), (0, 20), 1), ((0, 20), (6, 23), 1), ((6, 23), (6, 29), 1),
        ((6, 29), (0, 32), 1), ((24, 0), (18, 3), 1), ((18, 3), (18, 9), 1),
        ((18, 9), (24, 12), 1), ((24, 12), (24, 20), 1), ((24, 20), (18, 23), 1),
        ((18, 23), (18, 29), 1), ((18, 29), (24, 32), 1)} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ)), segment ℝ (intPoint s.1) (intPoint s.2.1) := by
    rw [innerSupport,
      innerSegments_strands (sameInside_refl strands disc 0) fitsDisc_strands (fun _ => rfl),
      ← strands_table, Set.biUnion_image]
    congr! 2
  rw [hseg, strandPath_eq, strandPath_eq]
  simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
  rw [(segment_bump (P := (0, 0)) (Q := (6, 3))
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num) (by norm_num)
    (fun y h => bump_eq.1 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (6, 3)) (Q := (6, 9))
    (by norm_num : (3 : ℝ) ≤ 9) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.1 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (6, 9)) (Q := (0, 12))
    (by norm_num : (9 : ℝ) ≤ 12) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.1 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (0, 12)) (Q := (0, 20))
    (by norm_num : (12 : ℝ) ≤ 20) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.1 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (0, 20)) (Q := (6, 23))
    (by norm_num : (20 : ℝ) ≤ 23) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.1 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (6, 23)) (Q := (6, 29))
    (by norm_num : (23 : ℝ) ≤ 29) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.2.1 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (6, 29)) (Q := (0, 32))
    (by norm_num : (29 : ℝ) ≤ 32) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.2.2 h)).1 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (24, 0)) (Q := (18, 3))
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num) (by norm_num)
    (fun y h => bump_eq.1 h)).2 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (18, 3)) (Q := (18, 9))
    (by norm_num : (3 : ℝ) ≤ 9) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.1 h)).2 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (18, 9)) (Q := (24, 12))
    (by norm_num : (9 : ℝ) ≤ 12) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.1 h)).2 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (24, 12)) (Q := (24, 20))
    (by norm_num : (12 : ℝ) ≤ 20) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.1 h)).2 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (24, 20)) (Q := (18, 23))
    (by norm_num : (20 : ℝ) ≤ 23) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.1 h)).2 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (18, 23)) (Q := (18, 29))
    (by norm_num : (23 : ℝ) ≤ 29) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.2.1 h)).2 (by norm_num) (by norm_num)]
  rw [(segment_bump (P := (18, 29)) (Q := (24, 32))
    (by norm_num : (29 : ℝ) ≤ 32) (by norm_num) (by norm_num)
    (fun y h => bump_eq.2.2.2.2.2.2 h)).2 (by norm_num) (by norm_num)]
  simp only [Set.union_assoc]

/-- The graph of a continuous function times the interval is a disc. -/
theorem isDisc_strandPath {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected (strandPath f ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Nonempty ((strandPath f ×ˢ Set.Icc (0 : ℝ) 1 : Set ((ℝ × ℝ) × ℝ)) ≃ₜ
        Metric.closedBall (0 : ℝ × ℝ) 1) := by
  let g : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => ((f p.1, p.1), p.2)
  have hg : Continuous g := ((hf.comp continuous_fst).prodMk continuous_fst).prodMk continuous_snd
  have hK : Convex ℝ (Set.Icc (0 : ℝ) 32 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have e : g '' (Set.Icc (0 : ℝ) 32 ×ˢ Set.Icc (0 : ℝ) 1) =
      strandPath f ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨x, z⟩
    simp only [g, strandPath, Set.mem_image, Set.mem_prod, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨y, _, ⟨hy, hz⟩, e, rfl⟩ => ⟨⟨y, hy, e⟩, hz⟩,
      fun ⟨⟨y, hy, e⟩, hz⟩ => ⟨y, z, ⟨hy, hz⟩, e, rfl⟩⟩
  rw [← e]
  refine ⟨hK.isPreconnected.image _ hg.continuousOn,
    nonempty_homeomorph_ball hK (isCompact_Icc.prod isCompact_Icc) ?_ hg fun p _ q _ h => ?_⟩
  · rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨(2, 1 / 2), ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · simp only [g, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2

variable {N : ℕ}

/-- **The straight piece is two strips.** -/
theorem support_straightTerm (pos : Bool) :
    (straightTerm N pos).support = strandPath bump ×ˢ Set.Icc (0 : ℝ) 1 ∪
      (strandPath fun y => 24 - bump y) ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hends := (exists_standard_straight pos).1.choose_spec.2
  refine (iUnion_hull_localPieces_downFoam (U := disc)
    (exists_standard_straight pos).1.choose_spec.1 hends convex_disc
      (isClearOutside_resolution convex_disc interior_disc_nonempty fitsDisc_strands
        (hasClearSegments_of_strictConvex strictConvex_disc fitsDisc_strands) _)).trans ?_
  rw [innerSupport_strands, Set.union_prod]

/-- **The straight piece is two discs, each from the bottom to the top.** -/
theorem isDiscs_straightTerm (pos : Bool) : (straightTerm N pos).IsDiscs True := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  have hb : Continuous bump := by unfold bump; fun_prop
  obtain ⟨sA, eA⟩ := isDisc_strandPath hb
  obtain ⟨sB, eB⟩ := isDisc_strandPath (continuous_const.sub hb : Continuous fun y => 24 - bump y)
  have key : ∀ (A B : Set ((ℝ × ℝ) × ℝ)) (u v : Set ((ℝ × ℝ) × ℝ)), IsOpen u → IsOpen v →
      Disjoint u v → A ⊆ u → B ⊆ v → IsPreconnected A → x ∈ A →
      connectedComponentIn (A ∪ B) x = A := by
    intro A B u v hu hv huv hAu hBv hA hxA
    refine subset_antisymm (fun y hy => ?_)
      (hA.subset_connectedComponentIn hxA Set.subset_union_left)
    by_contra hyA
    have hsub := connectedComponentIn_subset (A ∪ B) x
    obtain ⟨z, -, hzu, hzv⟩ := isPreconnected_connectedComponentIn (F := A ∪ B) (x := x) u v hu hv
      (hsub.trans (Set.union_subset_union hAu hBv))
      ⟨x, mem_connectedComponentIn (Set.subset_union_left hxA), hAu hxA⟩
      ⟨y, hy, hBv ((hsub hy).resolve_left hyA)⟩
    exact Set.disjoint_left.1 huv hzu hzv
  have ou : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 < 12} := isOpen_lt (by fun_prop) continuous_const
  have ov : IsOpen {p : (ℝ × ℝ) × ℝ | 12 < p.1.1} := isOpen_lt continuous_const (by fun_prop)
  have hd : Disjoint {p : (ℝ × ℝ) × ℝ | p.1.1 < 12} {p | 12 < p.1.1} :=
    Set.disjoint_left.2 fun p (h : p.1.1 < 12) (h' : 12 < p.1.1) => lt_asymm h h'
  have hA : strandPath bump ×ˢ Set.Icc (0 : ℝ) 1 ⊆ {p : (ℝ × ℝ) × ℝ | p.1.1 < 12} := by
    rintro ⟨_, z⟩ ⟨⟨y, -, rfl⟩, -⟩
    show bump y < 12
    linarith [bump_le y]
  have hB : (strandPath fun y => 24 - bump y) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : (ℝ × ℝ) × ℝ | 12 < p.1.1} := by
    rintro ⟨_, z⟩ ⟨⟨y, -, rfl⟩, -⟩
    show 12 < 24 - bump y
    exact lt_sub_comm.1 ((bump_le y).trans_lt (by norm_num))
  have ends : ∀ {P : Set (ℝ × ℝ)}, x ∈ P ×ˢ Set.Icc (0 : ℝ) 1 → True → ∀ h : ℝ, h = 0 ∨ h = 1 →
      ∃ y ∈ P ×ˢ Set.Icc (0 : ℝ) 1, y.2 = h := fun hx _ h hh =>
    ⟨(x.1, h), ⟨hx.1, by rcases hh with rfl | rfl <;> norm_num⟩, rfl⟩
  rw [support_straightTerm] at hx ⊢
  rcases hx with hx | hx
  · rw [key _ _ _ _ ou ov hd hA hB sA hx]
    exact ⟨eA, ends hx⟩
  · rw [Set.union_comm, key _ _ _ _ ov ou hd.symm hB hA sB hx]
    exact ⟨eB, ends hx⟩

end StandardBigon

end FoamCat
