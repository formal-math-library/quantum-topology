/-
Drawings of isotopic pictures.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Context
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Heights
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Official
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PlaneColouring
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.VertexMap
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Zigzag

/-!
# Drawings of isotopic pictures

Every picture has a drawing with discs about its vertices, and the drawings of isotopic pictures are
carried onto each other by diffeomorphisms of the plane.

## Main results

* `FurtherNotions.PlanarIsotopy.isCarried_of_step`: drawings of lists of slices which differ by an
  elementary move.
* `FurtherNotions.PlanarIsotopy.isCarried_of_isoIn`, `FurtherNotions.PlanarIsotopy.isCarried_of_isotopic`:
  drawings of isotopic lists of slices and of isotopic pictures, with the same ends, are carried
  onto each other.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.exists_image_eq_of_isotopic`: so are their discs.
* `FurtherNotions.PlanarIsotopy.exists_isRoundDrawing`: every picture has a drawing with discs about its
  vertices.
-/

open Set Metric Filter Topology ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Elementary moves are diffeomorphisms

Drawings of two lists of slices which differ by an elementary move are carried onto each other. -/

section Moves

variable {ι : Type} {X : ι → Colour} {σ : Bool} {a b : ℕ} {l l' u w w' : List (Slice ι)}

/-- A list of slices which is put together from two lists fits when both of them do. -/
theorem exists_valid_of_append (h : Valid X σ a (u ++ w) b) :
    ∃ c, Valid X σ a u c ∧ Valid X σ c w b := by
  induction u generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons g u ih =>
    obtain ⟨c, h₁, h₂⟩ := ih h.2
    exact ⟨c, ⟨h.1, h₁⟩, h₂⟩

/-- An exchange of heights is carried out by a diffeomorphism. -/
theorem isMove_of_isExchange (h : Exchange X l l') (hl : Valid X σ a l b) (hd : (discs l).Nodup) :
    IsMove X a l l' b := by
  obtain ⟨g, h, d, rfl, rfl⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := hl
  have h₄ : g.pos + g.inp ≤ a := by
    cases g with
    | min p => exact h₁
    | max p => exact h₁
    | disc p i => exact h₁.1
  have h₅ : g.pos + g.out X + d + h.inp ≤ a - g.inp + g.out X := by
    cases h with
    | min p => exact h₂
    | max p => exact h₂
    | disc p i => exact h₂.1
  have h₆ : a - g.inp + g.out X - h.inp + h.out X = b := by
    cases h <;> exact h₃
  have h₇ := (isMove_exchange X g h d fun i hi hi' => ?_).shift g.pos
    (a - (g.pos + (g.inp + (h.inp + d))))
  · have e₁ : g.pos + (g.inp + (h.inp + d)) + (a - (g.pos + (g.inp + (h.inp + d)))) = a := by omega
    have e₂ : g.pos + (g.out X + (h.out X + d)) + (a - (g.pos + (g.inp + (h.inp + d)))) = b := by
      omega
    have e₃ : [g.setPos 0, h.setPos (g.out X + d)].map (Slice.shift g.pos) =
        [g, h.setPos (g.pos + g.out X + d)] := by
      rw [Nat.add_assoc]
      cases g <;> cases h <;> rfl
    have e₄ : [h.setPos (g.inp + d), g.setPos 0].map (Slice.shift g.pos) =
        [h.setPos (g.pos + g.inp + d), g] := by
      rw [Nat.add_assoc]
      cases g <;> cases h <;> rfl
    rwa [e₁, e₂, e₃, e₄] at h₇
  · rw [discs_cons, List.nodup_append] at hd
    exact hd.2.2 i (Option.mem_toList.2 hi) i (mem_discs_setPos.2 hi') rfl

/-- An exchange does not change the discs. -/
theorem mem_discs_of_isExchange (h : Exchange X l l') (i : ι) : i ∈ discs l' ↔ i ∈ discs l := by
  obtain ⟨g, h, d, rfl, rfl⟩ := h
  have h₁ (g h : Slice ι) : discs [g, h] = discs [g] ++ discs [h] := discs_append [g] [h]
  rw [h₁, h₁, List.mem_append, List.mem_append, mem_discs_setPos, mem_discs_setPos, or_comm]

/-- Drawings of two lists of slices which differ by a move are carried onto each other. -/
theorem IsMove.isCarried {a' b' : ℕ} {s t s' t' r : ℝ} {A B : Set ℝ} {v v' : ι → ℂ} {S S' : Set ℂ}
    (h : IsMove X a l l' b) (hl : ∀ i, i ∈ discs l' ↔ i ∈ discs l) (hu : Valid X σ a' u a)
    (hw : Valid X σ b w b') (hd : (discs (u ++ l ++ w)).Nodup) (hst : s < t) (hr : 0 < r)
    (hA : A.ncard = a') (hB : B.ncard = b') (hS : IsDrawing X v s t r A (u ++ l ++ w) B S)
    (hS' : IsDrawing X v' s t r A (u ++ l' ++ w) B S') (hs : s' < s) (ht : t < t') :
    IsCarried s' t' r {i | i ∈ discs (u ++ l ++ w)} v S v' S' := by
  obtain ⟨v₁, v₁', S₁, S₁', h₁, h₁', h₂⟩ := h.exists_isCarried (fun i => (hl i).1) hu hw hd hst hr
    hS.finite_bottom (fun x => hS.abs_lt_of_mem_bottom) hA hS.finite_top
    (fun x => hS.abs_lt_of_mem_top) hB
  refine (hS.isCarried h₁ hs ht).trans ((h₂.mono hs.le ht.le le_rfl subset_rfl).trans
    ((h₁'.isCarried hS' hs ht).mono le_rfl le_rfl le_rfl fun i hi => ?_))
  simpa [discs_append, hl] using hi

/-- The zigzags, straightened. -/
theorem isMove_zigzag (X : ι → Colour) : IsMove X 1 [Slice.min 0, Slice.max 1] [] 1 ∧
    IsMove X 1 [Slice.min 1, Slice.max 0] [] 1 := by
  obtain ⟨S, h₁, h₂⟩ := exists_zigzag X 0 (Or.inl rfl)
  obtain ⟨S', h₁', h₂'⟩ := exists_zigzag X 0 (Or.inr rfl)
  simp only [if_true, show (-1 : ℝ) ≠ 1 by norm_num, if_false] at h₁ h₁'
  have h := isDrawing_line X 0 (s := -2) (t := 2) two_pos
  have h₀ : {i | i ∈ discs ([] : List (Slice ι))} = ∅ := eq_empty_of_forall_notMem fun i => by
    simp [discs]
  exact ⟨⟨-2, 2, 2, {0}, {0}, 0, 0, S, _, by norm_num, ncard_singleton _, ncard_singleton _, h₁, h,
    h₂.symm.mono le_rfl le_rfl le_rfl h₀.subset⟩,
    ⟨-2, 2, 2, {0}, {0}, 0, 0, S', _, by norm_num, ncard_singleton _, ncard_singleton _, h₁', h,
    h₂'.symm.mono le_rfl le_rfl le_rfl h₀.subset⟩⟩

/-- The full turns of a disc, in both directions. -/
theorem isMove_turn (X : ι → Colour) (i : ι) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsMove X 0 [Slice.disc 0 i] (mins 0 (2 * (X i).2) ++ Slice.disc (2 * (X i).2) i ::
      maxes (if σ = 1 then 2 * (X i).2 else 0) (2 * (X i).2)) (2 * (X i).2) := by
  obtain ⟨r, -, A, B, S, hA, hAn, -, hBn, h⟩ := exists_isDrawing_slice X (.disc 0 i)
  obtain rfl := (ncard_eq_zero hA).1 hAn
  obtain ⟨S', h₁, h₂⟩ := h.exists_turn hσ
  exact ⟨_, _, _, _, _, _, _, _, _, by norm_num, hAn, hBn, h, h₁, h₂.mono le_rfl le_rfl le_rfl
    fun j hj => by simpa [discs, Slice.name?] using hj⟩

/-- Straightening a zigzag is carried out by a diffeomorphism. -/
theorem isMove_of_isZigzag (h : Zigzag l) (hl : Valid X σ a l b) : IsMove X a l [] b := by
  obtain ⟨p, rfl | rfl⟩ := h
  · obtain ⟨h₁, h₂, h₃⟩ := hl
    have h₂ : p + 1 + 2 ≤ a + 2 := h₂
    have h := (isMove_zigzag X).1.shift p (a - (p + 1))
    rw [show p + 1 + (a - (p + 1)) = a by omega] at h
    obtain rfl : a = b := h₃
    exact h
  · obtain ⟨h₁, h₂, h₃⟩ := hl
    have h₁ : p + 1 ≤ a := h₁
    have h := (isMove_zigzag X).2.shift p (a - (p + 1))
    rw [show p + 1 + (a - (p + 1)) = a by omega] at h
    obtain rfl : a = b := h₃
    exact h

/-- Shifting a list of minima shifts its position. -/
theorem map_shift_mins (p q n : ℕ) :
    (mins q n : List (Slice ι)).map (Slice.shift p) = mins (p + q) n := by
  rw [mins, mins, List.map_map]
  exact List.map_congr_left fun t _ => congrArg Slice.min (Nat.add_assoc p q t).symm

/-- Shifting a list of maxima shifts its position. -/
theorem map_shift_maxes (p q n : ℕ) :
    (maxes q n : List (Slice ι)).map (Slice.shift p) = maxes (p + q) n := by
  rw [maxes, maxes, List.map_map]
  exact List.map_congr_left fun t _ => congrArg Slice.max (Nat.add_assoc p q t).symm

/-- A full turn of a disc is carried out by a diffeomorphism. -/
theorem isMove_of_isTurn (h : Turn X l l') (hl : Valid X σ a l b) : IsMove X a l l' b := by
  obtain ⟨p, i, rfl, h⟩ := h
  obtain ⟨h₁, h₂⟩ := hl
  have h₁ : p ≤ a := h₁.1
  have h₂ : a + 2 * (X i).2 = b := h₂
  have h₃ {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) := (isMove_turn X i hτ).shift p (a - p)
  rw [show p + 0 + (a - p) = a by omega, show p + 2 * (X i).2 + (a - p) = b by omega] at h₃
  simp only [List.map_cons, List.map_nil, List.map_append, map_shift_mins, map_shift_maxes] at h₃
  rcases h with rfl | rfl
  · simpa using h₃ (Or.inl rfl)
  · simpa [show (-1 : ℝ) ≠ 1 by norm_num] using h₃ (Or.inr rfl)

/-- **Elementary moves are carried out by diffeomorphisms.** Drawings of two lists of slices which
differ by an elementary move, with the same ends, are carried onto each other. -/
theorem isCarried_of_step {s t s' t' r : ℝ} {A B : Set ℝ} {v v' : ι → ℂ} {S S' : Set ℂ}
    (h : Step X w w') (hw : Valid X σ a w b) (hd : (discs w).Nodup) (hst : s < t) (hr : 0 < r)
    (hA : A.ncard = a) (hB : B.ncard = b) (hS : IsDrawing X v s t r A w B S)
    (hS' : IsDrawing X v' s t r A w' B S') (hs : s' < s) (ht : t < t') :
    IsCarried s' t' r {i | i ∈ discs w} v S v' S' := by
  obtain ⟨u, u', l, l', rfl, rfl, h⟩ := h
  obtain ⟨c, h₁, h₂⟩ := exists_valid_of_append hw
  obtain ⟨c', h₁, h₃⟩ := exists_valid_of_append h₁
  have hd' : (discs l).Nodup := by
    rw [discs_append, discs_append, List.nodup_append, List.nodup_append] at hd
    exact hd.1.2.1
  refine IsMove.isCarried ?_ ?_ h₁ h₂ hd hst hr hA hB hS hS' hs ht
  · rcases h with ⟨h, rfl⟩ | h | h
    · exact isMove_of_isZigzag h h₃
    · exact isMove_of_isExchange h h₃ hd'
    · exact isMove_of_isTurn h h₃
  · intro i
    rcases h with ⟨⟨p, rfl | rfl⟩, rfl⟩ | h | ⟨p, j, rfl, rfl | rfl⟩
    · rfl
    · rfl
    · exact mem_discs_of_isExchange h i
    · rw [discs_append, discs_cons, discs_cons, discs_mins, discs_maxes]
      rfl
    · rw [discs_append, discs_cons, discs_cons, discs_mins, discs_maxes]
      rfl

end Moves

/-! ### Drawings of isotopic pictures

Isotopic pictures are joined by elementary moves, and each of them is carried out by a
diffeomorphism. -/

section Chain

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y} {s t s' t' r : ℝ}
  {A B : Set ℝ} {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ}

/-- Isotopic lists of slices fit in the same places. -/
theorem IsoIn.valid_iff {σ : Bool} {a b : ℕ} {w w' : List (Slice ι)} (h : IsoIn X a b w w') :
    Valid X σ a w b ↔ Valid X σ a w' b := by
  induction h with
  | rel w w' h =>
    simp_rw [PlanarIsotopy.valid_iff, h.1, h.2.1, isShaded_iff_of_step h.2.2]
  | refl w => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Drawings of isotopic lists of slices are carried onto each other.** -/
theorem isCarried_of_isoIn {σ : Bool} {a b : ℕ} {w w' : List (Slice ι)} (h : IsoIn X a b w w')
    (hw : Valid X σ a w b) (hd : (discs w).Nodup) (hst : s < t) (hr : 0 < r) (hA : A.ncard = a)
    (hB : B.ncard = b) (hS : IsDrawing X v s t r A w B S) (hS' : IsDrawing X v' s t r A w' B S')
    (hs : s' < s) (ht : t < t') : IsCarried s' t' r {i | i ∈ discs w} v S v' S' := by
  induction h generalizing v S v' S' with
  | rel w w' h => exact isCarried_of_step h.2.2 hw hd hst hr hA hB hS hS' hs ht
  | refl w => exact hS.isCarried hS' hs ht
  | symm w w' h ih =>
    have hp := IsoIn.perm_discs h
    exact (ih ((IsoIn.valid_iff h).2 hw) (hp.nodup_iff.2 hd) hS' hS).symm.mono le_rfl le_rfl
      le_rfl fun i => hp.mem_iff.2
  | trans w₁ w₂ w₃ h h' ih₁ ih₂ =>
    have hp := IsoIn.perm_discs h
    obtain ⟨v₂, S₂, h₂⟩ := exists_isDrawing ((IsoIn.valid_iff h).1 hw) (hp.nodup_iff.1 hd) hst hr
      hS.finite_bottom (fun x => hS.abs_lt_of_mem_bottom) hA hS.finite_top
      (fun x => hS.abs_lt_of_mem_top) hB
    exact (ih₁ hw hd hS h₂).trans ((ih₂ ((IsoIn.valid_iff h).1 hw) (hp.nodup_iff.1 hd) h₂ hS').mono
      le_rfl le_rfl le_rfl fun i => hp.mem_iff.1)

/-- **Drawings of isotopic pictures are carried onto each other.** -/
theorem isCarried_of_isotopic (h : Isotopic T T') (hst : s < t) (hr : 0 < r)
    (hB : B.ncard = 2 * Y.2) (hS : IsDrawing X v s t r ∅ T.word B S)
    (hS' : IsDrawing X v' s t r ∅ T'.word B S') (hs : s' < s) (ht : t < t') :
    IsCarried s' t' r univ v S v' S' :=
  (isCarried_of_isoIn (isotopic_iff.1 h) T.valid T.nodup hst hr (ncard_empty ℝ) hB hS hS' hs
    ht).mono le_rfl le_rfl le_rfl fun i _ => T.mem i

/-- The number of strings that leave the unit disc. -/
theorem ncard_ends (n : ℕ) : (ends n).ncard = n := by
  have h : ends n = (fun j : ℕ => ((j : ℝ) + 1) / (n + 1) - 1 / 2) '' Iio n :=
    ext fun x => exists_congr fun j => and_congr_right fun _ => eq_comm
  rw [h, ncard_image_of_injective, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
  intro i j hij
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simpa [div_left_inj' hn] using hij

/-- A picture has finitely many discs. -/
theorem finite_of_picture (T : Picture X Y) : Finite ι :=
  finite_univ_iff.1 ((discs T.word).finite_toSet.subset fun i _ => T.mem i)

/-- **A diffeomorphism of the plane carries the drawings of isotopic pictures and their discs onto
each other.** -/
theorem IsRoundDrawing.exists_image_eq_of_isotopic (hT : Isotopic T T')
    (h : IsRoundDrawing T v ρ S) (h' : IsRoundDrawing T' v' ρ' S') :
    ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧ (∀ z, 1 ≤ ‖z‖ → φ z = z) ∧ φ '' S = S' ∧
      ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → φ (v i + ρ i * z) = v' i + ρ' i * z :=
  have := finite_of_picture T
  h.exists_image_eq h'.toHasRoundDiscs ((isCarried_of_isotopic hT (by norm_num) (by norm_num)
    (ncard_ends _) h.isDrawing h'.isDrawing (by norm_num) (by norm_num)).mono le_rfl le_rfl
      (by norm_num) le_rfl)

end Chain

/-! ### Discs about the vertices of a drawing -/

section Round

variable {ι : Type} {X : ι → Colour} {Y : Colour}

/-- The strings that leave the unit disc do so over the box of the drawing. -/
theorem abs_lt_of_mem_ends {n : ℕ} {x : ℝ} (hx : x ∈ ends n) : |x| < 1 / 2 := by
  obtain ⟨j, hj, rfl⟩ := hx
  have h1 : (j : ℝ) < n := by exact_mod_cast hj
  have h2 : 0 < ((j : ℝ) + 1) / (n + 1) := by positivity
  have h3 : ((j : ℝ) + 1) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **Every picture has a drawing with round discs about its vertices.** -/
theorem exists_isRoundDrawing (T : Picture X Y) : ∃ v ρ S, IsRoundDrawing T v ρ S := by
  have hfin : Finite ι := finite_of_picture T
  obtain ⟨v, S, h⟩ : ∃ v S, IsDrawing X v (-1 / 2) (1 / 2) (1 / 2) ∅ T.word (ends (2 * Y.2)) S :=
    exists_isDrawing T.valid T.nodup (by norm_num) (by norm_num) finite_empty (by simp)
      (ncard_empty ℝ) (finite_ends _) (fun x => abs_lt_of_mem_ends) (ncard_ends _)
  obtain ⟨z, hz⟩ := h.exists_hasEvents
  choose k hk hvk p hkp using fun i => hz.exists_vertex (T.mem i)
  have hsmall : ∀ ε > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, 4 * r < ε := fun ε hε => by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 4 by positivity)] with r hr
    linarith [hr.2]
  have hv : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, closedBall (v i) (2 * r) ⊆
      ball 0 1 ∩ {z | z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)} := fun i => by
    have h1 := hz.event _ (hk i)
    rw [hkp, ← hvk] at h1
    have h2 := abs_lt.1 (h.abs_re_lt _ h1.1)
    have h3 := h1.im_lt h.above
    have h4 := h1.lt_im h.below
    have h5 : v i ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      nlinarith
    obtain ⟨ε, hε, h6⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds h5) h1.2.2.2)
    filter_upwards [hsmall ε hε, self_mem_nhdsWithin] with r hr hr0
    exact (closedBall_subset_ball (by linarith [mem_Ioi.1 hr0])).trans h6
  have hvv : ∀ i j, i ≠ j → ∀ᶠ r : ℝ in 𝓝[>] 0,
      Disjoint (closedBall (v i) (2 * r)) (closedBall (v j) (2 * r)) := fun i j hij => by
    have hne : k i ≠ k j := fun h1 => by
      have h2 := congrArg Slice.name? ((hkp i).symm.trans ((getElem_congr_idx h1).trans (hkp j)))
      exact hij (Option.some_injective _ h2)
    have h1 : v i ≠ v j := fun h1 => by
      rw [hvk, hvk] at h1
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact (hz.im_lt _ _ h2 (hk j)).ne (congrArg _ h1)
      · exact (hz.im_lt _ _ h2 (hk i)).ne' (congrArg _ h1)
    filter_upwards [hsmall _ (dist_pos.2 h1)] with r hr
    exact closedBall_disjoint_closedBall (by linarith)
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (((eventually_all.2 hv).and (eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_all.2 (hvv i j))).and self_mem_nhdsWithin).exists
  exact ⟨v, fun _ => r, S, ⟨fun _ => hr, fun i z hz => (h1 i hz).2, fun i => (h1 i).trans
    inter_subset_left, fun i j hij => h2 i j hij⟩, h⟩

end Round

end FurtherNotions.PlanarIsotopy
