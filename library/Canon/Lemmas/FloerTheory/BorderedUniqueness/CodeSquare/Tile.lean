/-
The developments of the empty bigons and squares of a nice code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Grid
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons

/-!
# Tiles

A non-negative domain of index one of a nice code is developed from each of its corners: a
rectangle once, a bigon twice, as the image of a rectangle of a double cover.  This is recorded on
the code alone, so that parts of two such domains can be added as boxes.

## Main definitions

* `FloerTheory.BorderedUniqueness.CodeSquare.IsSmallDomain`: non-negative domains of index one.
* `FloerTheory.BorderedUniqueness.CodeSquare.IsNiceClosedCode`: the hypotheses on a code.
* `FloerTheory.BorderedUniqueness.CodeSquare.Tile`: the development.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.exists_tile`: every such domain has one.
* `FloerTheory.BorderedUniqueness.CodeSquare.Tile.turn`: the opposite corner gives another.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- A closed code with bigons and squares off the marked faces in which jumps along one family
alone force a domain to vanish, with the admissibility that follows. -/
structure IsNiceClosedCode (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (circ : Fin m × Bool → Fin g) (P : Finset (Fin m × ZMod 4)) : Prop where
  /-- The ends and circles fit. -/
  dart : IsDartCode edge circ
  /-- The faces off the base point are bigons and squares. -/
  nice : HasBigonSquareFaces edge P
  /-- No positive periodic domain avoids the base point. -/
  admissible : IsAdmissibleCode edge P
  /-- Jumps along one family alone force zero. -/
  jump : ∀ (e : Bool) (f : Fin m × ZMod 4 → ℤ), (∀ d, f (faceNext edge d) = f d) →
    (∀ d ∈ P, f d = 0) → (∀ d, endColour d = e → f (edge d) = f d) → f = 0

variable (hc : IsDartCode edge circ)

/-- Four times the index of a function on corners between two sets of crossings. -/
noncomputable def index (x y : Finset (Fin m)) (D : Fin m × ZMod 4 → ℤ) : ℤ :=
  DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) D

/-- A non-negative domain of index one. -/
structure IsSmallDomain (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m))
    (A : Fin m × ZMod 4 → ℤ) : Prop where
  /-- It is a domain. -/
  domain : HeegaardFloer.IsDomain edge P A x y
  /-- It is not negative. -/
  nonneg : ∀ d, 0 ≤ A d
  /-- Its index is one. -/
  index_eq : index hc x y A = 4

/-- The function `A` is developed from the end `h` as a rectangle of size `L × n`, once or, for
a bigon, twice. -/
structure Tile (A : Fin m × ZMod 4 → ℤ) (h : Fin m × ZMod 4) (L n μ : ℕ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < L
  /-- The height is positive. -/
  height_pos : 0 < n
  /-- Going east and north commute. -/
  commutes : Commutes (codeMap hc) h L n
  /-- The values at the places of the development. -/
  values : ∀ a b, a ≤ L → b ≤ n →
    A ((codeMap hc).pos h a b) = (if a < L ∧ b < n then 1 else 0) ∧
    A ((codeMap hc).rot ((codeMap hc).pos h a b)) = (if 0 < a ∧ b < n then 1 else 0) ∧
    A ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h a b))) =
      (if 0 < a ∧ 0 < b then 1 else 0) ∧
    A ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h a b)))) =
      (if a < L ∧ 0 < b then 1 else 0)
  /-- It is developed once or twice. -/
  times : μ = 1 ∨ μ = 2
  /-- The development counts it that often. -/
  box_eq : ∀ d, box (codeMap hc) h 0 L 0 n d = μ * A d
  /-- Only the two halves of a bigon meet. -/
  vert_eq : ∀ i j s t, i ≤ L → j ≤ L → s ≤ n → t ≤ n → vert hc h i s = vert hc h j t →
    (i = j ∧ s = t) ∨ (μ = 2 ∧ i + j = L ∧ s + t = n)
  /-- The halves of a bigon differ by a half turn. -/
  half : μ = 2 → ∀ i s, i ≤ L → s ≤ n → (codeMap hc).pos h (L - i) (n - s) =
    (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h i s))

variable {hc} {A : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4} {L n μ : ℕ}

/-- The development from the next corner. -/
theorem Tile.quarter (T : Tile hc A h L n μ) :
    Tile hc A ((codeMap hc).rot ((codeMap hc).pos h L 0)) n L μ where
  width_pos := T.height_pos
  height_pos := T.width_pos
  commutes := T.commutes.quarter
  values a b ha hb := by
    obtain ⟨v0, v1, v2, v3⟩ := T.values (L - b) a (Nat.sub_le L b) ha
    simp only [pos_quarter T.commutes ha hb, (codeMap hc).rot_four, v0, v1, v2, v3]
    refine ⟨if_congr ?_ rfl rfl, if_congr ?_ rfl rfl, if_congr ?_ rfl rfl, if_congr ?_ rfl rfl⟩ <;>
      constructor <;> rintro ⟨p, q⟩ <;> constructor <;> omega
  times := T.times
  box_eq d := by rw [box_quarter T.commutes le_rfl le_rfl, Nat.sub_self, Nat.sub_zero, T.box_eq]
  vert_eq i j s t hi hj hs ht e := by
    unfold vert at e
    rw [pos_quarter T.commutes hi hs, pos_quarter T.commutes hj ht] at e
    rcases T.vert_eq _ _ _ _ (Nat.sub_le L s) (Nat.sub_le L t) hi hj e with
      ⟨a, b⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨b, by omega⟩
    · exact Or.inr ⟨a, c, by omega⟩
  half hμ i s hi hs := by
    rw [pos_quarter T.commutes (Nat.sub_le n i) (Nat.sub_le L s), pos_quarter T.commutes hi hs,
      T.half hμ (L - s) i (Nat.sub_le L s) hi]

/-- The development from the opposite corner. -/
theorem Tile.turn (T : Tile hc A h L n μ) :
    Tile hc A ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h L n))) L n μ := by
  have := T.quarter.quarter
  rwa [pos_quarter T.commutes le_rfl (Nat.zero_le L), Nat.sub_zero] at this

/-- A developed function is one where the development is and zero elsewhere. -/
theorem Tile.apply_eq (T : Tile hc A h L n μ) (d : Fin m × ZMod 4) :
    A d = if box (codeMap hc) h 0 L 0 n d = 0 then 0 else 1 := by
  have hμ : (μ : ℤ) ≠ 0 := by rcases T.times with e | e <;> simp [e]
  split_ifs with hz
  · rw [T.box_eq] at hz
    exact (mul_eq_zero.1 hz).resolve_left hμ
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [mem_Ico] at hi hs
  have v := fun a b => T.values a b
  rcases (by contrapose! hne; simp [square, hne] :
      d = (codeMap hc).pos h i s ∨ d = (codeMap hc).rot ((codeMap hc).pos h (i + 1) s) ∨
      d = (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h (i + 1) (s + 1))) ∨
      d = (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h i (s + 1)))))
    with e | e | e | e
  · rw [e, (v i s (by omega) (by omega)).1, if_pos (by omega)]
  · rw [e, (v (i + 1) s (by omega) (by omega)).2.1, if_pos (by omega)]
  · rw [e, (v (i + 1) (s + 1) (by omega) (by omega)).2.2.1, if_pos (by omega)]
  · rw [e, (v i (s + 1) (by omega) (by omega)).2.2.2, if_pos (by omega)]

/-- The value of a developed function is at most one. -/
theorem Tile.le_one (T : Tile hc A h L n μ) (d : Fin m × ZMod 4) : A d ≤ 1 := by
  rw [T.apply_eq]
  split_ifs <;> norm_num

/-- Two functions developed alike are equal. -/
theorem Tile.ext {A' : Fin m × ZMod 4 → ℤ} {μ' : ℕ} (T : Tile hc A h L n μ)
    (T' : Tile hc A' h L n μ') : A = A' :=
  funext fun d => (T.apply_eq d).trans (T'.apply_eq d).symm

/-- A box inside a tile is at most the tile, counted as often. -/
theorem Tile.box_le (T : Tile hc A h L n μ) {i₀ i₁ s₀ s₁ : ℕ} (hi : i₁ ≤ L) (hs : s₁ ≤ n)
    (d : Fin m × ZMod 4) : box (codeMap hc) h i₀ i₁ s₀ s₁ d ≤ μ * A d :=
  (box_mono (Nat.zero_le _) hi (Nat.zero_le _) hs d).trans_eq (T.box_eq d)

/-! ### From a classification to a development -/

variable {H : Type*} [DecidableEq H] {N : DartMap H} {a : H}

/-- A square with a count has the dart as a corner. -/
theorem corner_of_square_ne_zero {i s : ℕ} {d : H} (h : square N a i s d ≠ 0) :
    d = N.pos a i s ∨ d = N.rot (N.pos a (i + 1) s) ∨
      d = N.rot (N.rot (N.pos a (i + 1) (s + 1))) ∨
        d = N.rot (N.rot (N.rot (N.pos a i (s + 1)))) := by
  contrapose! h
  simp [square, h]

/-- A rectangle is counted once by its development. -/
theorem box_eq_indicator (hR : N.Rectangle a L n) (d : H) :
    box N a 0 L 0 n d = N.indicator a L n d := by
  classical
  have hcol : ∀ i s j t, N.pos a i s ≠ N.rot (N.pos a j t) := fun i s j t e => by
    have := congrArg N.colour e
    simp [DartMap.colour_rot, DartMap.colour_pos] at this
  have h13 : ∀ i s j t, N.pos a i s ≠ N.rot (N.rot (N.rot (N.pos a j t))) := fun i s j t e =>
    hcol j t i s (by rw [e, N.rot_four])
  have same : ∀ i < L, ∀ s < n, ∀ j < L, ∀ t < n, square N a i s d ≠ 0 →
      square N a j t d ≠ 0 → i = j ∧ s = t := by
    intro i hi s hs j hj t ht hne hne'
    have inj := fun i j s t => hR.injective i j s t
    have ne2 := fun i j s t => hR.pos_ne_rot_rot i j s t
    rcases corner_of_square_ne_zero hne with e | e | e | e <;>
      rcases corner_of_square_ne_zero hne' with f | f | f | f <;>
      have q := e.symm.trans f
    · exact inj i j s t hi.le hj.le hs.le ht.le q
    · exact absurd q (hcol _ _ _ _)
    · exact absurd q (ne2 i (j + 1) s (t + 1) hi.le hj hs.le ht)
    · exact absurd q (h13 _ _ _ _)
    · exact absurd q.symm (hcol _ _ _ _)
    · obtain ⟨u, v⟩ := inj (i + 1) (j + 1) s t hi hj hs.le ht.le (N.rot.injective q)
      exact ⟨by omega, v⟩
    · exact absurd (N.rot.injective q) (hcol _ _ _ _)
    · exact absurd (N.rot.injective q) (ne2 (i + 1) j s (t + 1) hi hj.le hs.le ht)
    · exact absurd q.symm (ne2 j (i + 1) t (s + 1) hj.le hi ht.le hs)
    · exact absurd (N.rot.injective q).symm (hcol _ _ _ _)
    · obtain ⟨u, v⟩ := inj (i + 1) (j + 1) (s + 1) (t + 1) hi hj hs ht
        (N.rot.injective (N.rot.injective q))
      omega
    · exact absurd (N.rot.injective (N.rot.injective q)) (hcol _ _ _ _)
    · exact absurd q.symm (h13 _ _ _ _)
    · exact absurd (N.rot.injective q).symm (ne2 (j + 1) i t (s + 1) hj hi.le ht.le hs)
    · exact absurd (N.rot.injective (N.rot.injective q)).symm (hcol _ _ _ _)
    · obtain ⟨u, v⟩ := inj i j (s + 1) (t + 1) hi.le hj.le hs ht
        (N.rot.injective (N.rot.injective (N.rot.injective q)))
      omega
  rw [DartMap.indicator]
  split_ifs with hex
  · obtain ⟨i, hi, s, hs, hd⟩ := hex
    obtain ⟨v0, v1, v2, v3⟩ := hR.indicator_pos hi.le hs.le
    have hne : square N a i s d = 1 := by
      simp only [square]
      rcases hd with e | e | e | e
      · rw [if_pos e, if_neg (fun f => hcol _ _ _ _ (e.symm.trans f)),
          if_neg (fun f => hR.pos_ne_rot_rot i (i + 1) s (s + 1) hi.le hi hs.le hs (e.symm.trans f)),
          if_neg (fun f => h13 _ _ _ _ (e.symm.trans f))]
        norm_num
      · rw [if_pos e, if_neg (fun f => hcol _ _ _ _ (f.symm.trans e)),
          if_neg (fun f => hcol _ _ _ _ (N.rot.injective (e.symm.trans f))),
          if_neg (fun f => hR.pos_ne_rot_rot (i + 1) i s (s + 1) hi hi.le hs.le hs
            (N.rot.injective (e.symm.trans f)))]
        norm_num
      · rw [if_pos e,
          if_neg (fun f => hR.pos_ne_rot_rot i (i + 1) s (s + 1) hi.le hi hs.le hs
            (f.symm.trans e)),
          if_neg (fun f => hcol _ _ _ _ (N.rot.injective (f.symm.trans e))),
          if_neg (fun f => hcol _ _ _ _ (N.rot.injective (N.rot.injective (e.symm.trans f))))]
        norm_num
      · rw [if_pos e, if_neg (fun f => h13 _ _ _ _ (f.symm.trans e)),
          if_neg (fun f => hR.pos_ne_rot_rot (i + 1) i s (s + 1) hi hi.le hs.le hs
            (N.rot.injective (f.symm.trans e))),
          if_neg (fun f => hcol _ _ _ _ (N.rot.injective (N.rot.injective (f.symm.trans e))))]
        norm_num
    rw [box, sum_eq_single_of_mem i (by simp [hi]) fun j hj hji => ?_,
      sum_eq_single_of_mem s (by simp [hs]) fun t ht hts => ?_, hne]
    · by_contra h0
      exact hts (same i hi t (mem_Ico.1 ht).2 i hi s hs h0 (by simp [hne])).2
    · refine sum_eq_zero fun t ht => ?_
      by_contra h0
      exact hji (same j (mem_Ico.1 hj).2 t (mem_Ico.1 ht).2 i hi s hs h0 (by simp [hne])).1
  · refine sum_eq_zero fun i hi => sum_eq_zero fun s hs => ?_
    by_contra h0
    exact hex ⟨i, (mem_Ico.1 hi).2, s, (mem_Ico.1 hs).2, corner_of_square_ne_zero h0⟩

/-- A rectangle over the code that the function pulls back to its indicator is a tile. -/
theorem tile_of_rectangle {A : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4} {L n : ℕ}
    (hR : (codeMap hc).Rectangle h L n) (hA : ∀ d, A d = (codeMap hc).indicator h L n d) :
    Tile hc A h L n 1 where
  width_pos := hR.width_pos
  height_pos := hR.height_pos
  commutes := hR.east_pos
  values a b ha hb := by simpa only [hA] using hR.indicator_pos ha hb
  times := Or.inl rfl
  box_eq d := by rw [box_eq_indicator hR, hA, Nat.cast_one, one_mul]
  vert_eq i j s t hi hj hs ht e := by
    refine Or.inl (hR.injective i j s t hi hj hs ht ?_)
    have hat := (atVertex_iff hc ((codeMap hc).pos h j t) ((codeMap hc).pos h i s)).2 e
    rcases hat with q | q | q | q
    · exact q
    · have := congrArg (codeMap hc).colour q
      simp [DartMap.colour_rot, DartMap.colour_pos] at this
    · exact absurd q (hR.pos_ne_rot_rot i j s t hi hj hs ht)
    · have := congrArg (codeMap hc).colour q
      simp [DartMap.colour_rot, DartMap.colour_pos] at this
  half e := absurd e (by norm_num)

/-- A rectangle of a double cover, symmetric under the half turn with the change of sheets, that
the function pulls back to its indicator is a tile counted twice. -/
theorem tile_of_doubleCover {A : Fin m × ZMod 4 → ℤ} {h : Fin m × ZMod 4} {L n : ℕ}
    {c : Fin m × ZMod 4 → ZMod 2} (hcf : ∀ k, c ((codeMap hc).flip k) = c k)
    (hR : ((codeMap hc).doubleCover c hcf).Rectangle (h, 0) L n)
    (hA : ∀ a : (Fin m × ZMod 4) × ZMod 2,
      A a.1 = ((codeMap hc).doubleCover c hcf).indicator (h, 0) L n a)
    (hsym : ∀ j ≤ L, ∀ s ≤ n, ((codeMap hc).doubleCover c hcf).pos (h, 1) j s =
      ((codeMap hc).doubleCover c hcf).rot (((codeMap hc).doubleCover c hcf).rot
        (((codeMap hc).doubleCover c hcf).pos (h, 0) (L - j) (n - s)))) :
    Tile hc A h L n 2 := by
  set M := codeMap hc with hM
  set C := M.doubleCover c hcf with hC
  have hπ : ∀ (a : (Fin m × ZMod 4) × ZMod 2) j s, (C.pos a j s).1 = M.pos a.1 j s :=
    M.fst_doubleCover_pos c hcf
  have hrot : ∀ a, (C.rot a).1 = M.rot a.1 := fun _ => rfl
  have hshift : ∀ j s, C.pos (h, 1) j s = ((C.pos (h, 0) j s).1, (C.pos (h, 0) j s).2 + 1) :=
    fun j s => by simpa using M.doubleCover_pos_add c hcf (h, 0) 1 j s
  have hturn : ∀ j ≤ L, ∀ s ≤ n, M.pos h j s = M.rot (M.rot (M.pos h (L - j) (n - s))) := by
    intro j hj s hs
    have := congrArg Prod.fst (hsym j hj s hs)
    rwa [hπ, DartMap.doubleCover_rot, DartMap.doubleCover_rot, hπ] at this
  refine ⟨hR.width_pos, hR.height_pos, fun i hi s hs => ?_, fun a b ha hb => ?_, Or.inr rfl,
    fun d => ?_, fun i j s t hi hj hs ht e => ?_, fun _ i s hi hs => ?_⟩
  · have := congrArg Prod.fst (hR.east_pos i hi s hs)
    rwa [DartMap.doubleCover_east, hπ, hπ] at this
  · have := hR.indicator_pos ha hb
    simp only [← hA, hrot, hπ] at this
    exact this
  · have key : ∀ i s, square M h i s d =
        square C (h, 0) i s (d, 0) + square C (h, 0) i s (d, 1) := by
      intro i s
      have e2 : ∀ (a : (Fin m × ZMod 4) × ZMod 2), (if d = a.1 then (1 : ℤ) else 0) =
          (if (d, (0 : ZMod 2)) = a then 1 else 0) + (if (d, (1 : ZMod 2)) = a then 1 else 0) := by
        rintro ⟨k, r⟩
        have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
        by_cases hk : d = k <;> rcases h2 r with rfl | rfl <;> simp [hk]
      simp only [square, ← hπ (h, 0)]
      rw [e2 (C.pos (h, 0) i s), show M.rot (C.pos (h, 0) (i + 1) s).1 =
        (C.rot (C.pos (h, 0) (i + 1) s)).1 from rfl, e2,
        show M.rot (M.rot (C.pos (h, 0) (i + 1) (s + 1)).1) =
          (C.rot (C.rot (C.pos (h, 0) (i + 1) (s + 1)))).1 from rfl, e2,
        show M.rot (M.rot (M.rot (C.pos (h, 0) i (s + 1)).1)) =
          (C.rot (C.rot (C.rot (C.pos (h, 0) i (s + 1))))).1 from rfl, e2]
      ring
    calc box M h 0 L 0 n d = box C (h, 0) 0 L 0 n (d, 0) + box C (h, 0) 0 L 0 n (d, 1) := by
          simp only [box, key, sum_add_distrib]
      _ = A d + A d := by rw [box_eq_indicator hR, box_eq_indicator hR, ← hA, ← hA]
      _ = (2 : ℕ) * A d := by push_cast; ring
  · obtain ⟨k, hk, hkq⟩ : ∃ k, (k = M.pos h j t ∨ k = M.rot (M.rot (M.pos h j t))) ∧
        M.pos h i s = k := by
      rcases (atVertex_iff hc (M.pos h j t) (M.pos h i s)).2 e with q | q | q | q
      · exact ⟨_, Or.inl rfl, q⟩
      · have := congrArg M.colour q
        simp [hM, DartMap.colour_rot, DartMap.colour_pos] at this
      · exact ⟨_, Or.inr rfl, q⟩
      · have := congrArg M.colour q
        simp [hM, DartMap.colour_rot, DartMap.colour_pos] at this
    subst hkq
    have h2 : ∀ r r' : ZMod 2, r = r' ∨ r = r' + 1 := by decide
    rcases hk with q | q <;> rcases h2 (C.pos (h, 0) i s).2 (C.pos (h, 0) j t).2 with r | r
    · exact Or.inl (hR.injective i j s t hi hj hs ht (Prod.ext (by rw [hπ, hπ]; exact q) r))
    · refine absurd ?_ (hR.pos_ne_rot_rot i (L - j) s (n - t) hi (Nat.sub_le L j) hs
        (Nat.sub_le n t))
      rw [← hsym j hj t ht, hshift]
      exact Prod.ext (by rw [hπ, hπ]; exact q) r
    · refine absurd ?_ (hR.pos_ne_rot_rot i j s t hi hj hs ht)
      exact Prod.ext (by rw [DartMap.doubleCover_rot, DartMap.doubleCover_rot, hπ, hπ]; exact q) r
    · refine Or.inr ⟨rfl, ?_⟩
      have : C.pos (h, 0) i s = C.rot (C.rot (C.pos (h, 1) j t)) := by
        rw [hshift]
        exact Prod.ext (by rw [DartMap.doubleCover_rot, DartMap.doubleCover_rot, hπ, hπ]; exact q) r
      rw [hsym j hj t ht, C.rot_four] at this
      obtain ⟨u, v⟩ := hR.injective i (L - j) s (n - t) hi (Nat.sub_le L j) hs (Nat.sub_le n t) this
      omega
  · rw [hturn i hi s hs, M.rot_four]

variable {x y : Finset (Fin m)}

/-- The crossing of the origin of a tile, at a nonzero corner, is at the origin. -/
theorem Tile.eq_of_fst_eq {A : Fin m × ZMod 4 → ℤ} {h k : Fin m × ZMod 4} {L n μ : ℕ}
    (T : Tile hc A h L n μ) (hk : k.1 = h.1) (hne : A k ≠ 0) : k = h := by
  obtain ⟨-, v1, v2, v3⟩ := T.values 0 0 (Nat.zero_le L) (Nat.zero_le n)
  simp only [DartMap.pos_zero, lt_self_iff_false, false_and, and_false, if_false] at v1 v2 v3
  rcases (atVertex_iff hc h k).2 hk with e | e | e | e
  · exact e
  all_goals exact absurd (e ▸ ‹A _ = 0›) hne

/-- **Every non-negative domain of index one is developed from each of its corners.** -/
theorem exists_tile (hN : IsNiceClosedCode edge circ P) (hx : IsGenerator circ x)
    (hy : IsGenerator circ y) {A : Fin m × ZMod 4 → ℤ} (hA : IsSmallDomain hN.dart P x y A)
    {k : Fin m × ZMod 4} (hk : ¬ (k.1 ∈ x ↔ k.1 ∈ y)) (hne : A k ≠ 0) :
    ∃ L n μ, Tile hN.dart A k L n μ := by
  classical
  set hc := hN.dart
  obtain ⟨-, hcases⟩ :=
    (isNiceDomain hc hN.nice hx hy hN.jump hA.domain hA.nonneg).rectangle_or_bigon hA.index_eq
  rcases hcases with ⟨h, L, n, -, -, hR, hD, hcor, -, -, -⟩ |
    ⟨h, -, -, c, hcf, L, n, hR, hD, hsym, hcor, -, -⟩
  · have T := tile_of_rectangle hR (congrFun hD)
    obtain ⟨a, b, ha, hb, hat⟩ := (hcor k).1 hk
    have e := (atVertex_iff hc _ _).1 hat
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at e
    · exact ⟨L, n, 1, T.eq_of_fst_eq e hne ▸ T⟩
    · refine ⟨n, L, 1, T.turn.quarter.eq_of_fst_eq ?_ hne ▸ T.turn.quarter⟩
      rw [pos_turn T.commutes le_rfl (Nat.zero_le n), Nat.sub_self, Nat.sub_zero]
      exact e
    · exact ⟨n, L, 1, T.quarter.eq_of_fst_eq e hne ▸ T.quarter⟩
    · exact ⟨L, n, 1, T.turn.eq_of_fst_eq e hne ▸ T.turn⟩
  · have T := tile_of_doubleCover hcf hR hD hsym
    rcases (hcor k).1 hk with e | e
    · exact ⟨L, n, 2, T.eq_of_fst_eq ((atVertex_iff hc _ _).1 e) hne ▸ T⟩
    · have e' : k.1 = ((codeMap hc).pos h L 0).1 := (atVertex_iff hc _ _).1 e
      exact ⟨n, L, 2, T.quarter.eq_of_fst_eq e' hne ▸ T.quarter⟩

end FloerTheory.BorderedUniqueness.CodeSquare
