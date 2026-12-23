/-
The windows of cable towers at the region of a move.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerRows
import Canon.Lemmas.FoamCategories.Kirby.Invariance.NarrowRegion
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionTowers
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops

/-!
# The windows of cable towers at a region

Two cable towers over diagrams that differ in the region of a move, with the same multiplicities
and shifts outside and with multiplicities named by a lift inside, are straight strands, common
stages, the stages of the two sides and common stages again; the two sides on straight strands
have isotopic words, so they are isomorphic.  Between two states of one side the windows from the
junction below the region to the junction above it have maps spanned by one.

## Main results

* `FoamCat.shift_regionStages`: the stages of a region as one word.
* `FoamCat.exists_regionCut`: **the cut of two towers at a region**.
* `FoamCat.exists_spanned_regionWindow`: **maps between the windows of a region**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r r' : ℕ} {u v : List Bool}

/-! ### Renamed rows -/

/-- The turnbacks of a row see the directions of the strands only. -/
theorem junctionWord_renameStrand (ρ : Option (Fin r') → Option (Fin r)) (a : ℕ) :
    ∀ (R : List (TangleStrand r' × ℕ × ℕ)) (off : ℕ),
      junctionWord a off (R.map fun z => (renameStrand ρ z.1, z.2)) = junctionWord a off R
  | [], _ => rfl
  | (x, A, B) :: R, off => by
    simp only [List.map_cons, junctionWord, junctionWord_renameStrand ρ a R]
    rfl

/-- Renaming components keeps the word of a row. -/
theorem rowWord_renameStrand (ρ : Option (Fin r') → Option (Fin r)) (a : ℕ)
    (P : List (TangleStrand r')) (A B : List ℕ) :
    rowWord a (P.map (renameStrand ρ)) A B = rowWord a P A B := by
  rw [rowWord, List.zip_map_left, rowWord]
  exact junctionWord_renameStrand ρ a _ 0

/-! ### Crossings of a region -/

/-- A row of crossings with `B` strands has `B` of them. -/
theorem wordCrossings_crossingRow (o : Bool) : ∀ B, wordCrossings (crossingRow o B) = B
  | 0 => rfl
  | B + 1 => by
    simp [crossingRow, wordCrossings_crossingRow o B, PlanarPiece.crossings, Nat.add_comm]

/-- A grid of crossings has `A * B` of them. -/
theorem wordCrossings_grid (o : Bool) : ∀ A B, wordCrossings (grid o A B) = A * B
  | 0, _ => by simp [grid]
  | A + 1, B => by
    simp [grid, wordCrossings_grid o A B, wordCrossings_crossingRow, Nat.add_one_mul]

/-- The crossings of a cabled layer of odd bundles are odd. -/
theorem wordCrossings_cabledLayer_mod_two (w : Option (Fin r) → ℕ) (l : TangleLayer r) :
    wordCrossings (cabledWord w [l]) % 2 = oddCrossings w [l] := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · simp [cabledWord, cabledPiece, oddCrossings,
      wordCrossings_of_caps (forall_cap_nestedCaps (w x.1))]
  · simp [cabledWord, cabledPiece, oddCrossings,
      wordCrossings_of_cups (forall_cup_nestedCups (w x.1))]
  · simp only [cabledWord, cabledPiece, oddCrossings, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.append_nil, Nat.add_zero, wordCrossings_move, wordCrossings_grid]
    rw [Nat.mul_mod]
    simp only [Nat.odd_iff]
    rcases Nat.mod_two_eq_zero_or_one (w x.1) with e | e <;>
      rcases Nat.mod_two_eq_zero_or_one (w y.1) with e' | e' <;> simp [e, e']

/-- Odd crossings add along concatenation. -/
theorem oddCrossings_append (base : Option (Fin r) → ℕ) (ls ls' : List (TangleLayer r)) :
    oddCrossings base (ls ++ ls') = oddCrossings base ls + oddCrossings base ls' := by
  simp [oddCrossings]

/-- The crossings of odd bundles of renamed layers. -/
theorem oddCrossings_renameLayer {ρ : Option (Fin r') → Option (Fin r)}
    {base : Option (Fin r) → ℕ} {w : Option (Fin r') → ℕ}
    (hw : ∀ c, Odd (w c) ↔ Odd (base (ρ c))) :
    ∀ L : List (TangleLayer r'), oddCrossings base (L.map (renameLayer ρ)) = oddCrossings w L
  | [] => rfl
  | l :: L => by
    rw [List.map_cons, ← List.singleton_append, oddCrossings_append,
      ← List.singleton_append (l := L), oddCrossings_append, oddCrossings_renameLayer hw L]
    congr 1
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [oddCrossings, renameLayer, mapLayer, mapPiece, renameStrand, Piece.cross,
      Piece.cap,
      Piece.cup, hw]

/-- **The stages of a region as one word**: their shifts take off half of the crossings, all but
the odd crossings of odd bundles. -/
theorem shift_regionStages (w : Option (Fin r) → ℕ) : ∀ L : List (TangleLayer r),
    stagesWord (regionStages w L) = cabledWord w L ∧
      stagesQShift (regionStages w L) = stagesHShift (regionStages w L) ∧
      2 * stagesHShift (regionStages w L) + wordCrossings (cabledWord w L) = oddCrossings w L
  | [] => ⟨rfl, rfl, rfl⟩
  | [l] => by
    have := wordCrossings_cabledLayer_mod_two w l
    refine ⟨by simp [regionStages, stagesWord, TowerStage.balanced], rfl, ?_⟩
    simp only [regionStages, stagesHShift, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, TowerStage.balanced, TowerStage.hShift]
    rw [show ((cabledWord w [l]).map PlanarPiece.crossings).sum =
      wordCrossings (cabledWord w [l]) from rfl]
    omega
  | l :: l' :: L => by
    obtain ⟨e₁, e₂, e₃⟩ := shift_regionStages w (l' :: L)
    have := wordCrossings_cabledLayer_mod_two w l
    have ec : cabledWord w (l :: l' :: L) = cabledWord w [l] ++ cabledWord w (l' :: L) :=
      cabledWord_append w [l] (l' :: L)
    have eo : oddCrossings w (l :: l' :: L) = oddCrossings w [l] + oddCrossings w (l' :: L) :=
      oddCrossings_append w [l] (l' :: L)
    refine ⟨?_, ?_, ?_⟩
    · rw [regionStages, stagesWord_cons, stagesWord_cons, e₁, ec]
      rfl
    · simp only [stagesQShift, stagesHShift] at e₂ ⊢
      simp [regionStages, e₂, TowerStage.balanced]
    · simp only [stagesHShift] at e₃ ⊢
      rw [ec, eo, wordCrossings_append]
      simp only [regionStages, List.map_cons, List.sum_cons, TowerStage.balanced,
        TowerStage.hShift]
      rw [show ((cabledWord w [l]).map PlanarPiece.crossings).sum =
        wordCrossings (cabledWord w [l]) from rfl]
      push_cast
      omega

/-- The number of stages of a region. -/
theorem length_regionStages (w : Option (Fin r) → ℕ) : ∀ {L : List (TangleLayer r)}, L ≠ [] →
    (regionStages w L).length = 2 * L.length - 1
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: l' :: L, _ => by
    have := length_regionStages w (L := l' :: L) (List.cons_ne_nil _ _)
    simp only [regionStages, List.length_cons] at this ⊢
    omega

/-! ### Levels of a region -/

/-- The strands above consecutive layers named by a lift. -/
theorem levelWord_add_of_isPath {ls : List (TangleLayer r)}
    {ρ : Option (Fin r') → Option (Fin r)} :
    ∀ {L : List (TangleLayer r')} {P Q : List (TangleStrand r')} {j : ℕ}, L ≠ [] →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q →
      (∀ i < L.length, ls[j + i]? = (L[i]?).map (renameLayer ρ)) →
      levelWord u ls (j + L.length) = Q.map (renameStrand ρ)
  | [], _, _, _, h, _, _ => absurd rfl h
  | [l], _, Q, j, _, ⟨_, hQ⟩, hls => by
    obtain rfl : _ = Q := hQ
    have h0 : ls[j]? = some (renameLayer ρ l) := by simpa using hls 0 (by simp)
    simp [levelWord, h0]
  | l :: l' :: L, _, Q, j, _, ⟨_, hp⟩, hls => by
    have := levelWord_add_of_isPath (ls := ls) (j := j + 1) (by simp) hp fun i hi => by
      have := hls (i + 1) (by simpa using hi)
      rwa [List.getElem?_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this
    rw [← this]
    congr 1
    simp only [List.length_cons]
    omega

/-- Layers in the middle of a list. -/
theorem getElem?_regionLayer {α β : Type} (B C : List α) (f : β → α) {L : List β} {i : ℕ}
    (hi : i < L.length) : (B ++ L.map f ++ C)[B.length + i]? = (L[i]?).map f := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hi), List.getElem?_map]

/-- The entries above a region. -/
theorem getElem?_regionUpper {α : Type} (B R C : List α) (i : ℕ) :
    (B ++ R ++ C)[B.length + R.length + i]? = C[i]? := by
  rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]

section Tower

variable {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {a : ℕ}
  {q : ℕ → ℤ}

/-- **The strands above some pairs** of a tower whose junctions are rows. -/
theorem towerAfter_stagePairs (hrow : ∀ j ≤ ls.length, IsTurnRow a (levelWord u ls j)
      (belowMultiplicities u ls base μ j) (aboveMultiplicities u ls base μ j)) :
    ∀ {d j : ℕ}, j + d ≤ ls.length →
      towerAfter (aboveMultiplicities u ls base μ j).sum (stagePairs u ls base μ a q j d) =
        (aboveMultiplicities u ls base μ (j + d)).sum
  | 0, _, _ => rfl
  | d + 1, j, hj => by
    have hl : ls[j]? = some ls[j] := List.getElem?_eq_getElem (by omega)
    have e := wordAfter_cableLayer
      (fun t => ((layerSegments ls[j] j)[t]?).elim [] fun σ =>
        parallelStrands (μ (j, t)) σ.strand) ls[j]
    rw [map_length_layerParallels (map_bottomSlots _ j),
      map_length_layerParallels (map_topSlots _ j)] at e
    have hA := (fits_rowWord (hrow (j + 1) (by omega))).2
    simp only [rowWord] at hA
    rw [show d + 1 = 1 + d by omega, stagePairs_add, towerAfter_append]
    have h1 : towerAfter (aboveMultiplicities u ls base μ j).sum
        (stagePairs u ls base μ a q j 1) = (aboveMultiplicities u ls base μ (j + 1)).sum := by
      simp only [stagePairs, List.range'_one, List.flatMap_cons, List.flatMap_nil, hl,
        Option.elim_some, List.append_nil, towerAfter, layerStage, TowerStage.balanced,
        junctionStage]
      rw [show (aboveMultiplicities u ls base μ j).sum =
        ((bottomSlots ls[j]).map fun t => μ (j, t)).sum by simp [aboveMultiplicities, hl], e,
        show ((topSlots ls[j]).map fun t => μ (j, t)).sum =
          (belowMultiplicities u ls base μ (j + 1)).sum by simp [belowMultiplicities, hl]]
      exact hA
    rw [h1, towerAfter_stagePairs hrow (by omega), ← Nat.add_assoc]

/-- A straight lowest junction. -/
theorem junctionStage_zero (h0 : aboveMultiplicities u ls base μ 0 =
      belowMultiplicities u ls base μ 0) (hq : q 0 = 0) :
    junctionStage u ls base μ a q 0 = straightStage (-((oddCrossings base ls / 2 : ℕ) : ℤ))
      (-((oddCrossings base ls / 2 : ℕ) : ℤ)) := by
  simp only [junctionStage, junctionBalance, if_true, hq, add_zero, h0,
    junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]

/-- The arcs at the bottom are single strands. -/
theorem sum_belowMultiplicities_zero (hbase : base none = 1) :
    (belowMultiplicities u ls base μ 0).sum = u.length := by
  simp [belowMultiplicities, levelWord, Function.comp_def, hbase]

end Tower

/-! ### The cut -/

section Cut

variable {k : Type} [CommRing k] {ρ : Option (Fin r') → Option (Fin r)} {B C : List (TangleLayer r)}
  {L L' : List (TangleLayer r')} {P Q : List (TangleStrand r')} {base : Option (Fin r) → ℕ}
  {w : Option (Fin r') → ℕ} {μ μ' : ℕ × ℕ → ℕ} {a : ℕ} {q q' : ℕ → ℤ}

/-- **The cut of two towers at a region**: straight strands, the common stages below, the sides of
the region and the common stages above, and the sides on straight strands are isomorphic. -/
theorem exists_regionCut (hR : IsMoveRegion P L L' Q) (hL : L ≠ []) (hL' : L' ≠ [])
    (hbase : base none = 1) (hw : ∀ c, Odd (w c) ↔ Odd (base (ρ c)))
    (hrow : ∀ j ≤ (B ++ L.map (renameLayer ρ) ++ C).length,
      IsTurnRow a (levelWord u (B ++ L.map (renameLayer ρ) ++ C) j)
        (belowMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ j)
        (aboveMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ j))
    (h0 : aboveMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ 0 =
      belowMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ 0)
    (hμ : ∀ i s σ, segmentAt L (i, s) = some σ → μ (B.length + i, s) = w σ.strand.1)
    (hμ' : ∀ i s σ, segmentAt L' (i, s) = some σ → μ' (B.length + i, s) = w σ.strand.1)
    (hlow : ∀ i < B.length, ∀ s, μ (i, s) = μ' (i, s))
    (hhigh : ∀ i s, μ (B.length + L.length + i, s) = μ' (B.length + L'.length + i, s))
    (hq0 : q 0 = 0) (hqlow : ∀ i ≤ B.length, q i = q' i)
    (hqR : ∀ i, 0 < i → i < L.length → q (B.length + i) = 0)
    (hqR' : ∀ i, 0 < i → i < L'.length → q' (B.length + i) = 0)
    (hqhigh : ∀ i, q (B.length + L.length + i) = q' (B.length + L'.length + i)) :
    ∃ (h s h' s' : ℤ) (pre mid mid' post : List TowerStage) (mm cc : ℕ)
      (_ : towerAfter u.length pre = mm) (hmid : towerAfter mm (straightStage h s :: mid) = cc)
      (hmid' : towerAfter mm (straightStage h' s' :: mid') = cc),
      pre.length = 2 * B.length ∧ mid.length = 2 * L.length - 1 ∧
      mid'.length = 2 * L'.length - 1 ∧
      levelTower u (B ++ L.map (renameLayer ρ) ++ C) base μ a q =
        straightStage h s :: (pre ++ (mid ++ post)) ∧
      levelTower u (B ++ L'.map (renameLayer ρ) ++ C) base μ' a q' =
        straightStage h' s' :: (pre ++ (mid' ++ post)) ∧
      Nonempty (towerArrow k mm (straightStage h s :: mid) hmid ≅
        towerArrow k mm (straightStage h' s' :: mid') hmid') := by
  obtain ⟨hP, hP'⟩ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L' Q := by
    obtain ⟨E, F, M, M', p, q, -, -, -, h₁, h₂, -⟩ := hR
    exact ⟨h₁, h₂⟩
  set ls := B ++ L.map (renameLayer ρ) ++ C with els
  set ls' := B ++ L'.map (renameLayer ρ) ++ C with els'
  have hls : ∀ i < L.length, ls[B.length + i]? = (L[i]?).map (renameLayer ρ) :=
    fun i hi => getElem?_regionLayer B C _ hi
  have hls' : ∀ i < L'.length, ls'[B.length + i]? = (L'[i]?).map (renameLayer ρ) :=
    fun i hi => getElem?_regionLayer B C _ hi
  obtain ⟨e₁, a₁, b₁⟩ := stagePairs_region (u := u) (a := a) (base := base) hL hP hls hμ hqR
  obtain ⟨e₁', a₁', b₁'⟩ :=
    stagePairs_region (u := u) (a := a) (base := base) hL' hP' hls' hμ' hqR'
  have hB : ∀ i < B.length, ls[i]? = ls'[i]? := fun i hi => by
    simp [els, els', List.getElem?_append_left hi]
  have hC : ∀ i, ls[B.length + L.length + i]? = ls'[B.length + L'.length + i]? := fun i => by
    have e := getElem?_regionUpper B (L.map (renameLayer ρ)) C i
    have e' := getElem?_regionUpper B (L'.map (renameLayer ρ)) C i
    rw [List.length_map] at e e'
    rw [els, els', e, e']
  have h0' : aboveMultiplicities u ls' base μ' 0 = belowMultiplicities u ls' base μ' 0 := by
    rw [show belowMultiplicities u ls' base μ' 0 = belowMultiplicities u ls base μ 0 from rfl, ← h0]
    rcases Nat.eq_zero_or_pos B.length with hb | hb
    · rw [← hb, a₁, a₁']
    · refine (aboveMultiplicities_congr (hB 0 hb) (fun hn => ?_) (hlow 0 hb)).symm
      rw [List.getElem?_eq_none_iff] at hn
      simp only [els, List.length_append] at hn
      omega
  have hpre : stagePairs u ls base μ a q 0 B.length =
      stagePairs u ls' base μ' a q' 0 B.length := by
    refine stagePairs_congr (fun i hi => by simpa using hB i hi)
      (fun i hi s => by simpa using hlow i hi s) (fun i hi => ?_)
      fun i hi => hqlow _ (by omega)
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ B.length by omega) with hi' | hi'
    · simp only [Nat.zero_add]
      exact aboveMultiplicities_congr (hB _ hi') (fun hn => by
        rw [List.getElem?_eq_none_iff] at hn
        simp only [els, List.length_append] at hn
        omega) (hlow _ hi')
    · rw [Nat.zero_add, hi', a₁, a₁']
  have hw₁ := levelWord_add_of_isPath (u := u) hL hP hls
  have hw₁' := levelWord_add_of_isPath (u := u) hL' hP' hls'
  have habove : aboveMultiplicities u ls base μ (B.length + L.length) =
      aboveMultiplicities u ls' base μ' (B.length + L'.length) :=
    aboveMultiplicities_congr (by simpa using hC 0) (fun _ => hw₁.trans hw₁'.symm)
      (fun s => by simpa using hhigh 0 s)
  have hb : junctionStage u ls base μ a q (B.length + L.length) =
      junctionStage u ls' base μ' a q' (B.length + L'.length) := by
    have := List.length_pos_of_ne_nil hL
    have := List.length_pos_of_ne_nil hL'
    have hqb : q (B.length + L.length) = q' (B.length + L'.length) := by simpa using hqhigh 0
    simp only [junctionStage, junctionBalance,
      show B.length + L.length ≠ 0 by omega, show B.length + L'.length ≠ 0 by omega, if_false,
      hw₁, hw₁', b₁, b₁', habove, hqb]
  have hpost : stagePairs u ls base μ a q (B.length + L.length) C.length =
      stagePairs u ls' base μ' a q' (B.length + L'.length) C.length := by
    refine stagePairs_congr (fun i _ => hC i) (fun i _ s => hhigh i s) (fun i hi => ?_)
      fun i _ => hqhigh (i + 1)
    refine aboveMultiplicities_congr (by simpa [Nat.add_assoc] using hC (i + 1)) (fun _ => ?_)
      fun s => by simpa [Nat.add_assoc] using hhigh (i + 1) s
    simp only [levelWord, hC i]
  have key : ∀ (S : List (TangleLayer r')) (ν : ℕ × ℕ → ℕ) (p : ℕ → ℤ),
      aboveMultiplicities u (B ++ S.map (renameLayer ρ) ++ C) base ν 0 =
        belowMultiplicities u (B ++ S.map (renameLayer ρ) ++ C) base ν 0 → p 0 = 0 →
      stagePairs u (B ++ S.map (renameLayer ρ) ++ C) base ν a p B.length S.length =
        regionStages w S ++ [junctionStage u (B ++ S.map (renameLayer ρ) ++ C) base ν a p
          (B.length + S.length)] →
      levelTower u (B ++ S.map (renameLayer ρ) ++ C) base ν a p =
        straightStage (-((oddCrossings base (B ++ S.map (renameLayer ρ) ++ C) / 2 : ℕ) : ℤ))
            (-((oddCrossings base (B ++ S.map (renameLayer ρ) ++ C) / 2 : ℕ) : ℤ)) ::
          (stagePairs u (B ++ S.map (renameLayer ρ) ++ C) base ν a p 0 B.length ++
            (regionStages w S ++
              (junctionStage u (B ++ S.map (renameLayer ρ) ++ C) base ν a p (B.length + S.length) ::
                stagePairs u (B ++ S.map (renameLayer ρ) ++ C) base ν a p (B.length + S.length)
                  C.length))) := by
    intro S ν p h hp e
    rw [levelTower_eq_stagePairs, junctionStage_zero h hp,
      show (B ++ S.map (renameLayer ρ) ++ C).length = B.length + S.length + C.length by
        simp [Nat.add_assoc],
      stagePairs_add, stagePairs_add, Nat.zero_add, e]
    simp
  -- the isomorphism of the sides
  obtain ⟨hf, hf'⟩ := fits_cabledWord w hP
  obtain ⟨hg, hg'⟩ := fits_cabledWord w hP'
  have hlen : B.length ≤ ls.length := by simp [els]
  have hm : towerAfter u.length (stagePairs u ls base μ a q 0 B.length) = cabledWidth w P := by
    rw [← sum_belowMultiplicities_zero (ls := ls) (μ := μ) hbase, ← h0,
      towerAfter_stagePairs hrow (by omega), Nat.zero_add, a₁]
    rfl
  obtain ⟨s₁, s₂, s₃⟩ := shift_regionStages w L
  obtain ⟨t₁, t₂, t₃⟩ := shift_regionStages w L'
  have hmid : ∀ {S : List (TangleLayer r')} (x : ℤ),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P S Q →
      towerAfter (cabledWidth w P) (straightStage x x :: regionStages w S) = cabledWidth w Q := by
    intro S x hS
    rw [← wordAfter_stagesWord, stagesWord_cons, (shift_regionStages w S).1]
    exact (fits_cabledWord w hS).2
  refine ⟨-((oddCrossings base ls / 2 : ℕ) : ℤ), -((oddCrossings base ls / 2 : ℕ) : ℤ),
    -((oddCrossings base ls' / 2 : ℕ) : ℤ), -((oddCrossings base ls' / 2 : ℕ) : ℤ),
    stagePairs u ls base μ a q 0 B.length, regionStages w L, regionStages w L',
    junctionStage u ls base μ a q (B.length + L.length) ::
      stagePairs u ls base μ a q (B.length + L.length) C.length, cabledWidth w P, cabledWidth w Q,
    hm, hmid _ hP, hmid _ hP', length_stagePairs u ls base μ a q (by omega),
    length_regionStages w hL, length_regionStages w hL', key L μ q h0 hq0 e₁, ?_, ?_⟩
  · rw [key L' μ' q' h0' ((hqlow 0 (Nat.zero_le _)).symm.trans hq0) e₁', hpre, hb, hpost]
  have hmove := isotopyMove_cabledWord_tangleStep w hR.tangleStep hP
  obtain ⟨d, hd, -⟩ := hmove.exists_isShiftEquiv (k := k)
  have eodd : ∀ S : List (TangleLayer r'), oddCrossings base (B ++ S.map (renameLayer ρ) ++ C) =
      oddCrossings base B + oddCrossings w S + oddCrossings base C := fun S => by
    rw [oddCrossings_append, oddCrossings_append, oddCrossings_renameLayer hw]
  refine (nonempty_iso_stages (k := k) ?_ (hmid _ hP) (hmid _ hP') ?_ ?_).map fun i =>
    tangleKomIso i
  · simpa only [stagesWord_cons, TowerStage.word, straightStage, s₁, t₁, List.nil_append] using
      hmove
  · simp only [stagesWord_cons, TowerStage.word, straightStage, s₁, t₁, List.nil_append]
    simp only [stagesHShift, List.map_cons, List.sum_cons] at s₃ t₃ ⊢
    have o₁ : oddCrossings base ls = _ := eodd L
    have o₂ : oddCrossings base ls' = _ := eodd L'
    simp only [TowerStage.hShift] at s₃ t₃ ⊢
    omega
  · simp only [stagesHShift, stagesQShift, List.map_cons, List.sum_cons] at s₂ t₂ ⊢
    simp only [TowerStage.hShift, TowerStage.qShift] at s₂ t₂ ⊢
    omega

end Cut

/-! ### The windows -/

/-- Widened multiplicities are at least those of the names. -/
theorem IsWidened.forall₂_le {w : Option (Fin r) → ℕ} {a : ℕ} :
    ∀ {P : List (TangleStrand r)} {A : List ℕ}, IsWidened a w P A →
      List.Forall₂ (· ≤ ·) (levelMultiplicities w P) A
  | _, _, .nil => .nil
  | _, _, .cons h hA => .cons (isTurnback_of_widened h).2.2 (IsWidened.forall₂_le hA)

section Windows

variable {k : Type} [CommRing k] {ρ : Option (Fin r') → Option (Fin r)}
  {B C : List (TangleLayer r)} {R R' L : List (TangleLayer r')} {P Q : List (TangleStrand r')}
  {base : Option (Fin r) → ℕ} {w w₂ : Option (Fin r') → ℕ} {μ μ₂ : ℕ × ℕ → ℕ} {a : ℕ}
  {q q₂ : ℕ → ℤ}

/-- **Maps between the windows of a region**: two states of one side, with common multiplicities
just outside that are at least those inside, have maps spanned by one in degrees from `-1` on. -/
theorem exists_spanned_regionWindow (hR : IsMoveRegion P R R' Q) (hS : L = R ∨ L = R')
    (hL : L ≠ [])
    (hpath : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b))
      (B ++ L.map (renameLayer ρ) ++ C) (v.map fun b => (none, b)))
    (hw : ∀ c, Odd (w c) ↔ Odd (base (ρ c))) (hw₂ : ∀ c, Odd (w₂ c) ↔ Odd (base (ρ c)))
    (hμ : ∀ i s σ, segmentAt L (i, s) = some σ → μ (B.length + i, s) = w σ.strand.1)
    (hμ₂ : ∀ i s σ, segmentAt L (i, s) = some σ → μ₂ (B.length + i, s) = w₂ σ.strand.1)
    (hqR : ∀ i, 0 < i → i < L.length → q (B.length + i) = 0)
    (hqR₂ : ∀ i, 0 < i → i < L.length → q₂ (B.length + i) = 0)
    {A D : List ℕ}
    (hA : belowMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ B.length = A)
    (hA₂ : belowMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ₂ B.length = A)
    (hD : aboveMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ (B.length + L.length) = D)
    (hD₂ : aboveMultiplicities u (B ++ L.map (renameLayer ρ) ++ C) base μ₂
      (B.length + L.length) = D)
    (hwA : IsWidened a w P A) (hwA₂ : IsWidened a w₂ P A) (hwD : IsWidened a w Q D)
    (hwD₂ : IsWidened a w₂ Q D) {δ : ℤ}
    (hδ : q B.length + q (B.length + L.length) -
      (q₂ B.length + q₂ (B.length + L.length)) = δ) (hδ' : -1 ≤ δ) {c : ℕ}
    (hW : towerAfter A.sum
      (junctionStage u (B ++ L.map (renameLayer ρ) ++ C) base μ a q B.length ::
        stagePairs u (B ++ L.map (renameLayer ρ) ++ C) base μ a q B.length L.length) = c)
    (hW₂ : towerAfter A.sum
      (junctionStage u (B ++ L.map (renameLayer ρ) ++ C) base μ₂ a q₂ B.length ::
        stagePairs u (B ++ L.map (renameLayer ρ) ++ C) base μ₂ a q₂ B.length L.length) = c) :
    ∃ D₀ : towerArrow k A.sum _ hW ⟶ towerArrow k A.sum _ hW₂, ∀ f, ∃ x : k, f = x • D₀ := by
  set ls := B ++ L.map (renameLayer ρ) ++ C with els
  have hP : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q := by
    obtain ⟨E, F, M, M', p, q, -, -, -, h₁, h₂, -⟩ := hR
    rcases hS with rfl | rfl <;> assumption
  have hls : ∀ i < L.length, ls[B.length + i]? = (L[i]?).map (renameLayer ρ) :=
    fun i hi => getElem?_regionLayer B C _ hi
  have hwP : levelWord u ls B.length = P.map (renameStrand ρ) := by
    obtain ⟨l, L', rfl⟩ := List.exists_cons_of_ne_nil hL
    have h0 : ls[B.length]? = some (renameLayer ρ l) := by simpa using hls 0 (by simp)
    rw [(levelWord_eq hpath).1 _ _ h0, dom_renameLayer, ← hP.1]
  have hwQ := levelWord_add_of_isPath (u := u) hL hP hls
  have hbal : junctionBalance ls base (B.length + L.length) = 0 := by
    have := List.length_pos_of_ne_nil hL
    rw [junctionBalance, if_neg (by omega)]
  have key : ∀ {ν : ℕ × ℕ → ℕ} {p : ℕ → ℤ} {y : Option (Fin r') → ℕ},
      (∀ i s σ, segmentAt L (i, s) = some σ → ν (B.length + i, s) = y σ.strand.1) →
      (∀ i, 0 < i → i < L.length → p (B.length + i) = 0) →
      belowMultiplicities u ls base ν B.length = A →
      aboveMultiplicities u ls base ν (B.length + L.length) = D →
      let W := junctionStage u ls base ν a p B.length ::
        stagePairs u ls base ν a p B.length L.length
      stagesWord W = narrowWord a y P L Q A D ∧
        2 * stagesHShift W + wordCrossings (stagesWord W) =
          2 * junctionBalance ls base B.length + oddCrossings y L ∧
        stagesQShift W - stagesHShift W = p B.length + p (B.length + L.length) := by
    intro ν p y hν hp eA eD W
    obtain ⟨e₁, e₂, e₃⟩ := stagePairs_region (u := u) (a := a) (base := base) hL hP hls hν hp
    obtain ⟨s₁, s₂, s₃⟩ := shift_regionStages y L
    have j₁ : (junctionStage u ls base ν a p B.length).word =
        rowWord a P A (levelMultiplicities y P) := by
      simp only [junctionStage, TowerStage.word, hwP, eA, e₂]
      exact rowWord_renameStrand ρ a P A _
    have j₂ : (junctionStage u ls base ν a p (B.length + L.length)).word =
        rowWord a Q (levelMultiplicities y Q) D := by
      simp only [junctionStage, TowerStage.word, hwQ, eD, e₃]
      exact rowWord_renameStrand ρ a Q _ D
    have hword : stagesWord W = narrowWord a y P L Q A D := by
      simp only [W, e₁, stagesWord, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
        List.append_nil] at s₁ ⊢
      rw [j₁, j₂, s₁, narrowWord, List.append_assoc]
    refine ⟨hword, ?_, ?_⟩
    · rw [hword]
      simp only [narrowWord, wordCrossings_append, rowWord, wordCrossings_junctionWord,
        Nat.zero_add, Nat.add_zero]
      simp only [W, e₁, stagesHShift, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
        List.sum_append, List.sum_nil, junctionStage, TowerStage.hShift, hbal] at s₃ ⊢
      omega
    · simp only [W, e₁, stagesHShift, stagesQShift, List.map_cons, List.map_append, List.map_nil,
        List.sum_cons, List.sum_append, List.sum_nil, junctionStage, TowerStage.hShift,
        TowerStage.qShift, hbal] at s₂ ⊢
      omega
  obtain ⟨f₁, f₂, f₃⟩ := key hμ hqR hA hD
  obtain ⟨g₁, g₂, g₃⟩ := key hμ₂ hqR₂ hA₂ hD₂
  have hpair := hR.isSpannedPair_narrow (k := k) (a := a) (δ := δ) hδ' hwA.isRow.1 hwA₂.isRow.1
    hwD.isRow.2 hwD₂.isRow.2 (IsWidened.forall₂_le hwA) (IsWidened.forall₂_le hwA₂)
    (IsWidened.forall₂_le hwD)
    (IsWidened.forall₂_le hwD₂) hS hS
  rw [← f₁, ← g₁] at hpair
  have hodd : oddCrossings w L = oddCrossings w₂ L :=
    oddCrossings_congr fun c => (hw c).trans (hw₂ c).symm
  exact hasSpannedHom_stages hpair hW hW₂ (by rw [f₂, g₂, hodd]) (by omega)

end Windows

end FoamCat

end
