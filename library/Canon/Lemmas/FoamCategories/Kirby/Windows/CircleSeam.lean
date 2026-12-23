/-
The points where the circle of a segment and the turnbacks at its ends meets a junction.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.SlideTransfer
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircuitDot

/-!
# The seam of a born circle

Two parallels of a segment, joined by turnbacks in the junctions at its two ends, make a circle.
Its points on a junction of the block are closed under the slides of the words on the two sides
of that seam, each moving a point to another one.

## Main results

* `FoamCat.exists_seam_below`: the seam above the lower junction.
* `FoamCat.exists_seam_above`: the seam below the upper junction.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {k : Type} [CommRing k] {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {P : ℕ → List (ℕ × List PlanarPiece)}

/-- Places in different slots differ. -/
theorem sum_take_add_ne {L : List ℕ} {i i' x x' : ℕ} (h : i ≠ i') (hx : x < L.getD i 0)
    (hx' : x' < L.getD i' 0) : (L.take i).sum + x ≠ (L.take i').sum + x' := by
  wlog hlt : i < i' generalizing i i' x x'
  · exact (this h.symm hx' hx (by omega)).symm
  have hi : i < L.length := by
    by_contra hh
    simp [List.getD, List.getElem?_eq_none (show L.length ≤ i by omega)] at hx
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at hx
  have e : (L.take (i + 1)).sum = (L.take i).sum + L[i] := by
    rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
  have hle : (L.take (i + 1)).sum ≤ (L.take i').sum := by
    obtain ⟨c, rfl⟩ : ∃ c, i' = i + 1 + c := ⟨i' - (i + 1), by omega⟩
    rw [List.take_add (i := i + 1) (j := c), List.sum_append]
    omega
  omega

variable {j t a a' : ℕ} {l : TangleLayer r} {σ : Segment r}

/-- The places of two parallels at an end of a segment differ from each other and from those at
the other end on its level. -/
theorem exists_junctionPlace (hl : ls[j]? = some l) (hσ : (layerSegments l j)[t]? = some σ)
    {Q : ℕ × ℕ} (hQ : σ.tail = Q ∨ σ.head = Q) (ha : a < μ (j, t)) :
    (Q.1 = j → ∃ i y, junctionPlace u ls base μ true Q a = .inr i ∧
      i = ((aboveMultiplicities u ls base μ j).take Q.2).sum + y ∧
      y < (aboveMultiplicities u ls base μ j).getD Q.2 0) ∧
    (Q.1 = j + 1 → ∃ i y, junctionPlace u ls base μ false Q a = .inl i ∧
      i = ((belowMultiplicities u ls base μ (j + 1)).take Q.2).sum + y ∧
      y < (belowMultiplicities u ls base μ (j + 1)).getD Q.2 0) := by
  obtain ⟨Qj, Qi⟩ := Q
  rcases ((isEnd_layerSegments hσ).1 _).1 hQ with ⟨e, h⟩ | ⟨e, h⟩ <;> simp only at e <;> subst e
  · refine ⟨fun _ => ⟨_, _, rfl, rfl, ?_⟩, fun e => absurd e (by simp)⟩
    have e : (aboveMultiplicities u ls base μ Qj).getD Qi 0 = μ (Qj, t) := by
      simp [aboveMultiplicities, hl, List.getD, h]
    simp only [e, if_true]
    split_ifs <;> omega
  · refine ⟨fun e => absurd e (by simp), fun _ => ⟨_, _, rfl, rfl, ?_⟩⟩
    have e : (belowMultiplicities u ls base μ (j + 1)).getD Qi 0 = μ (j, t) := by
      simp [belowMultiplicities, hl, List.getD, h]
    simp only [e, Bool.false_eq_true, if_false]
    split_ifs <;> omega

/-- Two parallels of one point stand at two places. -/
theorem junctionPlace_ne (hl : ls[j]? = some l) (hσ : (layerSegments l j)[t]? = some σ)
    {Q : ℕ × ℕ} (hQ : σ.tail = Q ∨ σ.head = Q) (ha : a < μ (j, t)) (ha' : a' < μ (j, t))
    (hne : a ≠ a') :
    junctionPlace u ls base μ (decide (Q.1 = j)) Q a ≠
      junctionPlace u ls base μ (decide (Q.1 = j)) Q a' := by
  obtain ⟨Qj, Qi⟩ := Q
  rcases ((isEnd_layerSegments hσ).1 _).1 hQ with ⟨e, h⟩ | ⟨e, h⟩ <;> simp only at e <;> subst e
  · simp only [junctionPlace, decide_true, if_true, aboveMultiplicities, hl, Option.elim_some,
      List.getD, List.getElem?_map, h, Option.map_some, Option.getD_some]
    intro e
    have := Sum.inr_injective e
    split_ifs at this <;> omega
  · simp only [junctionPlace, Nat.succ_ne_self, decide_false, Bool.false_eq_true, if_false,
      belowMultiplicities, hl, Option.elim_some, List.getD, List.getElem?_map, h, Option.map_some,
      Option.getD_some]
    intro e
    have := Sum.inl_injective e
    split_ifs at this <;> omega

variable (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) (hst : IsState u ls base μ P) (hl : ls[j]? = some l)
  (hσ : (layerSegments l j)[t]? = some σ) (ha : a < μ (j, t)) (ha' : a' < μ (j, t))
  (hne : a ≠ a')
  (hend : ∀ Q, (σ.tail = Q ∨ σ.head = Q) → ∃ e,
    SlidesPlaces (wordComplex k (sideBottoms (P Q.1)).sum (sideWord (P Q.1)))
      (junctionPlace u ls base μ (decide (Q.1 = j)) Q a)
      (junctionPlace u ls base μ (decide (Q.1 = j)) Q a') e)

include hp hst hl hσ ha ha' hne hend

/-- **The seam above the lower junction**: the places of the two parallels there are closed under
slides of that junction, and of the layer with the junction above it. -/
theorem exists_seam_below (hside : σ.tail.1 = j ∨ σ.head.1 = j) :
    ∃ S : Finset ℕ,
      (∀ Q c, (σ.tail = Q ∨ σ.head = Q) → Q.1 = j → c = a ∨ c = a' →
        ∃ i ∈ S, junctionPlace u ls base μ true Q c = .inr i) ∧
      ∀ i ∈ S,
        (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex k (sideBottoms (P j)).sum (sideWord (P j))) (.inr i) (.inr i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex k (sideTops (P j)).sum
          (layerWord μ l j ++ sideWord (P (j + 1)))) (.inl i) (.inl i') e := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨hwid, hmid⟩ : ((bottomSlots ls[j]).map fun s => μ (j, s)).sum = (sideTops (P j)).sum ∧
      wordAfter (sideTops (P j)).sum (layerWord μ ls[j] j) = (sideBottoms (P (j + 1))).sum := by
    refine ⟨by rw [(hst.layerSides hj).tops_eq], ?_⟩
    have h := wordAfter_cableLayer
      (fun t => ((layerSegments ls[j] j)[t]?).elim [] fun σ =>
        parallelStrands (μ (j, t)) σ.strand) ls[j]
    rw [map_length_layerParallels (map_bottomSlots _ j),
      map_length_layerParallels (map_topSlots _ j), ← (hst.layerSides hj).tops_eq,
      ← (hst.layerSides hj).bottoms_eq] at h
    exact h
  have he : ∀ s < segmentCount ls[j], (((layerSegments ls[j] j)[s]?).elim [] fun ρ =>
      parallelStrands (μ (j, s)) ρ.strand).length = μ (j, s) := fun s hs =>
    length_layerParallels (μ := μ) (segmentCount_eq ls[j] j ▸ hs)
  have slide : ∀ {c}, c < μ (j, t) → ∃ e, SlidesPlaces
      (wordComplex k (sideTops (P j)).sum (layerWord μ ls[j] j))
      (Sum.swap (junctionPlace u ls base μ (decide (σ.tail.1 = j)) σ.tail c))
      (Sum.swap (junctionPlace u ls base μ (decide (σ.head.1 = j)) σ.head c)) e := fun hc => by
    have h := slidesPlaces_segment (k := k) (ν := fun s => μ (j, s)) he hσ hc
    rw [endPlace_eq (μ := μ) (base := base) hp hl hσ (Or.inl rfl),
      endPlace_eq (μ := μ) (base := base) hp hl hσ (Or.inr rfl), hwid] at h
    exact ⟨_, h⟩
  obtain ⟨eT, hT⟩ := hend σ.tail (Or.inl rfl)
  obtain ⟨eH, hH⟩ := hend σ.head (Or.inr rfl)
  obtain ⟨f, hf⟩ := slide ha
  obtain ⟨f', hf'⟩ := slide ha'
  obtain ⟨hends, hTH⟩ := isEnd_layerSegments hσ
  -- one end at each level: the layer and the turnback above it
  have turn : ∀ {Q Q' : ℕ × ℕ} {i i' d d' g g' eQ eQ'},
      (σ.tail = Q ∨ σ.head = Q) → (∀ R, σ.tail = R ∨ σ.head = R → R = Q ∨ R = Q') → Q.1 = j →
      Q'.1 ≠ j → junctionPlace u ls base μ true Q a = .inr i →
      junctionPlace u ls base μ true Q a' = .inr i' →
      SlidesPlaces (wordComplex k (sideBottoms (P j)).sum (sideWord (P j)))
        (.inr i) (.inr i') eQ →
      SlidesPlaces (wordComplex k (sideBottoms (P (j + 1))).sum (sideWord (P (j + 1))))
        (.inl d) (.inl d') eQ' →
      SlidesPlaces (wordComplex k (sideTops (P j)).sum (layerWord μ ls[j] j))
        (.inl i) (.inr d) g →
      SlidesPlaces (wordComplex k (sideTops (P j)).sum (layerWord μ ls[j] j))
        (.inl i') (.inr d') g' →
      ∃ S : Finset ℕ,
      (∀ Q c, (σ.tail = Q ∨ σ.head = Q) → Q.1 = j → c = a ∨ c = a' →
        ∃ i ∈ S, junctionPlace u ls base μ true Q c = .inr i) ∧
      ∀ i ∈ S,
        (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex k (sideBottoms (P j)).sum (sideWord (P j))) (.inr i) (.inr i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex k (sideTops (P j)).sum
          (layerWord μ ls[j] j ++ sideWord (P (j + 1)))) (.inl i) (.inl i') e := by
    intro Q Q' i i' d d' g g' eQ eQ' hQ honly hj₁ hj₂ hi hi' hx hz hy hy'
    have hii : i' ≠ i := fun h => junctionPlace_ne (u := u) (base := base) hl hσ hQ ha' ha hne.symm
      (by rw [decide_eq_true hj₁, hi, hi', h])
    rw [← hmid] at hz
    have hu := (hy.stack_below hy' hz).word_append
    refine ⟨{i, i'}, fun R c hR hjR hc => ?_, fun x hx' => ?_⟩
    · obtain rfl : R = Q := (honly R hR).resolve_right fun e => hj₂ (e ▸ hjR)
      rcases hc with rfl | rfl
      exacts [⟨i, by simp, hi⟩, ⟨i', by simp, hi'⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      exacts [⟨⟨i', by simp, hii, _, hx⟩, i', by simp, hii, _, hu⟩,
        ⟨⟨i, by simp, hii.symm, _, hx.symm⟩, i, by simp, hii.symm, _, hu.symm⟩]
  rcases (hends σ.tail).1 (Or.inl rfl) with ⟨eT₁, -⟩ | ⟨eT₁, -⟩ <;>
    rcases (hends σ.head).1 (Or.inr rfl) with ⟨eH₁, -⟩ | ⟨eH₁, -⟩
  · -- both ends at the lower level
    rw [decide_eq_true eT₁] at hT hf hf'
    rw [decide_eq_true eH₁] at hH hf hf'
    rw [eT₁] at hT
    rw [eH₁] at hH
    obtain ⟨i, y, hi, ei, hy⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha).1 eT₁
    obtain ⟨i', y', hi', ei', hy'⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha').1 eT₁
    obtain ⟨d, z, hd, ed, hz⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha).1 eH₁
    obtain ⟨d', z', hd', ed', hz'⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha').1 eH₁
    have hP : σ.tail.2 ≠ σ.head.2 := fun e => hTH (Prod.ext (eT₁.trans eH₁.symm) e)
    have hii : i' ≠ i := fun h => junctionPlace_ne (u := u) (base := base) hl hσ (Or.inl rfl) ha' ha hne.symm
      (by rw [decide_eq_true eT₁, hi, hi', h])
    have hdd : d' ≠ d := fun h => junctionPlace_ne (u := u) (base := base) hl hσ (Or.inr rfl) ha' ha hne.symm
      (by rw [decide_eq_true eH₁, hd, hd', h])
    have hid : d ≠ i := by rw [ei, ed]; exact sum_take_add_ne hP.symm hz hy
    have hid' : d' ≠ i' := by rw [ei', ed']; exact sum_take_add_ne hP.symm hz' hy'
    rw [hi, hi'] at hT
    rw [hd, hd'] at hH
    rw [hi, hd, Sum.swap_inr, Sum.swap_inr] at hf
    rw [hi', hd', Sum.swap_inr, Sum.swap_inr] at hf'
    have h₁ := (hf.stack_lower (X := wordComplex k (wordAfter (sideTops (P j)).sum
      (layerWord μ ls[j] j)) (sideWord (P (j + 1))))).word_append
    have h₂ := (hf'.stack_lower (X := wordComplex k (wordAfter (sideTops (P j)).sum
      (layerWord μ ls[j] j)) (sideWord (P (j + 1))))).word_append
    refine ⟨{i, i', d, d'}, fun R c hR _ hc => ?_, fun x hx => ?_⟩
    · rcases hR with rfl | rfl <;> rcases hc with rfl | rfl
      exacts [⟨i, by simp, hi⟩, ⟨i', by simp, hi'⟩, ⟨d, by simp, hd⟩, ⟨d', by simp, hd'⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [⟨⟨i', by simp, hii, _, hT⟩, d, by simp, hid, _, h₁⟩,
        ⟨⟨i, by simp, hii.symm, _, hT.symm⟩, d', by simp, hid', _, h₂⟩,
        ⟨⟨d', by simp, hdd, _, hH⟩, i, by simp, hid.symm, _, h₁.symm⟩,
        ⟨⟨d, by simp, hdd.symm, _, hH.symm⟩, i', by simp, hid'.symm, _, h₂.symm⟩]
  · -- upwards
    rw [decide_eq_true eT₁] at hT hf hf'
    rw [decide_eq_false (show σ.head.1 ≠ j by omega)] at hH hf hf'
    rw [eT₁] at hT
    rw [eH₁] at hH
    obtain ⟨i, -, hi, -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha).1 eT₁
    obtain ⟨i', -, hi', -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha').1 eT₁
    obtain ⟨d, -, hd, -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha).2 eH₁
    obtain ⟨d', -, hd', -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha').2 eH₁
    rw [hi, hi'] at hT
    rw [hd, hd'] at hH
    rw [hi, hd] at hf
    rw [hi', hd'] at hf'
    exact turn (Q' := σ.head) (Or.inl rfl) (fun R hR => by rcases hR with rfl | rfl <;> simp)
      eT₁ (by omega) hi hi' hT hH hf hf'
  · -- downwards
    rw [decide_eq_false (show σ.tail.1 ≠ j by omega)] at hT hf hf'
    rw [decide_eq_true eH₁] at hH hf hf'
    rw [eT₁] at hT
    rw [eH₁] at hH
    obtain ⟨i, -, hi, -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha).1 eH₁
    obtain ⟨i', -, hi', -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha').1 eH₁
    obtain ⟨d, -, hd, -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha).2 eT₁
    obtain ⟨d', -, hd', -, -⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha').2 eT₁
    rw [hi, hi'] at hH
    rw [hd, hd'] at hT
    rw [hi, hd] at hf
    rw [hi', hd'] at hf'
    exact turn (Q' := σ.tail) (Or.inr rfl) (fun R hR => by rcases hR with rfl | rfl <;> simp)
      eH₁ (by omega) hi hi' hH hT hf.symm hf'.symm
  · omega

/-- **The seam below the upper junction**, for a segment with both ends there. -/
theorem exists_seam_above (hT₁ : σ.tail.1 = j + 1) (hH₁ : σ.head.1 = j + 1) :
    ∃ S : Finset ℕ,
      (∀ Q c, (σ.tail = Q ∨ σ.head = Q) → c = a ∨ c = a' →
        ∃ i ∈ S, junctionPlace u ls base μ false Q c = .inl i) ∧
      ∀ i ∈ S,
        (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex k (sideBottoms (P (j + 1))).sum (sideWord (P (j + 1))))
          (.inl i) (.inl i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex k (sideBottoms (P j)).sum
          (sideWord (P j) ++ layerWord μ l j)) (.inr i) (.inr i') e := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have hwid : ((bottomSlots ls[j]).map fun s => μ (j, s)).sum =
      wordAfter (sideBottoms (P j)).sum (sideWord (P j)) := by
    rw [(fits_sideWord (hst.fits j hj.le)).2, (hst.layerSides hj).tops_eq]
  have he : ∀ s < segmentCount ls[j], (((layerSegments ls[j] j)[s]?).elim [] fun ρ =>
      parallelStrands (μ (j, s)) ρ.strand).length = μ (j, s) := fun s hs =>
    length_layerParallels (μ := μ) (segmentCount_eq ls[j] j ▸ hs)
  have slide : ∀ {c d d'}, c < μ (j, t) →
      junctionPlace u ls base μ false σ.tail c = .inl d →
      junctionPlace u ls base μ false σ.head c = .inl d' → ∃ e, SlidesPlaces
      (wordComplex k (sideBottoms (P j)).sum (sideWord (P j) ++ layerWord μ ls[j] j))
      (.inr d) (.inr d') e := fun hc hd hd' => by
    have h := slidesPlaces_segment (k := k) (ν := fun s => μ (j, s)) he hσ hc
    rw [endPlace_eq (μ := μ) (base := base) hp hl hσ (Or.inl rfl),
      endPlace_eq (μ := μ) (base := base) hp hl hσ (Or.inr rfl),
      decide_eq_false (show σ.tail.1 ≠ j by omega), decide_eq_false (show σ.head.1 ≠ j by omega),
      hd, hd', hwid] at h
    exact ⟨_, (h.stack_upper (Y := wordComplex k _ (sideWord (P j)))).word_append⟩
  obtain ⟨eT, hT⟩ := hend σ.tail (Or.inl rfl)
  obtain ⟨eH, hH⟩ := hend σ.head (Or.inr rfl)
  rw [decide_eq_false (show σ.tail.1 ≠ j by omega), hT₁] at hT
  rw [decide_eq_false (show σ.head.1 ≠ j by omega), hH₁] at hH
  obtain ⟨i, y, hi, ei, hy⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha).2 hT₁
  obtain ⟨i', y', hi', ei', hy'⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inl rfl) ha').2 hT₁
  obtain ⟨d, z, hd, ed, hz⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha).2 hH₁
  obtain ⟨d', z', hd', ed', hz'⟩ := (exists_junctionPlace (u := u) (base := base) hl hσ (Or.inr rfl) ha').2 hH₁
  have hP : σ.tail.2 ≠ σ.head.2 := fun e =>
    (isEnd_layerSegments hσ).2 (Prod.ext (hT₁.trans hH₁.symm) e)
  have hii : i' ≠ i := fun h => junctionPlace_ne (u := u) (base := base) hl hσ (Or.inl rfl) ha' ha hne.symm
    (by rw [decide_eq_false (show σ.tail.1 ≠ j by omega), hi, hi', h])
  have hdd : d' ≠ d := fun h => junctionPlace_ne (u := u) (base := base) hl hσ (Or.inr rfl) ha' ha hne.symm
    (by rw [decide_eq_false (show σ.head.1 ≠ j by omega), hd, hd', h])
  have hid : d ≠ i := by rw [ei, ed]; exact sum_take_add_ne hP.symm hz hy
  have hid' : d' ≠ i' := by rw [ei', ed']; exact sum_take_add_ne hP.symm hz' hy'
  obtain ⟨f, h₁⟩ := slide ha hi hd
  obtain ⟨f', h₂⟩ := slide ha' hi' hd'
  rw [hi, hi'] at hT
  rw [hd, hd'] at hH
  refine ⟨{i, i', d, d'}, fun R c hR hc => ?_, fun x hx => ?_⟩
  · rcases hR with rfl | rfl <;> rcases hc with rfl | rfl
    exacts [⟨i, by simp, hi⟩, ⟨i', by simp, hi'⟩, ⟨d, by simp, hd⟩, ⟨d', by simp, hd'⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨⟨i', by simp, hii, _, hT⟩, d, by simp, hid, _, h₁⟩,
      ⟨⟨i, by simp, hii.symm, _, hT.symm⟩, d', by simp, hid', _, h₂⟩,
      ⟨⟨d', by simp, hdd, _, hH⟩, i, by simp, hid.symm, _, h₁.symm⟩,
      ⟨⟨d, by simp, hdd.symm, _, hH.symm⟩, i', by simp, hid'.symm, _, h₂.symm⟩]

end FoamCat

end
