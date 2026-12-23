/-
The fold of a circle with given walls.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleEquivalence
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleWordUnique

/-!
# The fold of a circle

The word of a circle that meets given walls in the order of their numbers lists them backwards,
each with the sign opposite to that of its point; so the reversed circle is folded to the walls in
the order of their numbers with these very signs.

## Main results

* `FurtherTheory.DefectFold.fold_eq_word`: a reading folds a line to the word of any coloured
  order of its circle.
* `FurtherTheory.DefectFold.fold_reversedCircle`: the fold of a reversed circle.
* `FurtherTheory.DefectFold.joinSphere_line`: the link of a point of a line beside a pole.
-/

noncomputable section

universe u

namespace FurtherTheory.DefectFold

open Finset DefectTQFT DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3)

/-- The vertices of a circle in the order of their numbers. -/
def circleOrder : CyclicOrder (circleSphere wall region) where
  size := circleSize n
  vertex i := i % circleSize n
  three_le := three_le_circleSize _
  periodic i := Nat.add_mod_right i _
  injOn i hi j hj h := by
    simp only [Set.mem_Iio] at hi hj
    dsimp only at h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  isSome_label s := (isSome_circleLabel wall region s).trans <|
    exists_congr fun i => and_congr_right fun hi => by
      rw [Nat.mod_eq_of_lt hi]
  orient_edge i := by
    have h := orient_circleSphere_edge wall region (i := i % circleSize n)
      (Nat.mod_lt _ (by have := three_le_circleSize n; omega))
    rwa [Nat.mod_add_mod] at h

/-- The letter at a vertex: at every third one the wall with the opposite sign. -/
theorem wall_circleOrder {v : ℕ} (hv : v < circleSize n) :
    (circleOrder wall region).wall v =
      if h : v / 3 < n ∧ v % 3 = 0 then
        some ((wall ⟨v / 3, h.1⟩).1, -(wall ⟨v / 3, h.1⟩).2)
      else none := by
  have e : (circleOrder wall region).vertex v = v := Nat.mod_eq_of_lt hv
  simp only [CyclicOrder.wall, e]
  change ((circleLabel _ _ {v}).bind _) = _
  rw [circleLabel_singleton wall region hv, circleVertexLabel]
  by_cases h : v / 3 < n ∧ v % 3 = 0
  · rw [dif_pos h, dif_pos h]
    simp only [Option.bind_some, dite_true, Option.some.injEq]
    exact Prod.ext rfl (congrArg Neg.neg (isTop_circleSphere_wall _ _ hv h))
  · rw [dif_neg h, dif_neg h]
    simp

/-- The word of a circle lists its walls backwards, with the opposite signs. -/
theorem word_circleOrder :
    (circleOrder wall region).word =
      (List.ofFn fun a => ((wall a).1, -(wall a).2)).reverse := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h : ∀ v ∈ List.range (circleOrder wall region).size,
        (circleOrder wall region).wall v = none := fun v hv => by
      rw [wall_circleOrder wall region (List.mem_range.1 hv), dif_neg]
      simp
    simp [CyclicOrder.word, CyclicOrder.wallsBefore, List.filterMap_eq_nil_iff.2 h]
  have hsize : (circleOrder wall region).size = 3 * n := by
    simp [circleOrder, circleSize]; omega
  have hpre : ∀ k ≤ n, (circleOrder wall region).wallsBefore (3 * k) =
      (List.ofFn fun a => ((wall a).1, -(wall a).2)).take k := by
    intro k hk
    induction k with
    | zero => simp [CyclicOrder.wallsBefore]
    | succ k ih =>
      have h0 := wall_circleOrder wall region (v := 3 * k) (by simp [circleSize]; omega)
      have h1 := wall_circleOrder wall region (v := 3 * k + 1) (by simp [circleSize]; omega)
      have h2 := wall_circleOrder wall region (v := 3 * k + 2) (by simp [circleSize]; omega)
      rw [dif_pos ⟨by omega, by omega⟩] at h0
      rw [dif_neg fun h => by omega] at h1 h2
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega]
      simp only [CyclicOrder.wallsBefore_succ, h0, h1, h2, Option.toList_none, List.append_nil,
        Option.toList_some, ih (by omega)]
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
  rw [CyclicOrder.word, hsize, hpre n le_rfl, List.take_of_length_le (by simp)]

/-- The word of the reversed circle lists the walls in the order of their numbers with their
signs. -/
theorem word_reverse_circleOrder :
    (circleOrder wall region).reverse.word = List.ofFn wall := by
  rw [CyclicOrder.word_reverse, word_circleOrder, List.map_reverse, List.reverse_reverse,
    List.map_ofFn]
  exact congrArg List.ofFn (funext fun a => Prod.ext rfl (neg_neg _))

/-- A circle without walls lies in one region. -/
theorem label_circleSphere_zero (wall : Fin 0 → L 2 × ℤˣ) (region : ℕ → L 3) {s : Finset ℕ}
    {x : Σ i, L i} (hx : (circleSphere wall region).label s = some x) : x = ⟨3, region 0⟩ := by
  change circleLabel wall region s = some x at hx
  have hle : s ⊆ Finset.range 3 → ∀ j ≤ s.sup id, j / 3 = 0 := fun h j hj => by
    have : s.sup id ≤ 2 := Finset.sup_le fun b hb => by
      have := Finset.mem_range.1 (h hb)
      simp only [id]
      omega
    omega
  have key : ∀ j, j = 0 → (⟨3, region j⟩ : Σ i, L i) = ⟨3, region 0⟩ := fun j hj => by rw [hj]
  have hn : circleSize 0 = 3 := rfl
  rw [circleLabel, hn] at hx
  by_cases h1 : s = {0, 3 - 1}
  · rw [if_pos h1] at hx
    exact (Option.some.inj hx).symm.trans (key _ rfl)
  rw [if_neg h1] at hx
  by_cases h2 : s.card = 1 ∧ s ⊆ Finset.range 3
  · rw [if_pos h2, circleVertexLabel, dif_neg fun h => Nat.not_lt_zero _ h.1] at hx
    exact (Option.some.inj hx).symm.trans (key _ (hle h2.2 _ le_rfl))
  rw [if_neg h2] at hx
  by_cases h3 : s.card = 2 ∧ s ⊆ Finset.range 3 ∧ s = {s.sup id - 1, s.sup id}
  · rw [if_pos h3] at hx
    exact (Option.some.inj hx).symm.trans (key _ (hle h3.2.1 _ (Nat.sub_le _ _)))
  rw [if_neg h3] at hx
  cases hx

variable {D : DefectTQFT.DefectData.{u} 3} (A : AdjacencyReading D)

/-- A reading folds a line to the word of any coloured order of a circle around it, and to the
bulk of that circle if the word is empty. -/
theorem fold_eq_word (X : D.Label 1) {S : StratifiedComplex D.Label 2}
    (hS : Class.mk S = D.adjacency 1 X 1) (C : CyclicOrder S)
    (h : C.IsColoured A.source A.target) :
    (C.word ≠ [] → A.fold X = .inr ↑C.word) ∧
      ∀ u, C.word = [] → S.label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, u⟩ →
        A.fold X = .inl u := by
  obtain ⟨S', hS', a, l, hf, ⟨φ⟩⟩ := A.line_sphere X
  obtain ⟨a', ha', -, ⟨φ'⟩⟩ := C.exists_chart h
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS'.trans hS.symm)
  obtain ⟨K, -⟩ := φ.exists_spaceChart (isTame_middleSquare _ _ _ _)
  obtain ⟨K', -⟩ := φ'.exists_spaceChart (isTame_middleSquare _ _ _ _)
  obtain ⟨K'', -⟩ := K'.exists_comp_iso e (isTame_middleSquare _ _ _ _).isVolume
  obtain ⟨hr, ha⟩ := SpaceChart.word_isRotated K K''
  refine ⟨fun hw => ?_, fun u hw hu => ?_⟩
  · have hl : l ≠ [] := fun hl => hw (List.isRotated_nil_iff.1 (hl ▸ hr).symm)
    rw [hf, if_neg hl, Cycle.coe_eq_coe.2 hr]
  · have hl : l = [] := List.isRotated_nil_iff.1 (hw ▸ hr)
    rw [hf, if_pos hl, ha hl]
    rw [ha'] at hu
    exact congrArg _ (eq_of_heq (Sigma.mk.inj (Option.some.inj hu)).2)

/-- A line around which a decorated circle with the given walls runs backwards is folded to these
walls in the order of their numbers with their signs, or to the region of the circle if there
are none. -/
theorem fold_reversedCircle (wall : Fin n → D.Label 2 × ℤˣ) (region : ℕ → D.Label 3)
    (X : D.Label 1) (hX : Class.mk (circleSphere wall region).reverse = D.adjacency 1 X 1)
    (hsph : IsDefectSphere D.adjacency (i := 1) (circleSphere wall region).reverse) :
    A.fold X = if n = 0 then .inl (region 0) else .inr ↑(List.ofFn wall) := by
  have h : (circleOrder wall region).reverse.IsColoured A.source A.target :=
    (circleOrder wall region).reverse.label_cases hsph.1 A.adjacency_surface
  obtain ⟨hne, hnil⟩ := fold_eq_word A X hX _ h
  rw [word_reverse_circleOrder] at hne hnil
  split_ifs with hn
  · subst hn
    refine hnil _ (by simp) ?_
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1
      (mem_faces.1 ((circleOrder wall region).reverse.edge_mem
        ((circleOrder wall region).reverse.size - 1)))
    have hs := (circleOrder wall region).reverse.size_pos
    rw [Nat.sub_add_cancel hs] at hr
    rw [hr]
    exact congrArg some (label_circleSphere_zero wall region hr)
  · exact hne (by simpa using hn)

/-- In the link of a point of a line, the pole `2` joined to a point of a wall and to the edge
after it carries their labels, and the listing with the pole after the simplex of the transverse
sphere has the sign opposite to that of this simplex. -/
theorem joinSphere_line (x : L 1) (S : StratifiedComplex L 2) {v : ℕ} {y : L 2} {r : L 3}
    (hv : S.label {v} = some ⟨2, y⟩) (he : S.label {v, v + 1} = some ⟨3, r⟩) :
    ((joinSphere 1 ⟨1, x⟩ 1 S).label {2 * v + 1, 2} = some ⟨2, y⟩ ∧
        (joinSphere 1 ⟨1, x⟩ 1 S).orient {2 * v + 1, 2} * shuffleSign {2 * v + 1} {2} =
          -S.orient {v}) ∧
      (joinSphere 1 ⟨1, x⟩ 1 S).label {2 * v + 1, 2 * (v + 1) + 1, 2} = some ⟨3, r⟩ ∧
        (joinSphere 1 ⟨1, x⟩ 1 S).orient {2 * v + 1, 2 * (v + 1) + 1, 2} *
          shuffleSign {2 * v + 1, 2 * (v + 1) + 1} {2} = -S.orient {v, v + 1} := by
  have key : ∀ (b : Finset ℕ) (i : Σ i, L i), b.Nonempty → S.label b = some i →
      b.card + 2 = i.1 + 1 →
      let u := b.image (2 * · + 1) ∪ {2}
      (joinSphere 1 ⟨1, x⟩ 1 S).label u = some i ∧
        (joinSphere 1 ⟨1, x⟩ 1 S).orient u * shuffleSign (b.image (2 * · + 1)) {2} =
          -S.orient b := by
    intro b i hb hi hc u
    have hE : evenPart u = {1} := by
      ext p
      simp only [evenPart, u, mem_image, mem_filter, mem_union, mem_singleton]
      constructor
      · rintro ⟨q, ⟨⟨a, ha, rfl⟩ | rfl, hq⟩, rfl⟩
        · omega
        · rfl
      · exact fun hp => ⟨2, ⟨Or.inr rfl, rfl⟩, hp.symm⟩
    have hO : oddPart u = b := by
      ext p
      simp only [oddPart, u, mem_image, mem_filter, mem_union, mem_singleton]
      constructor
      · rintro ⟨q, ⟨⟨a, ha, rfl⟩ | rfl, hq⟩, rfl⟩
        · rwa [show (2 * a + 1) / 2 = a by omega]
        · omega
      · exact fun hp => ⟨2 * p + 1, ⟨Or.inl ⟨p, hp, rfl⟩, by omega⟩, by omega⟩
    have hl : joinLabel 1 ⟨1, x⟩ S u = some i := by
      rw [joinLabel, if_neg, hO, if_neg hb.ne_empty, hi]
      simp only [not_or, not_not, hE]
      exact ⟨by simp [u], by decide, by decide⟩
    refine ⟨hl, ?_⟩
    have hcard : u.card = b.card + 1 := by
      rw [card_union_of_disjoint (by simp), card_image_of_injective _ fun a c h => by
        simpa using h, card_singleton]
    change topOrient _ _ _ u * _ = _
    rw [topOrient, if_pos ⟨i, hl, by omega⟩]
    simp only [hE, hO, if_neg hb.ne_empty]
    rw [show (range ((1 : Fin 4).val + 1 - 1 + 1) \ {1}).sum id = 0 by decide, pow_zero, one_mul,
      one_mul, show ({1} : Finset ℕ).image (2 * ·) = {2} by rfl, mul_assoc, Int.units_mul_self,
      mul_one]
  refine ⟨?_, ?_⟩
  · simpa using key {v} _ (singleton_nonempty v) hv (by simp)
  · simpa [insert_union] using key {v, v + 1} _ (by simp) he (by simp)

end FurtherTheory.DefectFold

end
