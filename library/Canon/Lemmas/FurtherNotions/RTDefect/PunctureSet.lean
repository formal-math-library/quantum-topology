/-
The set of punctures of a decorated sphere.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.CircleFold
import Canon.Lemmas.FurtherTheory.RTDefect.LineCircle
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique

/-!
# The set of punctures

Around a point of a line on a decorated sphere there are the walls of the line in their order.  So a
tangent vector before the first of them makes the point into a puncture.  The other punctures are
the points chosen on the walls.

## Main results

* `FurtherNotions.RTDefect.exists_isPuncture_of_line`: every point of a line is a puncture.
* `FurtherNotions.RTDefect.exists_isPuncture_iff`: all punctures.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

section Rotation

variable {α : Type*} {β : Type*}

/-- A rotation of a list to a given first entry. -/
theorem exists_append_of_isRotated {l m : List β} {g : β} (h : l ~r g :: m) :
    ∃ a b, l = a ++ g :: b ∧ b ++ a = m := by
  obtain ⟨n, hn, h⟩ := List.isRotated_iff_mod.1 h
  rw [List.rotate_eq_drop_append_take hn] at h
  have hl := List.take_append_drop n l
  match hd : l.drop n with
  | [] =>
    rw [hd, List.nil_append] at h
    rw [hd, List.append_nil, h] at hl
    exact ⟨[], m, hl.symm, List.append_nil m⟩
  | b :: t =>
    rw [hd] at h hl
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    exact ⟨_, _, hl.symm, h'⟩

/-- If no two entries with letters follow each other in a cyclic list whose letters are a given word
up to rotation, the list can begin with an entry without a letter, after which the word is read. -/
theorem exists_isRotated_cons {f : α → Option β} {r : α → α → Prop} {l : List α} {m : List β}
    (h : l.filterMap f ~r m) (hl : l ≠ []) (hc : Cycle.Chain r l)
    (hr : ∀ a b, r a b → f a = none ∨ f b = none) :
    ∃ v t, l ~r v :: t ∧ f v = none ∧ t.filterMap f = m := by
  match m with
  | [] =>
    have h := List.filterMap_eq_nil_iff.1 (List.isRotated_nil_iff.1 h)
    match l with
    | v :: t =>
      exact ⟨v, t, .refl _, h v List.mem_cons_self,
        List.filterMap_eq_nil_iff.2 fun a ha => h a (List.mem_cons_of_mem v ha)⟩
  | g :: m =>
    obtain ⟨a, b, h₁, rfl⟩ := exists_append_of_isRotated h
    obtain ⟨l₁, l₂, rfl, rfl, h₂⟩ := List.filterMap_eq_append_iff.1 h₁
    obtain ⟨l₃, x, l₄, rfl, h₃, hx, rfl⟩ := List.filterMap_eq_cons_iff.1 h₂
    have hrot : l₁ ++ (l₃ ++ x :: l₄) ~r x :: (l₄ ++ (l₁ ++ l₃)) := by
      simpa using List.isRotated_append (l := l₁ ++ l₃) (l' := x :: l₄)
    rw [Cycle.coe_eq_coe.2 hrot, Cycle.chain_coe_cons] at hc
    have hm : (l₄ ++ (l₁ ++ l₃)).filterMap f = l₄.filterMap f ++ l₁.filterMap f := by
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_eq_nil_iff.2 h₃,
        List.append_nil]
    rcases List.eq_nil_or_concat' (l₄ ++ (l₁ ++ l₃)) with e | ⟨t, v, e⟩ <;> rw [e] at hrot hc hm
    · simpa [hx] using hr _ _ (List.isChain_pair.1 hc)
    · have hv : f v = none := by
        have := hr v x (List.isChain_append_cons_cons.1
          (show (x :: t ++ v :: [x]).IsChain r by simpa using hc)).2.1
        simpa [hx] using this
      refine ⟨v, x :: t, hrot.trans ?_, hv, ?_⟩
      · simpa using List.isRotated_append (l := x :: t) (l' := [v])
      · rw [List.filterMap_append, List.filterMap_cons_none hv, List.filterMap_nil,
          List.append_nil] at hm
        rw [List.filterMap_cons_some hx, hm]

end Rotation

section Circle

variable {L : Fin 4 → Type u} {U : StratifiedComplex L 2}

/-- The wall at a vertex of a circle with the sign of the point. -/
def wallLetter (U : StratifiedComplex L 2) (a : ℕ) : Option (L 2 × ℤˣ) :=
  (U.label {a}).bind fun x => if h : x.1 = 2 then some (h ▸ x.2, U.orient {a}) else none

theorem wallLetter_eq_some {a : ℕ} {w : L 2 × ℤˣ} :
    wallLetter U a = some w ↔ U.label {a} = some ⟨2, w.1⟩ ∧ U.orient {a} = w.2 := by
  constructor
  · intro h
    obtain ⟨⟨i, x⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl | hi := eq_or_ne i 2
    · obtain rfl := Option.some.inj ((dif_pos rfl).symm.trans h)
      exact ⟨hx, rfl⟩
    · exact absurd ((dif_neg hi).symm.trans h) (Option.some_ne_none _).symm
  · rintro ⟨h, h'⟩
    rw [wallLetter, h, h']
    rfl

/-- The vertices of a circle in their order, with the word of its walls. -/
theorem exists_list_word (C : CyclicOrder U) {r : ℕ → ℕ → Prop}
    (hr : ∀ i, r (C.vertex i) (C.vertex (i + 1))) :
    ∃ l : List ℕ, l ≠ [] ∧ l.Nodup ∧ (∀ u, u ∈ l ↔ u ∈ U.vertices) ∧ Cycle.Chain r l ∧
      l.filterMap (wallLetter U) = (C.word.map fun p => (p.1, -p.2)).reverse := by
  obtain ⟨N, hN⟩ : ∃ N, C.size = N + 1 := ⟨C.size - 1, by have := C.size_pos; omega⟩
  refine ⟨(List.range C.size).map C.vertex, by simp [hN], List.nodup_range.map_on fun x hx y hy h =>
    C.injOn (List.mem_range.1 hx) (List.mem_range.1 hy) h, fun u => ?_, ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact C.vertex_mem _
    · intro hu
      obtain ⟨i, hi, h | h⟩ := (C.isSome_label {u}).1 hu
      · exact ⟨i, List.mem_range.2 hi, (Finset.singleton_injective h).symm⟩
      · exact absurd (congrArg Finset.card h)
          (by rw [Finset.card_singleton, Finset.card_pair (C.vertex_ne_succ i)]; norm_num)
  · rw [← Cycle.map_coe, Cycle.chain_map, hN, Cycle.chain_range_succ]
    refine ⟨?_, fun j _ => hr _⟩
    rw [← C.periodic 0, zero_add, hN]
    exact hr N
  · rw [CyclicOrder.word, List.map_reverse, List.reverse_reverse, CyclicOrder.wallsBefore,
      List.filterMap_map, List.map_filterMap]
    refine congrArg (List.filterMap · _) (funext fun i => ?_)
    rw [CyclicOrder.wall, Function.comp_apply, wallLetter]
    rcases U.label {C.vertex i} with _ | ⟨j, y⟩
    · rfl
    · change dite _ _ _ = Option.map _ (dite _ _ _)
      split_ifs <;> simp

end Circle

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1} {p : ℕ} {x : LineLabel P E}

/-- The circle around a point of a line is the one that its label prescribes. -/
theorem class_link_of_line (h : IsModelledAt (higherData P E).adjacency S p)
    (hp : S.label {p} = some ⟨1, x⟩) :
    Class.mk (if S.orient {p} = 1 then (S.link p).reverse else S.link p) =
      (higherData P E).adjacency 1 x 1 := by
  obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, hK, ho, hε, -, ⟨e⟩⟩⟩ := h
  · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ))
      (Option.some.inj (hz.symm.trans hp))) (by rw [hl]; norm_num)
  obtain ⟨rfl, hy⟩ : j = 1 ∧ HEq y x := by
    obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hp))
    exact ⟨Fin.castSucc_injective _ h, h'⟩
  obtain rfl := eq_of_heq hy
  obtain rfl := hε (by norm_num)
  obtain rfl : o = S.orient {p} := (mul_one o).symm.trans (ho rfl)
  refine (class_mk_eq_mk_iff.2 ?_).trans hK
  have hj := joinSphere_self (⟨1, y⟩ : Σ i, rtLabels P E PEmpty.{v + 2} i) (S.orient {p}) K
  obtain ⟨a, -⟩ := exists_iso_map (if S.orient {p} = 1 then K.reverse else K) (f := (2 * · + 1))
    fun a _ b _ h => by simpa using h
  have e' := Iso.trans (hj ▸ e) a.symm
  split_ifs at e' ⊢
  · exact ⟨reverse_reverse_eq K ▸ e'.reverse⟩
  · exact ⟨e'⟩

/-- The walls of a line are the word of every circle of its class. -/
theorem word_isRotated_of_line (A : AdjacencyReading (higherData P E))
    {U : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 2} (Q : CyclicOrder U)
    (hQ : Q.IsColoured A.source A.target) (hU : Class.mk U = (higherData P E).adjacency 1 x 1) :
    Q.word ~r List.ofFn fun i => ((x.wall i).1, x.sign i) := by
  have h := DefectFold.fold_reversedCircle A (fun i => ((x.wall i).1, x.sign i))
    (fun j => x.region (Fin.ofNat _ (j + 1))) x rfl (isDefectSphere_lineCircle _ _ _ x).reverse
  obtain ⟨h₁, h₂⟩ := DefectFold.fold_eq_word A x hU Q hQ
  by_cases hw : Q.word = []
  · obtain ⟨c, hc⟩ : ∃ c, U.label {Q.vertex (Q.size - 1), Q.vertex (Q.size - 1 + 1)} =
        some ⟨3, c⟩ := by
      rcases hQ (Q.size - 1) with ⟨u, -, h, -⟩ | ⟨y, -, h, -⟩ <;> exact ⟨_, h⟩
    rw [Nat.sub_add_cancel Q.size_pos] at hc
    have h₃ := (h₂ c hw hc).symm.trans h
    split_ifs at h₃ with hx
    have e : Q.word = List.ofFn fun i => ((x.wall i).1, x.sign i) :=
      hw.trans (List.ofFn_eq_nil_iff.2 hx).symm
    exact e ▸ .refl _
  · have h₃ := (h₁ hw).symm.trans h
    split_ifs at h₃
    exact Cycle.coe_eq_coe.1 (Sum.inr.inj h₃)

/-- The neighbours of a point of a line in their order, with the walls of the line. -/
theorem exists_star_of_line (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hp : S.label {p} = some ⟨1, x⟩) :
    ∃ (f : ℕ → Option (WallLabel P × ℤˣ)) (star : List ℕ), star ≠ [] ∧ star.Nodup ∧
      (∀ u, u ∈ star ↔ u ≠ p ∧ {p, u} ∈ S.faces) ∧
      Cycle.Chain (fun u w => u ≠ w ∧ {p, u, w} ∈ S.faces ∧
        S.orient {p, u, w} * shuffleSign {p} {u} * shuffleSign {p, u} {w} = S.orient {p}) star ∧
      star.filterMap f ~r List.ofFn (fun i => ((x.wall i).1, x.sign i)) ∧
      ∀ u w, f u = some w ↔ (p ≠ u ∧ S.label {p, u} = some ⟨2, w.1⟩) ∧
        (IsInward S p u ↔ w.2 = S.orient {p}) := by
  have hV : p ∈ S.vertices := mem_faces.2 (by rw [hp]; rfl)
  have hL := isDefectSphere_link hS hV
  obtain ⟨A⟩ := exists_adjacencyReading (higherData P E)
  obtain ⟨Q⟩ := exists_cyclicOrder hL A.adjacency_surface
  have hQ : Q.IsColoured A.source A.target := Q.label_cases hL.1 A.adjacency_surface
  have hc := class_link_of_line (hS.1 p hV) hp
  have hl (u : ℕ) : u ∈ (S.link p).vertices ↔ u ≠ p ∧ {p, u} ∈ S.faces :=
    mem_faces_link.trans (by simp [eq_comm])
  have hw (u : ℕ) (c : WallLabel P) : (S.link p).label {u} = some ⟨2, c⟩ ↔
      p ≠ u ∧ S.label {p, u} = some ⟨2, c⟩ := by
    rcases eq_or_ne p u with rfl | h
    · simp [link]
    · have e : (S.link p).label {u} = S.label {p, u} := by simp [link, h]
      exact ⟨fun h' => ⟨h, e.symm.trans h'⟩, fun h' => e.trans h'.2⟩
  let r (ε : ℤˣ) (u w : ℕ) : Prop := u ≠ w ∧ {p, u, w} ∈ S.faces ∧
    S.orient {p, u, w} * shuffleSign {p} {u} * shuffleSign {p, u} {w} = ε
  rcases Int.units_eq_one_or (S.orient {p}) with ho | ho <;> rw [ho] at hc ⊢
  · obtain ⟨l, h₀, h₁, h₂, h₃, h₄⟩ := exists_list_word Q (r := r 1) fun i =>
      ⟨Q.vertex_ne_succ i, Q.triangle i⟩
    refine ⟨wallLetter (S.link p), l, h₀, h₁, fun u => (h₂ u).trans (hl u), h₃, ?_, ?_⟩
    · exact h₄.trans Q.word_reverse.symm ▸
        word_isRotated_of_line A Q.reverse (Q.isColoured_reverse hQ) hc
    · exact fun u w => (wallLetter_eq_some (U := S.link p)).trans
        ((and_congr_right fun h => by
          rw [isInward_iff h]
          exact (by decide : ∀ a b : ℤˣ, a = b ↔ (a = 1 ↔ b = 1)) _ _).trans
            (and_congr_left fun _ => hw u w.1))
  · obtain ⟨l, h₀, h₁, h₂, h₃, h₄⟩ := exists_list_word Q.reverse (r := r (-1)) fun i =>
      ⟨Q.reverse.vertex_ne_succ i, Q.triangle_reverse i⟩
    refine ⟨wallLetter (S.link p).reverse, l, h₀, h₁, fun u => (h₂ u).trans (hl u), h₃, ?_, ?_⟩
    · have h₅ : (Q.reverse.word.map fun p => (p.1, -p.2)).reverse = Q.word := by
        rw [Q.word_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
        exact List.map_id'' (fun a => by simp) _
      exact h₄.trans h₅ ▸ word_isRotated_of_line A Q hQ hc
    · exact fun u w => (wallLetter_eq_some (U := (S.link p).reverse)).trans
        ((and_congr_right fun h => by
          rw [isInward_iff h, orient_reverse (P := S.link p) ⟨_, h, rfl⟩]
          exact (by decide : ∀ a b : ℤˣ, -a = b ↔ (a = 1 ↔ b = -1)) _ _).trans
            (and_congr_left fun _ => hw u w.1))

/-- The entries with letters and their letters. -/
theorem forall₂_filterMap {α β : Type*} {f : α → Option β} {r : α → β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b, f a = some b → r a b) →
      List.Forall₂ r (l.filter fun a => (f a).isSome) (l.filterMap f)
  | [], _ => .nil
  | a :: l, h => by
    have ih := forall₂_filterMap fun b hb => h b (List.mem_cons_of_mem a hb)
    match ha : f a with
    | none => rwa [List.filter_cons_of_neg (by simp [ha]), List.filterMap_cons_none ha]
    | some b =>
      rw [List.filter_cons_of_pos (by simp [ha]), List.filterMap_cons_some ha]
      exact .cons (h a List.mem_cons_self b ha) ih

/-- An edge runs in a wall or in a region. -/
theorem exists_region_of_edge {u : ℕ} (hne : p ≠ u) (hu : {p, u} ∈ S.faces) :
    IsWallEdge S p u ∨ ∃ c, S.label {p, u} = some ⟨3, c⟩ := by
  obtain ⟨⟨i, c⟩, hc⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hu)
  have hi := S.card_le hc
  rw [Finset.card_pair hne] at hi
  obtain rfl | rfl : i = 2 ∨ i = 3 := by
    revert hi
    fin_cases i <;> simp
  exacts [.inl ⟨hne, c, hc⟩, .inr ⟨c, hc⟩]

/-- Every point of a line on a decorated sphere is a puncture, if there is room for a tangent vector
between any two walls at the point. -/
theorem exists_isPuncture_of_line (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hp : S.label {p} = some ⟨1, x⟩) {R : Finset ι} (hx : loopRegions x.region ⊆ R)
    (τ : Set (ℕ × ℤˣ)) (h : ∀ u w, u ≠ w → IsWallEdge S p u → IsWallEdge S p w →
      {p, u, w} ∉ S.faces) :
    ∃ v ends, IsPuncture S τ p (.inl ⟨x, hx⟩) v (S.orient {p}) ends := by
  obtain ⟨f, l, h₀, h₁, h₂, h₃, h₄, h₅⟩ := exists_star_of_line hS hp
  have hf (u : ℕ) : f u = none ∨ IsWallEdge S p u := by
    cases hu : f u with
    | none => exact .inl rfl
    | some w => exact .inr ⟨((h₅ u w).1 hu).1.1, w.1, ((h₅ u w).1 hu).1.2⟩
  have hg {u : ℕ} (hu : IsWallEdge S p u) : (f u).isSome := by
    obtain ⟨hne, c, hc⟩ := hu
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, IsInward S p u ↔ s = S.orient {p} := by
      by_cases hi : IsInward S p u
      · exact ⟨_, iff_of_true hi rfl⟩
      · exact ⟨-S.orient {p}, iff_of_false hi ((by decide : ∀ ε : ℤˣ, -ε ≠ ε) _)⟩
    rw [(h₅ u (c, s)).2 ⟨⟨hne, hc⟩, hs⟩]
    rfl
  obtain ⟨v, t, hr, hv, ht⟩ := exists_isRotated_cons h₄ h₀ h₃ fun a b hab =>
    (hf a).imp_right fun ha => (hf b).resolve_right fun hb => h a b hab.1 ha hb hab.2.1
  have hm (u : ℕ) : u ∈ v :: t ↔ u ≠ p ∧ {p, u} ∈ S.faces := hr.mem_iff.symm.trans (h₂ u)
  refine ⟨v, t.filter fun u => (f u).isSome, ⟨hp, rfl⟩, ?_, ⟨fun u hu => ?_, v :: t,
    List.filter_sublist.cons_cons v, hr.nodup_iff.1 h₁, hm, ?_⟩, ?_⟩
  · obtain ⟨hne, hv'⟩ := (hm v).1 List.mem_cons_self
    exact (exists_region_of_edge hne.symm hv').resolve_left fun h => by simpa [hv] using hg h
  · refine (List.mem_cons.1 ((hm u).2 ⟨hu.1.symm, ?_⟩)).elim (fun h => h ▸ List.mem_cons_self)
      fun h => List.mem_cons_of_mem v (List.mem_filter.2 ⟨h, hg hu⟩)
    obtain ⟨-, c, hc⟩ := hu
    exact mem_faces.2 (by rw [hc]; rfl)
  · rw [← Cycle.coe_eq_coe.2 hr]
    exact h₃.imp fun _ _ h => h.2
  · exact (congrArg (List.Forall₂ _ _) ht).mp
      (forall₂_filterMap fun u _ w hw => ⟨((h₅ u w).1 hw).1.2, ((h₅ u w).1 hw).2⟩)

/-- The regions of a line lie at each of its points. -/
theorem exists_label_of_mem_loopRegions (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hp : S.label {p} = some ⟨1, x⟩) {r : ι} (hr : r ∈ loopRegions x.region) :
    ∃ s, S.label s = some ⟨3, r⟩ := by
  have hc := class_link_of_line (hS.1 p (mem_faces.2 (by rw [hp]; rfl))) hp
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < max x.size 1 ∧ x.region (Fin.ofNat _ (j + 1)) = r := by
    obtain ⟨a, rfl⟩ : ∃ a, x.region a = r := by
      classical
      simpa using hr
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
    · rcases Nat.eq_zero_or_pos x.size with h | h
      · refine ⟨0, by simp, congrArg _ (Fin.ext ?_)⟩
        simp [h]
      · refine ⟨x.size - 1, by omega, (congrArg _ (Fin.ext ?_)).trans x.region_last⟩
        simp [Nat.sub_add_cancel h]
    · refine ⟨a, by omega, congrArg _ (Fin.ext ?_)⟩
      simp
  have h : ∃ s, (circleSphere (L := rtLabels P E PEmpty.{v + 2})
      (fun a => ((x.wall a).1, x.sign a)) fun j => x.region (Fin.ofNat _ (j + 1))).reverse.label s =
        some ⟨3, x.region (Fin.ofNat _ (j + 1))⟩ := by
    refine ⟨{3 * j + 1}, (circleLabel_singleton _ _ (by rw [circleSize]; omega)).trans
      (congrArg some ((circleVertexLabel_region _ _ (by omega)).trans (congrArg (fun i =>
        (⟨3, x.region (Fin.ofNat _ (i + 1))⟩ : Σ i, rtLabels P E PEmpty.{v + 2} i)) ?_)))⟩
    omega
  obtain ⟨s, hs⟩ := (class_mk_eq_mk_iff.1 hc.symm).exists_label h
  have hs' : (S.link p).label s = some ⟨3, x.region (Fin.ofNat _ (j + 1))⟩ := by
    split_ifs at hs <;> exact hs
  exact ⟨_, (label_link_of_mem (mem_faces.2 (by rw [hs']; rfl))).symm.trans hs'⟩

/-- At a point of a wall there is an edge in a region. -/
theorem exists_region_of_wall_point (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {w : WallLabel P} (hp : S.label {p} = some ⟨2, w⟩) : ∃ v c, S.label {p, v} = some ⟨3, c⟩ := by
  have hV : p ∈ S.vertices := mem_faces.2 (by rw [hp]; rfl)
  have hL := isDefectSphere_link hS hV
  obtain ⟨A⟩ := exists_adjacencyReading (higherData P E)
  obtain ⟨Q⟩ := exists_cyclicOrder hL A.adjacency_surface
  obtain ⟨a, b, -, hw, -⟩ := exists_wallEdges hS.1 hp
  by_contra! h
  have key (i : ℕ) : Q.vertex i = a ∨ Q.vertex i = b := by
    obtain ⟨hi, -, hf⟩ := mem_faces_link.1 (Q.vertex_mem i)
    exact (hw _).1 ((exists_region_of_edge (by simpa using hi) hf).resolve_right
      fun ⟨c, hc⟩ => h _ c hc)
  have hne {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) : Q.vertex i ≠ Q.vertex j :=
    fun e => hij (Q.injOn (hi.trans_le Q.three_le) (hj.trans_le Q.three_le) e)
  have h₀₁ := hne (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  have h₀₂ := hne (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have h₁₂ := hne (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  rcases key 0 with e₀ | e₀ <;> rcases key 1 with e₁ | e₁ <;> rcases key 2 with e₂ | e₂ <;>
    simp_all

/-- The punctures of the surface `R(S, τ)` are the points of lines, with their orientations, and the
points that `τ` has on the walls, with theirs. -/
theorem exists_isPuncture_iff (hS : @IsDefectSphere _ _ (higherData P E).adjacency 0 S)
    {R : Finset ι} (hR : ∀ r s, S.label s = some ⟨3, r⟩ → r ∈ R) (τ : Set (ℕ × ℤˣ))
    (h : ∀ u w, u ≠ w → IsWallEdge S p u → IsWallEdge S p w → {p, u, w} ∉ S.faces) (ε : ℤˣ) :
    (∃ (X : StrandLabel P E R) (v : ℕ) (ends : List ℕ), IsPuncture S τ p X v ε ends) ↔
      (∃ x, S.label {p} = some ⟨1, x⟩) ∧ S.orient {p} = ε ∨
        (∃ w, S.label {p} = some ⟨2, w⟩) ∧ (p, ε) ∈ τ := by
  constructor
  · rintro ⟨x | w, v, ends, h⟩
    · exact .inl ⟨⟨x.1, h.label_point.1⟩, h.label_point.2⟩
    · exact .inr ⟨⟨w.1.1, h.label_point.1⟩, h.label_point.2⟩
  · rintro (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨w, hw⟩, hτ⟩)
    · exact ⟨_, exists_isPuncture_of_line hS hx (fun r hr =>
        (exists_label_of_mem_loopRegions hS hx hr).elim (hR r)) τ h⟩
    · obtain ⟨v, c, hv⟩ := exists_region_of_wall_point hS hw
      have hr {r : ι} (h : r = w.source ∨ r = w.target) : r ∈ R :=
        (exists_regions_of_wall P E hS.1 ⟨_, hw⟩ h).elim (hR r)
      exact ⟨_, v, (existsUnique_isPuncture (w := ⟨w, hr (.inl rfl), hr (.inr rfl)⟩)
        hS hw hτ hv).exists.choose_spec⟩

end FurtherNotions.RTDefect

end
