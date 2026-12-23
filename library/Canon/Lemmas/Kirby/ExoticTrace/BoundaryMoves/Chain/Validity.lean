/-
Embedded states of integer polygons, checked fast in the kernel.
-/
import Canon.Lemmas.Knot.PolygonChain.BoolCheck
import Canon.Lemmas.Knot.PolygonChain.BoxTree
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# A fast check that a state is embedded

The edges of the state are put into a tree of boxes, with coordinates translated to natural
numbers, and only the pairs with overlapping boxes are compared: such edges follow one another and
leave each other in a coordinate, or have a plane between them that is parallel to an axis or to
both edges.

## Main definitions and results

* `Knot.PolygonChain.validB`, `Knot.PolygonChain.polyLink_embedded_of_validB`: a fast check that a
  state is embedded.
-/

open PolyLink

noncomputable section

namespace Knot.PolygonChain

/-- The integer is at least `-K`. -/
def inRangeB (K : ℕ) : ℤ → Bool
  | .ofNat _ => true
  | .negSucc n => Nat.blt n K

/-- All coordinates of the state are at least `-K`. -/
def translatesB (K : ℕ) (S : List (List Point)) : Bool :=
  List.rec true (fun l _ r => Bool.rec false r (List.rec true (fun p _ r' => Bool.rec false r'
    (andCase (inRangeB K p.1) (andCase (inRangeB K p.2.1) (inRangeB K p.2.2)))) l)) S

/-- The box of an edge. -/
def edgeBox (e : NatPoint × NatPoint) : Box :=
  ⟨Box.least e.1.1 e.2.1, Box.largest e.1.1 e.2.1, Box.least e.1.2.1 e.2.2.1,
    Box.largest e.1.2.1 e.2.2.1, Box.least e.1.2.2 e.2.2.2, Box.largest e.1.2.2 e.2.2.2⟩

/-- One coordinate passes from `a` to `s` and strictly on to `q`. -/
def goesOnB (a s q : ℕ) : Bool :=
  orCase (andCase (Nat.ble a s) (Nat.blt s q)) (andCase (Nat.ble s a) (Nat.blt q s))

/-- The edge `f` follows `e` and goes strictly on in some coordinate. -/
def followsB (e f : NatPoint × NatPoint) : Bool :=
  andCase (sameCoords e.2.1 e.2.2.1 e.2.2.2 f.1.1 f.1.2.1 f.1.2.2)
    (orCase (goesOnB e.1.1 e.2.1 f.2.1) (orCase (goesOnB e.1.2.1 e.2.2.1 f.2.2.1)
      (goesOnB e.1.2.2 e.2.2.2 f.2.2.2)))

/-- Twice the area of a triangle in the plane, its positive part. -/
def areaPlus (a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul a₁ b₂) (Nat.mul b₁ c₂)) (Nat.mul c₁ a₂)

/-- Two points of the plane are on the same side of a line, given by two points. -/
def sameSideB (a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : ℕ) : Bool :=
  orCase
    (andCase (Nat.blt (areaPlus a₁ a₂ b₁ b₂ p₁ p₂) (areaPlus a₂ a₁ b₂ b₁ p₂ p₁))
      (Nat.blt (areaPlus a₁ a₂ b₁ b₂ q₁ q₂) (areaPlus a₂ a₁ b₂ b₁ q₂ q₁)))
    (andCase (Nat.blt (areaPlus a₂ a₁ b₂ b₁ p₂ p₁) (areaPlus a₁ a₂ b₁ b₂ p₁ p₂))
      (Nat.blt (areaPlus a₂ a₁ b₂ b₁ q₂ q₁) (areaPlus a₁ a₂ b₁ b₂ q₁ q₂)))

/-- The lines through `A`, `B` and through `P`, `Q` are skew. -/
def skewB (a₁ a₂ a₃ b₁ b₂ b₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ) : Bool :=
  let u := crossPlus (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub q₃ p₃) (Nat.sub p₃ q₃)
    (Nat.sub b₃ a₃) (Nat.sub a₃ b₃) (Nat.sub q₂ p₂) (Nat.sub p₂ q₂)
  let u' := crossPlus (Nat.sub b₃ a₃) (Nat.sub a₃ b₃) (Nat.sub q₂ p₂) (Nat.sub p₂ q₂)
    (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub q₃ p₃) (Nat.sub p₃ q₃)
  let v := crossPlus (Nat.sub b₃ a₃) (Nat.sub a₃ b₃) (Nat.sub q₁ p₁) (Nat.sub p₁ q₁)
    (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub q₃ p₃) (Nat.sub p₃ q₃)
  let v' := crossPlus (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub q₃ p₃) (Nat.sub p₃ q₃)
    (Nat.sub b₃ a₃) (Nat.sub a₃ b₃) (Nat.sub q₁ p₁) (Nat.sub p₁ q₁)
  let w := crossPlus (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub q₂ p₂) (Nat.sub p₂ q₂)
    (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub q₁ p₁) (Nat.sub p₁ q₁)
  let w' := crossPlus (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub q₁ p₁) (Nat.sub p₁ q₁)
    (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub q₂ p₂) (Nat.sub p₂ q₂)
  !Nat.beq (Nat.add (formAt u v w a₁ a₂ a₃) (formAt u' v' w' p₁ p₂ p₃))
    (Nat.add (formAt u' v' w' a₁ a₂ a₃) (formAt u v w p₁ p₂ p₃))

/-- The edges start at different points, and meet in a common end at most: one follows the other,
or they are on one side of each other in a coordinate plane, or on skew lines. -/
def clearB (e f : NatPoint × NatPoint) : Bool :=
  andCase (!sameCoords e.1.1 e.1.2.1 e.1.2.2 f.1.1 f.1.2.1 f.1.2.2)
    (orCase (followsB e f) (orCase (followsB f e)
      (orCase (sameSideB e.1.1 e.1.2.2 e.2.1 e.2.2.2 f.1.1 f.1.2.2 f.2.1 f.2.2.2)
        (orCase (sameSideB f.1.1 f.1.2.2 f.2.1 f.2.2.2 e.1.1 e.1.2.2 e.2.1 e.2.2.2)
          (orCase (sameSideB e.1.1 e.1.2.1 e.2.1 e.2.2.1 f.1.1 f.1.2.1 f.2.1 f.2.2.1)
            (skewB e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2
              f.1.1 f.1.2.1 f.1.2.2 f.2.1 f.2.2.1 f.2.2.2))))))

/-- A check, on coordinates translated by `K`, that a state is embedded. -/
def validB (K : ℕ) (S : List (List Point)) : Bool :=
  decide (∀ l ∈ S, 3 ≤ l.length) && translatesB K S &&
    boxPairsB clearB edgeBox (natEdges (S.map (List.map (toNatPoint K))))

/-- A state that passes the check translates back. -/
theorem fromNatState_of_translatesB {K : ℕ} {S : List (List Point)}
    (h : translatesB K S = true) : fromNatState K (S.map (List.map (toNatPoint K))) = S := by
  have hx : ∀ x : ℤ, inRangeB K x = true → ((x + K).toNat : ℤ) - K = x := by
    intro x hx
    match x with
    | .ofNat n => simp only [Int.ofNat_eq_natCast]; omega
    | .negSucc n =>
      rw [inRangeB, Nat.blt_eq] at hx
      omega
  induction S with
  | nil => rfl
  | cons l S ih =>
    replace h := (rec_false_eq_and _ _).symm.trans (show Bool.rec false (translatesB K S) _ = true
      from h)
    rw [Bool.and_eq_true] at h
    simp only [fromNatState, List.map_cons, List.cons.injEq] at ih ⊢
    refine ⟨?_, ih h.2⟩
    obtain ⟨h, -⟩ := h
    induction l with
    | nil => rfl
    | cons p l ihl =>
      replace h := (rec_false_eq_and _ _).symm.trans (show Bool.rec false (List.rec true _ l)
        (andCase (inRangeB K p.1) (andCase (inRangeB K p.2.1) (inRangeB K p.2.2))) = true from h)
      rw [Bool.and_eq_true] at h
      obtain ⟨h₁, h₂⟩ := h
      simp only [Bool.and_eq_true, andCase_eq] at h₁
      simp only [List.map_cons, List.cons.injEq, fromNat, toNatPoint]
      exact ⟨Prod.ext (hx _ h₁.1) (Prod.ext (hx _ h₁.2.1) (hx _ h₁.2.2)), ihl h₂⟩

/-- A linear function separates the edge `f` from `e`, except perhaps at a common end. -/
def Clear (e f : Point × Point) : Prop := ∃ w, SeparatedBy w e.1 e.2 e.2 f.1 f.2

/-- A function that is constant on `e` and larger, or smaller, on `f`. -/
theorem clear_of_dot {w A B P Q : Point} (hB : dot w B = dot w A)
    (h : dot w A < dot w P ∧ dot w A < dot w Q ∨ dot w P < dot w A ∧ dot w Q < dot w A) :
    Clear (A, B) (P, Q) := by
  refine ⟨w, Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  simp only [hB]
  tauto

/-- Edges on skew lines. -/
theorem clear_of_skew {A B P Q : Point}
    (h : dot (vecProd (diff B A) (diff Q P)) A ≠ dot (vecProd (diff B A) (diff Q P)) P) :
    Clear (A, B) (P, Q) := by
  have hQ : dot (vecProd (diff B A) (diff Q P)) Q = dot (vecProd (diff B A) (diff Q P)) P := by
    simp only [dot, vecProd, diff]; ring
  refine clear_of_dot (w := vecProd (diff B A) (diff Q P)) ?_ ?_
  · simp only [dot, vecProd, diff]; ring
  · rw [hQ]
    omega

/-- Edges with boxes apart. -/
theorem clear_of_apart {K : ℕ} {e f : NatPoint × NatPoint} (h : (edgeBox e).Apart (edgeBox f)) :
    Clear (fromNat K e.1, fromNat K e.2) (fromNat K f.1, fromNat K f.2) := by
  simp only [edgeBox, Box.Apart, Box.least_eq_min, Box.largest_eq_max] at h
  rcases h with h | h | h | h | h | h
  on_goal 1 => refine ⟨(1, 0, 0), Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  on_goal 2 => refine ⟨(1, 0, 0), Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  on_goal 3 => refine ⟨(0, 1, 0), Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  on_goal 4 => refine ⟨(0, 1, 0), Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  on_goal 5 => refine ⟨(0, 0, 1), Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  on_goal 6 => refine ⟨(0, 0, 1), Or.inl ((beside_iff _ _ _ _ _).2 ?_)⟩
  all_goals simp only [dot, fromNat]; omega

/-- An edge that follows another one and goes strictly on in a coordinate. -/
theorem clear_of_followsB {K : ℕ} {e f : NatPoint × NatPoint} (h : followsB e f = true) :
    Clear (fromNat K e.1, fromNat K e.2) (fromNat K f.1, fromNat K f.2) := by
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := e
  obtain ⟨⟨p₁, p₂, p₃⟩, q₁, q₂, q₃⟩ := f
  simp only [followsB, goesOnB, sameCoords, andCase_eq, orCase_eq, Bool.or_eq_true,
    Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, h | h | h⟩ := h
  · refine ⟨(1, 0, 0), Or.inr (Or.inl ⟨Or.inr rfl, ?_⟩)⟩
    simp only [dot, fromNat]; omega
  · refine ⟨(0, 1, 0), Or.inr (Or.inl ⟨Or.inr rfl, ?_⟩)⟩
    simp only [dot, fromNat]; omega
  · refine ⟨(0, 0, 1), Or.inr (Or.inl ⟨Or.inr rfl, ?_⟩)⟩
    simp only [dot, fromNat]; omega

/-- The two sides of a line, by the signs of areas. -/
theorem sameSideB_iff {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : ℕ} :
    sameSideB a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ = true ↔
      (((b₁ : ℤ) - a₁) * (p₂ - a₂) - (b₂ - a₂) * (p₁ - a₁) < 0 ∧
        ((b₁ : ℤ) - a₁) * (q₂ - a₂) - (b₂ - a₂) * (q₁ - a₁) < 0) ∨
      (0 < ((b₁ : ℤ) - a₁) * (p₂ - a₂) - (b₂ - a₂) * (p₁ - a₁) ∧
        0 < ((b₁ : ℤ) - a₁) * (q₂ - a₂) - (b₂ - a₂) * (q₁ - a₁)) := by
  have key : ∀ c₁ c₂ : ℕ, ((b₁ : ℤ) - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁) =
      (areaPlus a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) - (areaPlus a₂ a₁ b₂ b₁ c₂ c₁ : ℕ) := fun c₁ c₂ => by
    simp only [areaPlus, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  simp only [sameSideB, andCase_eq, orCase_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, key]
  omega

/-- Edges that pass the test start at different points and meet in a common end at most. -/
theorem of_clearB {K : ℕ} {e f : NatPoint × NatPoint} (h : clearB e f = true) :
    e.1 ≠ f.1 ∧ (Clear (fromNat K e.1, fromNat K e.2) (fromNat K f.1, fromNat K f.2) ∨
      Clear (fromNat K f.1, fromNat K f.2) (fromNat K e.1, fromNat K e.2)) := by
  simp only [clearB, andCase_eq, orCase_eq, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨hne, h⟩ := h
  refine ⟨fun h' => ?_, ?_⟩
  · simp [h', sameCoords, andCase_eq] at hne
  rcases h with h | h | h
  · exact Or.inl (clear_of_followsB h)
  · exact Or.inr (clear_of_followsB h)
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := e
  obtain ⟨⟨p₁, p₂, p₃⟩, q₁, q₂, q₃⟩ := f
  rcases h with h | h | h | h
  · refine Or.inl (clear_of_dot (w := ((b₃ : ℤ) - a₃, 0, (a₁ : ℤ) - b₁)) ?_ ?_)
    · simp only [dot, fromNat]; ring
    · rw [sameSideB_iff] at h
      simp only [dot, fromNat]
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  · refine Or.inr (clear_of_dot (w := ((q₃ : ℤ) - p₃, 0, (p₁ : ℤ) - q₁)) ?_ ?_)
    · simp only [dot, fromNat]; ring
    · rw [sameSideB_iff] at h
      simp only [dot, fromNat]
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  · refine Or.inl (clear_of_dot (w := ((b₂ : ℤ) - a₂, (a₁ : ℤ) - b₁, 0)) ?_ ?_)
    · simp only [dot, fromNat]; ring
    · rw [sameSideB_iff] at h
      simp only [dot, fromNat]
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  · have hne : dot (vecProd (diff (fromNat K (b₁, b₂, b₃)) (fromNat K (a₁, a₂, a₃)))
        (diff (fromNat K (q₁, q₂, q₃)) (fromNat K (p₁, p₂, p₃)))) (fromNat K (a₁, a₂, a₃)) ≠
      dot (vecProd (diff (fromNat K (b₁, b₂, b₃)) (fromNat K (a₁, a₂, a₃)))
        (diff (fromNat K (q₁, q₂, q₃)) (fromNat K (p₁, p₂, p₃)))) (fromNat K (p₁, p₂, p₃)) := by
      intro e
      simp only [skewB, Bool.not_eq_true'] at h
      refine Nat.ne_of_beq_eq_false h ?_
      rw [← @Nat.cast_inj ℤ]
      have hd : ∀ a b : ℕ, ((b : ℤ) - K) - ((a : ℤ) - K) =
          ((Nat.sub b a : ℕ) : ℤ) - (Nat.sub a b : ℕ) := by
        intro a b
        rw [cast_sub_sub_cast_sub]
        ring
      simp only [formAt, crossPlus, Nat.add_eq, Nat.mul_eq]
      push_cast
      simp only [dot, vecProd, diff, fromNat, hd] at e
      simp only [Nat.sub_eq] at e ⊢
      linear_combination e
    exact Or.inl (clear_of_skew hne)

/-- A state is embedded if its edges start at different points and have linear functions between
them. -/
theorem embedded_of_pairwise_clear {n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    (hlen : S.length = n) (h3 : ∀ l ∈ S, 3 ≤ l.length)
    (h : (allEdges S).Pairwise fun e f => e.1 ≠ f.1 ∧ (Clear e f ∨ Clear f e)) :
    (polyLink n s S).Embedded := by
  have hnd : S.flatten.Nodup := by
    have e : (allEdges S).map Prod.fst = S.flatten := by
      rw [allEdges, List.map_flatMap, List.flatten_eq_flatMap]
      congr 1
      funext l
      exact List.map_fst_zip (by simp)
    rw [← e]
    exact List.pairwise_map.2 (h.imp fun h => h.1)
  have hget : ∀ i : Fin n, S.getD i [] = S[(i : ℕ)]'(hlen ▸ i.isLt) := fun i =>
    List.getD_eq_getElem _ _ _
  rw [List.nodup_flatten] at hnd
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij v hv hv' => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · rw [polyLink, List.length_map, hget i]
    exact h3 _ (List.getElem_mem _)
  · rw [polyLink, hget i]
    exact (hnd.1 _ (List.getElem_mem _)).map (point_injective hs)
  · simp only [polyLink, hget, List.mem_map] at hv hv'
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨p', hp', he⟩ := hv'
    rw [point_injective hs he] at hp'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hp hp'
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hp' hp
  · obtain ⟨f, hf, rfl⟩ := exists_of_mem_edges he
    obtain ⟨f', hf', rfl⟩ := exists_of_mem_edges he'
    let R : Point × Point → Point × Point → Prop := fun e f => e = f ∨ Clear e f ∨ Clear f e
    have : Std.Symm R := ⟨fun e f h => h.imp Eq.symm Or.symm⟩
    rcases List.Pairwise.forall_of_forall (R := R) (fun _ _ => Or.inl rfl)
      (h.imp fun h => Or.inr h.2) hf hf' with rfl | ⟨w, h⟩ | ⟨w, h⟩
    · exact absurd rfl hne
    · exact eq_endpoint_of_separatedBy hs h (segment_subset_triangle _ _ _ hx) hx'
    · exact (eq_endpoint_of_separatedBy hs h (segment_subset_triangle _ _ _ hx') hx).symm

/-- A state that passes the check is embedded. -/
theorem polyLink_embedded_of_validB {n K : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    (hlen : S.length = n) (h : validB K S = true) : (polyLink n s S).Embedded := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h3, hS⟩, hp⟩ := h
  refine embedded_of_pairwise_clear hs hlen h3 ?_
  rw [← fromNatState_of_translatesB hS, allEdges_fromNatState, List.pairwise_map]
  refine (pairwise_of_boxPairsB hp).imp fun {e f} h => ?_
  have hinj : Function.Injective (fromNat K) := fun P Q e => by
    simp only [fromNat, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  rcases h with h | h
  · refine ⟨fun he => ?_, Or.inl (clear_of_apart h)⟩
    have he : e.1 = f.1 := hinj he
    simp only [edgeBox, Box.Apart, Box.least_eq_min, Box.largest_eq_max, he] at h
    omega
  · exact ⟨hinj.ne (of_clearB (K := K) h).1, (of_clearB h).2⟩

end Knot.PolygonChain

end
