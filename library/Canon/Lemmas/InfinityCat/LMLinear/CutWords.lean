/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.AlgebraicTopology.Quasicategory.Operad.StepTens

/-!
# Words of maps to the diagram of a left module

The functor `lcutGammaFunctor` from `Δᵒᵖ × [1]` to the category of operators of left modules sends
`([n], 0)` to `n` algebras and a module and `([n], 1)` to `n` algebras (Lurie, *Higher algebra*,
Remark 4.2.2.8).  Its maps have intervals as fibres.  The elements that a map `f` uses, in the order
of its fibres, form its word; after an inert map the fibres of a map of the diagram are consecutive
intervals of the word of the inert one.

## Main definitions and results

* `InfinityCat.CutArrows.word`, `InfinityCat.CutArrows.ends`
* `InfinityCat.CutArrows.fibre_comp`: the fibres of an inert map followed by a map of the diagram.
* `InfinityCat.CutArrows.exists_hom`: maps of the diagram with given intervals.
* `InfinityCat.CutArrows.exists_inert`: inert maps with a given word.
-/

open CategoryTheory Opposite SimplexCategory

namespace InfinityCat.CutArrows

/-! ### Intervals of a list -/

section Intervals

variable {α β : Type*}

/-- Consecutive intervals of a list follow one another. -/
theorem extract_append (V : List α) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    V.extract a b ++ V.extract b c = V.extract a c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h'
  rw [List.extract, List.extract, List.extract, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    Nat.add_assoc, Nat.add_sub_cancel_left, List.take_add, List.drop_drop]

/-- The length of an interval of a list. -/
theorem length_extract {V : List α} {a b : ℕ} (h : b ≤ V.length) :
    (V.extract a b).length = b - a := by
  rw [List.extract, List.length_take, List.length_drop]
  omega

/-- An interval of an interval of a list. -/
theorem extract_extract (V : List α) {a b c d : ℕ} (h : a + d ≤ b) :
    (V.extract a b).extract c d = V.extract (a + c) (a + d) := by
  rw [List.extract, List.extract, List.extract, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

/-- Lists that are consecutive intervals of a list make up an interval. -/
theorem flatMap_extract (V : List α) {e : ℕ → ℕ} (he : Monotone e) (r : ℕ)
    {F : Fin r → List α} (hF : ∀ i : Fin r, F i = V.extract (e i) (e (i + 1))) :
    (List.finRange r).flatMap F = V.extract (e 0) (e r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
      ih fun i => hF i.castSucc, hF]
    exact extract_append V (he (Nat.zero_le r)) (he (Nat.le_succ r))

/-- The lists of a row are consecutive intervals of their concatenation. -/
theorem exists_extract (r : ℕ) (F : Fin r → List α) : ∃ e : ℕ → ℕ, Monotone e ∧ e 0 = 0 ∧
    e r = ((List.finRange r).flatMap F).length ∧
    ∀ i : Fin r, F i = ((List.finRange r).flatMap F).extract (e i) (e (i + 1)) := by
  induction r with
  | zero => exact ⟨fun _ => 0, monotone_const, rfl, by simp, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨e, he, h₀, hr, h⟩ := ih fun i => F i.castSucc
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    set W := (List.finRange r).flatMap fun i => F i.castSucc
    refine ⟨fun i => if i ≤ r then e i else (W ++ F (Fin.last r)).length, fun i j hij => ?_,
      by simpa using h₀, by simp, fun i => ?_⟩
    · have h₁ := he hij
      have h₂ : i ≤ r → e i ≤ W.length := fun hi => hr ▸ he hi
      simp only [List.length_append]
      split_ifs <;> omega
    · induction i using Fin.lastCases with
      | last =>
        simp only [Fin.val_last, le_refl, ↓reduceIte, hr, Nat.not_succ_le_self]
        rw [List.extract, List.drop_left, List.length_append, Nat.add_sub_cancel_left,
          List.take_length]
      | cast i =>
        have h₁ : e (i + 1) ≤ W.length := hr ▸ he i.isLt
        rw [h i]
        simp only [Fin.val_castSucc]
        rw [if_pos i.isLt.le, if_pos (Nat.succ_le_of_lt i.isLt), List.extract, List.extract,
          List.drop_append_of_le_length ((he (Nat.le_succ i)).trans h₁),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- The concatenation of lists with one element. -/
theorem flatMap_eq_map {G : α → List β} {v : α → β} (h : ∀ k, G k = [v k]) (L : List α) :
    L.flatMap G = L.map v := by
  rw [funext h, List.map_eq_flatMap]

/-- A list of numbers that runs from `a` to `b`. -/
theorem eq_extract_finRange {n a b : ℕ} {L : List (Fin n)} (hb : b ≤ n)
    (h : L.map Fin.val = List.range' a (b - a)) : L = (List.finRange n).extract a b := by
  refine List.map_injective_iff.2 Fin.val_injective (h.trans ?_)
  rw [List.extract, List.map_take, List.map_drop, List.map_coe_finRange_eq_range,
    List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one,
    List.take_range'_of_length_ge (by omega)]

end Intervals

/-! ### Words -/

section Words

variable {m n : ℕ}

/-- A map in the category of operators of the associative operad is determined by its ordered
fibres. -/
theorem assHom_ext {f g : Ass.Hom m n} (h : ∀ j, f.fibre j = g.fibre j) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) (funext h)
  cases o with
  | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  | some i =>
    refine Option.ext fun j => ?_
    exact (f.mem_fibre i j).symm.trans
      ((iff_of_eq (congrArg (i ∈ ·) (h j))).trans (g.mem_fibre i j))

/-- A map is inert exactly when each of its fibres has one element. -/
theorem inert_iff (g : Ass.Hom m n) :
    FinPointed.inert g.toFinPointed ↔ ∀ k, ∃ l, g.fibre k = [l] := by
  refine forall_congr' fun k => ⟨?_, ?_⟩
  · rintro ⟨_ | l, h, hl⟩
    · exact absurd (g.toFinPointed.hom.map_point.symm.trans h) (by rintro ⟨⟩)
    · refine ⟨l, List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (g.nodup k)
        (List.nodup_singleton l)).2 fun i => ?_)⟩
      rw [g.mem_fibre, List.mem_singleton]
      exact ⟨fun hi => Option.some.inj (hl _ hi), fun hi => hi ▸ h⟩
  · rintro ⟨l, hl⟩
    refine ⟨some l, (g.mem_fibre l k).1 (hl ▸ List.mem_singleton_self l), ?_⟩
    rintro (_ | i) hi
    · exact absurd (g.toFinPointed.hom.map_point.symm.trans hi) (by rintro ⟨⟩)
    · exact congrArg some (List.mem_singleton.1 (hl ▸ (g.mem_fibre i k).2 hi))

/-- The fibres of a map are disjoint. -/
theorem eq_of_fibre_eq (f : Ass.Hom m n) {i j : Fin n} {l : Fin m} (hi : f.fibre i = [l])
    (hj : f.fibre j = [l]) : i = j :=
  Option.some.inj (((f.mem_fibre l i).1 (hi ▸ List.mem_singleton_self l)).symm.trans
    ((f.mem_fibre l j).1 (hj ▸ List.mem_singleton_self l)))

/-- An injective map of numbers, read backwards, is an inert map. -/
theorem exists_assHom {v : Fin n → Fin m} (hv : Function.Injective v) :
    ∃ g : Ass.Hom m n, ∀ j, g.fibre j = [v j] := by
  classical
  refine ⟨⟨FinPointed.ofPartial (Function.partialInv v), fun j => [v j],
    fun _ => List.nodup_singleton _, fun i j => ?_⟩, fun _ => rfl⟩
  exact List.mem_singleton.trans (eq_comm.trans (hv.isPartialInv j i).symm)

/-- The elements of the source that a map uses, in the order of its fibres. -/
def word (f : Ass.Hom m n) : List (Fin m) := (List.finRange n).flatMap f.fibre

/-- A word has no letter twice. -/
theorem nodup_word (f : Ass.Hom m n) : (word f).Nodup :=
  List.nodup_flatMap.2 ⟨fun i _ => f.nodup i, (List.nodup_finRange n).imp fun {i j} h x hx hy => h
    (Option.some.inj (((f.mem_fibre x i).1 hx).symm.trans ((f.mem_fibre x j).1 hy)))⟩

/-- The fibres of a map are consecutive intervals of its word. -/
theorem exists_fibre_eq (f : Ass.Hom m n) : ∃ e : ℕ → ℕ, Monotone e ∧ e 0 = 0 ∧
    e n = (word f).length ∧ ∀ i : Fin n, f.fibre i = (word f).extract (e i) (e (i + 1)) :=
  exists_extract n f.fibre

variable {g : Ass.Hom m n} (hg : ∀ k, ∃ l, g.fibre k = [l])

include hg

/-- The number of letters in the word of an inert map. -/
theorem length_word : (word g).length = n := by
  choose v hv using hg
  rw [word, flatMap_eq_map hv, List.length_map, List.length_finRange]

/-- The fibres of an inert map are the letters of its word. -/
theorem fibre_eq_extract (j : Fin n) : g.fibre j = (word g).extract j (j + 1) := by
  choose v hv using hg
  rw [word, flatMap_eq_map hv, List.extract, Nat.add_sub_cancel_left, ← List.map_drop,
    ← List.map_take, List.take_one_drop_eq_of_lt_length (by simp)]
  simp [hv]

end Words

/-! ### Maps of the diagram of a left module -/

variable {X Y Z : SimplexCategoryᵒᵖ × Fin 2}

/-- The place where the fibre with the number `i` of a map of the diagram begins. -/
def ends (Φ : X ⟶ Y) (i : ℕ) : ℕ :=
  if h : i < Y.1.unop.len + 1 then Φ.1.unop.toOrderHom ⟨i, h⟩ else X.1.unop.len + 1

theorem monotone_ends (Φ : X ⟶ Y) : Monotone (ends Φ) := by
  intro i j h
  unfold ends
  split_ifs with h₁ h₂ h₂
  · exact Φ.1.unop.toOrderHom.monotone (Fin.mk_le_mk.2 h)
  · exact (Fin.is_lt _).le
  · omega
  · exact le_rfl

theorem ends_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) (i : ℕ) : ends (Φ ≫ Ψ) i = ends Φ (ends Ψ i) := by
  by_cases h : i < Z.1.unop.len + 1
  · rw [ends, ends, dif_pos h, ends, dif_pos h, dif_pos (Fin.is_lt _)]
    rfl
  · rw [ends, ends, dif_neg h, ends, dif_neg h, dif_neg (lt_irrefl _)]

theorem ends_last (Φ : X ⟶ Y) : ends Φ (Y.1.unop.len + 1) = X.1.unop.len + 1 :=
  dif_neg (lt_irrefl _)

theorem ends_le_len (Φ : X ⟶ Y) {i : ℕ} (hi : i ≤ Y.1.unop.len) : ends Φ i ≤ X.1.unop.len := by
  rw [ends, dif_pos (Nat.lt_succ_of_le hi)]
  exact Nat.le_of_lt_succ (Fin.is_lt _)

/-- A map of the diagram is determined by the places where its fibres begin. -/
theorem hom_ext {Φ Ψ : X ⟶ Y} (h : ∀ i ≤ Y.1.unop.len, ends Φ i = ends Ψ i) : Φ = Ψ := by
  refine Prod.ext (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => Fin.ext ?_)))) (Subsingleton.elim _ _)
  have h' := h i (Nat.le_of_lt_succ i.isLt)
  rwa [ends, ends, dif_pos i.isLt, dif_pos i.isLt] at h'

/-- The values of the cone of a monotone map. -/
theorem val_coneHom {a b : SimplexCategory} (φ : a ⟶ b) (i : Fin (a.len + 2)) :
    (LCut.coneHom φ.toOrderHom i : ℕ) =
      if h : (i : ℕ) < a.len + 1 then (φ.toOrderHom ⟨i, h⟩ : ℕ) else b.len + 1 := by
  change (LCut.coneFun φ.toOrderHom i : ℕ) = _
  induction i using Fin.lastCases with
  | last => simp [LCut.coneFun]
  | cast i =>
    rw [LCut.coneFun, Fin.lastCases_castSucc,
      dif_pos (show (i.castSucc : ℕ) < a.len + 1 from i.isLt)]
    rfl

/-- The fibres of a map of the diagram are intervals. -/
theorem fibre_map_val (Φ : X ⟶ Y) (i : Fin (lcutGammaFunctor.obj Y).n) :
    ((LM.Hom.toAss (lcutGammaFunctor.map Φ)).fibre i).map Fin.val =
      List.range' (ends Φ i) (ends Φ (i + 1) - ends Φ i) := by
  obtain ⟨a, ε⟩ := X
  obtain ⟨b, δ⟩ := Y
  obtain ⟨φ, h⟩ := Φ
  change a ⟶ b at φ
  change ε ⟶ δ at h
  have hc : ∀ j : Fin (b.unop.len + 1),
      (Ass.Hom.fibre (cutFunctor.map (LCut.rightCone.map φ.unop).op) j).map Fin.val =
        List.range' (ends (X := (a, ε)) (Y := (b, δ)) (φ, h) j)
          (ends (X := (a, ε)) (Y := (b, δ)) (φ, h) (j + 1) -
            ends (X := (a, ε)) (Y := (b, δ)) (φ, h) j) := fun j => by
    have e : ∀ k : Fin (b.unop.len + 2), ((LCut.rightCone.map φ.unop).toOrderHom k : ℕ) =
        ends (X := (a, ε)) (Y := (b, δ)) (φ, h) k := val_coneHom φ.unop
    exact (cutFunctor_fibre_map_val (LCut.rightCone.map φ.unop) j).trans
      (congrArg₂ (fun x y => List.range' x (y - x)) (e j.castSucc) (e j.succ))
  match ε, δ with
  | 0, 0 =>
    change Fin (b.unop.len + 1) at i
    refine Eq.trans ?_ (hc i)
    exact congrArg (List.map Fin.val) (List.flatMap_singleton _ i)
  | 0, 1 =>
    change Fin (b.unop.len) at i
    refine Eq.trans ?_ (hc i.castSucc)
    exact congrArg (List.map Fin.val) (List.flatMap_singleton _ i.castSucc)
  | 1, 1 =>
    change Fin (b.unop.len) at i
    have e : ∀ k : Fin (b.unop.len + 1), (φ.unop.toOrderHom k : ℕ) =
        ends (X := (a, 1)) (Y := (b, 1)) (φ, h) k := fun k =>
      Eq.symm (dif_pos (c := (k : ℕ) < b.unop.len + 1) k.isLt)
    refine Eq.trans ?_ ((cutFunctor_fibre_map_val φ.unop i).trans
      (congrArg₂ (fun x y => List.range' x (y - x)) (e i.castSucc) (e i.succ)))
    exact congrArg (List.map Fin.val) (List.flatMap_singleton _ i)
  | 1, 0 => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)

/-- The colours of the values of the diagram. -/
theorem map_col (X : SimplexCategoryᵒᵖ × Fin 2) :
    (List.finRange (lcutGammaFunctor.obj X).n).map (lcutGammaFunctor.obj X).col =
      List.replicate X.1.unop.len .a ++ if X.2 = 0 then [.m] else [] := by
  obtain ⟨a, ε⟩ := X
  match ε with
  | 0 =>
    change (List.finRange (a.unop.len + 1)).map (LM.tuple a.unop.len).col = _
    rw [List.finRange_succ_last]
    simp [Function.comp_def]
  | 1 =>
    change (List.finRange a.unop.len).map (fun _ => LM.Color.a) = _
    simp

/-- The number of elements of the values of the diagram. -/
theorem length_obj (X : SimplexCategoryᵒᵖ × Fin 2) :
    (lcutGammaFunctor.obj X).n = X.1.unop.len + if X.2 = 0 then 1 else 0 := by
  have h := congrArg List.length (map_col X)
  rw [List.length_map, List.length_finRange, List.length_append, List.length_replicate] at h
  rw [h]
  split_ifs <;> rfl

/-- The colour of a value of the diagram at a number. -/
theorem col_eq_m_iff (X : SimplexCategoryᵒᵖ × Fin 2) (k : Fin (lcutGammaFunctor.obj X).n) :
    (lcutGammaFunctor.obj X).col k = .m ↔ X.2 = 0 ∧ (k : ℕ) = X.1.unop.len := by
  obtain ⟨a, ε⟩ := X
  match ε with
  | 0 =>
    change Fin (a.unop.len + 1) at k
    change (if k = Fin.last a.unop.len then LM.Color.m else LM.Color.a) = LM.Color.m ↔ _
    split_ifs with h
    · exact ⟨fun _ => ⟨rfl, congrArg Fin.val h⟩, fun _ => rfl⟩
    · exact ⟨by rintro ⟨⟩, fun h' => absurd (Fin.ext h'.2) h⟩
  | 1 => exact ⟨by rintro ⟨⟩, fun h => absurd h.1 (by decide : (1 : Fin 2) ≠ 0)⟩

theorem ends_le (Φ : X ⟶ Y) {i : ℕ} (hi : i ≤ (lcutGammaFunctor.obj Y).n) :
    ends Φ i ≤ (lcutGammaFunctor.obj X).n := by
  have hX := length_obj X
  have hY := length_obj Y
  by_cases h : X.2 = 0
  · rw [hX, if_pos h]
    exact (monotone_ends Φ (by split_ifs at hY <;> omega)).trans (ends_last Φ).le
  · have h' : Y.2 ≠ 0 := fun h' => h (le_antisymm (h' ▸ leOfHom Φ.2) (Fin.zero_le _))
    rw [if_neg h'] at hY
    rw [hX, if_neg h]
    exact ends_le_len Φ (by omega)

/-- A map of the diagram with given intervals as fibres. -/
theorem exists_hom (hε : X.2 ≤ Y.2) {e : ℕ → ℕ} (he : Monotone e)
    (h₁ : e Y.1.unop.len ≤ X.1.unop.len)
    (h₂ : Y.2 = 0 → e (Y.1.unop.len + 1) = X.1.unop.len + 1) :
    ∃ Φ : X ⟶ Y, ∀ i ≤ (lcutGammaFunctor.obj Y).n, ends Φ i = e i := by
  let φ : Y.1.unop ⟶ X.1.unop := mkHom
    { toFun i := ⟨e i, Nat.lt_succ_of_le ((he (Nat.le_of_lt_succ i.isLt)).trans h₁)⟩
      monotone' i j h := Fin.mk_le_mk.2 (he h) }
  refine ⟨(φ.op, homOfLE hε), fun i hi => ?_⟩
  rw [length_obj] at hi
  by_cases h : i < Y.1.unop.len + 1
  · exact dif_pos h
  · have h' : Y.2 = 0 := by
      by_contra h'
      rw [if_neg h'] at hi
      omega
    rw [if_pos h'] at hi
    obtain rfl : i = Y.1.unop.len + 1 := le_antisymm hi (not_lt.1 h)
    exact (ends_last _).trans (h₂ h').symm

/-! ### Inert maps to the diagram -/

/-- Maps with one element in a fibre keep its colour. -/
theorem col_eq_of_fibre {x y : LM} (g : x ⟶ y) {k : Fin y.n} {l : Fin x.n}
    (hl : (LM.Hom.toAss g).fibre k = [l]) : x.col l = y.col k := by
  obtain ⟨c, hc⟩ := LM.Hom.coloring g k
  rw [hl, List.map_singleton] at hc
  cases h : y.col k <;> cases c <;> simp_all [List.replicate_succ]

variable {s : LM}

/-- Inert maps with a given word. -/
theorem exists_inert {x : LM} {V : List (Fin s.n)} (hV : V.Nodup)
    (hc : V.map s.col = (List.finRange x.n).map x.col) :
    ∃ g : s ⟶ x, word (LM.Hom.toAss g) = V ∧ ∀ j, ∃ l, (LM.Hom.toAss g).fibre j = [l] := by
  have h : x.n = V.length := by
    have := congrArg List.length hc
    rwa [List.length_map, List.length_map, List.length_finRange, eq_comm] at this
  obtain ⟨n, col⟩ := x
  subst h
  obtain ⟨g, hg⟩ := exists_assHom (List.nodup_iff_injective_get.1 hV)
  have hV' : (List.finRange V.length).map V.get = V := List.map_get_finRange V
  refine ⟨⟨g, fun j => ?_⟩, (flatMap_eq_map hg _).trans hV', fun j => ⟨_, hg j⟩⟩
  rw [hg]
  have hc' := (congrArg (List.map s.col) hV').trans hc
  rw [List.map_map] at hc'
  exact (LM.IsColoring.singleton _ _).of_eq (List.map_inj_left.1 hc' j (List.mem_finRange j))

/-- The colours of the word of a map to a value of the diagram. -/
theorem exists_map_word (f : s ⟶ lcutGammaFunctor.obj X) :
    ∃ k, (word (LM.Hom.toAss f)).map s.col =
      List.replicate k .a ++ if X.2 = 0 then [.m] else [] := by
  have h : LM.IsColoring (lcutGammaFunctor.obj X).col (if X.2 = 0 then .m else .a)
      (List.finRange (lcutGammaFunctor.obj X).n) := ⟨X.1.unop.len, by
    rw [map_col]
    split_ifs <;> simp_all⟩
  obtain ⟨k, hk⟩ := h.flatMap (LM.Hom.coloring f)
  refine ⟨k, hk.trans ?_⟩
  split_ifs <;> simp_all

/-- A map to a value of the diagram with a module has a module in its last fibre. -/
theorem exists_fibre_ne_nil (f : s ⟶ lcutGammaFunctor.obj X) (hX : X.2 = 0) :
    ∃ i : Fin (lcutGammaFunctor.obj X).n, (i : ℕ) = X.1.unop.len ∧
      (LM.Hom.toAss f).fibre i ≠ [] := by
  have hn : X.1.unop.len < (lcutGammaFunctor.obj X).n := by
    rw [length_obj, if_pos hX]
    exact Nat.lt_succ_self _
  refine ⟨⟨_, hn⟩, rfl, fun h => ?_⟩
  obtain ⟨k, hk⟩ := LM.Hom.coloring f ⟨_, hn⟩
  rw [h, if_pos ((col_eq_m_iff X _).2 ⟨hX, rfl⟩)] at hk
  simp at hk

/-- The fibres of an inert map followed by a map of the diagram are intervals of the word of the
inert map. -/
theorem fibre_comp {g : s ⟶ lcutGammaFunctor.obj X}
    (hg : ∀ k, ∃ l, (LM.Hom.toAss g).fibre k = [l]) (Φ : X ⟶ Y)
    (i : Fin (lcutGammaFunctor.obj Y).n) :
    (LM.Hom.toAss (g ≫ lcutGammaFunctor.map Φ)).fibre i =
      (word (LM.Hom.toAss g)).extract (ends Φ i) (ends Φ (i + 1)) := by
  choose v hv using hg
  change List.flatMap (LM.Hom.toAss g).fibre _ = _
  rw [word, flatMap_eq_map hv, flatMap_eq_map hv, List.extract, ← List.map_drop, ← List.map_take]
  exact congrArg _ (eq_extract_finRange (ends_le Φ i.isLt) (fibre_map_val Φ i))

/-- A map of the diagram between inert maps numbers the fibres one after the other. -/
theorem ends_eq_add {v : s ⟶ lcutGammaFunctor.obj X}
    (hv : ∀ j, ∃ l, (LM.Hom.toAss v).fibre j = [l]) {Φ : X ⟶ Y}
    (hg : ∀ j, ∃ l, (LM.Hom.toAss (v ≫ lcutGammaFunctor.map Φ)).fibre j = [l]) :
    ∀ j ≤ (lcutGammaFunctor.obj Y).n, ends Φ j = ends Φ 0 + j := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    obtain ⟨l, hl⟩ := hg ⟨j, hj⟩
    rw [fibre_comp hv] at hl
    have h := congrArg List.length hl
    rw [length_extract ((ends_le Φ hj).trans (length_word hv).ge)] at h
    have := ih (by omega)
    simp only [List.length_singleton] at h
    omega

end InfinityCat.CutArrows
