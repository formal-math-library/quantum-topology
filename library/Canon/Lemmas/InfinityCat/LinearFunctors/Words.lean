import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.InfinityCat.LinearFunctors.Gamma

/-!
# Morphisms to the values of `γ` as words

The functor `γ` from `Δᵒᵖ × [1]` to `LM^⊗` sends a map to one whose fibres are consecutive
intervals.  So every morphism `x ⟶ γ t` is an inert morphism followed by a value of `γ`, universally
among such factorisations: the inert morphism selects the points of the fibres, in their order
(Lurie, *Higher algebra*, Remark 4.2.2.8 and Proposition 4.1.2.11).

## Main definitions and results

* `InfinityCat.LeftModuleApproximation.inert`, `.collect`: the two factors.
* `InfinityCat.LeftModuleApproximation.existsUnique_lift`: the factorisation is universal.
-/

open CategoryTheory SimplexCategory Opposite Simplicial

noncomputable section

namespace InfinityCat.LeftModuleApproximation

section Lists

variable {α : Type*}

/-- The consecutive pieces of a list make it up. -/
theorem flatten_pieces (V : List α) {c : ℕ → ℕ} (hc : Monotone c) (N : ℕ) :
    (List.ofFn fun j : Fin N => (V.take (c (j + 1))).drop (c j)).flatten =
      (V.take (c N)).drop (c 0) := by
  induction N with
  | zero =>
    rw [List.ofFn_zero, List.flatten_nil]
    exact (List.drop_eq_nil_of_le (by simp)).symm
  | succ N ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    have h : V.take (c N) = (V.take (c (N + 1))).take (c N) := by
      rw [List.take_take, min_eq_left (hc N.le_succ)]
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [ih, List.flatten_singleton]
    rcases le_total (c N) (V.take (c (N + 1))).length with h' | h'
    · rw [h, ← List.drop_append_of_le_length (by
        rw [List.length_take, min_eq_left h']
        exact hc N.zero_le), List.take_append_drop]
    · rw [List.drop_eq_nil_of_le h', List.append_nil, h, List.take_of_length_le h']

/-- A sorted list of numbers is an interval if its members are one. -/
theorem eq_interval {N a b : ℕ} {L : List (Fin N)} (hL : L.Pairwise (· < ·))
    (h : ∀ k, k ∈ L ↔ a ≤ k ∧ k < b) : L = ((List.finRange N).take b).drop a := by
  have hs : (((List.finRange N).take b).drop a).Pairwise (· < ·) :=
    (List.sortedLT_finRange N).pairwise.sublist
      ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  refine List.Perm.eq_of_sortedLE (hL.imp le_of_lt).sortedLE (hs.imp le_of_lt).sortedLE
    ((List.perm_ext_iff_of_nodup (hL.imp ne_of_lt) (hs.imp ne_of_lt)).2 fun k => ?_)
  rw [h, List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨k - a, ?_, ?_⟩
    · have := k.isLt
      simp
      omega
    · ext
      simp
      omega
  · rintro ⟨j, hj, rfl⟩
    simp at hj ⊢
    omega

end Lists

/-! ### The fibres of the values of `γ` -/

variable {r s t : SimplexCategoryᵒᵖ × Fin 2}

/-- The place where the fibre of `γ f` over the point `j` begins. -/
def start (f : s ⟶ t) (j : ℕ) : ℕ :=
  if h : j < t.1.unop.len + 1 then f.1.unop.toOrderHom ⟨j, h⟩ else s.1.unop.len + 1

/-- The first fibres begin at the values of the map of orders. -/
theorem start_of_le (f : s ⟶ t) {j : ℕ} (h : j ≤ t.1.unop.len) :
    start f j = f.1.unop.toOrderHom ⟨j, Nat.lt_succ_of_le h⟩ :=
  dif_pos _

/-- After the last value of the map of orders the source ends. -/
theorem start_of_lt (f : s ⟶ t) {j : ℕ} (h : t.1.unop.len < j) :
    start f j = s.1.unop.len + 1 :=
  dif_neg (by omega)

/-- The fibres begin in their order. -/
theorem monotone_start (f : s ⟶ t) : Monotone (start f) := fun i j h => by
  rcases le_or_gt j t.1.unop.len with hj | hj
  · rw [start_of_le f hj, start_of_le f (h.trans hj)]
    exact f.1.unop.toOrderHom.monotone (Fin.mk_le_mk.2 h)
  · rw [start_of_lt f hj]
    rcases le_or_gt i t.1.unop.len with hi | hi
    · rw [start_of_le f hi]
      exact (Fin.isLt _).le
    · rw [start_of_lt f hi]

/-- The number of points of a value of `γ`. -/
theorem gamma_n (t : SimplexCategoryᵒᵖ × Fin 2) :
    (lcutGammaFunctor.obj t).n = t.1.unop.len + 1 - t.2 := by
  obtain ⟨a, i⟩ := t
  fin_cases i <;> rfl

/-- The colours of the points of a value of `γ`. -/
theorem gamma_col (t : SimplexCategoryᵒᵖ × Fin 2) (j : Fin (lcutGammaFunctor.obj t).n) :
    (lcutGammaFunctor.obj t).col j = if (j : ℕ) = t.1.unop.len then .m else .a := by
  obtain ⟨a, i⟩ := t
  fin_cases i
  · change (if (show Fin (a.unop.len + 1) from j) = Fin.last a.unop.len then _ else _) = _
    exact if_congr Fin.ext_iff rfl rfl
  · exact (if_neg (Fin.isLt j).ne).symm

/-- The points of the fibres of a map of cuts. -/
theorem mem_cutMap {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin n) (j : Fin m) :
    cutMap α k = some j ↔ (α j.castSucc : ℕ) ≤ k ∧ (k : ℕ) < α j.succ := by
  rw [FurtherTheory.AssociativeCut.cutMap_eq_some_iff, Fin.le_def, Fin.le_def, Fin.val_castSucc,
    Fin.val_succ, Nat.succ_le_iff]

/-- The values of a map of orders with one more last point. -/
theorem coneHom_val {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 2)) :
    (LCut.coneHom α j : ℕ) = if h : (j : ℕ) < m + 1 then (α ⟨j, h⟩ : ℕ) else n + 1 := by
  change (LCut.coneFun α j : ℕ) = _
  induction j using Fin.lastCases with
  | last => rw [LCut.coneFun, Fin.lastCases_last, dif_neg (by simp), Fin.val_last]
  | cast j =>
    rw [LCut.coneFun, Fin.lastCases_castSucc, dif_pos (show (j.castSucc : ℕ) < m + 1 from j.isLt)]
    rfl

/-- The points of the fibres of a value of `γ` at the time `0`. -/
theorem mem_fibre_lcut {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (j : Fin (b.unop.len + 1))
    (k : Fin (a.unop.len + 1)) : k ∈ (lcut.map f).toAss.fibre j ↔
      start (s := (a, 0)) (t := (b, 0)) (f, 𝟙 _) j ≤ k ∧
        k < start (s := (a, 0)) (t := (b, 0)) (f, 𝟙 _) (j + 1) := by
  refine (List.mem_filter.trans (and_iff_right (List.mem_finRange _))).trans ?_
  rw [decide_eq_true_iff]
  refine (mem_cutMap _ k j).trans ?_
  change (LCut.coneHom f.unop.toOrderHom j.castSucc : ℕ) ≤ k ∧
    k < (LCut.coneHom f.unop.toOrderHom j.succ : ℕ) ↔ _
  rw [coneHom_val, coneHom_val]
  rfl

/-- The fibres of the values of `γ` are consecutive intervals. -/
theorem fibre_gamma (f : s ⟶ t) (j : Fin (lcutGammaFunctor.obj t).n) :
    (lcutGammaFunctor.map f).toAss.fibre j =
      ((List.finRange _).take (start f (j + 1))).drop (start f j) := by
  suffices h : (∀ k, k ∈ (lcutGammaFunctor.map f).toAss.fibre j ↔
      start f j ≤ k ∧ k < start f (j + 1)) ∧
        ((lcutGammaFunctor.map f).toAss.fibre j).Pairwise (· < ·) from eq_interval h.2 h.1
  obtain ⟨a, i⟩ := s
  obtain ⟨b, i'⟩ := t
  obtain ⟨f, g⟩ := f
  fin_cases i <;> fin_cases i'
  · have h : (lcutGammaFunctor.map (X := (a, 0)) (Y := (b, 0)) (f, g)).toAss.fibre j =
        (lcut.map f).toAss.fibre j := List.flatMap_singleton _ _
    refine ⟨fun k => ?_, ?_⟩
    · exact (iff_of_eq (congrArg (k ∈ ·) h)).trans (mem_fibre_lcut f j k)
    · exact h ▸ ((List.sortedLT_finRange _).pairwise).filter _
  · have h : (lcutGammaFunctor.map (X := (a, 0)) (Y := (b, 1)) (f, g)).toAss.fibre j =
        (lcut.map f).toAss.fibre (Fin.castSucc j) := List.flatMap_singleton _ _
    refine ⟨fun k => ?_, ?_⟩
    · exact (iff_of_eq (congrArg (k ∈ ·) h)).trans (mem_fibre_lcut f _ k)
    · exact h ▸ ((List.sortedLT_finRange _).pairwise).filter _
  · exact absurd (leOfHom g) (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · have h : (lcutGammaFunctor.map (X := (a, 1)) (Y := (b, 1)) (f, g)).toAss.fibre j =
        (cutFunctor.map f).fibre j := List.flatMap_singleton _ _
    refine ⟨fun k => ?_, ?_⟩
    · refine (iff_of_eq (congrArg (k ∈ ·) h)).trans ?_
      refine (List.mem_filter.trans (and_iff_right (List.mem_finRange _))).trans ?_
      rw [decide_eq_true_iff]
      refine (mem_cutMap _ k j).trans ?_
      have : (j : ℕ) < b.unop.len := j.isLt
      rw [start_of_le _ (show (j : ℕ) ≤ b.unop.len by omega),
        start_of_le _ (show (j : ℕ) + 1 ≤ b.unop.len by omega)]
      rfl
    · exact h ▸ ((List.sortedLT_finRange _).pairwise).filter _

/-! ### Inert morphisms -/

variable {x y : LM}

/-- The inert morphism of `LM^⊗` that selects the points `l j`. -/
def select (l : Fin y.n → Fin x.n) (hl : Function.Injective l)
    (hc : ∀ j, x.col (l j) = y.col j) : x ⟶ y where
  toAss :=
    { toFinPointed := FinPointed.ofPartial fun i => open Classical in
        if h : ∃ j, l j = i then some h.choose else none
      fibre j := [l j]
      nodup _ := List.nodup_singleton _
      mem_fibre i j := by
        rw [List.mem_singleton]
        change _ ↔ dite _ _ _ = some j
        split_ifs with h
        · rw [Option.some_inj]
          exact ⟨fun h' => hl (h.choose_spec.trans h'), fun h' => h' ▸ h.choose_spec.symm⟩
        · exact iff_of_false (fun h' => h ⟨j, h'.symm⟩) nofun }
  coloring j := (LM.IsColoring.singleton x.col (l j)).of_eq (hc j)

/-- The fibres of an inert morphism followed by a value of `γ`. -/
theorem fibre_comp_gamma (v : x ⟶ lcutGammaFunctor.obj s) {l : Fin _ → Fin x.n}
    (hv : ∀ j, v.toAss.fibre j = [l j]) (f : s ⟶ t) (j : Fin (lcutGammaFunctor.obj t).n) :
    (v ≫ lcutGammaFunctor.map f).toAss.fibre j =
      ((List.ofFn l).take (start f (j + 1))).drop (start f j) := by
  change ((lcutGammaFunctor.map f).toAss.fibre j).flatMap v.toAss.fibre = _
  rw [fibre_gamma, List.ofFn_eq_map, ← List.map_take, ← List.map_drop, funext hv]
  exact List.flatMap_pure_eq_map _ _

/-- Morphisms of `LM^⊗` with the same fibres are equal. -/
theorem hom_ext {f g : x ⟶ y} (h : ∀ j, f.toAss.fibre j = g.toAss.fibre j) : f = g := by
  refine LM.Hom.ext (Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_)))
    (funext h))
  cases i with
  | none => exact f.toAss.toFinPointed.hom.map_point.trans g.toAss.toFinPointed.hom.map_point.symm
  | some i => exact Option.ext fun j =>
      (f.toAss.mem_fibre i j).symm.trans (h j ▸ g.toAss.mem_fibre i j)

/-! ### The universal inert morphism -/

/-- The points of the fibres of a morphism, in their order. -/
def letters (f : x ⟶ y) : List (Fin x.n) := (List.ofFn f.toAss.fibre).flatten

/-- No point lies in two fibres. -/
theorem nodup_letters (f : x ⟶ y) : (letters f).Nodup := by
  refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij k hi hj => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    exact f.toAss.nodup j
  · exact hij.ne (Option.some_injective _
      (((f.toAss.mem_fibre k i).1 hi).symm.trans ((f.toAss.mem_fibre k j).1 hj)))

/-- The colours of the points of the fibres of a morphism to a value of `γ`. -/
theorem map_letters (f : x ⟶ lcutGammaFunctor.obj t) : ∃ k, (letters f).map x.col =
    List.replicate k .a ++ if t.2 = 0 then [.m] else [] := by
  have h : LM.IsColoring (lcutGammaFunctor.obj t).col (if t.2 = 0 then .m else .a)
      (List.finRange _) := by
    obtain ⟨a, i⟩ := t
    fin_cases i
    · have h := LM.isColoring_act a.unop.len
      rwa [← List.finRange_succ_last] at h
    · exact LM.IsColoring.const _
  obtain ⟨k, hk⟩ := h.flatMap f.coloring
  refine ⟨k, ?_⟩
  rw [letters, List.ofFn_eq_map]
  refine hk.trans ?_
  split_ifs <;> simp_all

section Factorisation

variable (u : x ⟶ lcutGammaFunctor.obj t)

/-- The place among the points of all fibres where the fibre over the point `j` begins. -/
def place (j : ℕ) : ℕ := (((List.ofFn u.toAss.fibre).map List.length).take j).sum

/-- The first fibre begins at the first place. -/
theorem place_zero : place u 0 = 0 := by
  rw [place, List.take_zero, List.sum_nil]

/-- The fibres begin at later and later places. -/
theorem monotone_place : Monotone (place u) := List.monotone_sum_take _

/-- The last fibre ends at the last place. -/
theorem place_eq_length : place u (lcutGammaFunctor.obj t).n = (letters u).length := by
  rw [place, List.take_of_length_le (by simp), letters, List.length_flatten]

/-- The fibres are consecutive pieces of the list of all points. -/
theorem fibre_eq (j : Fin (lcutGammaFunctor.obj t).n) :
    u.toAss.fibre j = ((letters u).take (place u (j + 1))).drop (place u j) := by
  refine Eq.trans ?_ (List.drop_take_succ_flatten_eq_getElem _ j (by simp)).symm
  rw [List.getElem_ofFn]

/-- There are enough points. -/
theorem place_le : place u t.1.unop.len + 1 ≤ (letters u).length + t.2 := by
  have hn := gamma_n t
  rcases (by omega : (t.2 : ℕ) = 0 ∨ (t.2 : ℕ) = 1) with ht | ht
  · let j : Fin (lcutGammaFunctor.obj t).n := ⟨t.1.unop.len, by omega⟩
    obtain ⟨k, hk⟩ := u.coloring j
    rw [gamma_col, if_pos rfl, if_pos rfl] at hk
    have h := congrArg List.length (fibre_eq u j)
    have hk' := congrArg List.length hk
    simp only [List.length_map, List.length_append, List.length_singleton, List.length_drop,
      List.length_take] at h hk'
    have : place u j = place u t.1.unop.len := rfl
    omega
  · rw [← place_eq_length, hn, ht]
    rfl

/-- The object of all points of the fibres. -/
def middle : SimplexCategoryᵒᵖ × Fin 2 := (op ⦋(letters u).length + t.2 - 1⦌, t.2)

/-- The value of this object has one point for each point of the fibres. -/
theorem middle_n : (lcutGammaFunctor.obj (middle u)).n = (letters u).length := by
  have h := gamma_n (middle u)
  have h' := place_le u
  change _ = (letters u).length + t.2 - 1 + 1 - t.2 at h
  omega

/-- The map that collects the points of the fibres. -/
def collect : middle u ⟶ t :=
  (Quiver.Hom.op (SimplexCategory.mkHom ⟨fun j => ⟨place u j, by
    have h := place_le u
    have h' : place u j ≤ place u t.1.unop.len := monotone_place u (Nat.le_of_lt_succ j.isLt)
    omega⟩, fun _ _ h => monotone_place u h⟩), 𝟙 _)

/-- The fibres of the map that collects the points begin at the places of the fibres. -/
theorem start_collect {j : ℕ} (hj : j ≤ (lcutGammaFunctor.obj t).n) :
    start (collect u) j = place u j := by
  rcases le_or_gt j t.1.unop.len with h | h
  · exact start_of_le _ h
  · have hn := gamma_n t
    have h' := place_le u
    rw [start_of_lt _ h, show j = (lcutGammaFunctor.obj t).n by omega, place_eq_length]
    change (letters u).length + t.2 - 1 + 1 = _
    omega

/-- The letter at a place. -/
def letter (j : Fin (lcutGammaFunctor.obj (middle u)).n) : Fin x.n :=
  (letters u)[(j : ℕ)]'(j.isLt.trans_eq (middle_n u))

/-- The letters form the list of all points. -/
theorem ofFn_letter : List.ofFn (letter u) = letters u :=
  List.ext_getElem (List.length_ofFn.trans (middle_n u)) fun _ _ _ => List.getElem_ofFn _

/-- The letters have the colours of a value of `γ`. -/
theorem col_letter (j) : x.col (letter u j) = (lcutGammaFunctor.obj (middle u)).col j := by
  obtain ⟨k, hk⟩ := map_letters u
  have hj := j.isLt.trans_eq (middle_n u)
  have hm : (middle u).1.unop.len = (letters u).length + t.2 - 1 := rfl
  have h : x.col (letter u j) = ((letters u).map x.col)[(j : ℕ)]'(by simpa using hj) :=
    (List.getElem_map _).symm
  rw [h, gamma_col, hm, List.getElem_of_eq hk]
  have hl := congrArg List.length hk
  by_cases ht : t.2 = 0
  · simp only [ht, if_true] at hl ⊢
    rw [List.getElem_append]
    simp at hl ⊢
    split_ifs <;> first | rfl | omega
  · have ht' : (t.2 : ℕ) ≠ 0 := fun h => ht (Fin.ext h)
    simp only [ht, if_false, List.append_nil, List.getElem_replicate] at hl ⊢
    simp at hl
    exact (if_neg (by omega)).symm

/-- The morphism that selects the points of the fibres. -/
def inert : x ⟶ lcutGammaFunctor.obj (middle u) :=
  select (letter u) (fun _ _ h => Fin.ext (((nodup_letters u).getElem_inj_iff).1 h)) (col_letter u)

/-- The factorisation of a morphism to a value of `γ`. -/
theorem inert_comp_collect : inert u ≫ lcutGammaFunctor.map (collect u) = u :=
  hom_ext fun j => by
    rw [fibre_comp_gamma (l := letter u) (inert u) (fun _ => rfl), ofFn_letter, fibre_eq,
      start_collect u j.isLt, start_collect u j.isLt.le]

end Factorisation

/-- If the fibres are single points, the places are the numbers of the fibres. -/
theorem place_of_singletons {w : x ⟶ lcutGammaFunctor.obj t} {l : Fin _ → Fin x.n}
    (hw : ∀ j, w.toAss.fibre j = [l j]) {j : ℕ} (hj : j ≤ (lcutGammaFunctor.obj t).n) :
    place w j = j := by
  have h : (List.ofFn w.toAss.fibre).map List.length = List.replicate _ 1 :=
    List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_ofFn], fun k hk => by
      obtain ⟨_, h, rfl⟩ := List.mem_map.1 hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      rw [hw, List.length_singleton]⟩
  rw [place, h, List.take_replicate, List.sum_replicate, min_eq_left hj, smul_eq_mul, mul_one]

/-- The fibres of a composite with the map that collects the points. -/
theorem start_comp_collect (u : x ⟶ lcutGammaFunctor.obj t) (k : s ⟶ middle u) {i : ℕ}
    (hi : i ≤ t.1.unop.len) :
    start (k ≫ collect u) i = start k (place u i) := by
  rw [start_of_le _ hi, start_of_le k]
  · rfl
  · have := monotone_place u hi
    have := place_le u
    change _ ≤ (letters u).length + t.2 - 1
    omega

/-- Morphisms whose fibres begin at the same places are equal. -/
theorem eq_of_start_eq {k k' : s ⟶ t} (h : ∀ i ≤ t.1.unop.len, start k i = start k' i) :
    k = k' := by
  refine Prod.ext (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => Fin.ext ?_)))) (Subsingleton.elim _ _)
  have hi := Nat.le_of_lt_succ i.isLt
  have := h i hi
  rwa [start_of_le k hi, start_of_le k' hi] at this

/-- The fibres of a value of `γ` lie in its source. -/
theorem start_le (g : s ⟶ t) {j : ℕ} (hj : j ≤ (lcutGammaFunctor.obj t).n) :
    start g j ≤ (lcutGammaFunctor.obj s).n := by
  have hs := gamma_n s
  have ht := gamma_n t
  have h : (s.2 : ℕ) ≤ t.2 := leOfHom g.2
  rcases le_or_gt j t.1.unop.len with h' | h'
  · have := (g.1.unop.toOrderHom ⟨j, Nat.lt_succ_of_le h'⟩).isLt
    rw [start_of_le g h']
    omega
  · rw [start_of_lt g h']
    omega

/-- The fibres of a value of `γ` end before the last point of the source if its target has no
point of the colour `m`. -/
theorem start_n_add_le (g : s ⟶ t) :
    start g (lcutGammaFunctor.obj t).n + t.2 ≤ s.1.unop.len + 1 := by
  have ht := gamma_n t
  rcases le_or_gt (lcutGammaFunctor.obj t).n t.1.unop.len with h | h
  · have := (g.1.unop.toOrderHom ⟨_, Nat.lt_succ_of_le h⟩).isLt
    rw [start_of_le g h]
    omega
  · rw [start_of_lt g h]
    omega

section Universal

variable {u : x ⟶ lcutGammaFunctor.obj t} {v : x ⟶ lcutGammaFunctor.obj s} {l : Fin _ → Fin x.n}
  (hv : ∀ j, v.toAss.fibre j = [l j]) (g : s ⟶ t) (hg : v ≫ lcutGammaFunctor.map g = u)

include hv hg

/-- The points of the fibres are consecutive letters of the given selection. -/
theorem letters_eq : letters u =
    ((List.ofFn l).take (start g (lcutGammaFunctor.obj t).n)).drop (start g 0) := by
  subst hg
  rw [← flatten_pieces _ (monotone_start g), letters]
  exact congrArg (fun w => (List.ofFn w).flatten) (funext (fibre_comp_gamma v hv g))

/-- The fibres of a value of `γ` begin at the places of the fibres of the composite. -/
theorem start_eq {j : ℕ} (hj : j ≤ (lcutGammaFunctor.obj t).n) :
    start g j = start g 0 + place u j := by
  induction j with
  | zero => rw [place_zero, add_zero]
  | succ j ih =>
    have h := congrArg List.length (fibre_comp_gamma v hv g ⟨j, hj⟩)
    have h₁ := start_le g hj
    have h₂ := monotone_start g (Nat.le_add_right j 1)
    have h₃ : place u (j + 1) = place u j + (u.toAss.fibre ⟨j, hj⟩).length := by
      rw [place, place, List.sum_take_succ _ _ (by simpa using hj), List.getElem_map,
        List.getElem_ofFn]
    rw [hg, List.length_drop, List.length_take, List.length_ofFn] at h
    have h₄ := ih (Nat.le_of_succ_le hj)
    simp only at h
    omega

/-- The factorisation is universal. -/
theorem existsUnique_lift : ∃! h : s ⟶ middle u,
    v ≫ lcutGammaFunctor.map h = inert u ∧ h ≫ collect u = g := by
  have hN := start_n_add_le g
  have hw := letters_eq hv g hg
  have hp := start_eq hv g hg le_rfl
  rw [place_eq_length] at hp
  have hm : (middle u).1.unop.len + 1 = (letters u).length + t.2 := by
    have := place_le u
    change (letters u).length + t.2 - 1 + 1 = _
    omega
  let h : s ⟶ middle u := (Quiver.Hom.op (SimplexCategory.mkHom ⟨fun i => ⟨start g 0 + i,
    show start g 0 + (i : ℕ) < s.1.unop.len + 1 by
      have : (i : ℕ) < (middle u).1.unop.len + 1 := i.isLt
      omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩), g.2)
  have hh {i : ℕ} (hi : i ≤ (letters u).length) : start h i = start g 0 + i := by
    rcases le_or_gt i (middle u).1.unop.len with h' | h'
    · exact start_of_le h h'
    · have ht := gamma_n t
      rw [start_of_lt g (by omega)] at hp
      rw [start_of_lt h h']
      omega
  have hn := middle_n u
  refine ⟨h, ⟨hom_ext fun j => ?_, eq_of_start_eq fun i hi => ?_⟩, ?_⟩
  · have hj := j.isLt
    have h₁ := start_le g le_rfl
    have h₂ : start g 0 + j < (List.ofFn l).length := by
      rw [List.length_ofFn]
      omega
    rw [fibre_comp_gamma v hv, hh (by omega), hh (by omega), ← add_assoc,
      List.drop_take_succ_eq_cons_getElem _ _ h₂]
    have h₃ : letter u j = (List.ofFn l)[start g 0 + (j : ℕ)] := by
      rw [letter, List.getElem_of_eq hw, List.getElem_drop, List.getElem_take]
    exact congrArg (fun i => [i]) h₃.symm
  · have := gamma_n t
    have h₁ := monotone_place u (show i ≤ (lcutGammaFunctor.obj t).n by omega)
    rw [start_comp_collect u h hi, start_eq hv g hg (by omega), hh (by rwa [← place_eq_length])]
  · rintro k ⟨hk, hk'⟩
    refine eq_of_start_eq fun i hi => ?_
    have h₁ := start_comp_collect u k (Nat.zero_le _)
    rw [hk', place_zero] at h₁
    rw [hh (by omega), start_eq hv k hk (by omega), h₁,
      place_of_singletons (l := letter u) (fun _ => rfl) (by omega)]

end Universal

end InfinityCat.LeftModuleApproximation
