/-
The adjunctions between a thin rung and the opposite one, with degrees.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.FoamCategories.Sl2.BubbleValues
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus

/-!
# Moving a thin rung to the other side

A thin rung is adjoint to the opposite one by a creation and an annihilation, so a foam out of a
ladder with a rung on top, or at the bottom, is a foam out of the shorter ladder into one with
the opposite rung, its degree shifted by that of the creation.

## Main results

* `FoamCat.Sl2.vanishes_cons_iff`, `FoamCat.Sl2.vanishes_concat_iff`: vanishing degrees.
* `FoamCat.Sl2.Cyclic.cons`, `FoamCat.Sl2.Cyclic.concat`: degrees with one generator.
* `FoamCat.Sl2.Cyclic.endScalar`: a ladder whose endomorphisms of degree zero have one
  generator has only scalar ones.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {c e : Cell m} {d : ℤ}

/-- A combination of diagrams between ladders with different ends is zero. -/
theorem eq_zero_or_act_eq (hc : c ∈ foamCells x u v) :
    c = 0 ∨ wordAct Rung.act u x = wordAct Rung.act v x := by
  by_cases h : wordAct Rung.act u x = wordAct Rung.act v x
  · exact Or.inr h
  · exact Or.inl (eq_zero_of_mem_cells_of_wordAct_ne hc h)

variable [FoamRelations m]

/-- The foams of degree `d` from `u` to `v` are the multiples of one of them. -/
def Cyclic (x : Option (Labels m)) (u v : List (Rung m)) (d : ℤ) : Prop :=
  ∃ g ∈ cellsDeg x u v d, ∀ c ∈ cellsDeg x u v d, ∃ n : ℤ, c - n • g ∈ foamIdeal x u v

/-- If the endomorphisms of degree zero are the multiples of one of them, they are scalars. -/
theorem Cyclic.endScalar (h : Cyclic x u u 0) : EndScalar x u := by
  obtain ⟨c₀, h₀, hgen⟩ := h
  obtain ⟨l, hl⟩ := hgen 1 (one_mem_cellsDeg x u)
  obtain ⟨k, hk⟩ := hgen (c₀ * c₀) (cellsDeg_of_eq (mul_mem_cellsDeg h₀ h₀) (add_zero 0))
  have hc₀ : c₀ - k • 1 ∈ foamIdeal x u u := by
    have e : c₀ - k • 1 = c₀ * (1 - l • c₀) + l • (c₀ * c₀ - k • c₀) - k • (1 - l • c₀) := by
      simp only [mul_sub, smul_sub, mul_one, mul_smul_comm, smul_smul, mul_comm k l]
      abel
    rw [e]
    exact sub_mem (add_mem (mul_mem_ideal_of_mem_cells' h₀.1 hl) (Submodule.smul_mem _ l hk))
      (Submodule.smul_mem _ k hl)
  intro c hc
  obtain ⟨n, hn⟩ := hgen c hc
  refine ⟨n * k, ?_⟩
  have e : c - (n * k) • 1 = (c - n • c₀) + n • (c₀ - k • 1) := by
    simp only [smul_sub, smul_smul]
    abel
  rw [e]
  exact add_mem hn (Submodule.smul_mem _ n hc₀)

/-- Scalar endomorphisms are cyclic. -/
theorem EndScalar.cyclic (h : EndScalar x u) : Cyclic x u u 0 :=
  ⟨1, one_mem_cellsDeg x u, h⟩

/-- The degree of a cyclic group of foams may be rewritten. -/
theorem Cyclic.of_eq {d' : ℤ} (h : Cyclic x u v d) (e : d = d') : Cyclic x u v d' :=
  e ▸ h

/-- Cyclicity transported along isomorphisms. -/
theorem Cyclic.of_iso {u' v' : List (Rung m)} (h : Cyclic x u' v' d) (hu : LadderIso x u u')
    (hv : LadderIso x v v') : Cyclic x u v d := by
  obtain ⟨g, hg, hgen⟩ := h
  obtain ⟨α, hα, β, hβ, h1, -⟩ := hu
  obtain ⟨α', hα', β', hβ', h1', -⟩ := hv
  refine ⟨α * g * β', cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg hα hg) hβ') (by ring),
    fun c hc => ?_⟩
  obtain ⟨n, hn⟩ := hgen (β * c * α')
    (cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg hβ hc) hα') (by ring))
  refine ⟨n, ?_⟩
  have e : c - n • (α * g * β') = α * (β * c * α' - n • g) * β' -
      ((α * β - 1) * c * (α' * β') + c * (α' * β' - 1)) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  rw [e]
  exact sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα.1 hn) hβ'.1)
    (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells h1 hc.1)
      (mul_mem_cells hα'.1 hβ'.1)) (mul_mem_ideal_of_mem_cells' hc.1 h1'))

/-- Into a split ladder, when the higher summand receives nothing. -/
theorem SplitsTwo.cyclic_to {w : List (Rung m)} (h : SplitsTwo x v w)
    (h1 : Cyclic x u w (d + 1)) (h2 : Vanishes x u w (d - 1)) : Cyclic x u v d := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, -, -, e5⟩ := h
  obtain ⟨g, hg, hgen⟩ := h1
  refine ⟨g * q, cellsDeg_of_eq (mul_mem_cellsDeg hg hq) (by ring), fun c hc => ?_⟩
  obtain ⟨n, hn⟩ := hgen (c * p) (mul_mem_cellsDeg hc hp)
  refine ⟨n, ?_⟩
  have e : c - n • (g * q) = (c * p - n • g) * q + c * p' * q' - c * (p * q + p' * q' - 1) := by
    simp only [mul_sub, mul_add, sub_mul, mul_one, smul_mul_assoc, mul_assoc]
    abel
  rw [e]
  exact sub_mem (add_mem (mul_mem_ideal_of_mem_cells hn hq.1)
    (mul_mem_ideal_of_mem_cells (h2 (cellsDeg_of_eq (mul_mem_cellsDeg hc hp') (by ring))) hq'.1))
    (mul_mem_ideal_of_mem_cells' hc.1 e5)

/-- The shift of the adjunction moving the rung `a` applied over the labels `ℓ`. -/
def unitShift (a : Step m) (ℓ : Labels m) : ℤ := 1 + (ℓ a.target : ℤ) - ℓ a.source

omit [FoamRelations m] in
/-- The degree of a creation is the label difference at the two uprights. -/
theorem degree_create (a : Step m) (ℓ : Labels m) :
    (Piece.create a).degree ℓ = 1 - ((ℓ a.target : ℤ) - ℓ a.source) := by
  rw [← a.gap_signed]
  rfl

omit [FoamRelations m] in
/-- The degree of an annihilation is the label difference at the two uprights. -/
theorem degree_annihilate (a : Step m) (ℓ : Labels m) :
    (Piece.annihilate a).degree ℓ = 1 - ((ℓ a.target : ℤ) - ℓ a.source) := by
  rw [← a.gap_signed]
  rfl

omit [FoamRelations m] in
/-- The labels after a thin rung, at its two uprights. -/
theorem act_single_data {a : Step m} {ℓ ℓ' : Labels m}
    (h : (Rung.single a).act (some ℓ) = some ℓ') :
    (ℓ' a.source : ℤ) = ℓ a.source - 1 ∧ (ℓ' a.target : ℤ) = ℓ a.target + 1 := by
  have hst := a.source_ne_target
  simp only [Rung.act] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [Rung.step, Rung.label] at hc ⊢
  refine ⟨?_, ?_⟩
  · simp only [Function.update_of_ne hst, Function.update_self]
    omega
  · simp [Function.update_self]

variable {a : Step m} {ℓ : Labels m}

/-- Moving the top rung to the other side. -/
def topMate (x : Option (Labels m)) (a : Step m) (u : List (Rung m)) (c : Cell m) : Cell m :=
  foamCell x [] (.create a.reverse) u * PresentedBicategory.whisk ℤ [.single a.reverse] [] c

/-- Moving it back. -/
def topMateBack (x : Option (Labels m)) (a : Step m) (v : List (Rung m)) (c : Cell m) : Cell m :=
  PresentedBicategory.whisk ℤ [.single a] [] c * foamCell x [] (.annihilate a) v

omit [FoamRelations m] in
/-- The ends and the degree of the mate. -/
theorem topMate_mem (hy : wordAct Rung.act u x = some ℓ)
    (hc : c ∈ cellsDeg x (.single a :: u) v d) :
    topMate x a u c ∈ cellsDeg x u (.single a.reverse :: v) (d + unitShift a ℓ) := by
  have h1 : foamCell x [] (.create a.reverse) u ∈
      cellsDeg x u (.single a.reverse :: .single a :: u) (unitShift a ℓ) := by
    refine foamCell_mem_cellsDeg rfl (by simp [Piece.cod]) fun ℓ' hℓ' => ?_
    obtain rfl : ℓ = ℓ' := Option.some.inj (hy.symm.trans hℓ')
    rw [degree_create, a.target_reverse, a.source_reverse, unitShift]
    ring
  have h2 : PresentedBicategory.whisk ℤ [.single a.reverse] [] c ∈
      cellsDeg x ([.single a.reverse] ++ (.single a :: u) ++ [])
        ([.single a.reverse] ++ v ++ []) d :=
    whisk_mem_cellsDeg _ _ hc
  simp only [List.append_nil, List.cons_append, List.nil_append] at h2
  exact cellsDeg_of_eq (mul_mem_cellsDeg h1 h2) (add_comm _ _)

omit [FoamRelations m] in
/-- The ends and the degree of a foam moved back. -/
theorem topMateBack_mem (hy : wordAct Rung.act u x = some ℓ)
    (hc : c ∈ cellsDeg x u (.single a.reverse :: v) (d + unitShift a ℓ)) :
    topMateBack x a v c ∈ cellsDeg x (.single a :: u) v d := by
  rcases eq_zero_or_act_eq hc.1 with h0 | hact
  · rw [topMateBack, h0, map_zero, zero_mul]
    exact zero_mem _
  have h1 : foamCell x [] (.annihilate a) v ∈
      cellsDeg x (.single a :: .single a.reverse :: v) v (-unitShift a ℓ) := by
    refine foamCell_mem_cellsDeg (by simp [Piece.dom]) rfl fun ℓ' hℓ' => ?_
    rw [hy, wordAct_cons, hℓ'] at hact
    obtain ⟨e1, e2⟩ := act_single_data hact.symm
    rw [a.source_reverse] at e1
    rw [a.target_reverse] at e2
    rw [degree_annihilate, unitShift]
    omega
  have h2 : PresentedBicategory.whisk ℤ [.single a] [] c ∈
      cellsDeg x ([.single a] ++ u ++ []) ([.single a] ++ (.single a.reverse :: v) ++ [])
        (d + unitShift a ℓ) :=
    whisk_mem_cellsDeg _ _ hc
  simp only [List.append_nil, List.cons_append, List.nil_append] at h2
  exact cellsDeg_of_eq (mul_mem_cellsDeg h2 h1) (by ring)

/-- Moving up and back changes nothing. -/
theorem topMateBack_topMate (hc : c ∈ foamCells x (.single a :: u) v) :
    topMateBack x a v (topMate x a u c) - c ∈ foamIdeal x (.single a :: u) v := by
  rcases eq_zero_or_act_eq hc with h0 | hact
  · simp [topMate, topMateBack, h0]
  set s := Rung.single a :: u with hs
  have hA : foamCell (wordAct Rung.act s x) [] (.annihilate a) [] ∈
      foamCells (wordAct Rung.act s x) [.single a, .single a.reverse] [] :=
    foamCell_mem_of_eq rfl rfl
  have hx : PresentedBicategory.whisk ℤ [] s
        (foamCell (wordAct Rung.act s x) [] (.annihilate a) []) * c -
      PresentedBicategory.whisk ℤ [.single a, .single a.reverse] [] c *
        PresentedBicategory.whisk ℤ [] v (foamCell (wordAct Rung.act s x) [] (.annihilate a) []) ∈
      foamIdeal x ([.single a, .single a.reverse] ++ s) v := by
    have h := exchange_mem_ideal (R := FoamRelations.rel) hc hA
    rwa [whisk_nil c] at h
  have eu : PresentedBicategory.whisk ℤ [] s
      (foamCell (wordAct Rung.act s x) [] (.annihilate a) []) =
        foamCell x [] (.annihilate a) s := by
    simpa using whisk_foamCell (x := x) [] s [] (.annihilate a) []
  have ev : PresentedBicategory.whisk ℤ [] v
      (foamCell (wordAct Rung.act s x) [] (.annihilate a) []) =
        foamCell x [] (.annihilate a) v := by
    rw [hact]
    simpa using whisk_foamCell (x := x) [] v [] (.annihilate a) []
  rw [eu, ev] at hx
  have hz : foamCell x [.single a] (.create a.reverse) u * foamCell x [] (.annihilate a) s - 1 ∈
      foamIdeal x s s := by
    have h := whisk_mem_ideal (R := FoamRelations.rel) [] u (a := x) (mem_of_isotopy
      (x := wordAct Rung.act u x) (.zigzag_right a ·)
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq (s := [.single a])
        (t := [.single a, .single a.reverse, .single a]) rfl (by simp [Piece.cod]))
        (foamCell_mem_of_eq rfl rfl)) (one_mem_cells _ _)))
    simp only [map_sub, map_mul, map_one, whisk_foamCell] at h
    exact h
  have hC : foamCell x [.single a] (.create a.reverse) u ∈
      foamCells x s ([.single a, .single a.reverse] ++ s) :=
    foamCell_mem_of_eq rfl (by simp [Piece.cod, hs])
  have e1 : PresentedBicategory.whisk ℤ [.single a] [] (foamCell x [] (.create a.reverse) u) =
      foamCell x [.single a] (.create a.reverse) u := by
    simpa using whisk_foamCell (x := x) [Rung.single a] [] [] (.create a.reverse) u
  have e : topMateBack x a v (topMate x a u c) - c =
      -(foamCell x [.single a] (.create a.reverse) u *
          (foamCell x [] (.annihilate a) s * c -
            PresentedBicategory.whisk ℤ [.single a, .single a.reverse] [] c *
              foamCell x [] (.annihilate a) v)) +
        (foamCell x [.single a] (.create a.reverse) u * foamCell x [] (.annihilate a) s - 1) *
          c := by
    rw [topMateBack, topMate, map_mul, whisk_whisk, e1]
    simp only [List.cons_append, List.nil_append]
    noncomm_ring
  rw [e]
  exact add_mem (neg_mem (mul_mem_ideal_of_mem_cells' hC hx)) (mul_mem_ideal_of_mem_cells hz hc)

/-- Moving back and up changes nothing. -/
theorem topMate_topMateBack (hc : c ∈ foamCells x u (.single a.reverse :: v)) :
    topMate x a u (topMateBack x a v c) - c ∈ foamIdeal x u (.single a.reverse :: v) := by
  rcases eq_zero_or_act_eq hc with h0 | hact
  · simp [topMate, topMateBack, h0]
  set t := Rung.single a.reverse :: v with ht
  have hC : foamCell (wordAct Rung.act u x) [] (.create a.reverse) [] ∈
      foamCells (wordAct Rung.act u x) [] [.single a.reverse, .single a] :=
    foamCell_mem_of_eq rfl (by simp [Piece.cod])
  have hx : PresentedBicategory.whisk ℤ [] u
        (foamCell (wordAct Rung.act u x) [] (.create a.reverse) []) *
          PresentedBicategory.whisk ℤ [.single a.reverse, .single a] [] c -
      c * PresentedBicategory.whisk ℤ [] t
        (foamCell (wordAct Rung.act u x) [] (.create a.reverse) []) ∈
      foamIdeal x u ([.single a.reverse, .single a] ++ t) := by
    have h := exchange_mem_ideal (R := FoamRelations.rel) hc hC
    rwa [whisk_nil c] at h
  have eu : PresentedBicategory.whisk ℤ [] u
      (foamCell (wordAct Rung.act u x) [] (.create a.reverse) []) =
        foamCell x [] (.create a.reverse) u := by
    simpa using whisk_foamCell (x := x) [] u [] (.create a.reverse) []
  have et : PresentedBicategory.whisk ℤ [] t
      (foamCell (wordAct Rung.act u x) [] (.create a.reverse) []) =
        foamCell x [] (.create a.reverse) t := by
    rw [hact]
    simpa using whisk_foamCell (x := x) [] t [] (.create a.reverse) []
  rw [eu, et] at hx
  have hz : foamCell x [] (.create a.reverse) t *
      foamCell x [.single a.reverse] (.annihilate a) v - 1 ∈ foamIdeal x t t := by
    have hzig : foamCell (wordAct Rung.act v x) [] (.create a.reverse) [.single a.reverse] *
        foamCell (wordAct Rung.act v x) [.single a.reverse] (.annihilate a) [] - 1 ∈
          foamIdeal (wordAct Rung.act v x) [.single a.reverse] [.single a.reverse] := by
      refine mem_of_isotopy (fun h => ?_) (sub_mem (mul_mem_cells
        (foamCell_mem_of_eq (t := [.single a.reverse, .single a, .single a.reverse]) rfl
          (by simp [Piece.cod])) (foamCell_mem_of_eq rfl rfl)) (one_mem_cells _ _))
      have := IsotopyRelation.zigzag_left (x := wordAct Rung.act v x) a.reverse h
      rwa [foamCell_annihilate_congr a.reverse_reverse] at this
    have h := whisk_mem_ideal (R := FoamRelations.rel) [] v (a := x) hzig
    simp only [map_sub, map_mul, map_one, whisk_foamCell] at h
    exact h
  have hA : foamCell x [.single a.reverse] (.annihilate a) v ∈
      foamCells x ([.single a.reverse, .single a] ++ t) t :=
    foamCell_mem_of_eq rfl rfl
  have e1 : PresentedBicategory.whisk ℤ [.single a.reverse] [] (foamCell x [] (.annihilate a) v) =
      foamCell x [.single a.reverse] (.annihilate a) v := by
    simpa using whisk_foamCell (x := x) [Rung.single a.reverse] [] [] (.annihilate a) v
  have e : topMate x a u (topMateBack x a v c) - c =
      (foamCell x [] (.create a.reverse) u *
          PresentedBicategory.whisk ℤ [.single a.reverse, .single a] [] c -
        c * foamCell x [] (.create a.reverse) t) *
        foamCell x [.single a.reverse] (.annihilate a) v +
      c * (foamCell x [] (.create a.reverse) t *
        foamCell x [.single a.reverse] (.annihilate a) v - 1) := by
    rw [topMateBack, topMate, map_mul, whisk_whisk, e1]
    simp only [List.cons_append, List.nil_append]
    noncomm_ring
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells hx hA) (mul_mem_ideal_of_mem_cells' hc hz)

/-- The mate of what vanishes vanishes. -/
theorem topMate_mem_foamIdeal (hc : c ∈ foamIdeal x (.single a :: u) v) :
    topMate x a u c ∈ foamIdeal x u (.single a.reverse :: v) := by
  have h : PresentedBicategory.whisk ℤ [.single a.reverse] [] c ∈
      foamIdeal x ([.single a.reverse] ++ (.single a :: u) ++ [])
        ([.single a.reverse] ++ v ++ []) := whisk_mem_ideal _ _ hc
  simp only [List.append_nil, List.cons_append, List.nil_append] at h
  exact mul_mem_ideal_of_mem_cells' (foamCell_mem_of_eq rfl (by simp [Piece.cod])) h

/-- What vanishes moved back vanishes. -/
theorem topMateBack_mem_foamIdeal (hc : c ∈ foamIdeal x u (.single a.reverse :: v)) :
    topMateBack x a v c ∈ foamIdeal x (.single a :: u) v := by
  have h : PresentedBicategory.whisk ℤ [.single a] [] c ∈
      foamIdeal x ([.single a] ++ u ++ []) ([.single a] ++ (.single a.reverse :: v) ++ []) :=
    whisk_mem_ideal _ _ hc
  simp only [List.append_nil, List.cons_append, List.nil_append] at h
  exact mul_mem_ideal_of_mem_cells h (foamCell_mem_of_eq (by simp [Piece.dom]) rfl)

/-- A degree is absent out of a ladder with a rung on top exactly when the shifted degree is
absent with the rung moved to the other side. -/
theorem vanishes_cons_iff (hy : wordAct Rung.act u x = some ℓ) :
    Vanishes x (.single a :: u) v d ↔
      Vanishes x u (.single a.reverse :: v) (d + unitShift a ℓ) := by
  constructor
  · intro h c hc
    simpa using neg_mem (sub_mem (topMate_topMateBack hc.1)
      (topMate_mem_foamIdeal (h (topMateBack_mem hy hc))))
  · intro h c hc
    simpa using neg_mem (sub_mem (topMateBack_topMate hc.1)
      (topMateBack_mem_foamIdeal (h (topMate_mem hy hc))))

/-- Cyclicity moved back. -/
theorem Cyclic.cons (hy : wordAct Rung.act u x = some ℓ)
    (h : Cyclic x u (.single a.reverse :: v) (d + unitShift a ℓ)) :
    Cyclic x (.single a :: u) v d := by
  obtain ⟨g, hg, hgen⟩ := h
  refine ⟨topMateBack x a v g, topMateBack_mem hy hg, fun c hc => ?_⟩
  obtain ⟨n, hn⟩ := hgen _ (topMate_mem hy hc)
  refine ⟨n, ?_⟩
  have h' := sub_mem (topMateBack_mem_foamIdeal hn) (topMateBack_topMate hc.1)
  have e : topMateBack x a v (topMate x a u c - n • g) - (topMateBack x a v (topMate x a u c) - c) =
      c - n • topMateBack x a v g := by
    simp only [topMateBack, map_sub, map_zsmul, sub_mul, smul_mul_assoc]
    abel
  rwa [e] at h'

variable {ℓ' : Labels m}

/-- Moving the bottom rung to the other side, seen from the labels `y` above it. -/
def bottomMate (y : Option (Labels m)) (a : Step m) (u : List (Rung m)) (c : Cell m) : Cell m :=
  foamCell y u (.create a) [] * PresentedBicategory.whisk ℤ [] [.single a.reverse] c

/-- Moving it back, seen from the labels `x` below it. -/
def bottomMateBack (x : Option (Labels m)) (a : Step m) (v : List (Rung m)) (c : Cell m) : Cell m :=
  PresentedBicategory.whisk ℤ [] [.single a] c * foamCell x v (.annihilate a.reverse) []

omit [FoamRelations m] in
/-- The labels below a rung from those above it. -/
theorem act_below (h : (Rung.single a).act (some ℓ) = some ℓ') :
    wordAct Rung.act [.single a.reverse] (some ℓ') = some ℓ :=
  act_single_reverse h

omit [FoamRelations m] in
/-- A foam read at the labels below a rung. -/
theorem mem_cellsDeg_below (h : (Rung.single a).act (some ℓ) = some ℓ') {s t : List (Rung m)}
    (hc : c ∈ cellsDeg (some ℓ) s t d) :
    c ∈ cellsDeg (wordAct Rung.act [.single a.reverse] (some ℓ')) s t d := by
  rw [act_below h]
  exact hc

omit [FoamRelations m] in
/-- The ends and the degree of the bottom mate. -/
theorem bottomMate_mem (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hc : c ∈ cellsDeg (some ℓ) (u ++ [.single a]) v d) :
    bottomMate (some ℓ') a u c ∈
      cellsDeg (some ℓ') u (v ++ [.single a.reverse]) (d - unitShift a ℓ) := by
  have h1 : foamCell (some ℓ') u (.create a) [] ∈
      cellsDeg (some ℓ') u (u ++ [.single a, .single a.reverse]) (-unitShift a ℓ) := by
    refine foamCell_mem_cellsDeg (by simp [Piece.dom]) (by simp [Piece.cod]) fun ν hν => ?_
    obtain rfl : ℓ' = ν := Option.some.inj hν
    obtain ⟨e1, e2⟩ := act_single_data h
    rw [degree_create, unitShift]
    omega
  have h2 := whisk_mem_cellsDeg [] [.single a.reverse] (mem_cellsDeg_below h hc)
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at h2
  exact cellsDeg_of_eq (mul_mem_cellsDeg h1 h2) (by ring)

omit [FoamRelations m] in
/-- The ends and the degree of a foam moved back below. -/
theorem bottomMateBack_mem (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hc : c ∈ cellsDeg (some ℓ') u (v ++ [.single a.reverse]) (d - unitShift a ℓ)) :
    bottomMateBack (some ℓ) a v c ∈ cellsDeg (some ℓ) (u ++ [.single a]) v d := by
  have h1 : foamCell (some ℓ) v (.annihilate a.reverse) [] ∈
      cellsDeg (some ℓ) (v ++ [.single a.reverse, .single a]) v (unitShift a ℓ) := by
    refine foamCell_mem_cellsDeg (by simp [Piece.dom]) (by simp [Piece.cod]) fun ν hν => ?_
    obtain rfl : ℓ = ν := Option.some.inj hν
    rw [degree_annihilate, a.target_reverse, a.source_reverse, unitShift]
    ring
  have hc' : c ∈ cellsDeg (wordAct Rung.act [.single a] (some ℓ)) u (v ++ [.single a.reverse])
      (d - unitShift a ℓ) := by
    rw [show wordAct Rung.act [.single a] (some ℓ) = some ℓ' from h]
    exact hc
  have h2 := whisk_mem_cellsDeg [] [.single a] hc'
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at h2
  exact cellsDeg_of_eq (mul_mem_cellsDeg h2 h1) (by ring)

/-- Moving below and back changes nothing. -/
theorem bottomMateBack_bottomMate (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hc : c ∈ foamCells (some ℓ) (u ++ [.single a]) v) :
    bottomMateBack (some ℓ) a v (bottomMate (some ℓ') a u c) - c ∈
      foamIdeal (some ℓ) (u ++ [.single a]) v := by
  have hA : foamCell (some ℓ) [] (.annihilate a.reverse) [] ∈
      foamCells (some ℓ) [.single a.reverse, .single a] [] :=
    foamCell_mem_of_eq (by simp [Piece.dom]) rfl
  have hw : wordAct Rung.act [.single a.reverse, .single a] (some ℓ) = some ℓ := by
    show (Rung.single a.reverse).act ((Rung.single a).act (some ℓ)) = some ℓ
    rw [h]
    exact act_single_reverse h
  have hc' : c ∈ foamCells (wordAct Rung.act [.single a.reverse, .single a] (some ℓ))
      (u ++ [.single a]) v := by
    rw [hw]
    exact hc
  have hx := exchange_mem_ideal (R := FoamRelations.rel) hA hc'
  rw [whisk_nil c] at hx
  have eA : ∀ p : List (Rung m), PresentedBicategory.whisk ℤ p []
      (foamCell (some ℓ) [] (.annihilate a.reverse) []) =
        foamCell (some ℓ) p (.annihilate a.reverse) [] := fun p => by
    simpa using whisk_foamCell (x := some ℓ) p [] [] (.annihilate a.reverse) []
  rw [eA, eA] at hx
  have hx' : PresentedBicategory.whisk ℤ [] [.single a.reverse, .single a] c *
        foamCell (some ℓ) v (.annihilate a.reverse) [] -
      foamCell (some ℓ) (u ++ [.single a]) (.annihilate a.reverse) [] * c ∈
      foamIdeal (some ℓ) ((u ++ [.single a]) ++ [.single a.reverse, .single a]) v := by
    simp only [List.append_nil] at hx
    exact hx
  have hC : foamCell (some ℓ) u (.create a) [.single a] ∈ foamCells (some ℓ) (u ++ [.single a])
      ((u ++ [.single a]) ++ [.single a.reverse, .single a]) :=
    foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])
  have hz : foamCell (some ℓ) u (.create a) [.single a] *
      foamCell (some ℓ) (u ++ [.single a]) (.annihilate a.reverse) [] - 1 ∈
        foamIdeal (some ℓ) (u ++ [.single a]) (u ++ [.single a]) := by
    have h' := whisk_mem_ideal (R := FoamRelations.rel) u [] (a := some ℓ) (mem_of_isotopy
      (x := some ℓ) (.zigzag_left a ·)
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq (s := [.single a])
        (t := [.single a, .single a.reverse, .single a]) rfl (by simp [Piece.cod]))
        (foamCell_mem_of_eq (by simp [Piece.dom]) rfl)) (one_mem_cells _ _)))
    have e1 := whisk_foamCell (x := some ℓ) u [] [] (.create a) [.single a]
    have e2 := whisk_foamCell (x := some ℓ) u [] [.single a] (.annihilate a.reverse) []
    simp only [wordAct_nil, List.append_nil] at e1 e2 h'
    rw [map_sub, map_mul, map_one, e1, e2] at h'
    exact h'
  have e1 : PresentedBicategory.whisk ℤ [] [.single a] (foamCell (some ℓ') u (.create a) []) =
      foamCell (some ℓ) u (.create a) [.single a] := by
    have := whisk_foamCell (x := some ℓ) [] [Rung.single a] u (.create a) []
    rw [show wordAct Rung.act [.single a] (some ℓ) = some ℓ' from h] at this
    simpa using this
  have e : bottomMateBack (some ℓ) a v (bottomMate (some ℓ') a u c) - c =
      foamCell (some ℓ) u (.create a) [.single a] *
          (PresentedBicategory.whisk ℤ [] [.single a.reverse, .single a] c *
              foamCell (some ℓ) v (.annihilate a.reverse) [] -
            foamCell (some ℓ) (u ++ [.single a]) (.annihilate a.reverse) [] * c) +
        (foamCell (some ℓ) u (.create a) [.single a] *
          foamCell (some ℓ) (u ++ [.single a]) (.annihilate a.reverse) [] - 1) * c := by
    rw [bottomMateBack, bottomMate, map_mul, whisk_whisk, e1]
    simp only [List.cons_append, List.nil_append]
    noncomm_ring
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells' hC hx') (mul_mem_ideal_of_mem_cells hz hc)

/-- Moving back and below changes nothing. -/
theorem bottomMate_bottomMateBack (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hc : c ∈ foamCells (some ℓ') u (v ++ [.single a.reverse])) :
    bottomMate (some ℓ') a u (bottomMateBack (some ℓ) a v c) - c ∈
      foamIdeal (some ℓ') u (v ++ [.single a.reverse]) := by
  have hC : foamCell (some ℓ') [] (.create a) [] ∈
      foamCells (some ℓ') [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hc' : c ∈ foamCells (wordAct Rung.act [] (some ℓ')) u (v ++ [.single a.reverse]) := hc
  have hx := exchange_mem_ideal (R := FoamRelations.rel) hC hc'
  rw [whisk_nil c] at hx
  have eC : ∀ p : List (Rung m), PresentedBicategory.whisk ℤ p []
      (foamCell (some ℓ') [] (.create a) []) = foamCell (some ℓ') p (.create a) [] := fun p => by
    simpa using whisk_foamCell (x := some ℓ') p [] [] (.create a) []
  rw [eC, eC] at hx
  have hx' : c * foamCell (some ℓ') (v ++ [.single a.reverse]) (.create a) [] -
      foamCell (some ℓ') u (.create a) [] *
        PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse] c ∈
      foamIdeal (some ℓ') u ((v ++ [.single a.reverse]) ++ [.single a, .single a.reverse]) := by
    simp only [List.append_nil] at hx
    exact hx
  have hA : foamCell (some ℓ') v (.annihilate a.reverse) [.single a.reverse] ∈
      foamCells (some ℓ') ((v ++ [.single a.reverse]) ++ [.single a, .single a.reverse])
        (v ++ [.single a.reverse]) :=
    foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])
  have hz : foamCell (some ℓ') (v ++ [.single a.reverse]) (.create a) [] *
      foamCell (some ℓ') v (.annihilate a.reverse) [.single a.reverse] - 1 ∈
        foamIdeal (some ℓ') (v ++ [.single a.reverse]) (v ++ [.single a.reverse]) := by
    have hzig : foamCell (some ℓ') [.single a.reverse] (.create a) [] *
        foamCell (some ℓ') [] (.annihilate a.reverse) [.single a.reverse] - 1 ∈
          foamIdeal (some ℓ') [.single a.reverse] [.single a.reverse] := by
      refine mem_of_isotopy (fun h => ?_) (sub_mem (mul_mem_cells
        (foamCell_mem_of_eq (t := [.single a.reverse, .single a, .single a.reverse]) rfl rfl)
        (foamCell_mem_of_eq (by simp [Piece.dom]) rfl)) (one_mem_cells _ _))
      have := IsotopyRelation.zigzag_right (x := some ℓ') a.reverse h
      rwa [foamCell_create_congr a.reverse_reverse] at this
    have h' := whisk_mem_ideal (R := FoamRelations.rel) v [] (a := some ℓ') hzig
    have e1 := whisk_foamCell (x := some ℓ') v [] [.single a.reverse] (.create a) []
    have e2 := whisk_foamCell (x := some ℓ') v [] [] (.annihilate a.reverse) [.single a.reverse]
    simp only [wordAct_nil, List.append_nil] at e1 e2 h'
    rw [map_sub, map_mul, map_one, e1, e2] at h'
    exact h'
  have e1 : PresentedBicategory.whisk ℤ [] [.single a.reverse]
      (foamCell (some ℓ) v (.annihilate a.reverse) []) =
        foamCell (some ℓ') v (.annihilate a.reverse) [.single a.reverse] := by
    have := whisk_foamCell (x := some ℓ') [] [Rung.single a.reverse] v (.annihilate a.reverse) []
    rw [act_below h] at this
    simpa using this
  have e : bottomMate (some ℓ') a u (bottomMateBack (some ℓ) a v c) - c =
      -(c * foamCell (some ℓ') (v ++ [.single a.reverse]) (.create a) [] -
          foamCell (some ℓ') u (.create a) [] *
            PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse] c) *
        foamCell (some ℓ') v (.annihilate a.reverse) [.single a.reverse] +
      c * (foamCell (some ℓ') (v ++ [.single a.reverse]) (.create a) [] *
        foamCell (some ℓ') v (.annihilate a.reverse) [.single a.reverse] - 1) := by
    rw [bottomMateBack, bottomMate, map_mul, whisk_whisk, e1]
    simp only [List.cons_append, List.nil_append]
    noncomm_ring
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells (neg_mem hx') hA) (mul_mem_ideal_of_mem_cells' hc hz)

/-- The bottom mate of what vanishes vanishes. -/
theorem bottomMate_mem_foamIdeal (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hc : c ∈ foamIdeal (some ℓ) (u ++ [.single a]) v) :
    bottomMate (some ℓ') a u c ∈ foamIdeal (some ℓ') u (v ++ [.single a.reverse]) := by
  have h' := whisk_right_mem_of_act (act_below h) hc
  simp only [List.append_assoc, List.singleton_append] at h'
  exact mul_mem_ideal_of_mem_cells'
    (foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])) h'

/-- What vanishes moved back below vanishes. -/
theorem bottomMateBack_mem_foamIdeal (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hc : c ∈ foamIdeal (some ℓ') u (v ++ [.single a.reverse])) :
    bottomMateBack (some ℓ) a v c ∈ foamIdeal (some ℓ) (u ++ [.single a]) v := by
  have hw : wordAct Rung.act [.single a] (some ℓ) = some ℓ' := h
  have h' := whisk_right_mem_of_act hw hc
  simp only [List.append_assoc, List.singleton_append] at h'
  exact mul_mem_ideal_of_mem_cells h'
    (foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod]))

/-- A degree is absent out of a ladder with a rung at the bottom exactly when the shifted degree
is absent with the rung moved to the other side. -/
theorem vanishes_concat_iff (h : (Rung.single a).act (some ℓ) = some ℓ') :
    Vanishes (some ℓ) (u ++ [.single a]) v d ↔
      Vanishes (some ℓ') u (v ++ [.single a.reverse]) (d - unitShift a ℓ) := by
  constructor
  · intro hv c hc
    simpa using neg_mem (sub_mem (bottomMate_bottomMateBack h hc.1)
      (bottomMate_mem_foamIdeal h (hv (bottomMateBack_mem h hc))))
  · intro hv c hc
    simpa using neg_mem (sub_mem (bottomMateBack_bottomMate h hc.1)
      (bottomMateBack_mem_foamIdeal h (hv (bottomMate_mem h hc))))

/-- Cyclicity moved back below. -/
theorem Cyclic.concat (h : (Rung.single a).act (some ℓ) = some ℓ')
    (hcy : Cyclic (some ℓ') u (v ++ [.single a.reverse]) (d - unitShift a ℓ)) :
    Cyclic (some ℓ) (u ++ [.single a]) v d := by
  obtain ⟨g, hg, hgen⟩ := hcy
  refine ⟨bottomMateBack (some ℓ) a v g, bottomMateBack_mem h hg, fun c hc => ?_⟩
  obtain ⟨n, hn⟩ := hgen _ (bottomMate_mem h hc)
  refine ⟨n, ?_⟩
  have h' := sub_mem (bottomMateBack_mem_foamIdeal h hn) (bottomMateBack_bottomMate h hc.1)
  have e : bottomMateBack (some ℓ) a v (bottomMate (some ℓ') a u c - n • g) -
      (bottomMateBack (some ℓ) a v (bottomMate (some ℓ') a u c) - c) =
        c - n • bottomMateBack (some ℓ) a v g := by
    simp only [bottomMateBack, map_sub, map_zsmul, sub_mul, smul_mul_assoc]
    abel
  rwa [e] at h'

end FoamCat.Sl2
