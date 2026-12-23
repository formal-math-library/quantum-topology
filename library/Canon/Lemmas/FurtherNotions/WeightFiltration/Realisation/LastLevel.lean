/-
The realisation of a truncated semi-simplicial space, from that of the levels before the last one.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Space

/-!
# Attaching the last level

The realisation of a semi-simplicial space with the levels `0, …, s` arises from that of the levels
below `s` by attaching `D_s × Δ^s` along `D_s × ∂Δ^s`.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace.incl`: the realisation of the levels below the last
  one, in the realisation.
* `FurtherNotions.WeightFiltration.TruncatedSpace.lastCell`: the simplices of the last level.

## Main results

* `FurtherNotions.WeightFiltration.TruncatedSpace.isClosedEmbedding_incl`: the first one is a closed
  subspace.
* `FurtherNotions.WeightFiltration.TruncatedSpace.isQuotientMap_incl_lastCell`: the realisation is
  obtained from it by attaching the last level.
-/

open Topology Set

universe u

namespace FurtherNotions.WeightFiltration

/-- The identity of two faces of two faces, on the vertices. -/
theorem succAbove_comp_succAbove {p : ℕ} {i j : Fin (p + 2)} (h : i ≤ j) :
    i.castSucc.succAbove ∘ j.succAbove = j.succ.succAbove ∘ i.succAbove := by
  funext k
  apply Fin.ext
  have h' : i.val ≤ j.val := h
  simp only [Function.comp_apply, succAbove_val, Fin.val_castSucc, Fin.val_succ,
    ChainFactorization.EilenbergZilber.EZ.skp]
  split_ifs <;> omega

namespace TruncatedSpace

noncomputable section

variable {s : ℕ} (D : TruncatedSpace.{u} (s + 1))

/-- The levels below the last one. -/
@[reducible] def init : TruncatedSpace.{u} s := D.firstLevels s.le_succ

/-- The realisation of the levels below the last one, in the realisation. -/
def incl : C(D.init.Realisation, D.Realisation) := (D.firstLevelsHom s.le_succ).realisation

/-- The simplices of the last level. -/
def lastCell : C(D.obj ⟨s, Nat.lt_succ_self s⟩ × stdSimplex ℝ (Fin (s + 1)), D.Realisation) :=
  D.cell s (Nat.lt_succ_self s)

/-- The simplices of two faces agree where the faces meet, for ordered faces. -/
theorem cell_face_eq_of_lt {p : ℕ} (hp : p + 1 < s + 1) (x : D.obj ⟨p + 1, hp⟩) {i j : Fin (p + 2)}
    (hij : i < j) {t t' : stdSimplex ℝ (Fin (p + 1))}
    (h : simplexMap i.succAbove t = simplexMap j.succAbove t') :
    D.init.cell p (Nat.lt_of_succ_lt_succ hp) (D.face p hp i x, t) =
      D.init.cell p (Nat.lt_of_succ_lt_succ hp) (D.face p hp j x, t') := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last _)).ne
  have hij' : i ≤ j := Fin.castSucc_lt_succ_iff.1 hij
  have hj : t j = 0 := by
    rw [← simplexMap_apply (f := i.castSucc.succAbove) Fin.succAbove_right_injective, h,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hij')]
    exact simplexMap_apply_of_ne (fun k => Fin.succAbove_ne j.succ k) t'
  have hi : t' i = 0 := by
    rw [← simplexMap_apply (f := j.succ.succAbove) Fin.succAbove_right_injective, ← h,
      Fin.succAbove_of_castSucc_lt _ _ hij]
    exact simplexMap_apply_of_ne (fun k => Fin.succAbove_ne i.castSucc k) t
  rcases p with _ | p
  · have h1 := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_one, ← Fin.fin_one_eq_zero j, hj] at h1
    exact absurd h1 zero_ne_one
  obtain ⟨t, rfl⟩ := exists_simplexMap_succAbove hj
  obtain ⟨t', rfl⟩ := exists_simplexMap_succAbove hi
  have h2 : t = t' := by
    refine simplexMap_injective (f := j.succ.succAbove ∘ i.succAbove)
      (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective) ?_
    conv_lhs => rw [← succAbove_comp_succAbove hij']
    rw [← simplexMap_comp, ← simplexMap_comp]
    exact h
  rw [D.init.cell_face (Nat.lt_of_succ_lt_succ hp), D.init.cell_face (Nat.lt_of_succ_lt_succ hp),
    ← h2, D.face_face p hp i j hij']

/-- The simplices of two faces agree where the faces meet. -/
theorem cell_face_eq {p : ℕ} (hp : p + 1 < s + 1) (x : D.obj ⟨p + 1, hp⟩) {i j : Fin (p + 2)}
    {t t' : stdSimplex ℝ (Fin (p + 1))}
    (h : simplexMap i.succAbove t = simplexMap j.succAbove t') :
    D.init.cell p (Nat.lt_of_succ_lt_succ hp) (D.face p hp i x, t) =
      D.init.cell p (Nat.lt_of_succ_lt_succ hp) (D.face p hp j x, t') := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact D.cell_face_eq_of_lt hp x hij h
  · rw [simplexMap_injective Fin.succAbove_right_injective h]
  · exact (D.cell_face_eq_of_lt hp x hij h.symm).symm

/-! ### Normal forms -/

/-- The cells below the last level, among all cells. -/
def inclCells (u : D.init.Cells) : D.Cells := ⟨u.1.castSucc, u.2⟩

/-- A point of the lower levels, from its place among all cells. -/
theorem mk_eq_cell {w : D.init.Cells} {p : ℕ} (hp : p < s)
    {y : D.obj ⟨p, hp.trans s.lt_succ_self⟩ × stdSimplex ℝ (Fin (p + 1))}
    (h : D.inclCells w = ⟨⟨p, hp.trans s.lt_succ_self⟩, y⟩) :
    (Quot.mk _ w : D.init.Realisation) = D.init.cell p hp y := by
  obtain ⟨⟨q, hq⟩, z⟩ := w
  obtain rfl : q = p := congrArg (fun u => u.1.1) h
  obtain rfl : z = y := eq_of_heq (Sigma.mk.inj h).2
  rfl

/-- The point `u` is, or lies on a face glued to, the point `w` below the last level. -/
def Reaches (u : D.Cells) (w : D.init.Cells) : Prop :=
  u = D.inclCells w ∨ D.Glue u (D.inclCells w)

variable {D}

/-- The points below the last level that a point reaches are glued to each other. -/
theorem mk_eq_of_reaches {u : D.Cells} {w w' : D.init.Cells} (h : D.Reaches u w)
    (h' : D.Reaches u w') : (Quot.mk _ w : D.init.Realisation) = Quot.mk _ w' := by
  have key : ∀ {w w' : D.init.Cells}, D.Glue (D.inclCells w) (D.inclCells w') →
      (Quot.mk _ w : D.init.Realisation) = Quot.mk _ w' := by
    rintro ⟨⟨q, hq⟩, z⟩ w' ⟨p, hp, i, x, t, h1, h2⟩
    obtain rfl : q = p + 1 := congrArg (fun u => u.1.1) h1
    rw [D.mk_eq_cell hq h1, D.mk_eq_cell (Nat.lt_of_succ_lt hq) h2]
    exact D.init.cell_face hq i x t
  rcases h with rfl | h <;> rcases h' with h' | h'
  · obtain ⟨⟨p, hp⟩, y⟩ := w'
    exact D.mk_eq_cell hp h'
  · exact key h'
  · rw [h'] at h
    exact (key h).symm
  · obtain ⟨p, hp, i, x, t, rfl, h1⟩ := h
    obtain ⟨p', hp', i', x', t', h2, h3⟩ := h'
    obtain rfl : p = p' := Nat.succ_injective (congrArg (fun u => u.1.1) h2)
    have h4 := eq_of_heq (Sigma.mk.inj h2).2
    obtain rfl : x = x' := congrArg Prod.fst h4
    rw [D.mk_eq_cell (Nat.lt_of_succ_lt_succ hp) h1, D.mk_eq_cell (Nat.lt_of_succ_lt_succ hp) h3]
    exact D.cell_face_eq hp x (congrArg Prod.snd h4)

open Classical in
/-- The point below the last level that a point of the cells reaches, or the point itself. -/
def normalForm (u : D.Cells) : D.init.Realisation ⊕ D.Cells :=
  if h : ∃ w, D.Reaches u w then Sum.inl (Quot.mk _ h.choose) else Sum.inr u

/-- The normal form of a point that reaches a point below the last level. -/
theorem normalForm_of_reaches {u : D.Cells} {w : D.init.Cells} (h : D.Reaches u w) :
    normalForm u = Sum.inl (Quot.mk _ w) := by
  have h' : ∃ w, D.Reaches u w := ⟨w, h⟩
  rw [normalForm, dif_pos h', mk_eq_of_reaches h'.choose_spec h]

/-- Points that are glued have the same normal form. -/
theorem normalForm_eq_of_glue {u v : D.Cells} (h : D.Glue u v) : normalForm u = normalForm v := by
  obtain ⟨p, hp, i, x, t, hu, rfl⟩ := id h
  have hv : D.inclCells ⟨⟨p, Nat.lt_of_succ_lt_succ hp⟩, D.face p hp i x, t⟩ =
    ⟨⟨p, Nat.lt_of_succ_lt hp⟩, D.face p hp i x, t⟩ := rfl
  rw [normalForm_of_reaches (Or.inr (hv ▸ h)), normalForm_of_reaches (Or.inl hv.symm)]

variable (D) in
/-- The normal form of a point of the realisation. -/
def normalFormMap : D.Realisation → D.init.Realisation ⊕ D.Cells :=
  Quot.lift normalForm fun _ _ => normalForm_eq_of_glue

/-- The normal form of a point below the last level is that point. -/
theorem normalFormMap_incl (y : D.init.Realisation) : D.normalFormMap (D.incl y) = Sum.inl y := by
  obtain ⟨w, rfl⟩ := Quot.mk_surjective y
  exact normalForm_of_reaches (Or.inl rfl)

variable (D) in
/-- The lower levels are not identified further in the realisation. -/
theorem incl_injective : Function.Injective D.incl := fun y y' h => by
  have h1 := congrArg D.normalFormMap h
  rw [normalFormMap_incl, normalFormMap_incl] at h1
  exact Sum.inl_injective h1

/-! ### The last level -/

/-- An inner point of a simplex of the last level is its own normal form. -/
theorem normalFormMap_lastCell {x : D.obj ⟨s, s.lt_succ_self⟩ × stdSimplex ℝ (Fin (s + 1))}
    (hx : x ∉ boundary _ s) :
    D.normalFormMap (D.lastCell x) = Sum.inr ⟨⟨s, s.lt_succ_self⟩, x⟩ := by
  refine dif_neg ?_
  rintro ⟨w, h | ⟨p, hp, i, y, t, h, -⟩⟩
  · exact absurd (congrArg (fun u => u.1.1) h) w.1.2.ne'
  · obtain rfl : s = p + 1 := congrArg (fun u => u.1.1) h
    obtain rfl := eq_of_heq (Sigma.mk.inj h).2
    exact hx ⟨i, simplexMap_apply_of_ne (fun k => Fin.succAbove_ne i k) t⟩

variable (D) in
/-- A simplex of the last level meets the lower levels in its boundary. -/
theorem lastCell_mem_range_iff (x : D.obj ⟨s, s.lt_succ_self⟩ × stdSimplex ℝ (Fin (s + 1))) :
    D.lastCell x ∈ range D.incl ↔ x ∈ boundary _ s := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hx
    have h := congrArg D.normalFormMap hy
    rw [normalFormMap_incl, normalFormMap_lastCell hx] at h
    cases h
  · rcases s with _ | s
    · rw [boundary_zero]
      exact fun h => h.elim
    · rintro ⟨i, hi⟩
      obtain ⟨t, ht⟩ := exists_simplexMap_succAbove hi
      refine ⟨D.init.cell s s.lt_succ_self (D.face s (s + 1).lt_succ_self i x.1, t), ?_⟩
      have h := D.cell_face (s + 1).lt_succ_self i x.1 t
      rw [ht] at h
      exact h.symm

/-- The inner points of the simplices of the last level are not identified. -/
theorem lastCell_eq_imp {x x' : D.obj ⟨s, s.lt_succ_self⟩ × stdSimplex ℝ (Fin (s + 1))}
    (h : D.lastCell x = D.lastCell x') : x = x' ∨ (x ∈ boundary _ s ∧ x' ∈ boundary _ s) := by
  by_cases hx : x ∈ boundary _ s
  · refine Or.inr ⟨hx, ?_⟩
    rwa [← D.lastCell_mem_range_iff, ← h, D.lastCell_mem_range_iff]
  · have hx' : x' ∉ boundary _ s := by
      rwa [← D.lastCell_mem_range_iff, ← h, D.lastCell_mem_range_iff]
    have h1 := congrArg D.normalFormMap h
    rw [normalFormMap_lastCell hx, normalFormMap_lastCell hx'] at h1
    exact Or.inl (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h1)).2)

variable (D) in
/-- The realisation of the levels below the last one is a closed subspace of the realisation. -/
theorem isClosedEmbedding_incl : IsClosedEmbedding D.incl := by
  refine .of_continuous_injective_isClosedMap D.incl.continuous D.incl_injective fun C hC => ?_
  refine D.isClosed_of_forall fun p hp => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | rfl
  · change IsClosed (D.init.cell p hp' ⁻¹' (D.incl ⁻¹' (D.incl '' C)))
    rw [preimage_image_eq C D.incl_injective]
    exact hC.preimage (D.init.cell p hp').continuous
  change IsClosed (D.lastCell ⁻¹' (D.incl '' C))
  rcases p with _ | s
  · convert isClosed_empty
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨y, -, hy⟩
    have h1 := (D.lastCell_mem_range_iff x).1 ⟨y, hy⟩
    rw [boundary_zero] at h1
    exact h1
  · have hs := (s + 1).lt_succ_self
    have h1 : D.lastCell ⁻¹' (D.incl '' C) = ⋃ i : Fin (s + 2),
        Prod.map id (simplexMap i.succAbove) ''
          {z | D.init.cell s s.lt_succ_self (D.face s hs i z.1, z.2) ∈ C} := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨i, hi⟩ := (D.lastCell_mem_range_iff x).1 ⟨y, h⟩
        obtain ⟨t, ht⟩ := exists_simplexMap_succAbove hi
        refine ⟨i, (x.1, t), ?_, Prod.ext rfl ht⟩
        have h2 : D.incl y = D.incl (D.init.cell s s.lt_succ_self (D.face s hs i x.1, t)) := by
          refine h.trans (Eq.trans ?_ (D.cell_face hs i x.1 t))
          rw [ht]
          rfl
        change D.init.cell s s.lt_succ_self (D.face s hs i x.1, t) ∈ C
        rwa [← D.incl_injective h2]
      · rintro ⟨i, z, hz, rfl⟩
        exact ⟨_, hz, (D.cell_face hs i z.1 z.2).symm⟩
    rw [h1]
    refine isClosed_iUnion_of_finite fun i => ?_
    refine (IsClosedEmbedding.id.prodMap
      (isClosedEmbedding_simplexMap Fin.succAbove_right_injective)).isClosedMap _ ?_
    exact hC.preimage ((D.init.cell s s.lt_succ_self).comp
      ((D.face s hs i).prodMap (ContinuousMap.id _))).continuous

variable (D) in
/-- The realisation is obtained by attaching the last level. -/
theorem isQuotientMap_incl_lastCell :
    IsQuotientMap (Sum.elim (Subtype.val : ↥(range D.incl) → _) D.lastCell) := by
  have hc : Continuous (Sum.elim (Subtype.val : ↥(range D.incl) → _) D.lastCell) :=
    continuous_subtype_val.sumElim D.lastCell.continuous
  rw [isQuotientMap_iff, isCoinducing_iff, and_comm]
  refine ⟨?_, fun U => ⟨fun hU => D.isOpen_of_forall fun p hp => ?_, fun hU => hU.preimage hc⟩⟩
  · intro y
    obtain ⟨p, hp, x, rfl⟩ := D.exists_cell_eq y
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | rfl
    · exact ⟨Sum.inl ⟨_, D.init.cell p hp' x, rfl⟩, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  · obtain ⟨h1, h2⟩ := isOpen_sum_iff.1 hU
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | rfl
    · exact h1.preimage (f := fun x => (⟨_, D.init.cell p hp' x, rfl⟩ : ↥(range D.incl)))
        ((D.incl.continuous.comp (D.init.cell p hp').continuous).subtype_mk _)
    · exact h2

end

end TruncatedSpace

end FurtherNotions.WeightFiltration
