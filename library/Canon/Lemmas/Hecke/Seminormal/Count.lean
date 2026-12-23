import Canon.Lemmas.Hecke.Seminormal.Module
import Canon.Lemmas.Young.Count
import Canon.Lemmas.Young.StandardSwap

/-!
# The number of standard tableaux of a Young diagram

A standard filling of the cells of a Young diagram `μ` with `m` entries
(`HeckeAlgebraB.Seminormal.Std μ.cells m`) is the same thing as a standard tableau with `m` cells
and shape `μ`, recorded as a standard sequence of cells (`YoungDiagram.Std`): a sequence of
distinct cells is standard exactly when it is a standard filling of the set of its cells
(`isStd_of_isStdSeq`, `IsStd.isStdSeq`). The correspondence `stdEquiv` carries the count of
standard tableaux over to the standard fillings:

* `natCard_std`: a diagram `μ` with `m` boxes has `YoungDiagram.numStandard μ` standard fillings;
* `sum_sq_card_std`: the squares of these numbers, over the diagrams with `m` boxes, add up to
  `m!`;
* `nonempty_std`: every Young diagram has a standard filling;
* `initEquiv`: the branching bijection, removing the largest entry of a standard filling of a
  diagram with `m + 1` boxes.
-/

namespace YoungDiagram

/-- Every Young diagram has a standard tableau: the number of them is positive. -/
theorem numStandard_pos (μ : YoungDiagram) : 0 < numStandard μ := by
  induction hm : μ.card using Nat.strong_induction_on generalizing μ with
  | _ m ih =>
    by_cases hμ : μ = ⊥
    · rw [hμ, numStandard_bot]
      exact Nat.one_pos
    · have hne : μ.cells.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact fun h => hμ (YoungDiagram.ext h)
      obtain ⟨c, hc⟩ := μ.cells.exists_maximal hne
      have h₁ : (c.1 + 1, c.2) ∉ μ := fun h => by
        have := hc.2 ((mem_cells _).mpr h) (Prod.le_def.mpr ⟨Nat.le_succ _, le_rfl⟩)
        exact absurd (Prod.le_def.mp this).1 (Nat.not_succ_le_self _)
      have h₂ : (c.1, c.2 + 1) ∉ μ := fun h => by
        have := hc.2 ((mem_cells _).mpr h) (Prod.le_def.mpr ⟨le_rfl, Nat.le_succ _⟩)
        exact absurd (Prod.le_def.mp this).2 (Nat.not_succ_le_self _)
      have hcard : μ.card = (μ.eraseCell c h₁ h₂).card + 1 :=
        (Finset.card_erase_add_one hc.1).symm
      have hmem : μ.eraseCell c h₁ h₂ ∈ μ.lowerCovers :=
        mem_lowerCovers.mpr ⟨cells_subset_iff.mp (Finset.erase_subset _ _), hcard⟩
      rw [numStandard_eq_sum hμ]
      exact lt_of_lt_of_le (ih _ (by omega) _ rfl)
        (Finset.single_le_sum (f := numStandard) (fun _ _ => Nat.zero_le _) hmem)

end YoungDiagram

namespace HeckeAlgebraB

namespace Seminormal

variable {m : ℕ}

/-- A standard sequence of cells is a standard filling of the set of its cells. -/
theorem isStd_of_isStdSeq {t : Fin m → ℕ × ℕ} (h : YoungDiagram.IsStdSeq t) :
    IsStd (Finset.univ.image t) t :=
  ⟨⟨h.1, fun c => by simp⟩, fun _ _ hij => h.le_of_le hij⟩

/-- The cells of a filling of `D` are those of `D`. -/
theorem IsFilling.image_eq {D : Finset (ℕ × ℕ)} {t : Fin m → ℕ × ℕ} (h : IsFilling D t) :
    Finset.univ.image t = D := by
  ext c
  rw [h.mem_iff]
  simp

/-- A standard filling of a Young diagram is a standard sequence of cells: the upper and the
left neighbour of each cell come earlier. -/
theorem IsStd.isStdSeq {μ : YoungDiagram} {t : Fin m → ℕ × ℕ} (h : IsStd μ.cells t) :
    YoungDiagram.IsStdSeq t := by
  refine ⟨h.injective, fun j hj => ?_, fun j hj => ?_⟩
  · have hle : ((t j).1 - 1, (t j).2) ≤ t j := Prod.le_def.mpr ⟨Nat.sub_le _ _, le_rfl⟩
    obtain ⟨i, hi⟩ := (h.mem_iff _).1 (μ.isLowerSet hle (h.mem j))
    refine ⟨i, lt_of_le_of_ne (h.mono i j (hi ▸ hle)) ?_, hi⟩
    rintro rfl
    have := congrArg Prod.fst hi
    simp only at this
    omega
  · have hle : ((t j).1, (t j).2 - 1) ≤ t j := Prod.le_def.mpr ⟨le_rfl, Nat.sub_le _ _⟩
    obtain ⟨i, hi⟩ := (h.mem_iff _).1 (μ.isLowerSet hle (h.mem j))
    refine ⟨i, lt_of_le_of_ne (h.mono i j (hi ▸ hle)) ?_, hi⟩
    rintro rfl
    have := congrArg Prod.snd hi
    simp only at this
    omega

/-- The standard fillings of a Young diagram `μ` with `m` entries are the standard tableaux with
`m` cells and shape `μ`: both record the cell of each entry. -/
def stdEquiv (μ : YoungDiagram) (m : ℕ) :
    Std μ.cells m ≃ {T : YoungDiagram.Std m // T.shape = μ} where
  toFun t := ⟨⟨t.1, t.2.isStdSeq⟩, YoungDiagram.ext t.2.image_eq⟩
  invFun T := ⟨T.1.box, by
    have h := isStd_of_isStdSeq T.1.isStdSeq
    have h2 : Finset.univ.image T.1.box = μ.cells := congrArg YoungDiagram.cells T.2
    rwa [h2] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence `stdEquiv` keeps the cell of each entry. -/
@[simp]
theorem stdEquiv_box (μ : YoungDiagram) (t : Std μ.cells m) :
    (stdEquiv μ m t).1.box = t.1 :=
  rfl

/-- The correspondence `stdEquiv` keeps the cell of each entry. -/
@[simp]
theorem coe_stdEquiv_symm (μ : YoungDiagram) (T : {T : YoungDiagram.Std m // T.shape = μ}) :
    ((stdEquiv μ m).symm T).1 = T.1.box :=
  rfl

/-- A Young diagram `μ` with `m` boxes has `YoungDiagram.numStandard μ` standard fillings. -/
theorem natCard_std {μ : YoungDiagram} (h : μ.card = m) :
    Nat.card (Std μ.cells m) = YoungDiagram.numStandard μ := by
  rw [Nat.card_congr (stdEquiv μ m), YoungDiagram.Std.card_shape_eq_of_card h]

/-- The squares of the numbers of standard fillings of the Young diagrams with `m` boxes add up
to `m!`. -/
theorem sum_sq_card_std (m : ℕ) :
    ∑ μ ∈ YoungDiagram.ofCard m, Nat.card (Std μ.cells m) ^ 2 = m.factorial := by
  rw [← YoungDiagram.sum_numStandard_sq m]
  exact Finset.sum_congr rfl fun μ hμ => by rw [natCard_std (YoungDiagram.mem_ofCard.mp hμ)]

/-- Every Young diagram has a standard filling. -/
theorem nonempty_std (μ : YoungDiagram) : Nonempty (Std μ.cells μ.card) := by
  have h := YoungDiagram.numStandard_pos μ
  rw [← natCard_std rfl] at h
  exact (Nat.card_pos_iff.mp h).1

/-! ### Removing the largest entry -/

/-- Two pairs of a Young diagram below `μ` and a standard filling of it agree when the fillings
agree. -/
theorem sigma_std_ext {μ : YoungDiagram}
    {a b : Σ ν : {ν : YoungDiagram // ν ≤ μ ∧ ν.card = m}, Std ν.1.cells m}
    (h : a.2.1 = b.2.1) : a = b := by
  obtain ⟨⟨ν, hν⟩, s, hs⟩ := a
  obtain ⟨⟨ν', hν'⟩, s', hs'⟩ := b
  simp only at h
  subst h
  obtain rfl : ν = ν' := YoungDiagram.ext (hs.image_eq.symm.trans hs'.image_eq)
  rfl

/-- The branching bijection for the standard fillings of a Young diagram `μ` with `m + 1` boxes:
removing the largest entry leaves a standard filling of a diagram with `m` boxes inside `μ`, and
every standard filling of such a diagram arises from exactly one standard filling of `μ`. -/
noncomputable def initEquiv {μ : YoungDiagram} (hμ : μ.card = m + 1) :
    Std μ.cells (m + 1) ≃ Σ ν : {ν : YoungDiagram // ν ≤ μ ∧ ν.card = m}, Std ν.1.cells m where
  toFun t :=
    ⟨⟨(stdEquiv μ (m + 1) t).1.trunc.shape, by
        have h := (stdEquiv μ (m + 1) t).1.shape_trunc_covBy
        rw [(stdEquiv μ (m + 1) t).2] at h
        exact ⟨h.le, YoungDiagram.Std.card_shape _⟩⟩,
      (stdEquiv _ m).symm ⟨(stdEquiv μ (m + 1) t).1.trunc, rfl⟩⟩
  invFun p :=
    (stdEquiv μ (m + 1)).symm ⟨(stdEquiv p.1.1 m p.2).1.snoc (ν := μ) (by
      rw [(stdEquiv p.1.1 m p.2).2]
      exact YoungDiagram.covBy_iff.mpr ⟨p.1.2.1, by rw [hμ, p.1.2.2]⟩),
      YoungDiagram.Std.shape_snoc _ _⟩
  left_inv t := by
    have key : ∀ (T : YoungDiagram.Std (m + 1)) (ν : YoungDiagram) (h : T.trunc.shape ⋖ ν),
        ν = T.shape → T.trunc.snoc h = T := by
      rintro T ν h rfl
      exact T.snoc_trunc
    refine Subtype.ext ?_
    exact congrArg YoungDiagram.Std.box
      (key (stdEquiv μ (m + 1) t).1 μ _ (stdEquiv μ (m + 1) t).2.symm)
  right_inv p := by
    refine sigma_std_ext ?_
    exact congrArg YoungDiagram.Std.box (YoungDiagram.Std.trunc_snoc (stdEquiv p.1.1 m p.2).1 _)

/-- The inverse of `initEquiv` keeps the cells of the entries of the given filling. -/
theorem initEquiv_symm_apply_castSucc {μ : YoungDiagram} (hμ : μ.card = m + 1)
    (p : Σ ν : {ν : YoungDiagram // ν ≤ μ ∧ ν.card = m}, Std ν.1.cells m) (i : Fin m) :
    ((initEquiv hμ).symm p : Fin (m + 1) → ℕ × ℕ) i.castSucc = (p.2 : Fin m → ℕ × ℕ) i :=
  YoungDiagram.Std.snoc_box_castSucc _ _ i

/-- The inverse of `initEquiv` places the largest entry in the cell of `μ` outside the smaller
diagram. -/
theorem initEquiv_symm_apply_last_notMem {μ : YoungDiagram} (hμ : μ.card = m + 1)
    (p : Σ ν : {ν : YoungDiagram // ν ≤ μ ∧ ν.card = m}, Std ν.1.cells m) :
    ((initEquiv hμ).symm p : Fin (m + 1) → ℕ × ℕ) (Fin.last m) ∉ p.1.1 := by
  intro h
  obtain ⟨i, hi⟩ := (p.2.2.mem_iff _).1 ((YoungDiagram.mem_cells _).mpr h)
  rw [← initEquiv_symm_apply_castSucc hμ p i] at hi
  exact (Fin.castSucc_lt_last i).ne (((initEquiv hμ).symm p).2.injective hi)

end Seminormal

end HeckeAlgebraB
