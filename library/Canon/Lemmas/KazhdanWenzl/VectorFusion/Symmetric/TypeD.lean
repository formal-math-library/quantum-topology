/-
The parameter `q` of a category with labels of type D is not `±1`.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.ColumnEnd
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Square
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Eta

/-!
# The symmetric case in type D

* `TubaWenzl.IsVectorLabelling.eta_ne_zero`: the parameter `q` of a category whose simple objects
  are labelled by the weights of type `D_n` of a level is not `±1`.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe v u

namespace TubaWenzl

variable {m M : ℕ}

/-- The common neighbour of `2 ε 0` and `ε 0 + ε 1`. -/
theorem rowWeight_two_add : rowWeight (m + 3) 2 + Pi.single 1 1 =
    colWeight (m + 3) 2 + Pi.single 0 1 := by
  rw [rowWeight_succ, ← rowWeight_one_add, add_right_comm]

/-- The weights `2 ε 0` and `ε 0 + ε 1` have two common neighbours. -/
theorem eq_of_common_neighbour {z : Fin (m + 3) → ℤ} (hz : z ∈ weightsD (m + 3) M)
    (h : VectorStep (colWeight (m + 3) 2) z) (h' : VectorStep (rowWeight (m + 3) 2) z) :
    z = colWeight (m + 3) 1 ∨ z = colWeight (m + 3) 2 + Pi.single 0 1 := by
  rcases eq_of_step_rowWeight hz h' with ⟨-, e⟩ | e | e
  · exact Or.inl (e.trans (rowWeight_one _))
  · have h0 := congrFun e 0
    obtain ⟨i, rfl | rfl⟩ := h <;>
    · simp only [add_single_apply, sub_single_apply, colWeight, rowWeight, Fin.val_zero] at h0
      split_ifs at h0 <;> omega
  · exact Or.inr (e.trans rowWeight_two_add)

/-- A column with one more box in the first row is no weight with the first coordinate one. -/
theorem colSide_ne (hM : 3 ≤ M) (j : ℕ) {z : weightsD (m + 3) M} (hz : z.1 0 = 1) :
    colSide m hM j ≠ z := by
  rintro rfl
  simp [colWeight] at hz

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] [BraidedCategory C] {L : (Fin (m + 3) → ℤ) → C} {X : C}
  {P : Param ℂ} {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : ℂ}

/-- **The parameter `q` is not `±1`** if the simple objects are labelled by the weights of type
`D_n` of a level. -/
theorem IsVectorLabelling.eta_ne_zero (h : IsVectorLabelling (weightsD (m + 3) M) ∅ L X)
    (hM : 3 ≤ M) (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {b : ℂ}
    (he : HasEigenvalues X (L (rowWeight (m + 3) 2)) (L (colWeight (m + 3) 2)) (γ * P.q)
      (-γ * (P.q : ℂ)⁻¹) b) : P.eta ≠ 0 := by
  obtain ⟨x', s', hx', hs', ch⟩ := exists_isChain_row m M
  have c := h.onGraph (by omega) hT (o := colVertex m hM 0) (colWeight_zero _)
  have h3 := h.hasThreeSummandSquare (by omega)
  rw [← colWeight_one_add] at he h3
  have hw : ∀ a : GraphPath (vectorNbr (weightsD (m + 3) M)) (colVertex m hM 0) 2
      (colVertex m hM 2), (T.g 0 : End (lpow X 2)) * c.idem a = (-(P.q : ℂ)⁻¹) • c.idem a :=
    fun a => hT.g_mul_idem hγ (c.retract a) (by rw [mul_neg, ← neg_mul]; exact he.2.1.2)
  have hs : ∀ a : GraphPath (vectorNbr (weightsD (m + 3) M)) (colVertex m hM 0) 2 (colSide m hM 0),
      (T.g 0 : End (lpow X 2)) * c.idem a = (P.q : ℂ) • c.idem a :=
    fun a => hT.g_mul_idem hγ (c.retract a) he.1.2
  have hD : s' 1 = colSide m hM 1 := Subtype.ext ((hs' 1 (by omega)).trans rowWeight_two_add)
  have hτ : colSide m hM (m + 2) ∈ vectorNbr _ (colVertex m hM (m + 3)) :=
    mem_vectorNbr.2 ⟨0, Or.inl rfl⟩
  refine eta_ne_zero_of_chains c hw hs hγ h3 he (isChain_col hM) (by omega) ch hM
    (y := halfNbr m hM)
    (y' := ⟨halfVertex m hM, (mem_vectorNbr_colVertex hM).2 (Or.inr (Or.inl (Or.inr rfl)))⟩)
    (t := ⟨colSide m hM (m + 1), (mem_vectorNbr_colVertex hM).2 (Or.inr (Or.inr rfl))⟩)
    (z := ⟨colSide m hM (m + 2), hτ⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Subtype.ext ((hx' 0 (by omega)).trans ((rowWeight_zero _).trans (colWeight_zero _).symm))
  · exact Subtype.ext ((hx' 2 (by omega)).trans colWeight_one_add.symm)
  · exact Subtype.ext ((hs' 0 (by omega)).trans rowWeight_one_add)
  · intro y hy
    rw [mem_vectorNbr, hx' M le_rfl] at hy
    have hy' := y.2
    refine Subtype.ext (Eq.trans ?_ (hx' (M - 1) (by omega)).symm)
    rcases eq_of_step_rowWeight hy' hy with ⟨-, e⟩ | e | e
    · exact e
    · rw [e, rowWeight_mem_iff] at hy'
      omega
    · rw [e, rowWeight_add_mem_iff (by omega)] at hy'
      omega
  · rw [hD]
    exact mem_vectorNbr.2 ⟨0, Or.inl rfl⟩
  · exact fun _ => hD.symm
  · intro z hz hz'
    rw [hD]
    have := mem_vectorNbr.1 hz'
    rw [show (colSide m hM 0).1 = rowWeight (m + 3) 2 from colWeight_one_add] at this
    exact (eq_of_common_neighbour z.2 (mem_vectorNbr.1 hz) this).imp (fun e => Subtype.ext e)
      fun e => Subtype.ext e
  · intro e
    obtain rfl : m = 0 := by omega
    exact hD.symm
  · exact (half_unique hM (Or.inl rfl)).1
  · exact (half_unique hM (Or.inr rfl)).1
  · exact colSide_ne hM _ (by simp [colWeight])
  · exact fun e => colSide_ne hM (m + 1) (z := colVertex m hM (m + 3)) (by simp [colWeight])
      (congrArg Subtype.val e).symm
  · exact fun e => colSide_ne hM (m + 1) (z := halfVertex m hM) (by simp [colWeight, Fin.ext_iff])
      (congrArg Subtype.val e).symm
  · intro z
    rcases (mem_vectorNbr_colVertex hM).1 z.2 with e | (e | e) | e
    exacts [Or.inl e, Or.inr (Or.inl (Subtype.ext e)), Or.inr (Or.inr (Or.inl (Subtype.ext e))),
      Or.inr (Or.inr (Or.inr (Subtype.ext e)))]
  · rintro z hz (h | h)
    exacts [(half_unique hM (Or.inl rfl)).2 z hz h, (half_unique hM (Or.inr rfl)).2 z hz h]
  · exact colSide_ne hM _ (by simp [colWeight])
  · intro z
    exact (eq_of_step_colWeight_self z.1.2 (mem_vectorNbr.1 z.2)).imp (fun e => Subtype.ext e)
      fun e => Subtype.ext (Subtype.ext e)
  · intro z hz
    have key (h0 : z.1.1 0 = 1) (h1 : z.1.1 (Fin.last _) ≠ 1) : False := by
      have := (mem_vectorNbr.1 hz).index_eq (a := 0) (b := Fin.last _)
        (by rw [h0]; simp [colWeight]) (by simpa [colWeight] using h1)
      simp [Fin.ext_iff] at this
    rcases (mem_vectorNbr_colVertex hM).1 z.2 with e | (e | e) | e
    · exact (key (by rw [e]; simp [colWeight]) (by rw [e]; simp [colWeight])).elim
    · exact Or.inl (Subtype.ext e)
    · exact (key (by rw [e]; simp [colWeight, Fin.ext_iff]) (by rw [e]; simp [colWeight])).elim
    · exact Or.inr (Subtype.ext e)

end TubaWenzl
