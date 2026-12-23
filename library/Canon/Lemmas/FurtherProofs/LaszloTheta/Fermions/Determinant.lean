/-
Determinants as forms on frames.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Frames
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants as forms on frames

Let `c` be coordinates on the vectors of Laurent series which on power series are the coefficients.
The determinant of the coordinates of a frame, up to any power from which on it is standard, is a
form on frames.

## Main definitions

* `LaszloTheta.frameMatrix`: the coordinates of a frame up to a power.
* `LaszloTheta.determinantForm`: the determinant.

## Main results

* `LaszloTheta.determinantForm_apply`.
-/

noncomputable section

open Function

namespace LaszloTheta

variable {b : Type*} [Fintype b] [DecidableEq b]
  {c : (b → LaurentSeries ℂ) →ₗ[ℂ] ℕ × b → ℂ}

omit [Fintype b] [DecidableEq b] in
/-- The coordinates of the vectors of a frame, up to the power `n`. -/
def frameMatrix (c : (b → LaurentSeries ℂ) →ₗ[ℂ] ℕ × b → ℂ) (n : ℕ)
    (u : ℕ × b → b → LaurentSeries ℂ) : Matrix (Fin n × b) (Fin n × b) ℂ :=
  Matrix.of fun k l => c (u (k.1, k.2)) (l.1, l.2)

/-- The determinant does not depend on the power, from which on the frame is standard. -/
theorem det_frameMatrix_eq (hc : ∀ v ∈ regularSeries b 0, ∀ l, c v l = coordinate l v)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u) (h : n ≤ m) :
    (frameMatrix c m u).det = (frameMatrix c n u).det := by
  have hrow : ∀ k l : Fin m × b, n ≤ k.1.1 → frameMatrix c m u k l = if l = k then 1 else 0 := by
    intro k l hk
    rw [frameMatrix, Matrix.of_apply, hu _ hk, hc _ (standardFrame_mem (by simp)),
      coordinate_standardFrame]
    refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff, Prod.ext_iff, Fin.ext_iff]
  rw [Matrix.twoBlockTriangular_det (frameMatrix c m u) (fun k => k.1.1 < n) fun k hk l hl => by
    rw [hrow k l (not_lt.1 hk), if_neg (by rintro rfl; exact hk hl)]]
  have h2 : ((frameMatrix c m u).toSquareBlockProp fun k => ¬k.1.1 < n) = 1 := by
    ext k l
    refine (hrow k.1 l.1 (not_lt.1 k.2)).trans ?_
    rw [Matrix.one_apply]
    exact if_congr (Subtype.ext_iff.symm.trans eq_comm) rfl rfl
  let e : Fin n × b ≃ {k : Fin m × b // k.1.1 < n} :=
    { toFun := fun k => ⟨(Fin.castLE h k.1, k.2), k.1.2⟩
      invFun := fun k => (⟨k.1.1.1, k.2⟩, k.1.2)
      left_inv := fun k => rfl
      right_inv := fun k => rfl }
  rw [h2, Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self e]
  rfl

open Classical in
/-- The value of the determinant on a family. -/
def determinantValue (c : (b → LaurentSeries ℂ) →ₗ[ℂ] ℕ × b → ℂ)
    (u : ℕ × b → b → LaurentSeries ℂ) : ℂ :=
  if h : ∃ n, IsStandardFrom n u then (frameMatrix c h.choose u).det else 0

theorem determinantValue_eq (hc : ∀ v ∈ regularSeries b 0, ∀ l, c v l = coordinate l v)
    {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u) :
    determinantValue c u = (frameMatrix c n u).det := by
  have h : ∃ n, IsStandardFrom n u := ⟨n, hu⟩
  rw [determinantValue, dif_pos h, ← det_frameMatrix_eq hc h.choose_spec (le_max_left _ n),
    det_frameMatrix_eq hc hu (le_max_right _ n)]

omit [Fintype b] in
/-- The coordinates of a frame with one vector replaced. -/
theorem frameMatrix_update {n : ℕ} {k : ℕ × b} (hk : k.1 < n) (u : ℕ × b → b → LaurentSeries ℂ)
    (v : b → LaurentSeries ℂ) : frameMatrix c n (update u k v) =
      (frameMatrix c n u).updateRow (⟨k.1, hk⟩, k.2) fun l => c v (l.1, l.2) := by
  ext i l
  rw [frameMatrix, Matrix.of_apply, Matrix.updateRow_apply]
  split_ifs with h
  · rw [h, update_self]
  · rw [update_of_ne (by rintro rfl; exact h rfl)]
    rfl

/-- **The determinant of the coordinates of a frame**, as a form on frames. -/
def determinantForm (hc : ∀ v ∈ regularSeries b 0, ∀ l, c v l = coordinate l v) :
    frameForms b where
  val :=
    { toMultilinearMap := MultilinearMap.mk' (determinantValue c)
        (fun u k x y => by
          by_cases h : ∃ v n, IsStandardFrom n (update u k v)
          · obtain ⟨n, hk, hn⟩ := exists_isStandardFrom_update h.choose_spec
            rw [determinantValue_eq hc (hn _), determinantValue_eq hc (hn _),
              determinantValue_eq hc (hn _), frameMatrix_update hk, frameMatrix_update hk,
              frameMatrix_update hk, ← Matrix.det_updateRow_add]
            congr 2
            funext l
            exact congrFun (map_add c x y) _
          · rw [determinantValue, determinantValue, determinantValue, dif_neg fun h' => h ⟨_, h'⟩,
              dif_neg fun h' => h ⟨_, h'⟩, dif_neg fun h' => h ⟨_, h'⟩, add_zero])
        (fun u k a x => by
          by_cases h : ∃ v n, IsStandardFrom n (update u k v)
          · obtain ⟨n, hk, hn⟩ := exists_isStandardFrom_update h.choose_spec
            rw [determinantValue_eq hc (hn _), determinantValue_eq hc (hn _),
              frameMatrix_update hk, frameMatrix_update hk, smul_eq_mul,
              ← Matrix.det_updateRow_smul]
            congr 2
            funext l
            exact congrFun (map_smul c a x) _
          · rw [determinantValue, determinantValue, dif_neg fun h' => h ⟨_, h'⟩,
              dif_neg fun h' => h ⟨_, h'⟩, smul_zero])
      map_eq_zero_of_eq' := fun u i j hij hne => by
        change determinantValue c u = 0
        by_cases h : ∃ n, IsStandardFrom n u
        · obtain ⟨n, hn⟩ := h
          rw [determinantValue_eq hc (hn.mono (by omega : n ≤ n + i.1 + j.1 + 1))]
          refine Matrix.det_zero_of_row_eq (i := (⟨i.1, by omega⟩, i.2))
            (j := (⟨j.1, by omega⟩, j.2)) (fun h =>
              hne (Prod.ext (Fin.ext_iff.1 (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)) ?_
          funext l
          exact congrFun (congrArg c hij) _
        · exact dif_neg h }
  property := by
    refine ⟨fun u hu => dif_neg fun h => hu _ h.choose_spec, fun n u k v hu hk hv => ?_⟩
    change determinantValue c _ = 0
    rw [determinantValue_eq hc (hu.update hk v), frameMatrix_update hk]
    refine Matrix.det_eq_zero_of_row_eq_zero (⟨k.1, hk⟩, k.2) fun l => ?_
    rw [Matrix.updateRow_self, hc v fun i m hm => hv i m (by omega)]
    exact hv _ _ (by simp)

/-- The determinant of a frame which is standard from the power `n` on. -/
theorem determinantForm_apply (hc : ∀ v ∈ regularSeries b 0, ∀ l, c v l = coordinate l v)
    {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u) :
    (determinantForm hc).1 u = (frameMatrix c n u).det :=
  determinantValue_eq hc hu

/-- A family of vectors up to the power `n`, continued by the standard vectors. -/
def extendFrame {n : ℕ} (x : Fin n × b → b → LaurentSeries ℂ) (k : ℕ × b) : b → LaurentSeries ℂ :=
  if h : k.1 < n then x (⟨k.1, h⟩, k.2) else standardFrame k

omit [Fintype b] in
theorem extendFrame_update {n : ℕ} (x : Fin n × b → b → LaurentSeries ℂ) (k : Fin n × b)
    (v : b → LaurentSeries ℂ) :
    extendFrame (update x k v) = update (extendFrame x) (k.1.1, k.2) v := by
  funext l
  by_cases h : l = (k.1.1, k.2)
  · rw [h, update_self, extendFrame, dif_pos k.1.2]
    exact update_self _ _ _
  · rw [update_of_ne h, extendFrame, extendFrame]
    split_ifs with hl
    · exact update_of_ne (fun h' => h (Prod.ext (Fin.ext_iff.1 (Prod.ext_iff.1 h').1)
        (Prod.ext_iff.1 h').2)) _ _
    · rfl

/-- An alternating map on frames whose vectors up to a power are combinations of the standard
ones. -/
theorem map_extendFrame_sum (α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ) {n : ℕ}
    (M : Matrix (Fin n × b) (Fin n × b) ℂ) :
    α (extendFrame fun k => ∑ l : Fin n × b, M k l • standardFrame (l.1.1, l.2)) =
      M.det * α standardFrame := by
  let σ : (Fin n × b → ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ) :=
    Fintype.linearCombination ℂ fun l : Fin n × b => standardFrame (l.1.1, l.2)
  let β : (b → LaurentSeries ℂ) [⋀^Fin n × b]→ₗ[ℂ] ℂ :=
    { toMultilinearMap := MultilinearMap.mk' (fun x => α (extendFrame x))
        (fun x k v w => by rw [extendFrame_update, extendFrame_update, extendFrame_update,
          α.map_update_add])
        (fun x k a v => by rw [extendFrame_update, extendFrame_update, α.map_update_smul])
      map_eq_zero_of_eq' := fun x i j hij hne => α.map_eq_zero_of_eq _ (i := (i.1.1, i.2))
        (j := (j.1.1, j.2)) (by
          rw [extendFrame, extendFrame, dif_pos i.1.2, dif_pos j.1.2]
          exact hij) fun h => hne (Prod.ext (Fin.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2) }
  have hstd : (extendFrame fun k : Fin n × b => σ (Pi.basisFun ℂ (Fin n × b) k)) =
      standardFrame := by
    funext k
    rw [extendFrame]
    split_ifs with hk
    · simp [σ]
    · rfl
  have h := congrArg (fun f => f fun i j => M i j)
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin n × b)) (β.compLinearMap σ))
  exact h.trans ((mul_comm _ _).trans
    (congrArg₂ (· * ·) (Pi.basisFun_det_apply _) (congrArg α hstd)))

/-- **Forms on frames which vanish along a complement of the power series** are multiples of the
determinant. -/
theorem frameForms_eq_det_mul {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ} (hα : α ∈ frameForms b)
    {P : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)} (hP : ∀ v ∈ regularSeries b 0, P v = v)
    (hP' : ∀ v, P v ∈ regularSeries b 0)
    (hker : ∀ n u k v, IsStandardFrom n u → k.1 < n → P v = 0 → α (update u k v) = 0)
    {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u) :
    α u = (frameMatrix (LinearMap.pi fun l => coordinate l ∘ₗ P) n u).det * α standardFrame := by
  have key : ∀ S ⊆ window b n, α (S.piecewise
      (fun k => ∑ l ∈ window b n, coordinate l (P (u k)) • standardFrame l) u) = α u := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      intro hS
      have hkn := mem_window.1 (hS (Finset.mem_insert_self k S))
      have hS' := (Finset.subset_insert k S).trans hS
      have hstd : IsStandardFrom n (S.piecewise
          (fun k => ∑ l ∈ window b n, coordinate l (P (u k)) • standardFrame l) u) := fun l hl => by
        rw [Finset.piecewise_eq_of_notMem _ _ _ fun h => not_lt.2 hl (mem_window.1 (hS' h)),
          hu l hl]
      rw [Finset.piecewise_insert, ← ih hS']
      set w := S.piecewise
        (fun k => ∑ l ∈ window b n, coordinate l (P (u k)) • standardFrame l) u
      have h1 := hker n w k (u k - P (u k)) hstd hkn (by rw [map_sub, hP _ (hP' _), sub_self])
      have h2 := hα.2 n w k _ hstd hkn (sub_sum_mem (hP' (u k)) n)
      rw [α.map_update_sub] at h1 h2
      rw [← sub_eq_zero.1 h2, ← sub_eq_zero.1 h1,
        ← Finset.piecewise_eq_of_notMem S (fun k => ∑ l ∈ window b n, coordinate l (P (u k)) •
          standardFrame l) u hk, update_eq_self]
  rw [← key _ subset_rfl, ← map_extendFrame_sum]
  refine congrArg α (funext fun k => ?_)
  by_cases hk : k.1 < n
  · rw [Finset.piecewise_eq_of_mem _ _ _ (mem_window.2 hk), extendFrame, dif_pos hk, sum_window]
    rfl
  · rw [Finset.piecewise_eq_of_notMem _ _ _ fun h => hk (mem_window.1 h), extendFrame, dif_neg hk,
      hu k (not_lt.1 hk)]

end LaszloTheta

end
