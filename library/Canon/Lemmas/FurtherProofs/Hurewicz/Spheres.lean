/-
Spheres in a Kan complex.
-/
import Canon.Lemmas.FurtherProofs.Hurewicz.SixTerm
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Spheres in a Kan complex

A sphere in a Kan complex is a simplex with constant boundary.  The four-dimensional spheres carry a
six-term relation: six of them are related if they are the faces of a five-dimensional simplex.
-/

open CategoryTheory Simplicial SSet

namespace Hurewicz

universe u

variable {K : SSet.{u}}

/-- A face of a face of a simplex, in terms of another face. -/
theorem face_face {n : ℕ} {j k : Fin (n + 3)} {i l : Fin (n + 2)} (hi : k.succAbove i = j)
    (hl : j.succAbove l = k) (z : K _⦋n + 2⦌) : K.δ i (K.δ k z) = K.δ l (K.δ j z) := by
  subst hi
  obtain h | h := Fin.lt_or_ge i.castSucc k
  · obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    have hik : i ≤ k := Fin.castSucc_lt_succ_iff.1 h
    rw [Fin.succAbove_of_castSucc_lt _ _ h] at hl ⊢
    obtain rfl : l = k := Fin.succAbove_right_injective
      (hl.trans (Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hik)).symm)
    exact ConcreteCategory.congr_hom (K.δ_comp_δ hik) z
  · obtain ⟨k, rfl⟩ := k.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (h.trans_lt i.castSucc_lt_last))
    have hik : k ≤ i := Fin.castSucc_le_castSucc_iff.1 h
    rw [Fin.succAbove_of_le_castSucc _ _ h] at hl ⊢
    obtain rfl : l = k := Fin.succAbove_right_injective
      (hl.trans (Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hik)).symm)
    exact (ConcreteCategory.congr_hom (K.δ_comp_δ hik) z).symm

/-- The filling of horns in a Kan complex, for families of faces. -/
theorem exists_filler [KanComplex K] {n : ℕ} (k : Fin (n + 3)) (y : Fin (n + 3) → K _⦋n + 1⦌)
    (hy : ∀ i j : Fin (n + 2), i ≤ j → i.castSucc ≠ k → j.succ ≠ k →
      K.δ i (y j.succ) = K.δ j (y i.castSucc)) :
    ∃ z : K _⦋n + 2⦌, ∀ j, j ≠ k → K.δ j z = y j := by
  have h : horn.IsCompatible (i := k) fun j _ => yonedaEquiv.symm (y j) := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjl)
    obtain ⟨l, rfl⟩ := l.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjl)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, Fin.pred_succ,
      Fin.castPred_castSucc, hy j l (Fin.castSucc_lt_succ_iff.1 hjl) hj hl]
  obtain ⟨φ, hφ⟩ := h.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv φ, fun j hj => ?_⟩
  rw [← stdSimplex.yonedaEquiv_δ_comp, hφ j hj, Equiv.apply_symm_apply]

/-- The constant simplex at a vertex. -/
def constSimplex (v : K _⦋0⦌) (n : ℕ) : K _⦋n⦌ :=
  K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v

/-- The faces of a constant simplex. -/
theorem δ_constSimplex (v : K _⦋0⦌) {n : ℕ} (i : Fin (n + 2)) :
    K.δ i (constSimplex v (n + 1)) = constSimplex v n := by
  change K.map _ (K.map _ v) = K.map _ v
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

/-- The degenerate simplices of a constant simplex. -/
theorem σ_constSimplex (v : K _⦋0⦌) {n : ℕ} (i : Fin (n + 1)) :
    K.σ i (constSimplex v n) = constSimplex v (n + 1) := by
  change K.map _ (K.map _ v) = K.map _ v
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

/-- A **sphere** of dimension `n + 1` at a vertex: a simplex with constant boundary. -/
abbrev Sphere (v : K _⦋0⦌) (n : ℕ) : Type u :=
  {p : K _⦋n + 1⦌ // ∀ i, K.δ i p = constSimplex v n}

/-- If all faces of a simplex but one are spheres, so is the last. -/
theorem isSphere_face {v : K _⦋0⦌} {n : ℕ} (k : Fin (n + 3)) (z : K _⦋n + 2⦌)
    (hz : ∀ j, j ≠ k → ∀ i, K.δ i (K.δ j z) = constSimplex v n) (i : Fin (n + 2)) :
    K.δ i (K.δ k z) = constSimplex v n := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne k i).symm
  rw [face_face rfl hl]
  exact hz _ (Fin.succAbove_ne k i) l

/-- All faces of a simplex but one can be prescribed spheres, and then the last is a sphere. -/
theorem exists_simplex_of_spheres [KanComplex K] {v : K _⦋0⦌} {n : ℕ} (k : Fin (n + 3))
    (x : Fin (n + 3) → Sphere v n) : ∃ (s : Sphere v n) (z : K _⦋n + 2⦌), K.δ k z = s.1 ∧
      ∀ i, i ≠ k → K.δ i z = (x i).1 := by
  obtain ⟨z, hz⟩ := exists_filler k (fun i => (x i).1) fun i j _ _ _ => by
    rw [(x j.succ).2, (x i.castSucc).2]
  exact ⟨⟨K.δ k z, isSphere_face k z fun j hj i => by rw [hz j hj, (x j).2]⟩, z, rfl, hz⟩

/-- Six four-dimensional spheres are related if they are the faces of a five-dimensional simplex. -/
def sphereRelation [KanComplex K] (v : K _⦋0⦌) : SixTermRelation (Sphere v 3) where
  base := ⟨constSimplex v 4, δ_constSimplex v⟩
  rel x := ∃ z : K _⦋5⦌, ∀ i, K.δ i z = (x i).1
  fill k x := by
    obtain ⟨s, z, hs, hz⟩ := exists_simplex_of_spheres k x
    refine ⟨s, z, fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, hs]
    · rw [Function.update_of_ne hi, hz i hi]
  rows w hw k h := by
    have : Nonempty (K _⦋5⦌) := ⟨constSimplex v 5⟩
    choose! z hz using h
    obtain ⟨Z, hZ⟩ := exists_filler k z fun i j hij hi hj => by
      rw [hz _ hj, hz _ hi]
      beta_reduce
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hij),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hij), hw]
    refine ⟨K.δ k Z, fun i => ?_⟩
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne k i).symm
    rw [face_face rfl hl, hZ _ (Fin.succAbove_ne k i), hz _ (Fin.succAbove_ne k i)]
    beta_reduce
    rw [hl, hw]
  adjacent k x := by
    refine ⟨K.σ k x.1, fun i => ?_⟩
    beta_reduce
    obtain h | rfl | h := lt_trichotomy i k.castSucc
    · have hk : k ≠ 0 := by
        rintro rfl
        exact absurd h (Fin.not_lt_zero i)
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk
      obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
      have hik : i ≤ k.castSucc := by
        rw [Fin.le_def]
        have := Fin.lt_def.1 h
        simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢
        lia
      rw [if_neg (by
        rintro (h' | h')
        · exact h.ne h'
        · exact (h.trans k.succ.castSucc_lt_succ).ne h')]
      refine (ConcreteCategory.congr_hom (K.δ_comp_σ_of_le hik) x.1).trans ?_
      exact (congrArg (K.σ k) (x.2 i)).trans (σ_constSimplex v k)
    · rw [if_pos (Or.inl rfl)]
      exact ConcreteCategory.congr_hom K.δ_comp_σ_self x.1
    · obtain rfl | h' := eq_or_ne i k.succ
      · rw [if_pos (Or.inr rfl)]
        exact ConcreteCategory.congr_hom K.δ_comp_σ_succ x.1
      · rw [if_neg (by
          rintro (h'' | h'')
          · exact h.ne h''.symm
          · exact h' h'')]
        obtain ⟨i, rfl⟩ := i.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
        have hki : k < i := by
          simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h h' ⊢
          lia
        obtain ⟨k, rfl⟩ := k.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hki)
        refine (ConcreteCategory.congr_hom (K.δ_comp_σ_of_gt hki) x.1).trans ?_
        exact (congrArg (K.σ k) (x.2 i)).trans (σ_constSimplex v k)

end Hurewicz
