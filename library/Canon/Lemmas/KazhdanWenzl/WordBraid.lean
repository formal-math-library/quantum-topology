/-
Moving the vector comodule across the word comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.Seminormal.ShiftConj
import Canon.Lemmas.KazhdanWenzl.WordComoduleShift

/-!
# The vector comodule commutes with the word comodules

Let `W_m` be the comodule of the words of length `m` over `O_q(SL_n)` and `V = W_1` the vector
comodule. Both `W_m ⊗ V` and `V ⊗ W_m` are the comodule `W_{m+1}`, by splitting a word after its
first `m` letters or after its first letter, and the Hecke algebra on `m` strands acts on the two
through the tower map and through the shift by one strand. These two maps are conjugate by the
unit `T_0 T_1 ⋯ T_{m-1}` of the Hecke algebra on `m + 1` strands, which gives an isomorphism
`W_m ⊗ V ≅ V ⊗ W_m` intertwining `h ▷ V` and `V ◁ h` for every element `h` of the Hecke algebra
(`QuantumGroup.OqSL.exists_iso_whiskerRight_comp`).
-/

universe u

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- A unit of the Hecke algebra acts on the comodule of words by an isomorphism. -/
noncomputable def heckeIso (m : ℕ)
    (c : (HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m)ˣ) :
    wordComodule q n m ≅ wordComodule q n m where
  hom := heckeEnd q n m c
  inv := heckeEnd q n m ↑c⁻¹
  hom_inv_id := by
    rw [← End.mul_def, ← map_mul, Units.inv_mul, map_one]
    rfl
  inv_hom_id := by
    rw [← End.mul_def, ← map_mul, Units.mul_inv, map_one]
    rfl

/-- The tower maps into Hecke algebras on equally many strands act in the same way. -/
theorem heckeEnd_incl_comp_eqToHom {m N N' : ℕ} (e : N = N') (hle : m ≤ N)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    heckeEnd q n N (HeckeAlgebraB.incl _ _ hle h) ≫ eqToHom (congrArg (wordComodule q n) e) =
      eqToHom (congrArg (wordComodule q n) e) ≫
        heckeEnd q n N' (HeckeAlgebraB.incl _ _ (e ▸ hle) h) := by
  subst e
  simp

/-- **The vector comodule commutes with the word comodules.** There is an isomorphism
`W_m ⊗ V ≅ V ⊗ W_m` of comodules that intertwines the actions of the Hecke algebra on `m`
strands on the two factors `W_m`. -/
theorem exists_iso_whiskerRight_comp (m : ℕ) :
    ∃ γ : wordComodule q n m ⊗ vectorComodule q n ≅ vectorComodule q n ⊗ wordComodule q n m,
      ∀ h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m,
        (heckeEnd q n m h ▷ vectorComodule q n) ≫ γ.hom =
          γ.hom ≫ (vectorComodule q n ◁ heckeEnd q n m h) := by
  obtain ⟨c, hc⟩ := HeckeAlgebraB.isUnit_prefixProd ((q : k) ^ 2 - 1) ((q : k) ^ 2)
    (q.isUnit.pow 2) (N := 1 + m) (p := m) (by omega)
  refine ⟨(wordSuccIso q n m).symm ≪≫
    eqToIso (congrArg (wordComodule q n) (Nat.add_comm m 1)) ≪≫ heckeIso q n (1 + m) c ≪≫
    wordAddIso q n 1 m ≪≫ whiskerRightIso (wordOneIso q n) (wordComodule q n m), fun h => ?_⟩
  have s1 : (heckeEnd q n m h ▷ vectorComodule q n) ≫ (wordSuccIso q n m).inv =
      (wordSuccIso q n m).inv ≫
        heckeEnd q n (m + 1) (HeckeAlgebraB.incl _ _ (Nat.le_succ m) h) := by
    rw [heckeEnd_incl, Iso.inv_hom_id_assoc]
  have s2 := heckeEnd_incl_comp_eqToHom q n (Nat.add_comm m 1) (Nat.le_succ m) h
  have s3 : heckeEnd q n (1 + m) (HeckeAlgebraB.incl _ _ (Nat.le_add_left m 1) h) ≫
      heckeEnd q n (1 + m) c = heckeEnd q n (1 + m) c ≫
        heckeEnd q n (1 + m) (HeckeAlgebraB.shift _ _ 1 h) := by
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, hc,
      HeckeAlgebraB.prefixProd_mul_incl]
  have s4 : heckeEnd q n (1 + m) (HeckeAlgebraB.shift _ _ 1 h) ≫ (wordAddIso q n 1 m).hom =
      (wordAddIso q n 1 m).hom ≫ (wordComodule q n 1 ◁ heckeEnd q n m h) := by
    rw [heckeEnd_shift, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have s5 : (wordComodule q n 1 ◁ heckeEnd q n m h) ≫ (wordOneIso q n).hom ▷ wordComodule q n m =
      (wordOneIso q n).hom ▷ wordComodule q n m ≫ (vectorComodule q n ◁ heckeEnd q n m h) :=
    whisker_exchange _ _
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, whiskerRightIso_hom, heckeIso,
    Category.assoc]
  rw [reassoc_of% s1, reassoc_of% s2, reassoc_of% s3, reassoc_of% s4, s5]

end OqSL

end QuantumGroup
