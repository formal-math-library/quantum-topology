import Canon.Lemmas.DefectTQFT.AGS.CyclicConjugacy
import Canon.Lemmas.FurtherTheory.AGS.CurveMonodromy
import Canon.Lemmas.FurtherTheory.AGS.MarkedPattern

/-!
# The matrices of a conjugate of a loop around a marked point

The two ends of the loop around a marked point are neighbours at the vertex, so the weights along a
conjugate of it cancel.  An endomorphism of the loop algebra that carries monodromies to those of
the images therefore carries the matrix of the loop to a conjugate as soon as the automorphism does
so with the loop.

## Main results

* `FurtherTheory.AGS.turnSum_of_isConj`: the weights along a conjugate of a loop cancel.
* `FurtherTheory.AGS.exists_generator_comp`: the image of the matrix of the loop.
-/

universe v u

open CategoryTheory MonoidalCategory
open DefectTQFT (exponentSum letterInv)
open DefectTQFT.AGS (turnSum letterSource)
open _root_.AGS (graphAlgebra graphPattern Monodromy)

namespace FurtherTheory.AGS

/-- The weights along a conjugate of a loop whose two half-edges are neighbours cancel. -/
theorem turnSum_of_isConj {n : ℕ} (P : GluingPattern n) {i : Fin n}
    (hi : (P.foot (.inr i) : ℕ) = P.foot (.inl i) + 1) {w : FreeGroup (Fin n)}
    (h : IsConj w (FreeGroup.of i)) : turnSum P w.toWord = 0 := by
  classical
  open FreeGroup.reduceCyclically in
  obtain ⟨u, v, hu, hv⟩ : ∃ u v : List (Fin n × Bool),
      w.toWord = u ++ v ++ FreeGroup.invRev u ∧ FreeGroup.IsCyclicallyReduced v :=
    ⟨conjugator w.toWord, FreeGroup.reduceCyclically w.toWord,
      (conj_conjugator_reduceCyclically _).symm, isCyclicallyReduced FreeGroup.isReduced_toWord⟩
  have hw : w = FreeGroup.mk u * FreeGroup.mk v * (FreeGroup.mk u)⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, ← hu, FreeGroup.mk_toWord]
  -- the cyclically reduced part is the loop itself
  obtain rfl : v = [(i, true)] := by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    obtain ⟨A, B, k, h₁, rfl, -⟩ := FreeGroup.exists_rotation_of_conj
      (w₀ := [(i, true)]) (c := c * FreeGroup.mk u) (by simp [FreeGroup.IsCyclicallyReduced])
      (List.cons_ne_nil _ _) hv (by
        rw [← show FreeGroup.of i = FreeGroup.mk [(i, true)] from rfl, ← hc, hw]
        group)
    rcases List.append_eq_singleton_iff.1 h₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [turnSum_eq P _ FreeGroup.isReduced_toWord, hu]
  have hr : FreeGroup.IsReduced (u ++ [(i, true)] ++ FreeGroup.invRev u) :=
    hu ▸ FreeGroup.isReduced_toWord
  rcases u.eq_nil_or_concat with rfl | ⟨U, x, rfl⟩
  · rfl
  have hI : FreeGroup.invRev (U ++ [x]) = letterInv x :: FreeGroup.invRev U := by
    simp [FreeGroup.invRev, letterInv]
  rw [List.concat_eq_append] at hr ⊢
  rw [hI, DefectTQFT.turnSum_append, ← hI, DefectTQFT.turnSum_invRev,
    show U ++ [x] ++ [(i, true)] = U ++ [x] ++ (i, true) :: [] from rfl, DefectTQFT.turnSum_append]
  have h₁ : (i, true) ≠ letterInv x := (DefectTQFT.isReduced_pair_iff x _).1
    (List.isChain_cons_cons.1 (hr.infix ⟨U, FreeGroup.invRev (U ++ [x]), by simp⟩ :
      FreeGroup.IsReduced [x, (i, true)])).1
  have h₂ : letterInv x ≠ letterInv (i, true) :=
    (DefectTQFT.isReduced_pair_iff _ _).1 (List.isChain_cons_cons.1 (hr.infix
      ⟨U ++ [x], FreeGroup.invRev U, by rw [hI]; simp⟩ :
        FreeGroup.IsReduced [(i, true), letterInv x])).1
  have n₁ := (sourcePosition_injective P).ne h₁
  have n₂ := (sourcePosition_injective P).ne h₂
  have hj : sourcePosition P (letterInv (i, true)) = sourcePosition P (i, true) + 1 := by
    simp [sourcePosition, letterSource, hi]
  simp only [DefectTQFT.turnSum, DefectTQFT.turn]
  rw [hj] at n₂ ⊢
  generalize sourcePosition P (i, true) = a, sourcePosition P (letterInv x) = b at *
  rcases lt_or_gt_of_ne n₁ with h | h
  · rw [Int.sign_eq_neg_one_iff_neg.2 (by omega), Int.sign_eq_one_iff_pos.2 (by omega)]
    ring
  · rw [Int.sign_eq_one_iff_pos.2 (by omega), Int.sign_eq_neg_one_iff_neg.2 (by omega)]
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} {g m : ℕ}

/-- When an endomorphism of the free group on the loops carries the loop around a marked point to a
conjugate, so does the endomorphism of the loop algebra with its matrix. -/
theorem exists_generator_comp {ρ : FreeGroup (Fin (2 * g + m)) →* FreeGroup (Fin (2 * g + m))}
    {φ : graphAlgebra F g m ⟶ graphAlgebra F g m}
    (h : IsMonodromyEndomorphism θ (graphPattern g m) F ρ φ) {j : Fin m}
    (hj : IsConj (ρ (.of (Fin.natAdd (2 * g) j))) (.of (Fin.natAdd (2 * g) j))) :
    ∃ U : (Monodromy (graphAlgebra F g m).X)ˣ, ∀ V,
      _root_.AGS.generator (graphPattern g m) F (Fin.natAdd (2 * g) j) V ≫ φ.hom =
        (U.1 * _root_.AGS.generator (graphPattern g m) F (Fin.natAdd (2 * g) j) * U⁻¹.1) V := by
  obtain ⟨κ, -, M, hM, hφ⟩ := h
  set i := Fin.natAdd (2 * g) j
  set P := graphPattern g m
  have hi : (P.foot (.inr i) : ℕ) = P.foot (.inl i) + 1 := by
    have h := foot_graphPattern g m i
    simp only [show ¬ i.val < 2 * g by simp [i], if_false] at h
    rw [h.1, h.2]
  obtain ⟨-, x, hx, h₁⟩ := (isPathMonodromy_iff κ _ _).1 (hM (.of i))
  obtain ⟨-, y, hy, h₂⟩ := (isPathMonodromy_iff κ _ _).1 (hM (ρ (.of i)))
  obtain ⟨c, hc⟩ := isConj_iff.1 hj.symm
  have he : exponentSum (ρ (.of i)) = exponentSum (.of i) := by simp [← hc, exponentSum]
  have hl : FreeGroup.lift y (ρ (.of i)) = FreeGroup.lift y c * y i * (FreeGroup.lift y c)⁻¹ := by
    simp [← hc]
  rw [turnSum_of_isConj P hi hj, he, hl, Units.val_mul, Units.val_mul, hy] at h₂
  rw [turnSum_of_isConj P hi (IsConj.refl _), FreeGroup.lift_apply_of, hx] at h₁
  refine ⟨FreeGroup.lift y c, fun V => ?_⟩
  have h := congrArg (Monodromy.scale κ (exponentSum (.of i)))
    ((funext fun V => (scale_comp κ _ _ φ.hom V).symm).trans
      (((funext fun V => congrArg (fun N => N V ≫ φ.hom) h₁.symm).trans
        (funext (hφ (.of i)))).trans h₂))
  rw [Monodromy.scale_scale, Monodromy.scale_scale, zero_sub, add_neg_cancel, Monodromy.scale_zero,
    Monodromy.scale_zero] at h
  exact congrFun h V

end FurtherTheory.AGS
