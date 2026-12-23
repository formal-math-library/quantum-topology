import Canon.Lemmas.LanglandsSatake.Convolution.LowestBound

/-!
# An upper bound read through a functor faithful in one degree

Let `G` be triangulated, send a class `S` placed in degree zero to degrees at most `e`, and kill
the cohomology in degree `e` of no non-zero member.  Then a bounded complex with cohomology in `S`
is in degrees at most `c` once its image is in degrees at most `c + e`.

## Main results

* `DerivedCategory.isLE_of_isLE_obj`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w w' v v' u u'

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (G : DerivedCategory A ⥤ DerivedCategory B) [G.CommShift ℤ]
  [G.IsTriangulated] (S : ObjectProperty A) [S.IsClosedUnderIsomorphisms] {e : ℤ}

/-- **The upper bound.** -/
theorem isLE_of_isLE_obj
    (hG : ∀ Y, S Y → (G.obj ((singleFunctor A 0).obj Y)).IsLE e)
    (hrefl : ∀ Y, S Y →
      IsZero ((homologyFunctor B e).obj (G.obj ((singleFunctor A 0).obj Y))) → IsZero Y)
    (X : DerivedCategory A) {a b : ℤ} [X.IsGE a] [X.IsLE b]
    (hS : ∀ i, S ((homologyFunctor A i).obj X)) (c : ℤ) (hX : (G.obj X).IsLE (c + e)) :
    X.IsLE c := by
  suffices key : ∀ n : ℕ, X.IsLE (c + n) → X.IsLE c by
    refine key (b - c).toNat ((isLE_iff X _).2 fun i hi => isZero_of_isLE X b i (by omega))
  intro n
  induction n with
  | zero => exact fun h => by simpa using h
  | succ n ih =>
    intro hm
    refine ih ((isLE_iff X _).2 fun i hi => ?_)
    rcases lt_or_ge (c + (n + 1 : ℕ)) i with h | h
    · exact isZero_of_isLE X _ i h
    obtain rfl : i = c + (n + 1 : ℕ) := by push_cast at h hi ⊢; omega
    rcases lt_or_ge (c + (n + 1 : ℕ)) a with ha | ha
    · exact isZero_of_isGE X a _ ha
    set m := c + ((n + 1 : ℕ) : ℤ)
    obtain ⟨T, hT, rfl, h₁, h₁', hiso, ⟨t⟩⟩ := exists_triangle_top_homology X a m ha
    have hS₁ (i) : S ((homologyFunctor A i).obj T.obj₁) := by
      rcases lt_or_ge i m with hi | hi
      · obtain ⟨ei⟩ := hiso i hi
        exact S.prop_of_iso ei.symm (hS i)
      · exact S.prop_of_iso ((isZero_of_isLE T.obj₁ (m - 1) i (by omega)).iso
          (isZero_of_isLE T.obj₂ m (m + 1) (by omega))).symm (hS (m + 1))
    have hG₁ : (G.obj T.obj₁).IsLE (m - 1 + e) := isLE_obj_of_single G S hG h₁ h₁' hS₁
    have hz : IsZero ((homologyFunctor B (m + e)).obj (G.obj T.obj₃)) :=
      (HomologySequence.exact₃ _ (G.map_distinguished T hT) (m + e) (m + e + 1)
        rfl).isZero_of_both_zeros
        ((isZero_of_isLE (G.obj T.obj₂) (c + e) (m + e) (by omega)).eq_of_src _ _)
        ((isZero_of_isLE (G.obj T.obj₁) (m - 1 + e) (m + e + 1) (by omega)).eq_of_tgt _ _)
    obtain ⟨l⟩ := nonempty_single_homology_iso (A := A) G m (m + e) e (by omega)
    exact hrefl _ (hS m)
      (hz.of_iso ((l.app _).symm ≪≫ (homologyFunctor B _).mapIso (G.mapIso t.symm)))

end DerivedCategory
