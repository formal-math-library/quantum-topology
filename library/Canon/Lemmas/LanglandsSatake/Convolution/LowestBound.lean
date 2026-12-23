import Canon.Lemmas.LanglandsSatake.Convolution.LowestDegreeImage

/-!
# A lower bound read through a functor faithful in one degree

Let `G` be triangulated, send a class `S` placed in degree zero to degrees at least `e`, and kill
the cohomology in degree `e` of no non-zero member.  Then a bounded complex with cohomology in `S`
is in degrees at least `c` once its image is in degrees at least `c + e`.

## Main results

* `DerivedCategory.isGE_of_isGE_obj`
* `DerivedCategory.nonempty_single_homology_iso`: shifting a degree through a functor.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w w' v v' u u'

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (G : DerivedCategory A ⥤ DerivedCategory B) [G.CommShift ℤ]

/-- The cohomology in degree `i` of the image of an object in degree `n` is that in degree
`i - n` of its image from degree zero, naturally. -/
theorem nonempty_single_homology_iso (n i j : ℤ) (h : i = j + n) :
    Nonempty (singleFunctor A n ⋙ G ⋙ homologyFunctor B i ≅
      singleFunctor A 0 ⋙ G ⋙ homologyFunctor B j) :=
  ⟨Functor.isoWhiskerRight (((singleFunctors A).shiftIso (-n) n 0 (by omega)).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (G.commShiftIso (-n)) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G ((homologyFunctor B 0).shiftIso (-n) i j (by omega)))⟩

variable [G.IsTriangulated] (S : ObjectProperty A) [S.IsClosedUnderIsomorphisms] {e : ℤ}

/-- **The lower bound.** -/
theorem isGE_of_isGE_obj
    (hG : ∀ Y, S Y → (G.obj ((singleFunctor A 0).obj Y)).IsGE e) (hzero : ∀ Y, IsZero Y → S Y)
    (hrefl : ∀ Y, S Y →
      IsZero ((homologyFunctor B e).obj (G.obj ((singleFunctor A 0).obj Y))) → IsZero Y)
    (X : DerivedCategory A) {a b : ℤ} [X.IsGE a] [X.IsLE b]
    (hS : ∀ i, S ((homologyFunctor A i).obj X)) (c : ℤ) (hX : (G.obj X).IsGE (c + e)) :
    X.IsGE c := by
  suffices key : ∀ m, a ≤ m → m ≤ c → X.IsGE m by
    rcases le_total a c with h | h
    · exact key c h le_rfl
    · exact (isGE_iff X c).2 fun i hi => isZero_of_isGE X a i (by omega)
  intro m hm
  induction m, hm using Int.leInduction with
  | base => exact fun _ => inferInstance
  | succ m _ ih =>
    intro hmc
    have hge : X.IsGE m := ih (by omega)
    obtain ⟨l⟩ := LanglandsSatake.nonempty_lowest_image_iso_of_degree G S e hG hzero
      (Functor.fromPUnit.{0} X) m (fun _ => hge) (fun _ => ⟨b, ‹X.IsLE b›⟩) fun _ i _ => hS i
    have h0 : IsZero ((homologyFunctor A m).obj X) := hrefl _ (hS m)
      ((isZero_of_isGE (G.obj X) (c + e) (m + e) (by omega)).of_iso (l.app ⟨⟨⟩⟩))
    refine (isGE_iff X (m + 1)).2 fun i hi => ?_
    rcases (show i < m ∨ i = m by omega) with h | rfl
    · exact isZero_of_isGE X m i h
    · exact h0

end DerivedCategory

end
