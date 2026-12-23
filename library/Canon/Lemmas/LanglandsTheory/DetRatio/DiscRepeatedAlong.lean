import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscRepeated
import Canon.Lemmas.LanglandsStatement.Hecke.DiscMaps

/-!
# The disc around points is a disc along the graphs of a tuple with these points

When the distinct points of a disc without punctures are the pullbacks of the points of a tuple,
with repetitions, the disc is a disc along the ideal of the graphs of the pulled back tuple, the
two ideals having powers in each other.

## Main results

* `LanglandsTheory.isDiscAlong_toDisc_pulled`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- **The disc is a disc along the graphs of a pulled back tuple with its points.** -/
theorem isDiscAlong_toDisc_pulled {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {D : PuncturedDiscData X}
    {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
    (hi : IsDiscInclusion D.tuple i) (hD : D.punctured = ∅) {S : Over (Spec (CommRingCat.of k))}
    {ι : Type u} [Fintype ι] {x : ι → (S ⟶ X)} {a : testScheme D.algebra ⟶ S}
    [IsAffineHom a.left] (hcov : ∀ l, ∃ q, a ≫ x l = D.tuple q)
    (h : IsSubtuple a x D.tuple) :
    IsDiscAlong (PuncturedDiscData.toDisc hi ≫ discTupleOverι i)
      (graphsIdeal fun l => a ≫ x l) := by
  obtain ⟨h', hiso, -⟩ := exists_discMap_eq_comp hcov h
  obtain ⟨j, hj⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra)
    fun l => a ≫ x l
  have hd : Spec.map h'.discMap ≫ j = i := by
    refine (hj.discMap_comp h' hi).trans ((congrArg (i ≫ ·) ?_).trans (Category.comp_id i))
    apply pullback.hom_ext <;> simp [testMap]
  let e : discTupleOver i ⟶ discTupleOver j := Over.homMk (Spec.map h'.discMap)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (X ⊗ testScheme D.algebra).hom) hd))
  have : IsIso e.left := inferInstanceAs (IsIso (Spec.map h'.discMap))
  have := isIso_toDisc hi hD
  have : IsIso (PuncturedDiscData.toDisc hi ≫ e).left := by
    rw [Over.comp_left]
    infer_instance
  have he : (PuncturedDiscData.toDisc hi ≫ e) ≫ discTupleOverι j =
      PuncturedDiscData.toDisc hi ≫ discTupleOverι i :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.OverMorphism.ext hd))
  rw [← he]
  exact (isDiscAlong_discTupleOverι hj
    (exists_regular_equation (R := D.algebra) fun l => a ≫ x l)).comp_isIso _

end LanglandsTheory

end
