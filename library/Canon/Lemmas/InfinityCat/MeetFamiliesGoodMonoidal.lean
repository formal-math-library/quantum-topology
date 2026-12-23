import Canon.InfinityCat.GoodMonoidal
import Canon.Lemmas.InfinityCat.MeetFamiliesGood
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# The monoidal infinity-category of a lattice: good or not

Let `L` be a lattice and `p : V ⟶ NDelta 1` a monoidal infinity-category that is a pullback of
the nerve of the finite families of elements of `L` along a map `g : NDelta 1 ⟶ NFin` that
cuts `[2]` into two points (`InfinityCat.NDelta.CutsTwo`), such as the nerve of the cut
functor.  Its tensor product is the meet.

## Main results

* `InfinityCat.MeetFam.isGoodMonoidal_of_isPullback`: when `L` is a frame, `p` is good.
* `InfinityCat.MeetFam.not_isGoodMonoidal_of_isPullback_filter`: when `L` is the lattice of
  the filters on the natural numbers, `p` is not good, although its underlying
  infinity-category has the colimits of every shape.
* `InfinityCat.small_nerve_nat_obj`: the nerve of the natural numbers is small.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The nerve of the natural numbers is small: it has countably many simplices in every
dimension. -/
theorem small_nerve_nat_obj (m : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve (ULift.{u + 1} ℕ)).obj m) := by
  have hinj : Function.Injective
      fun σ : ComposableArrows (ULift.{u + 1} ℕ) m.unop.len => σ.obj :=
    fun σ τ h => CategoryTheory.Functor.ext (fun i => congrFun h i)
      fun _ _ _ => Subsingleton.elim _ _
  have : Countable ((nerve (ULift.{u + 1} ℕ)).obj m) := hinj.countable
  exact Countable.toSmall _

namespace MeetFam

variable {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1} {g : NDelta.{u + 1} 1 ⟶ NFin.{u + 1}}
  {m : ℕ} {i₀ i₁ : Fin m}

/-- A monoidal infinity-category that is a pullback of the nerve of the finite families of
elements of a frame, along a map that cuts `[2]` into two points, is good: the colimit of a
diagram in the nerve of the frame is the least upper bound of its vertices, the vertices of a
diagram of a sifted shape are directed, and in a frame the meet of the least upper bounds of
two families that are directed together is the least upper bound of the meets. -/
theorem isGoodMonoidal_of_isPullback {L : Type (u + 1)} [Order.Frame L]
    {t : V ⟶ nerve (MeetFam L)} (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁) (hp : IsDeltaMonoidal 1 p) : IsGoodMonoidal p :=
  ⟨hp, fun K _ hs => ⟨hasColimitsOfShape_deltaUnderlying sq hg.app_corolla K,
    fun _ hT => preservesColimitsOfShape_of_isSifted sq hg hT hs⟩⟩

/-- A monoidal infinity-category that is a pullback of the nerve of the finite families of
filters on the natural numbers, along a map that cuts `[2]` into two points, is not good: its
tensor product, the meet, does not preserve the colimits of the shape of the nerve of the
natural numbers, which is small and sifted.  The principal filters of the initial segments
increase to the greatest filter, whose meet with the filter of cofinite sets is that filter,
while the meet of each of them with it is the least filter. -/
theorem not_isGoodMonoidal_of_isPullback_filter
    {t : V ⟶ nerve (MeetFam (Filter (ULift.{u + 1} ℕ)))}
    (sq : IsPullback t p (proj (Filter (ULift.{u + 1} ℕ))) g) (hg : NDelta.CutsTwo g i₀ i₁)
    (hp : IsDeltaMonoidal 1 p) : ¬ IsGoodMonoidal p := by
  intro hgood
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  exact not_preservesColimitsOfShape_nerve_nat sq hg hT monotone_principal_initial
    isLUB_iSup isLUB_iSup iSup_principal_inf_cofinite_ne
    ((hgood.2 _ small_nerve_nat_obj (isSifted_nerve_of_semilatticeSup _)).2 T hT)

end MeetFam

end InfinityCat
