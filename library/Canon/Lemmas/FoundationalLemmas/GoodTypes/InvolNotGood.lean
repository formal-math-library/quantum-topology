import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.Lemmas.FoundationalLemmas.GoodTypes.InvolColimits
import Canon.Lemmas.InfinityCat.AxisCut

/-!
# Filtered colimits do not suffice for goodness

Types with an involution without fixed point, with disjoint union as each of `n` tensor
products, have an object and the colimits of all small filtered categories, and for `n = 1`
every tensor product preserves these colimits, being left adjoint to the diagonal.  They are not
good, as they lack the colimit of a small sifted shape.  So sifted shapes cannot be replaced by
filtered ones.

## Main results

* `FoundationalLemmas.GoodTypes.filtered_and_not_isGoodMonoidal_of_isDeltaOfSymmetric_invol`.
* `FoundationalLemmas.GoodTypes.filtered_and_not_isGoodDeltaMonoidal_of_isDeltaOfSymmetric_invol`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodTypes

variable {V : SSet.{1}} {p : V ⟶ NDelta.{1} 1}

/-- The monoidal infinity-category of involutions without fixed point with disjoint union has
the colimits of small filtered categories, its tensor products preserve them, and it is not
good: it lacks the colimits of a small sifted shape. -/
theorem filtered_and_not_isGoodMonoidal_of_isDeltaOfSymmetric_invol
    (h : IsDeltaOfSymmetric InvolFam.proj p) :
    IsDeltaMonoidal 1 p ∧
      (∀ (J : Type 1) [Category.{0} J] [Small.{0} J] [IsFiltered J],
        HasColimitsOfShape (nerve J) (deltaUnderlying 1 p : SSet.{1}) ∧
          ∀ T, IsMonoidalProduct p T → PreservesColimitsOfShape (nerve J) T) ∧
      ¬ IsGoodMonoidal.{0} p := by
  have hJ := filteredColimits_deltaUnderlying_invol h
  obtain ⟨t, sq⟩ := h
  exact ⟨isDeltaMonoidal_of_isPullback_cut sq InvolFam.isSymmetricMonoidal_proj,
    fun J _ _ _ => hJ J,
    fun hg => not_hasColimitsOfShape_deltaUnderlying_invol sq (NDelta.cut_corolla 1)
      (hg.2 _ small_nerve_involShape isSifted_nerve_involShape).1⟩

/-- With disjoint union as each of `n` tensor products, the involutions without fixed point have
an object and the colimits of small filtered categories, and are not good, for `n = 0` too. -/
theorem filtered_and_not_isGoodDeltaMonoidal_of_isDeltaOfSymmetric_invol {n : ℕ} {W : SSet.{1}}
    {q : W ⟶ NDelta.{1} n} (h : IsDeltaOfSymmetric InvolFam.proj q) :
    IsDeltaMonoidal n q ∧ Nonempty ((deltaUnderlying n q : SSet.{1}) _⦋0⦌) ∧
      (∀ (J : Type 1) [Category.{0} J] [Small.{0} J] [IsFiltered J],
        HasColimitsOfShape (nerve J) (deltaUnderlying n q : SSet.{1})) ∧
      ¬ IsGoodDeltaMonoidal.{0} n q := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq InvolFam.isSymmetricMonoidal_proj,
    ⟨(InvolFam.underlyingIso ≪≫ e.symm).hom.app _ (nerveEquiv.symm (InvolShape.incl.obj (.of 0)))⟩,
    fun J _ _ _ => (hasColimitsOfShape_nerve_freeInvol J).of_iso
      (InvolFam.underlyingIso ≪≫ e.symm), fun hg => ?_⟩
  rcases n with - | n
  · exact not_hasColimitsOfShape_deltaUnderlying_invol sq (NDelta.cut_corolla 0)
      ((hg.2.2 rfl).2 _ small_nerve_involShape isSifted_nerve_involShape)
  · let σ : Fin 1 ↪ Fin (n + 1) := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
    have hq : IsDeltaRestriction σ q (Limits.pullback.snd q (NDelta.axes.{1} σ)) :=
      ⟨_, IsPullback.of_hasPullback _ _⟩
    obtain ⟨t', sq'⟩ := exists_isPullback_axes_cut ⟨t, sq⟩ hq
    obtain ⟨m, i₀, i₁, hcut⟩ := NDelta.exists_cutsTwo_axes_cut σ
    exact not_hasColimitsOfShape_deltaUnderlying_invol sq' hcut.app_corolla
      ((hg.2.1 σ _ _ hq).2 _ small_nerve_involShape isSifted_nerve_involShape).1

end FoundationalLemmas.GoodTypes
