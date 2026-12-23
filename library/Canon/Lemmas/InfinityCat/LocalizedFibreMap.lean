import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Maps of fibres between localisations

A map that takes one localisation at a class of edges to another localisation at the same class is
an equivalence. So a map over a base is an equivalence on a fibre when it extends a map whose
restriction to the fibre is a localisation along another such map.

## Main results

* `InfinityCat.isEquivalence_of_natEquiv_of_isLocalizationAt`: such a map is an equivalence.
* `InfinityCat.isEquivalence_fibreMap_of_isLocalizationAt`: the form on a fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.Localisation

namespace InfinityCat

variable {K : SSet.{u}} {W : K _⦋1⦌ → Prop}

/-- A map that takes one localisation to another at the same class is an equivalence. -/
theorem isEquivalence_of_natEquiv_of_isLocalizationAt {B B' : SSet.{u}} [Quasicategory B]
    [Quasicategory B'] {l : K ⟶ B} {l' : K ⟶ B'} (hl : IsLocalizationAt W l)
    (hl' : IsLocalizationAt W l') {e : B ⟶ B'} (h : NatEquiv (l ≫ e) l') : IsEquivalence e := by
  obtain ⟨T, hT, hlT⟩ := exists_isEquivalence_of_isLocalizationAt hl hl'
  exact hT.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
    (natEquiv_of_comp hl inferInstance (natEquiv_trans hlT (natEquiv_symm h))))

/-- A map over a base that takes `L` to `T` is an equivalence on a fibre on which `L` and `T` are
localisations at the same class. -/
theorem isEquivalence_fibreMap_of_isLocalizationAt {D X Y S : SSet.{u}} {r : D ⟶ S} {p : X ⟶ S}
    {q : Y ⟶ S} [InnerFibration p] [InnerFibration q] {L : D ⟶ X} {T : D ⟶ Y} {J : X ⟶ Y}
    (hL : L ≫ p = r) (hT : T ≫ q = r) (hJ : J ≫ q = p)
    (h : AreNaturallyEquivalentOver q (L ≫ J) T) (s : S _⦋0⦌) {j : K ⟶ (fibre r s : SSet.{u})}
    (hl : IsLocalizationAt W (j ≫ fibreMap L hL s))
    (hl' : IsLocalizationAt W (j ≫ fibreMap T hT s)) : IsEquivalence (fibreMap J hJ s) := by
  have := quasicategory_fibre p s
  have := quasicategory_fibre q s
  have hLJ : (L ≫ J) ≫ q = r := by rw [Category.assoc, hJ, hL]
  have e : fibreMap (L ≫ J) hLJ s = fibreMap L hL s ≫ fibreMap J hJ s := by
    rw [← cancel_mono (fibre q s).ι]
    simp
  refine isEquivalence_of_natEquiv_of_isLocalizationAt hl hl' ?_
  rw [Category.assoc, ← e]
  exact areNaturallyEquivalent_iff_natEquiv.1 ((h.fibreMap (hF := hLJ) (hG := hT) s).comp_left j)

end InfinityCat
