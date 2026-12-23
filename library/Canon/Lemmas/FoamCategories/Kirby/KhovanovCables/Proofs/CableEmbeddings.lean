/-
The values of cabling functors and of towers as classes of labelled states.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.CobordismAction
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableComparison
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SatelliteEmbeddings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ShellClasses
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerClasses

/-!
# Cabling functors and towers on labelled states

The homologies of the framed cables of a link and those of the towers of its cables are the classes
of the cycles of the same labelled states, in the same bidegrees.

## Main definitions

* `FoamCat.CableSetting.valueClass`: the classes of the values of a cabling functor.
* `FoamCat.CableComparison.stagesClass`: the classes of the homologies of the towers.

## Main results

* `FoamCat.CableComparison.range_valueClass`: both have the same images.
-/

open CategoryTheory
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open scoped Manifold

noncomputable section

namespace FoamCat

/-- The writhe of a drawn link, by the crossings of its mirror image. -/
theorem sum_crossingSign_eq (X : DrawnLink) : ∑ c, X.diagram.crossingSign c =
    ((mirrorDrawn X).diagram.numNegative : ℤ) - (mirrorDrawn X).diagram.numPositive := by
  classical
  obtain ⟨A⟩ := exists_arcDictionary X
  rw [(numNegative_eq A).1, (numNegative_eq A).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [GlFoam.DrawnDiagram.crossingSign]
  split_ifs <;> rfl

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []} (S : CableSetting T)

/-- The diagram of the mirror image of the framed cable with the numbers `m` of parallels. -/
abbrev CableSetting.framedCode (m : Fin r → ℕ) : Canon.LinkDiagram :=
  S.code (arePlaces_copyRadius (m := m))

variable (k) in
/-- Comparisons of the towers of the framed cable with the numbers `m` of parallels. -/
abbrev FramedComparison (m : Fin r → ℕ) : Type :=
  CableComparison k S (arePlaces_copyRadius (m := m))

variable {A : Lasagna.Theory.{0} k 2} {F : MultilinearFunctor k r}
  (e : ∀ (X : DrawnLink) (K : Lasagna.SphereLink), Lasagna.IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p))
  (η : ∀ (t : Fin r → ℤ) (m : Fin r → ℕ) (p : ℤ × ℤ), F.toFunctor.obj (powers k t m) p ≃ₗ[k]
    A.space (framedCable S.tube m) (shiftedDegree t p))

/-- **The classes of the values of a cabling functor** as classes of labelled states. -/
def CableSetting.valueClass (t : Fin r → ℤ) (m : Fin r → ℕ) (p : ℤ × ℤ) :
    F.toFunctor.obj (powers k t m) p →ₗ[k] StateClasses k (S.framedCode m) :=
  linkClass e _ (S.isVerticalLink_cable m) _ ∘ₗ (η t m p).toLinearMap

variable {S} {m : Fin r → ℕ} (C : FramedComparison k S m)

/-- **The classes of the homology of a tower** as classes of labelled states. -/
def CableComparison.stagesClass (t : Fin r → ℤ) (p : ℤ × ℤ) :
    (tautologicalHomology k).obj (towerObj k 0 (S.stages t m) (S.towerAfter_stages t m)) p →ₗ[k]
      StateClasses k (S.framedCode m) :=
  towerClass (C.isStateComparison t) p

/-- **Both are the same classes.** -/
theorem CableComparison.range_valueClass (t : Fin r → ℤ) (p : ℤ × ℤ) :
    LinearMap.range (S.valueClass e η t m p) = LinearMap.range (C.stagesClass t p) := by
  rw [CableSetting.valueClass, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    range_linkClass]
  refine Eq.trans (congrArg _ ?_) (range_towerClass (C.isStateComparison t) p).symm
  rw [framedDegree, sum_crossingSign_eq]
  push_cast
  ring

end FoamCat

end
