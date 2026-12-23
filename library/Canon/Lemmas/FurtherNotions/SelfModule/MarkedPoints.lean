import Canon.InfinityCat.MarkedFinSet
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.NerveHomotopyZero

/-!
# The number of marked points

The finite sets with one marked point and those with two form categories that are not equivalent:
some object has exactly two maps to another one in the first, and none has in the second.  Hence no
simplicial set has trivial fibrations to both nerves.

## Main results

* `FurtherNotions.nonempty_hom_equiv`: classes of edges over the nerve of a category.
* `FurtherNotions.not_trivialFibrations_fin_two`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FurtherNotions

/-- The maps of a category are the classes of edges of its nerve. -/
theorem bijective_nerveToCat_map {D : Type (u + 1)} [Category.{u} D] (v w : (nerve D) _⦋0⦌) :
    Function.Bijective fun f : hoObj v ⟶ hoObj w => (nerveToCat D).map f := by
  constructor
  · intro f g h
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    exact congrArg (fun e : Edge v w => Truncated.HomotopyCategory.homMk e.toTruncated)
      (nerve.homEquiv.injective ((nerveToCat_homMk e).symm.trans (h.trans (nerveToCat_homMk e'))))
  · exact fun m => ⟨Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm m).toTruncated,
      (nerveToCat_homMk _).trans (Equiv.apply_symm_apply _ m)⟩

/-- A trivial fibration onto the nerve of a category identifies the classes of edges with the maps
of the category. -/
theorem nonempty_hom_equiv {D : Type (u + 1)} [Category.{u} D] {W : SSet.{u + 1}} {p : W ⟶ nerve D}
    (hp : trivialFibrations p) {x y : W _⦋0⦌} {a b : D} (hx : p.app _ x = nerveEquiv.symm a)
    (hy : p.app _ y = nerveEquiv.symm b) : Nonempty ((hoObj x ⟶ hoObj y) ≃ (a ⟶ b)) := by
  obtain rfl : nerveEquiv (p.app _ x) = a := hx ▸ nerveEquiv.apply_symm_apply a
  obtain rfl : nerveEquiv (p.app _ y) = b := hy ▸ nerveEquiv.apply_symm_apply b
  have := quasicategory_of_trivialFibrations hp
  have := isEquivalence_hoFunctor_map (isEquivalence_of_trivialFibration p fun n =>
    hp _ (MorphismProperty.monomorphisms.infer_property _))
  exact ⟨(Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map p).toFunctor).homEquiv.trans
    (Equiv.ofBijective _ (bijective_nerveToCat_map _ _))⟩

/-- A simplicial set with a trivial fibration to the sets with one marked point has none to those
with two. -/
theorem not_trivialFibrations_fin_two {W : SSet.{1}} {p : W ⟶ NMarked.{1} Unit}
    {q : W ⟶ NMarked.{1} (Fin 2)} (hp : trivialFibrations p) : ¬ trivialFibrations q := by
  intro hq
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations hp
  have hσ' : ∀ n, p.app _ (σ.app _ (NMarked.pt n)) = NMarked.pt n := fun n =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _
  obtain ⟨e⟩ := nonempty_hom_equiv hp (hσ' 1) (hσ' 0)
  obtain ⟨e'⟩ := nonempty_hom_equiv hq (Equiv.symm_apply_apply nerveEquiv _).symm
    (Equiv.symm_apply_apply nerveEquiv _).symm
  have h := Nat.card_congr (e.symm.trans e')
  generalize nerveEquiv (q.app _ (σ.app _ (NMarked.pt 1))) = a at h
  generalize nerveEquiv (q.app _ (σ.app _ (NMarked.pt 0))) = b at h
  change Nat.card (Fin 1 → Option (Unit ⊕ Fin 0)) =
    Nat.card (Fin a.card → Option (Fin 2 ⊕ Fin b.card)) at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_sum, Fintype.card_unit] at h
  obtain h₀ | h₀ := Nat.eq_zero_or_pos a.card
  · simp [h₀] at h
  · have := Nat.le_self_pow h₀.ne' (2 + b.card + 1)
    omega

end FurtherNotions
