import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Summands

/-!
# Classes of maps of sections over a coproduct

CoCartesian sections over a coproduct are the families of sections over the summands, also after
passing to homotopy categories: a class of maps is a family of classes on the summands.  So a map
that is a counit on the sections over the coproduct is one on every summand.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 2.1.7.
See more: Lurie, Kerodon, Notation 5.3.1.10 (Tag 02T1).

## Main results

* `LanglandsTheory.Sections.isEquivalence_pi'_restriction`: the homotopy categories.
* `LanglandsTheory.Sections.bijective_comp_of_pi`: counits in a product.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsTheory.Sections

variable {X S K : SSet.{w}} {q : X ⟶ S} [InnerFibration q] {u : K ⟶ S}
  {I : Type} {Ks : I → SSet.{w}} (a : ∀ i, Ks i ⟶ K)

/-- **The homotopy category of sections over a coproduct** is the product of those over the
summands. -/
theorem isEquivalence_pi'_restriction
    (ha : ∀ n, Function.Bijective fun x : Σ i : ULift.{w} I, (Ks i.down).obj n =>
      (a x.1.down).app n x.2) :
    (Functor.pi' fun i => mapHomotopyCategory
      ((truncation 2).map (restriction q (a i) (rfl : a i ≫ u = a i ≫ u)))).IsEquivalence := by
  have : ∀ i, Quasicategory (sectionsOver q (a i ≫ u)) := fun i =>
    quasicategory_sectionsOver inferInstance _
  obtain ⟨F, hF⟩ := exists_glue_sectionsOver (q := q) (u := u)
    (fun i : ULift.{w} I => a i.down) ha (L := ∏ᶜ fun i : I => sectionsOver q (a i ≫ u))
    fun i => Pi.π (fun i : I => sectionsOver q (a i ≫ u)) i.down
  let L : sectionsOver q u ⟶ ∏ᶜ fun i : I => sectionsOver q (a i ≫ u) :=
    Pi.lift fun i => restriction q (a i) rfl
  have : IsIso L := ⟨F, sectionsOver_hom_ext (fun i : ULift.{w} I => a i.down) ha fun i => by
      rw [Category.assoc, hF, Pi.lift_π]
      exact (Category.id_comp _).symm,
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Category.id_comp]
      exact hF ⟨i⟩⟩
  have : Quasicategory (sectionsOver q u) := quasicategory_sectionsOver inferInstance u
  exact isEquivalence_pi'_of_isEquivalence_pi_lift (InfinityCat.isEquivalence_of_isIso L)

/-- **A counit in a product is one in every factor**, for any family of maps between the factors
with an image of the sources. -/
theorem bijective_comp_of_pi {C D : I → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)]
    (F : ∀ i, C i ⥤ D i) {z : ∀ i, C i} {d : ∀ i, D i} (f : ∀ i, (F i).obj (z i) ⟶ d i)
    (h : ∀ v : ∀ i, C i, Function.Bijective fun t : (∀ i, v i ⟶ z i) =>
      (fun i => (F i).map (t i) ≫ f i : ∀ i, (F i).obj (v i) ⟶ d i))
    (j : I) (v : C j) :
    Function.Bijective fun t : v ⟶ z j => (F j).map t ≫ f j := by
  classical
  let v' : ∀ i, C i := Function.update z j v
  have hj : v' j = v := Function.update_self _ _ _
  have hne : ∀ i, i ≠ j → v' i = z i := fun i hi => Function.update_of_ne hi _ _
  let ext : (v ⟶ z j) → ∀ i, v' i ⟶ z i := fun t i =>
    if hi : i = j then (hi.symm ▸ (eqToHom hj ≫ t) : v' i ⟶ z i) else eqToHom (hne i hi)
  refine ⟨fun t t' e => ?_, fun s => ?_⟩
  · have := congrFun ((h v').1 (a₁ := ext t) (a₂ := ext t') (funext fun i => ?_)) j
    · exact (cancel_epi (eqToHom hj)).1 (by simpa [ext] using this)
    · by_cases hi : i = j
      · subst hi
        simp [ext, eqToHom_map, show (F i).map t ≫ f i = (F i).map t' ≫ f i from e]
      · simp [ext, hi]
  · obtain ⟨t, ht⟩ := (h v').2 fun i =>
      if hi : i = j then
        (hi.symm ▸ (eqToHom (congrArg (F j).obj hj) ≫ s) : (F i).obj (v' i) ⟶ d i)
      else eqToHom (congrArg (F i).obj (hne i hi)) ≫ f i
    refine ⟨eqToHom hj.symm ≫ t j, ?_⟩
    have := congrFun ht j
    simp only [↓reduceDIte] at this
    simp [eqToHom_map, this]

end LanglandsTheory.Sections

end
