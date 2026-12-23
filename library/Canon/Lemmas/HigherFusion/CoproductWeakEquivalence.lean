/-
Disjoint unions of weak homotopy equivalences.
-/
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Disjoint unions of weak homotopy equivalences

A map of disjoint unions of simplicial sets that is a weak homotopy equivalence on each summand is
one: maps into a Kan complex and homotopies between them are given summand by summand, as the
product with an interval keeps disjoint unions.

* `HigherFusion.isWeakEquivalence_of_cofan`: the statement.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory HigherCat
open scoped Simplicial

namespace HigherFusion

variable {ι : Type v} {X Y : ι → SSet.{u}}

/-- Homotopies given on the summands of a coproduct give a homotopy. -/
theorem mk_eq_of_cofan {c : Cofan X} (hc : IsColimit c) {W : SSet.{u}} [SSet.KanComplex W]
    {g g' : c.pt ⟶ W}
    (h : ∀ i, HomotopyClass.mk (c.inj i ≫ g) = HomotopyClass.mk (c.inj i ≫ g')) :
    HomotopyClass.mk g = HomotopyClass.mk g' := by
  have H := fun i => (nonempty_homotopy_of_mk_eq (h i)).some
  have hc' := isColimitCofanMkObjOfIsColimit (tensorRight (Δ[1] : SSet.{u})) _ _
    (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _) (by simp) :
      c ≅ Cofan.mk c.pt fun i => c.inj i))
  let K : c.pt ⊗ (Δ[1] : SSet.{u}) ⟶ W := Cofan.IsColimit.desc hc' fun i => (H i).h
  have hK : ∀ i, c.inj i ▷ (Δ[1] : SSet.{u}) ≫ K = (H i).h := fun i =>
    Cofan.IsColimit.fac hc' (fun i => (H i).h) i
  refine HomotopyClass.mk_eq_of_homotopy
    { h := K
      h₀ := ?_
      h₁ := ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    rw [← SSet.ι₀_comp_assoc, hK, (H i).h₀]
    rfl
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    rw [← SSet.ι₁_comp_assoc, hK, (H i).h₁]
    rfl

/-- A map of disjoint unions that is a weak homotopy equivalence on each summand is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_of_cofan {c : Cofan X} {d : Cofan Y} (hc : IsColimit c)
    (hd : IsColimit d) (f : c.pt ⟶ d.pt) {g : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, c.inj i ≫ f = g i ≫ d.inj i) (hg : ∀ i, IsWeakEquivalence (g i)) :
    IsWeakEquivalence f := by
  intro W _
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective b
    simp only [HomotopyClass.precomp_mk] at hab
    refine mk_eq_of_cofan hd fun i => (hg i W).1 ?_
    simp only [HomotopyClass.precomp_mk]
    simp only [← Category.assoc, ← hf]
    simp only [Category.assoc]
    exact HomotopyClass.mk_comp_congr_right _ hab
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective a
    choose b hb using fun i => (hg i W).2 (HomotopyClass.mk (c.inj i ≫ a))
    choose b' hb' using fun i => HomotopyClass.mk_surjective (b i)
    refine ⟨HomotopyClass.mk (Cofan.IsColimit.desc hd b'), ?_⟩
    rw [HomotopyClass.precomp_mk]
    refine mk_eq_of_cofan hc fun i => ?_
    rw [← Category.assoc, hf, Category.assoc, Cofan.IsColimit.fac, ← HomotopyClass.precomp_mk,
      hb', hb]

end HigherFusion
