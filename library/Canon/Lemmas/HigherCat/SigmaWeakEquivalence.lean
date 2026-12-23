import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Coproducts of weak homotopy equivalences

The coproduct of a family of weak homotopy equivalences, taken simplex by simplex, is a weak
homotopy equivalence: maps and homotopies out of a coproduct are families of them.

## Main results

* `HigherCat.sigmaSSet`, `HigherCat.sigmaMap`: the coproduct of a family of simplicial sets.
* `HigherCat.isWeakEquivalence_sigmaMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

variable {ι : Type u} {A B : ι → SSet.{u}}

/-- The coproduct of a family of simplicial sets, formed in each degree as a sum of types. -/
def sigmaSSet (A : ι → SSet.{u}) : SSet.{u} where
  obj n := Σ i, (A i).obj n
  map θ := ↾fun x => ⟨x.1, (A x.1).map θ x.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (Sigma.mk x.1) (by simp)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (Sigma.mk x.1) ((Functor.map_comp_apply (A x.1) θ θ' x.2).trans rfl)

/-- The inclusion of a summand. -/
def sigmaInj (A : ι → SSet.{u}) (i : ι) : A i ⟶ sigmaSSet A where
  app _ := ↾fun x => ⟨i, x⟩
  naturality _ _ _ := rfl

/-- The map out of a coproduct given by a family of maps. -/
def sigmaDesc {W : SSet.{u}} (g : ∀ i, A i ⟶ W) : sigmaSSet A ⟶ W where
  app n := ↾fun x => (g x.1).app n x.2
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact NatTrans.naturality_apply (g x.1) θ x.2

/-- The map of coproducts of a family of maps. -/
def sigmaMap (f : ∀ i, A i ⟶ B i) : sigmaSSet A ⟶ sigmaSSet B :=
  sigmaDesc fun i => f i ≫ sigmaInj B i

/-- Two maps out of a coproduct into a Kan complex with the same homotopy classes on the
summands have the same homotopy class. -/
theorem sigma_mk_eq_of_forall {W : SSet.{u}} [SSet.KanComplex W] {g g' : sigmaSSet A ⟶ W}
    (h : ∀ i, HomotopyClass.mk (sigmaInj A i ≫ g) = HomotopyClass.mk (sigmaInj A i ≫ g')) :
    HomotopyClass.mk g = HomotopyClass.mk g' := by
  let H := fun i => (nonempty_homotopy_of_mk_eq (h i)).some
  refine HomotopyClass.mk_eq_of_homotopy
    { h :=
        { app := fun n => ↾fun z => (H z.1.1).h.app n ((z.1.2, z.2) : (A z.1.1 ⊗ Δ[1] : SSet.{u}).obj n)
          naturality := fun _ _ θ => by
            refine ConcreteCategory.hom_ext _ _ fun z => ?_
            exact NatTrans.naturality_apply (H z.1.1).h θ
              ((z.1.2, z.2) : (A z.1.1 ⊗ Δ[1] : SSet.{u}).obj _) }
      h₀ := by
        ext n z
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (H z.1).h₀ n) z.2
      h₁ := by
        ext n z
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (H z.1).h₁ n) z.2
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- A coproduct of weak homotopy equivalences is a weak homotopy equivalence. -/
theorem isWeakEquivalence_sigmaMap (f : ∀ i, A i ⟶ B i) (hf : ∀ i, IsWeakEquivalence (f i)) :
    IsWeakEquivalence (sigmaMap f) := by
  intro W _
  refine ⟨fun c c' hc => ?_, fun c => ?_⟩
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk] at hc
    refine sigma_mk_eq_of_forall fun i => (hf i W).1 ?_
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk]
    exact HomotopyClass.mk_comp_congr_right (sigmaInj A i) hc
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    have hs := fun i => (hf i W).2 (HomotopyClass.mk (sigmaInj A i ≫ g))
    choose d hd using hs
    choose g' hg' using fun i => HomotopyClass.mk_surjective (d i)
    refine ⟨HomotopyClass.mk (sigmaDesc g'), ?_⟩
    rw [HomotopyClass.precomp_mk]
    refine sigma_mk_eq_of_forall fun i => ?_
    have := hd i
    rw [← hg', HomotopyClass.precomp_mk] at this
    exact this

end HigherCat
