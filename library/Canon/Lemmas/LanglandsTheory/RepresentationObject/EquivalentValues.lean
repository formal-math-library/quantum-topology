import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Naturally equivalent families of modules have equivalent values

Where families of modules are naturally equivalent over their algebras and indices, a property of
modules that passes to retracts on homology holds for the value of one if it holds for that of
the other.

## Main results

* `LanglandsTheory.RepresentationObject.forall_tupleOf_of_areNaturallyEquivalentOver`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry

namespace LanglandsTheory.RepresentationObject

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A property that passes to retracts on homology and holds for the modules at a vertex of one
of two naturally equivalent families of modules, each of one position, holds for those of the
other. -/
theorem forall_tupleOf_of_areNaturallyEquivalentOver {C : SSet.{u + 1}}
    {F G : C ⟶ moduleFamily k} (h : AreNaturallyEquivalentOver (moduleFamilyProj k) F G)
    (c : C _⦋0⦌) (hone : (moduleFamilyToNFin k).app _ (F.app _ c) = NFin.pt.{u + 1} 1)
    (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M)
    (hG : ∀ a, P ((tupleOf (G.app _ c)).obj a).toDGModule) :
    ∀ a, P ((tupleOf (F.app _ c)).obj a).toDGModule := by
  have := h.innerFibration
  obtain ⟨-, H, h₀, h₁, -, hk⟩ := h
  obtain ⟨e, he, hinv⟩ := hk c
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have := quasicategory_fibre (moduleFamilyProj k) ((F ≫ moduleFamilyProj k).app _ c)
  obtain ⟨I⟩ := hinv.nonempty_invStruct
  let f : (fibre (moduleFamilyProj k) ((F ≫ moduleFamilyProj k).app _ c) : SSet.{u + 1}) ⟶ moduleFamily k :=
    (fibre (moduleFamilyProj k) ((F ≫ moduleFamilyProj k).app _ c)).ι
  have hp : f ≫ moduleFamilyProj k = SSet.const ((F ≫ moduleFamilyProj k).app _ c) := fibre_ι_comp _ _
  have hbase : f ≫ moduleFamilyToAlgebra k =
      SSet.const ((moduleFamilyToAlgebra k).app _ (F.app _ c)) := by
    rw [← lift_fst (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc]
    exact (congrArg (· ≫ fst _ _) hp).trans ((SSet.const_comp _ _).trans rfl)
  have hnfin : f ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [← lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc]
    exact (congrArg (· ≫ snd _ _) hp).trans ((SSet.const_comp _ _).trans (congrArg SSet.const hone))
  let g : (fibre (moduleFamilyProj k) ((F ≫ moduleFamilyProj k).app _ c) : SSet.{u + 1}) ⟶
      (underlying (modProj ((moduleFamilyToAlgebra k).app _ (F.app _ c))) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.lift f (range_le_fibre _ _ _ hbase))
      (range_le_fibre _ _ _ ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans hnfin))
  have := isIso_homMk_of_invStruct (I.map g)
  have hsrc : (moduleFamily k).δ 1 e.1 = F.app _ c := by rw [he, δ_one_component, h₀]
  have htgt : (moduleFamily k).δ 0 e.1 = G.app _ c := by rw [he, δ_zero_component, h₁]
  have key := forall_tupleOf_of_retract (Retract.ofIso (@asIso _ _ _ _ _ this)) P hP
    (fun a => by rw [← htgt] at hG; exact hG a)
  rw [← hsrc]
  exact key

end LanglandsTheory.RepresentationObject

end
