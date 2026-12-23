import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule

/-!
# The action on the two variables of a pair

In the domain of bilinear functors out of two modules over `V` a map of sets with two marked
points acts on each variable as the map that keeps only the marked point of this variable.  So a
point sent to the first marked point acts on the first variable and leaves the second as it is.

See more: Lurie, *Higher algebra*, Section 4.4.1.

## Main results

* `FurtherNotions.areNaturallyEquivalent_comp_fibreMapOver`
* `FurtherNotions.areNaturallyEquivalent_fstFamily`
* `FurtherNotions.areNaturallyEquivalent_sndFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-- A map over a map of bases that preserves coCartesian edges commutes with associated functors
up to natural equivalence. -/
theorem areNaturallyEquivalent_comp_fibreMapOver {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ T}
    (hq : IsCoCartesianFibration q) (g : S ⟶ T) (i : X ⟶ Y) (h : i ≫ q = p ≫ g)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (i.app _ e))
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hF : IsAssociatedFunctor p f F)
    {G : (fibre q (g.app _ s) : SSet.{u}) ⟶ fibre q (g.app _ t)}
    (hG : IsAssociatedFunctor q (f.map g) G) :
    AreNaturallyEquivalent (F ≫ fibreMapOver g i h t) (fibreMapOver g i h s ≫ G) := by
  obtain ⟨m, ⟨hmp, hmc⟩, hm₀, hm₁⟩ := hF
  obtain ⟨n, ⟨hnq, hnc⟩, hn₀, hn₁⟩ := hG
  have hι : ∀ v, fibreMapOver g i h v ≫ (fibre q (g.app _ v)).ι = (fibre p v).ι ≫ i := fun v =>
    Subcomplex.lift_ι _ _
  refine Straightening.areNaturallyEquivalent_of_transformations hq (f.map g).tgt_eq (G := m ≫ i)
    (G' := fibreMapOver g i h s ▷ Δ[1] ≫ n) ⟨?_, fun k => ?_⟩
    ⟨by rw [Category.assoc, hnq, whiskerRight_snd_assoc], fun k => ?_⟩ ?_ ?_ ?_
  · rw [Category.assoc, h, reassoc_of% hmp, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hc _ (hmc k)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hnc _
  · rw [ι₀_comp_assoc, hn₀, hι, ← Category.assoc ι₀, hm₀]
  · rw [← Category.assoc, hm₁, Category.assoc, Category.assoc, hι]
  · rw [ι₁_comp_assoc, hn₁, Category.assoc]

/-- A functor associated to the image of a map of marked sets is one for the image of its edge. -/
theorem isAssociatedFunctor_relabel {N : SSet.{u}} {s : N ⟶ NMarked.{u} Unit}
    (ψ : Fin 2 → Option Unit) {m n : ℕ} (φ : MarkedFin.of.{u} (ι := Fin 2) m ⟶ MarkedFin.of n)
    {F : (fibre s (NMarked.pt m) : SSet.{u}) ⟶ fibre s (NMarked.pt n)}
    (hF : IsAssociatedFunctor s (nerve.edgeMk ((MarkedFin.relabel ψ).map φ)) F) :
    IsAssociatedFunctor s ((nerve.edgeMk φ).map (NMarked.relabel ψ)) F := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  have e : ((nerve.edgeMk φ).map (NMarked.relabel ψ)).edge =
      (nerve.edgeMk ((MarkedFin.relabel ψ).map φ)).edge := nerveMap_app_mk₁ _ _
  exact ⟨h, e ▸ hh, h₀, h₁⟩

variable {V B C : SSet.{u}} {q : V ⟶ NFin.{u}} (qB : B ⟶ NFin.{u}) (qC : C ⟶ NFin.{u})
  (fB : V ⟶ B) (fC : V ⟶ C)

/-- The set with two marked points of a pair of objects of two modules. -/
noncomputable abbrev pairsToBase : functorPairs qB qC fB fC ⟶ NMarked.{u} (Fin 2) :=
  bilinearDomain.toBase (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
    (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC)

/-- The family of the first variable of a pair: the images of the objects that act and, as the
last one, the first variable. -/
noncomputable def fstFamily (n : ℕ) :
    (fibre (pairsToBase qB qC fB fC) (NMarked.pt n) : SSet.{u}) ⟶ fibre qB (NFin.pt (n + 1)) :=
  fibreMapOver (NMarked.relabel NMarked.keepFst) (bilinearDomain.fstVar _ _ _ _)
    (bilinearDomain.fstVar_comp _ _ _ _) (NMarked.pt n) ≫ functorModuleFamily qB fB n

/-- The family of the second variable of a pair. -/
noncomputable def sndFamily (n : ℕ) :
    (fibre (pairsToBase qB qC fB fC) (NMarked.pt n) : SSet.{u}) ⟶ fibre qC (NFin.pt (n + 1)) :=
  fibreMapOver (NMarked.relabel NMarked.keepSnd) (bilinearDomain.sndVar _ _ _ _)
    (bilinearDomain.sndVar_comp _ _ _ _) (NMarked.pt n) ≫ functorModuleFamily qC fC n

variable {qB qC fB fC} (hq : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
  (hC : IsSymmetricMonoidal qC) (hfB : IsSymMonFunctor q qB fB) (hfC : IsSymMonFunctor q qC fC)
  {m n : ℕ} (φ : MarkedFin.of.{u} (ι := Fin 2) m ⟶ MarkedFin.of n)
  {A : (fibre (pairsToBase qB qC fB fC) (NMarked.pt m) : SSet.{u}) ⟶
    fibre (pairsToBase qB qC fB fC) (NMarked.pt n)}
  (hA : IsAssociatedFunctor (pairsToBase qB qC fB fC) (nerve.edgeMk φ) A)

include hq hB hC hfB hfC hA

/-- A map of sets with two marked points acts on the first variable as the map that keeps only
the first marked point. -/
theorem areNaturallyEquivalent_fstFamily
    {G : (fibre qB (NFin.pt (m + 1)) : SSet.{u}) ⟶ fibre qB (NFin.pt (n + 1))}
    (hG : IsAssociatedFunctor qB (nerve.edgeMk
      (MarkedFin.withMarked.map ((MarkedFin.relabel NMarked.keepFst).map φ))) G) :
    AreNaturallyEquivalent (A ≫ fstFamily qB qC fB fC n) (fstFamily qB qC fB fC m ≫ G) := by
  have hN := isCommutativeModule_functorModule hq hB hfB
  have hM := isCommutativeModule_functorModule hq hC hfC
  have := hB.isCoCartesianFibration.1
  have := quasicategory_fibre qB (NFin.pt (n + 1))
  obtain ⟨F, hF⟩ := hN.isCoCartesianFibration.exists_isAssociatedFunctor
    (nerve.edgeMk ((MarkedFin.relabel NMarked.keepFst).map φ) :
      Edge (NMarked.pt.{u} (ι := Unit) m) (NMarked.pt n))
  have h₁ := (areNaturallyEquivalent_comp_fibreMapOver hN.isCoCartesianFibration
    (NMarked.relabel NMarked.keepFst) _ (bilinearDomain.fstVar_comp _ _ _ _)
    (fun e he => ((bilinearDomain.isCoCartesianEdge_toBase_iff hN.comp_eq
      hN.isCoCartesianFibration hN.isCoCartesianEdge_map hM e).1 he).1) hA
        (isAssociatedFunctor_relabel NMarked.keepFst φ hF)).comp_right
          (functorModuleFamily qB fB n)
  have h₂ := (areNaturallyEquivalent_functorModuleFamily hq hB hfB _ hF hG).comp_left
    (fibreMapOver (NMarked.relabel NMarked.keepFst) (bilinearDomain.fstVar _ _ _ _)
      (bilinearDomain.fstVar_comp (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
        (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC)) (NMarked.pt m))
  exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (Category.assoc _ _ _).symm).mp
    (h₁.trans ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm rfl).mp h₂))

/-- A map of sets with two marked points acts on the second variable as the map that keeps only
the second marked point. -/
theorem areNaturallyEquivalent_sndFamily
    {G : (fibre qC (NFin.pt (m + 1)) : SSet.{u}) ⟶ fibre qC (NFin.pt (n + 1))}
    (hG : IsAssociatedFunctor qC (nerve.edgeMk
      (MarkedFin.withMarked.map ((MarkedFin.relabel NMarked.keepSnd).map φ))) G) :
    AreNaturallyEquivalent (A ≫ sndFamily qB qC fB fC n) (sndFamily qB qC fB fC m ≫ G) := by
  have hN := isCommutativeModule_functorModule hq hB hfB
  have hM := isCommutativeModule_functorModule hq hC hfC
  have := hC.isCoCartesianFibration.1
  have := quasicategory_fibre qC (NFin.pt (n + 1))
  obtain ⟨F, hF⟩ := hM.isCoCartesianFibration.exists_isAssociatedFunctor
    (nerve.edgeMk ((MarkedFin.relabel NMarked.keepSnd).map φ) :
      Edge (NMarked.pt.{u} (ι := Unit) m) (NMarked.pt n))
  have h₁ := (areNaturallyEquivalent_comp_fibreMapOver hM.isCoCartesianFibration
    (NMarked.relabel NMarked.keepSnd) _ (bilinearDomain.sndVar_comp _ _ _ _)
    (fun e he => ((bilinearDomain.isCoCartesianEdge_toBase_iff hN.comp_eq
      hN.isCoCartesianFibration hN.isCoCartesianEdge_map hM e).1 he).2) hA
        (isAssociatedFunctor_relabel NMarked.keepSnd φ hF)).comp_right
          (functorModuleFamily qC fC n)
  have h₂ := (areNaturallyEquivalent_functorModuleFamily hq hC hfC _ hF hG).comp_left
    (fibreMapOver (NMarked.relabel NMarked.keepSnd) (bilinearDomain.sndVar _ _ _ _)
      (bilinearDomain.sndVar_comp (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
        (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC)) (NMarked.pt m))
  exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (Category.assoc _ _ _).symm).mp
    (h₁.trans ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm rfl).mp h₂))

end FurtherNotions
