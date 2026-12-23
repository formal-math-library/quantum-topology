import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.FurtherNotions.ModuleTensor.Realise

/-!
# Exchanging the variables of a bilinear functor

The bilinear domain of two modules is isomorphic to that of the modules in the other order, over
the exchange of the two marked points, and bilinear functors correspond.  So the bar construction
of `M` and `N` is also a base change of the bilinear domain of `N` and `M`.

## Main definitions and results

* `FurtherNotions.bilinearDomain.swap`: the exchange, with `FurtherNotions.bilinearDomain.isPullback_swap`.
* `FurtherNotions.isBilinearFunctor_swap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

namespace NMarked

open InfinityCat.NMarked

/-- After the exchange the first marked point is the second one. -/
theorem relabel_otherPoint_keepFst :
    relabel.{u} otherPoint ≫ relabel keepFst = relabel keepSnd :=
  congrArg nerveMap (MarkedFin.relabel_comp otherPoint keepFst keepSnd fun i => by
    fin_cases i <;> rfl)

/-- After the exchange the second marked point is the first one. -/
theorem relabel_otherPoint_keepSnd :
    relabel.{u} otherPoint ≫ relabel keepSnd = relabel keepFst :=
  congrArg nerveMap (MarkedFin.relabel_comp otherPoint keepSnd keepFst fun i => by
    fin_cases i <;> rfl)

/-- Merging the marked points does not see the exchange. -/
theorem relabel_otherPoint_keepBoth :
    relabel.{u} otherPoint ≫ relabel keepBoth = relabel keepBoth :=
  congrArg nerveMap (MarkedFin.relabel_comp otherPoint keepBoth keepBoth fun _ => rfl)

/-- Exchanging twice changes nothing. -/
theorem relabel_otherPoint_otherPoint :
    relabel.{u} otherPoint ≫ relabel otherPoint = 𝟙 _ :=
  congrArg nerveMap ((MarkedFin.relabel_comp otherPoint otherPoint some fun i => by
    fin_cases i <;> rfl).trans (MarkedFin.relabel_some some fun _ => rfl))

end NMarked

namespace bilinearDomain

open InfinityCat.bilinearDomain

variable {V N M : SSet.{u}} (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
  (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)

/-- Exchange the two variables. -/
noncomputable def swap : modulePairs sN rN sM rM ⟶ modulePairs sM rM sN rN :=
  pair (sndVar sN rN sM rM) (fstVar sN rN sM rM)
    (toBase sN rN sM rM ≫ NMarked.relabel NMarked.otherPoint)
    (by rw [Category.assoc, NMarked.relabel_otherPoint_keepFst, sndVar_comp])
    (by rw [Category.assoc, NMarked.relabel_otherPoint_keepSnd, fstVar_comp])
    (sndVar_comp_algebra sN rN sM rM)

/-- The first variable after the exchange. -/
@[reassoc (attr := simp)]
theorem swap_fstVar : swap sN rN sM rM ≫ fstVar sM rM sN rN = sndVar sN rN sM rM :=
  pair_fstVar

/-- The second variable after the exchange. -/
@[reassoc (attr := simp)]
theorem swap_sndVar : swap sN rN sM rM ≫ sndVar sM rM sN rN = fstVar sN rN sM rM :=
  pair_sndVar

/-- The marked points are exchanged. -/
@[reassoc (attr := simp)]
theorem swap_toBase : swap sN rN sM rM ≫ toBase sM rM sN rN =
    toBase sN rN sM rM ≫ NMarked.relabel NMarked.otherPoint :=
  pair_toBase

/-- Exchanging twice changes nothing. -/
@[reassoc (attr := simp)]
theorem swap_swap : swap sN rN sM rM ≫ swap sM rM sN rN = 𝟙 _ :=
  hom_ext (by simp) (by simp) (by simp [NMarked.relabel_otherPoint_otherPoint])

/-- The exchange of the variables lies, as an isomorphism, over that of the marked points. -/
theorem isPullback_swap : IsPullback (swap sN rN sM rM) (toBase sN rN sM rM)
    (toBase sM rM sN rN) (NMarked.relabel NMarked.otherPoint) :=
  have : IsIso (swap sN rN sM rM) := ⟨swap sM rM sN rN, swap_swap .., swap_swap ..⟩
  have : IsIso (NMarked.relabel.{u} NMarked.otherPoint) :=
    ⟨_, NMarked.relabel_otherPoint_otherPoint, NMarked.relabel_otherPoint_otherPoint⟩
  IsPullback.of_horiz_isIso ⟨swap_toBase ..⟩

variable {sN rN sM rM} in
/-- Over the empty set the exchange of the variables is that of the factors of a product. -/
theorem comp_ends_of_swap
    {j : (fibre (toBase sN rN sM rM) (NMarked.pt 0) : SSet.{u}) ⟶
      fibre (toBase sM rM sN rN) (NMarked.pt 0)}
    (hj : j ≫ (fibre _ _).ι = (fibre _ _).ι ≫ swap sN rN sM rM) :
    j ≫ ends sM rM sN rN = ends sN rN sM rM ≫ (β_ _ _).hom := by
  have e₁ := ends_fst_ι sM rM sN rN
  have e₁' := ends_fst_ι sN rN sM rM
  have e₂ := ends_snd_ι sM rM sN rN
  have e₂' := ends_snd_ι sN rN sM rM
  simp only [Category.assoc] at e₁ e₁' e₂ e₂'
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← cancel_mono (fibre sM (NMarked.pt 0)).ι]
    simp only [Category.assoc, braiding_hom_fst_assoc, e₁, e₂', reassoc_of% hj, swap_fstVar]
  · rw [← cancel_mono (fibre sN (NMarked.pt 0)).ι]
    simp only [Category.assoc, braiding_hom_snd_assoc, e₂, e₁', reassoc_of% hj, swap_sndVar]

/-- **The balanced value of a functor of pairs is that of the functor with the variables
exchanged.** -/
theorem IsBalancedValue.of_swap {T : SSet.{u}} {q : V ⟶ NFin.{u}} {sT : T ⟶ NMarked.{u} Unit}
    {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
    {hN : rN ≫ q = sN ≫ NMarked.collapse} {hM : rM ≫ q = sM ≫ NMarked.collapse}
    {P : modulePairs sN rN sM rM ⟶ T}
    {Q : bar q sM rM sN rN hM hN ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}
    (h : IsBalancedValue hM hN (swap sM rM sN rN ≫ P) Q) :
    modulePairs.IsBalancedValue q sN rN sM rM sT hN hM P Q := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h
  refine ⟨ofBar q sM rM sN rN hM hN ≫ swap sM rM sN rN, G, ⟨?_, ?_, ?_⟩, hG, ?_, hG₁, hGc⟩
  · rw [Category.assoc, swap_sndVar, ofBar, pair_fstVar]
  · rw [Category.assoc, swap_fstVar, ofBar, pair_sndVar]
  · rw [Category.assoc, swap_toBase, ofBar, pair_toBase_assoc, Category.assoc]
  · rw [hG₀, Category.assoc]

end bilinearDomain

/-- **Bilinear functors with the variables exchanged are bilinear.** -/
theorem isBilinearFunctor_swap {V N M T : SSet.{u}} {q : V ⟶ NFin.{u}}
    {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
    {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) {P : modulePairs sN rN sM rM ⟶ T}
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) :
    modulePairs.IsBilinearFunctor.{w} sM rM sN rN sT rT (bilinearDomain.swap sM rM sN rN ≫ P) := by
  obtain ⟨hPr, hPs, hPc, H, hH, hHP⟩ := modulePairs.isBilinearFunctor_iff.1 hP
  refine modulePairs.isBilinearFunctor_iff.2
    ⟨?_, ?_, fun e he => hPc _ ?_, (β_ _ _).hom ≫ H, ?_, ?_⟩
  · rw [Category.assoc, hPr, bilinearDomain.toAlgebra, bilinearDomain.swap_fstVar_assoc,
      bilinearDomain.sndVar_comp_algebra]
  · rw [Category.assoc, hPs, bilinearDomain.swap_toBase_assoc, NMarked.relabel_otherPoint_keepBoth]
  · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (bilinearDomain.isCoCartesianFibration_toBase hN.comp_eq hN.isCoCartesianFibration
        hN.isCoCartesianEdge_map hM) (bilinearDomain.isPullback_swap ..) e).2 he
  · exact FurtherTheory.RightTensored.preservesColimitsInEachVariable_braiding hH
  · let j : (fibre (bilinearDomain.toBase sM rM sN rN) (NMarked.pt 0) : SSet.{u}) ⟶
        fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt 0) :=
      fibreMapOver (NMarked.relabel NMarked.otherPoint) _ (bilinearDomain.swap_toBase ..) _
    have h := hHP.comp_left j
    have e := congrArg (· ≫ H) (bilinearDomain.comp_ends_of_swap (j := j) (Subcomplex.lift_ι _ _))
    simp only [Category.assoc] at e
    exact (congrArg (AreNaturallyEquivalent _) e).mp h

end FurtherNotions
