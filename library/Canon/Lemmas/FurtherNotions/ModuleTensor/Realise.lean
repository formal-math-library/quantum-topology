import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.FurtherNotions.ModuleTensor.Bar
import Canon.Lemmas.FurtherNotions.ModuleTensor.ToFibre

/-!
# The balanced functor of a bilinear functor

Let `(sN, rN)`, `(sM, rM)` and `(sT, rT)` be modules over a symmetric monoidal infinity-category
`q` and `P` a bilinear functor on `(N, M)` with values in `T`.  On the two-sided bar construction
of `N` and `M` it takes values over all finite sets with a marked point; letting all points act on
the marked one takes these to the underlying infinity-category of `T`.  The functor obtained is
balanced, and it preserves small colimits in each variable if `P` does.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main definitions

* `FurtherNotions.bilinearDomain.IsBalancedValue`: a functor on the bar construction is that of a
  bilinear functor.

## Main results

* `FurtherNotions.bilinearDomain.exists_isBalancedValue`
* `FurtherNotions.bilinearDomain.IsBalancedValue.isBalancedCocontinuous`
* `FurtherNotions.bilinearDomain.IsBalancedValue.comp`: compatibility with linear functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

namespace NMarked

open InfinityCat.NMarked

/-- At the start there are all steps. -/
theorem ι₀_absorbSteps : ι₀ ≫ absorbSteps.{u} = cutBetween ≫ relabel keepBoth :=
  ι₀_nerveHomotopy _

/-- At the end there are none. -/
theorem ι₁_absorbSteps : ι₁ ≫ absorbSteps.{u} = SSet.const (pt 0) :=
  (ι₁_nerveHomotopy _).trans (nerveMap_const (J := (DeltaN.{u} 1)ᵒᵖ) _)

/-- Over the interval without steps nothing moves. -/
theorem const_absorbSteps (K : SSet.{u}) :
    (SSet.const (NDelta.pt fun _ => ⦋0⦌) : K ⟶ NDelta.{u} 1) ▷ Δ[1] ≫ absorbSteps =
      SSet.const (pt 0) := by
  have h : lift (SSet.const (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)) (𝟙 Δ[1]) ≫ absorbSteps =
      SSet.const (pt 0) := by
    refine SSet.yonedaEquiv.injective
      ((component_nerveHomotopy _ (op (DeltaN.of fun _ : Fin 1 => ⦋0⦌))).trans ?_)
    rw [SSet.yonedaEquiv_const_one]
    exact ComposableArrows.ext₁ rfl rfl (funext fun i => i.elim0)
  have e : (SSet.const (NDelta.pt fun _ => ⦋0⦌) : K ⟶ NDelta.{u} 1) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [e, Category.assoc, h, comp_const]

end NMarked

namespace bilinearDomain

open InfinityCat.bilinearDomain

variable {V N M T T' : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {sT' : T' ⟶ NMarked.{u} Unit} (hN : rN ≫ q = sN ≫ NMarked.collapse)
  (hM : rM ≫ q = sM ≫ NMarked.collapse)

/-- A functor `Q` from the bar construction of two modules to the underlying infinity-category of a
third is the *balanced value* of a map `P` out of the bilinear domain if it is got from the values
of `P` on the bar construction by letting all points act on the marked one. -/
def IsBalancedValue (P : modulePairs sN rN sM rM ⟶ T)
    (Q : bar q sN rN sM rM hN hM ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})) : Prop :=
  IsTransportToFibre sT (bar.toDelta q sN rN sM rM hN hM ▷ Δ[1] ≫ NMarked.absorbSteps)
    (ofBar q sN rN sM rM hN hM ≫ P) Q

/-- A map out of the bilinear domain over merging the marked points has a balanced value. -/
theorem exists_isBalancedValue (hT : IsCoCartesianFibration sT)
    {P : modulePairs sN rN sM rM ⟶ T}
    (hP : P ≫ sT = toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth) :
    ∃ Q, IsBalancedValue hN hM (sT := sT) P Q := by
  refine exists_isTransportToFibre hT _ ?_ ?_
  · rw [ι₀_comp_assoc, NMarked.ι₀_absorbSteps, Category.assoc, hP,
      (isPullback_ofBar q sN rN sM rM hN hM).w_assoc]
  · rw [ι₁_comp_assoc, NMarked.ι₁_absorbSteps, comp_const]

variable {hN hM} {P : modulePairs sN rN sM rM ⟶ T}
  {Q Q' : bar q sN rN sM rM hN hM ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}

/-- Linear functors preserve balanced values. -/
theorem IsBalancedValue.comp (hQ : IsBalancedValue hN hM P Q) (F : T ⟶ T') (hF : F ≫ sT' = sT)
    (hFc : ∀ e : T _⦋1⦌, IsCoCartesianEdge sT e → IsCoCartesianEdge sT' (F.app _ e)) :
    IsBalancedValue hN hM (P ≫ F) (Q ≫ fibreMap F hF (NMarked.pt 0)) := by
  have := hQ.comp_right F hF hFc
  rwa [Category.assoc] at this

/-- **The balanced value of a bilinear functor is balanced and preserves small colimits in each
variable.** -/
theorem IsBalancedValue.isBalancedCocontinuous (hN' : IsCommutativeModule q sN rN)
    (hM' : IsCommutativeModule q sM rM) (hT : IsCoCartesianFibration sT)
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P) (hQ : IsBalancedValue hN hM P Q) :
    IsBalancedCocontinuous.{w} (associativeMonoidal q) (rightRestrictionToMonoidal q sN rN hN)
      (commutativeModuleRestrictionToMonoidal q sM rM hM) Q := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨-, hPs, hPc, H, hH, hHP⟩ := modulePairs.isBilinearFunctor_iff.1 hP
  refine ⟨fun e he => hQ.isInvertibleEdge_app hT.1 ?_, ?_⟩
  · rw [NatTrans.comp_app_apply]
    exact hPc _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (isCoCartesianFibration_toBase hN'.comp_eq hN'.isCoCartesianFibration
        hN'.isCoCartesianEdge_map hM') (isPullback_ofBar q sN rN sM rM hN hM) e).2 he)
  · have : InnerFibration sT := hT.1
    have : Quasicategory T := quasicategory_of_innerFibration sT
    have : Quasicategory (fibre sT (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
    obtain ⟨e, a, b, he, -, -, hab⟩ := exists_ends_ofBar q sN rN sM rM hN hM
    refine ⟨(a.hom ⊗ₘ b.hom) ≫ H, by simpa using hH.conj a b (Iso.refl _), ?_⟩
    have h₁ := hQ.comp_left (fibre (bar.toDelta q sN rN sM rM hN hM) (NDelta.pt fun _ => ⦋0⦌)).ι
    have hι : (fibre (toBase sN rN sM rM) (NMarked.pt 0)).ι ≫ P =
        fibreMapOver (NMarked.relabel NMarked.keepBoth) P hPs (NMarked.pt 0) ≫ (fibre _ _).ι :=
      (Subcomplex.lift_ι _ _).symm
    rw [← comp_whiskerRight_assoc, fibre_ι_comp, NMarked.const_absorbSteps, ← reassoc_of% he, hι,
      ← Category.assoc] at h₁
    have hH' := congrArg (· ≫ H) hab
    simp only [Category.assoc] at hH'
    exact (congrArg (AreNaturallyEquivalent _) hH'.symm).mp
      ((h₁.areNaturallyEquivalent_of_const hT.1).symm.trans (hHP.comp_left e.hom))

end bilinearDomain

end FurtherNotions
