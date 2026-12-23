import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Forget
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.BarCocone
import Canon.Lemmas.InfinityCat.TwoStepTransport

/-!
# The balanced value of the functor of pairs of an edge

Let `f` be an edge over the active map `⟨2⟩ ⟶ ⟨1⟩` between modules among presentable
infinity-categories, and let `P` be its functor of pairs.  The bar construction of the two members
of the source consists of the infinity-categories of `f` at the steps of the intervals, with two
marked points.  There the balanced value of `P` is transport along the maps that send all points to
one.

## Main results

* `InfinityCat.PrLTensor.exists_transport_of_isFoldFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory FurtherNotions.MarkedFin
open FurtherNotions (IsTransportToFibre)

namespace InfinityCat

namespace SemiInertFrom

/-- The semi-inert maps out of the start of an arrow are part of those out of its ends. -/
theorem mono_nerveMap_inclStart {m n : ℕ} (f : FinPtd.of.{u} n ⟶ FinPtd.of m) :
    Mono (nerveMap (inclStart (f := f))) := by
  have h₁ : Function.Injective (inclStart (f := f)).obj := by
    rintro ⟨⟨l, r, a⟩, ha⟩ ⟨⟨l', r', a'⟩, ha'⟩ h
    obtain rfl : l = l' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : r = r' := congrArg (fun t => t.obj.right) h
    injection h with h
    injection h with _ _ h
    obtain rfl : a = a' := h
    rfl
  have h₂ : (inclStart (f := f)).Faithful := ⟨fun h => hom_ext (congrArg (fun t => t.hom.right) h)⟩
  have : ∀ k, Mono ((nerveMap (inclStart (f := f))).app k) := fun k => (mono_iff_injective _).2
    fun x y h => by
      refine CategoryTheory.Functor.ext (fun i => h₁ (CategoryTheory.Functor.congr_obj h i))
        fun i j g => (inclStart (f := f)).map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact CategoryTheory.Functor.congr_hom h g
  exact NatTrans.mono_of_mono_app _

end SemiInertFrom

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X Y : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
  {hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 2}
  {hY : (commutativeModulesOver.proj proj.{w, u} B).app _ Y = NFin.pt 1}
  {f : Edge X Y}
  {hf : (commutativeModulesOver.proj proj.{w, u} B).app _ f.edge = (NFin.fold 2).edge}
  {V N M T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit}
  (hN : rN ≫ q = sN ≫ NMarked.collapse) (hM : rM ≫ q = sM ≫ NMarked.collapse)
  {mX : catElements (markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶ modulePairs sN rN sM rM}
  {mY : catElements (markedDiagram Y hY fun _ : Unit => 0) ⟶ T}
  {P : modulePairs sN rN sM rM ⟶ T}

/-- **The balanced value of the functor of pairs of an edge is a transport** in the elements of the
infinity-categories of the edge: its part `ψ` at the steps with two marked points is the bar
construction. -/
theorem exists_transport_of_isFoldFunctor
    (hmX : IsClassifyingEquivalence _ (bilinearDomain.toBase sN rN sM rM) mX)
    (hmY : IsClassifyingEquivalence _ sT mY)
    (hP : P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hPf : IsFoldFunctor hX hY f hf sT mX mY P)
    {Q : FurtherNotions.bilinearDomain.bar q sM rM sN rN hM hN ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})}
    (hQ : FurtherNotions.bilinearDomain.IsBalancedValue hM hN
      (FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P) Q)
    {χ : SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (SemiInertOver (ComposableArrows.mk₁ (FinPtd.fold.{u} 2)))) ⟶ CatInfty.{u}}
    (hχ : χ = foldDiagram f hf) {ψ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u}}
    (hψ : ψ = SSet.uliftFunctor.{u + 1, u}.map
      (ι₀ ≫ nerveHomotopy SemiInertFrom.stepsToPoint.{u}) ≫ χ) :
    ∃ θ : catElements ψ ⟶ FurtherNotions.bilinearDomain.bar q sM rM sN rN hM hN,
      IsEquivalenceOver (catElements.proj ψ)
        (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM hN) θ ∧
      (∃ h : ψ = SSet.uliftFunctor.{u + 1, u}.map (nerveMap cutAround) ≫ markedDiagram X hX id,
        θ ≫ FurtherNotions.bilinearDomain.ofBar q sM rM sN rN hM hN ≫
          FurtherNotions.bilinearDomain.swap sM rM sN rN = partOf h ≫ mX) ∧
      ∃ (i : catElements ψ ⟶ (fibre (catElements.proj χ)
          (nerveEquiv.symm SemiInertFrom.foldPoint) : SSet.{u}))
        (e : (fibre (catElements.proj χ) (nerveEquiv.symm SemiInertFrom.foldPoint) : SSet.{u}) ⟶
          (fibre sT (NMarked.pt 0) : SSet.{u})),
        IsTransportToFibre (catElements.proj χ)
          (catElements.proj ψ ▷ Δ[1] ≫ nerveHomotopy SemiInertFrom.stepsToPoint) (partOf hψ) i ∧
        IsEquivalence e ∧ AreNaturallyEquivalent (θ ≫ Q) (i ≫ e) := by
  subst hχ
  have hr : ι₀ ≫ nerveHomotopy SemiInertFrom.stepsToPoint.{u} = nerveMap cutAround ≫
      nerveMap (SemiInertFrom.marked id) ≫ nerveMap SemiInertFrom.inclStart := ι₀_nerveHomotopy _
  have hψ' : ψ = SSet.uliftFunctor.{u + 1, u}.map (nerveMap cutAround) ≫ markedDiagram X hX id := by
    rw [hψ, markedDiagram_source hX f hf, ← Functor.map_comp_assoc, hr]
  have hA := isPullback_partOf (markedDiagram_source hX f hf)
  have hm : Mono (partOf (markedDiagram_source hX f hf)) :=
    @Limits.PullbackCone.mono_fst_of_is_pullback_of_mono _ _ _ _ _ _ _ _ hA.isLimit
      (@mono_comp _ _ _ _ _ _ (SemiInertFrom.mono_nerveMap_marked fun _ _ h => h) _
        (SemiInertFrom.mono_nerveMap_inclStart _))
  have hQ' : IsTransportToFibre sT (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN hM hN ▷
      Δ[1] ≫ nerveHomotopy absorbMerged) ((FurtherNotions.bilinearDomain.ofBar q sM rM sN rN hM hN ≫
        FurtherNotions.bilinearDomain.swap sM rM sN rN) ≫ P) Q := by
    rw [nerveHomotopy_absorbMerged, Category.assoc]
    exact hQ
  obtain ⟨θ, hθ, hθe, i, e, hi, he, h⟩ := exists_transport_of_two_steps
    (isCoCartesianFibration_catElementsProj (foldDiagram f hf)) (isPullback_partOf hψ') hA hm
    (isPullback_partOf (markedDiagram_target hY f hf))
    ((FurtherNotions.bilinearDomain.isPullback_ofBar q sM rM sN rN hM hN).paste_horiz
      (FurtherNotions.bilinearDomain.isPullback_swap sM rM sN rN)) hmX.1 hmY.1 hmX.2 hmY.2 hP hPf
    (nerveMap_const _) (y := nerveEquiv.symm SemiInertFrom.foldPoint)
    (ComposableArrows.ext₀ rfl) hQ'
  have hj : partOf hψ' ≫ partOf (markedDiagram_source hX f hf) = partOf hψ :=
    (partOf_comp _ _).trans (partOf_congr hr.symm _ _)
  have hα : nerveHomotopy (Functor.whiskerLeft cutAround.{u} SemiInertFrom.mergeMarks ≫
      Functor.whiskerRight absorbMerged (SemiInertFrom.marked (fun _ : Unit => (0 : Fin 1)) ⋙
        SemiInertFrom.inclEnd)) = nerveHomotopy SemiInertFrom.stepsToPoint := by
    rw [← SemiInertFrom.mergeSteps_absorbPoints]
    refine nerveHomotopy_congr rfl (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq ((SemiInertFrom.marked (fun _ : Unit => (0 : Fin 1)) ⋙
        SemiInertFrom.inclEnd).map_id (MarkedFin.of 0))) fun j => heq_of_eq ?_
    exact congrArg (SemiInertFrom.mergeSteps.app j ≫ ·) (Category.comp_id _).symm
  exact ⟨θ, hθe, ⟨hψ', hθ⟩, i, e, (congrArg₂
    (fun H g => IsTransportToFibre (catElements.proj _) H g i)
    (congrArg (catElements.proj ψ ▷ Δ[1] ≫ ·) hα) hj).mp hi, he, h⟩

end PrLTensor

end InfinityCat
