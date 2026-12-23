/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Parts
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic
import Canon.Lemmas.InfinityCat.PartlyMarked.OfSemiInert
import Canon.Lemmas.InfinityCat.PartlyMarked.PairFamily

/-!
# The pairs of objects of two modules as a reading

Let a family join the pairs of objects of two modules to their members and to the algebra.  If its
fibres at the semi-inert maps out of `⟨2⟩` are the values of an object `X` of `Mod_B(Pr^L)^⊗`, then
the pairs are a reading of `X`.

## Main results

* `InfinityCat.PairFamily.exists_isReading`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

noncomputable section

namespace InfinityCat

/-- Losing all marks fixes the ordinary points. -/
theorem PartlyMarked.nerveHomotopy_lose_comp {ι : Type} :
    nerveHomotopy (lose.{u} (ι := ι)) ≫ nerveMap collapse =
      fst _ _ ≫ nerveMap MarkedFin.collapse := by
  refine (nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_ (nerveHomotopy_id MarkedFin.collapse))
  refine nerveHomotopy_congr rfl ?_ fun x => HEq.rfl
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change MarkedPos.elem? ((f i).elem?.map Sum.inr) = (f i).elem?
  cases (f i).elem? <;> rfl

/-- A part of a diagram classifies the part of the family. -/
theorem IsClassifyingEquivalence.exists_partOf {K K' E E' : SSet.{u}} {J : K' ⟶ K}
    {χ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    {ψ : SSet.uliftFunctor.{u + 1, u}.obj K' ⟶ CatInfty.{u}}
    (h : ψ = SSet.uliftFunctor.{u + 1, u}.map J ≫ χ) {p : E ⟶ K} {p' : E' ⟶ K'} {j : E' ⟶ E}
    (sq : IsPullback j p' p J) {f : catElements χ ⟶ E} (hf : IsClassifyingEquivalence χ p f) :
    ∃ m : catElements ψ ⟶ E', IsClassifyingEquivalence ψ p' m ∧ m ≫ j = partOf h ≫ f := by
  obtain ⟨m, hm, hm'⟩ := hf.2.exists_baseChange (isCoCartesianFibration_catElementsProj χ) hf.1
    (isPullback_partOf h) sq
  exact ⟨m, ⟨hf.1.of_isPullback sq, hm'⟩, hm⟩

namespace PairFamily

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} (F : PairFamily q sN rN sM rM)

/-- The algebra and the pairs are parts of the family over the semi-inert maps, and the part in the
algebra does not change along the maps that forget the marked points. -/
theorem exists_classified_parts (hq : IsSymmetricMonoidal q)
    {χ : SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertFrom.{u} 2)) ⟶ CatInfty.{u}}
    {f : catElements χ ⟶ pullback F.proj (nerveMap (SemiInertFrom.toPartlyMarked.{u} 2))}
    (hf : IsClassifyingEquivalence χ
      (pullback.snd F.proj (nerveMap (SemiInertFrom.toPartlyMarked 2))) f)
    {ψ : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u}}
    (hψ : ψ = SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.nullMap 2)) ≫ χ)
    {ω : SSet.uliftFunctor.{u + 1, u}.obj (NMarked.{u} (Fin 2)) ⟶ CatInfty.{u}}
    (hω : ω = SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.marked id)) ≫ χ) :
    ∃ (c : catElements ψ ⟶ V) (m : catElements ω ⟶ modulePairs sN rN sM rM),
      IsClassifyingEquivalence ψ q c ∧
      IsClassifyingEquivalence ω (bilinearDomain.toBase sN rN sM rM) m ∧
      (∃ (a : coCartesianArrowsOver (catElements.proj χ) (SemiInertFrom.forgetArrow id) ⟶
          catElements ω)
        (z : coCartesianArrowsOver (catElements.proj χ) (SemiInertFrom.forgetArrow id) ⟶
          catElements ψ),
        a ≫ partOf hω = coCartesianArrowsOver.start _ _ ∧
          z ≫ partOf hψ = coCartesianArrowsOver.finish _ _ ∧
            AreNaturallyEquivalentOver q (a ≫ m ≫ bilinearDomain.toAlgebra sN rN sM rM)
              (z ≫ c)) ∧
      m ≫ F.ofPair = partOf hω ≫ f ≫ pullback.fst _ _ := by
  have sqP := IsPullback.of_hasPullback F.proj (nerveMap (SemiInertFrom.toPartlyMarked.{u} 2))
  have eA : nerveMap (SemiInertFrom.nullMap.{u} 2) ≫ nerveMap (SemiInertFrom.toPartlyMarked 2) =
    nerveMap PartlyMarked.ofPointed :=
      congrArg nerveMap (SemiInertFrom.nullMap_comp_toPartlyMarked 2)
  have eM : nerveMap (SemiInertFrom.marked.{u} id) ≫ nerveMap (SemiInertFrom.toPartlyMarked 2) =
    nerveMap PartlyMarked.ofMarked :=
      congrArg nerveMap (SemiInertFrom.marked_comp_toPartlyMarked 2)
  have hF := F.isCoCartesianFibration
  have sA := F.isPullback_ofAlgebra
  have sM' := F.isPullback_ofPair
  rw [← eA] at sA
  rw [← eM] at sM'
  obtain ⟨c, hc, hc'⟩ := hf.exists_partOf hψ (IsPullback.of_right' sA sqP)
  obtain ⟨m, hm, hm'⟩ := hf.exists_partOf hω (IsPullback.of_right' sM' sqP)
  have hfst : m ≫ F.ofPair = partOf hω ≫ f ≫ pullback.fst _ _ := by
    have := congrArg (· ≫ pullback.fst _ _) hm'
    simpa using this
  have hfst' : c ≫ F.ofAlgebra = partOf hψ ≫ f ≫ pullback.fst _ _ := by
    have := congrArg (· ≫ pullback.fst _ _) hc'
    simpa using this
  have hT := coCartesianArrowsOver.isTransportOf (q := catElements.proj χ)
    (g := SemiInertFrom.forgetArrow id) (MonoidalClosed.uncurry_curry _)
  have hz : coCartesianArrowsOver.finish (catElements.proj χ) (SemiInertFrom.forgetArrow id) ≫
      catElements.proj χ = (coCartesianArrowsOver.proj _ _ ≫ NMarked.collapse) ≫
        nerveMap (SemiInertFrom.nullMap 2) := hT.comp_eq
  obtain ⟨a, ha⟩ : ∃ a, a ≫ partOf hω = coCartesianArrowsOver.start _ _ :=
    ⟨_, (isPullback_partOf hω).lift_fst _ _ hT.start_comp_eq⟩
  obtain ⟨z, hz'⟩ : ∃ z, z ≫ partOf hψ = coCartesianArrowsOver.finish _ _ :=
    ⟨_, (isPullback_partOf hψ).lift_fst _ _ hz⟩
  refine ⟨c, m, hc, hm, ⟨a, z, ha, hz', ?_⟩, hfst⟩
  have e₁ : a ≫ m ≫ bilinearDomain.toAlgebra sN rN sM rM =
      coCartesianArrowsOver.start _ _ ≫ f ≫ pullback.fst _ _ ≫ F.toAlgebra := by
    rw [← F.ofPair_toAlgebra, reassoc_of% hfst, ← ha, Category.assoc]
  have e₂ : z ≫ c =
      coCartesianArrowsOver.finish _ _ ≫ f ≫ pullback.fst _ _ ≫ F.toAlgebra := by
    rw [← hz', Category.assoc, ← reassoc_of% hfst', F.ofAlgebra_toAlgebra, Category.comp_id]
  obtain ⟨κ, hκ₁, hκ₂⟩ : ∃ κ : nerve (PartlyMarked.{u} (Fin 2)) ⟶ NFin.{u},
      F.toAlgebra ≫ q = F.proj ≫ κ ∧ nerveHomotopy PartlyMarked.lose ≫ κ =
        fst (nerve (MarkedFin.{u} (Fin 2))) _ ≫ NMarked.collapse :=
    ⟨_, F.toAlgebra_comp, PartlyMarked.nerveHomotopy_lose_comp⟩
  have hφ : (f ≫ pullback.fst _ _ ≫ F.toAlgebra) ≫ q = catElements.proj χ ≫
      nerveMap (SemiInertFrom.toPartlyMarked 2) ≫ κ := by
    rw [Category.assoc, Category.assoc, hκ₁, reassoc_of% sqP.w, ← hf.2.1, Category.assoc]
  have hφc : ∀ e, IsCoCartesianEdge (catElements.proj χ) e →
      IsCoCartesianEdge q ((f ≫ pullback.fst _ _ ≫ F.toAlgebra).app _ e) := fun e he =>
    F.isCoCartesianEdge_toAlgebra _
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hF sqP _).2
        ((CatTransfer.exists_inverse_preserving (isCoCartesianFibration_catElementsProj χ)
          (hF.of_isPullback sqP) hf.2).2.1 e he))
  obtain ⟨H, hH, h₀, h₁, hHc⟩ := hT
  have hHq : (H ≫ f ≫ pullback.fst _ _ ≫ F.toAlgebra) ≫ q = fst _ _ ≫
      coCartesianArrowsOver.proj _ (SemiInertFrom.forgetArrow id) ≫ NMarked.collapse := by
    rw [Category.assoc, hφ, reassoc_of% hH,
      reassoc_of% SemiInertFrom.nerveHomotopy_forgetMarks_comp, hκ₂]
    exact whiskerRight_fst_assoc _ _ _
  refine (congrArg₂ (AreNaturallyEquivalentOver q) e₁ e₂).mpr ?_
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    hq.isCoCartesianFibration).2 ⟨H ≫ f ≫ pullback.fst _ _ ≫ F.toAlgebra,
      ⟨hHq.trans (congrArg (fst _ _ ≫ ·) ?_), fun k => ?_⟩, ?_, ?_⟩
  · rw [← h₀, Category.assoc, Category.assoc, ← Category.assoc H, hHq]
    exact (ι₀_fst_assoc _ _).symm
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hφc _ (hHc k)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₀)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X : (commutativeModulesOver PrLTensor.proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
  {hX : (commutativeModulesOver.proj PrLTensor.proj.{w, u} B).app _ X = NFin.pt 2}
  {f : catElements (PrLTensor.valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of.{u} 2)) X hX) ⟶
    pullback F.proj (nerveMap (SemiInertFrom.toPartlyMarked.{u} 2))}

/-- **The pairs as a reading.**  If the values of `X` are the fibres of the family, then the pairs
of objects of the two modules are a reading of `X`. -/
theorem exists_isReading (hq : IsSymmetricMonoidal q)
    (hf : IsClassifyingEquivalence
      (PrLTensor.valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of.{u} 2)) X hX)
      (pullback.snd F.proj (nerveMap (SemiInertFrom.toPartlyMarked 2))) f) :
    ∃ (c : catElements (PrLTensor.algebraDiagram B) ⟶ V)
      (m : catElements (PrLTensor.markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶
        modulePairs sN rN sM rM),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) q c ∧
      PrLTensor.IsReading X hX id q c (bilinearDomain.toBase sN rN sM rM)
        (bilinearDomain.toAlgebra sN rN sM rM) m ∧
      m ≫ F.ofPair = partOf rfl ≫ f ≫ pullback.fst _ _ := by
  obtain ⟨c, m, hc, hm, h, hm'⟩ :=
    F.exists_classified_parts hq hf (PrLTensor.algebraDiagram_eq X hX) rfl
  exact ⟨c, m, hc, ⟨hm, h⟩, hm'⟩

end PairFamily

end InfinityCat
