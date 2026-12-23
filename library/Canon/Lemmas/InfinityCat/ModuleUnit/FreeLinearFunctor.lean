import Canon.Lemmas.InfinityCat.ModuleUnit.ConstantSection
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain

/-!
# The linear functor out of the algebra given by an object of a module

For an object `x` of a module over a symmetric monoidal infinity-category `q` there is a linear
functor from `q`, as a module over itself, that sends an object `a` to the action of `a` on `x`:
over a family it adds `x` to the family with the marked entry kept, and lets the kept point act
(Lurie, *Higher algebra*, Corollary 4.2.4.8).

## Main results

* `InfinityCat.IsCommutativeModule.exists_freeLinearFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MarkedFin

/-- A pointed set as a set with a marked point on which no point acts. -/
def unmarked : FinPtd.{u} ⥤ MarkedFin.{u} Unit where
  obj x := MarkedFin.of x.card
  map f := fun i => (f i).map Sum.inr
  map_id x := rfl
  map_comp {x y z} f g := funext fun i => by
    change ((f i).bind g).map Sum.inr = MarkedPos.bind ((f i).map Sum.inr) fun k => (g k).map Sum.inr
    rcases f i with _ | j <;> rfl

/-- Forgetting the marked point gives the pointed set back. -/
theorem unmarked_collapse : unmarked.{u} ⋙ collapse = 𝟭 FinPtd.{u} := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change MarkedPos.elem? ((f i).map Sum.inr : MarkedPos Unit y.card) = f i
  rcases f i with _ | j <;> rfl

/-- No point acts. -/
theorem unmarked_keepNone : unmarked.{u} ⋙ relabel keepNone = unmarked := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change MarkedPos.relabel keepNone ((f i).map Sum.inr : MarkedPos Unit y.card) = (f i).map Sum.inr
  rcases f i with _ | j <;> rfl

/-- The kept point goes back to the marked one. -/
def mergeKept : withMarked.{u} ⋙ unmarked ⟶ 𝟭 (MarkedFin.{u} Unit) where
  app x := MarkedPos.sendLast (n := x.card) (.marked ())
  naturality x y f := funext fun (i : Fin (x.card + 1)) => by
    change MarkedPos.bind ((MarkedPos.keepMap f i).map Sum.inr)
      (MarkedPos.sendLast (.marked ())) = (MarkedPos.sendLast (.marked ()) i).bind f
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.keepMap, MarkedPos.sendLast, MarkedPos.bind]
    | cast j =>
      rcases h : f j with _ | a | k <;>
        simp [MarkedPos.keepMap, MarkedPos.keep, MarkedPos.sendLast, MarkedPos.bind, h]

end MarkedFin

/-- Sending the kept point back and forgetting the marked point forgets the kept one. -/
theorem NMarked.mergeKept_collapse :
    nerveHomotopy MarkedFin.mergeKept.{u} ≫ collapse = nerveHomotopy MarkedFin.forgetMarked := by
  refine (nerveHomotopy_whiskerRight MarkedFin.mergeKept MarkedFin.collapse).trans ?_
  refine nerveHomotopy_congr ?_ ?_ fun x => heq_of_eq (funext fun (i : Fin (x.card + 1)) => ?_)
  · rw [Functor.assoc, MarkedFin.unmarked_collapse, Functor.comp_id]
  · rw [Functor.id_comp]
  · change (MarkedPos.sendLast (.marked ()) i).elem? = MarkedPos.forgetKept x.card i
    induction i using Fin.lastCases <;>
      simp [MarkedPos.sendLast, MarkedPos.forgetKept, MarkedPos.elem?]

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **The linear functor `a ↦ a ⊗ x` out of the algebra**: over the empty set it lets the one
point act on the pairs of the marked entry and `x`. -/
theorem IsCommutativeModule.exists_freeLinearFunctor (h : IsCommutativeModule q s r)
    (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (Φ : selfModule q ⟶ M) (hΦ : Φ ≫ s = selfModule.toBase q),
      Φ ≫ r = selfModule.toAlgebra q ∧
        (∀ e, IsCoCartesianEdge (selfModule.toBase q) e → IsCoCartesianEdge s (Φ.app _ e)) ∧
        ∃ L : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 1),
          L ≫ (fibre s _).ι ≫ r =
              (fibre (selfModule.toBase q) _).ι ≫ selfModule.arrow q ≫ arrowEnd V 0 ∧
            (∀ {G : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)},
              IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) G →
                AreNaturallyEquivalent (L ≫ G) (SSet.const x)) ∧
            ∀ {D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)},
              IsAssociatedFunctor s
                  (nerve.edgeMk (fun _ => MarkedPos.marked () :
                    MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D →
                AreNaturallyEquivalent (L ≫ D) (fibreMap Φ hΦ (NMarked.pt 0)) := by
  obtain ⟨X, hXs, hXr, hXc, hXx⟩ := h.exists_constantSection x
  have hs := h.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  let J : NFin.{u} ⟶ NMarked.{u} Unit := nerveMap MarkedFin.unmarked
  have hJ : J ≫ NMarked.collapse = 𝟙 _ := congrArg nerveMap MarkedFin.unmarked_collapse
  have hJk : J ≫ NMarked.relabel MarkedFin.keepNone = J :=
    congrArg nerveMap MarkedFin.unmarked_keepNone
  let j : V ⟶ algebraOverMarked q Unit :=
    pullback.lift (𝟙 V) (q ≫ J) (by rw [Category.id_comp, Category.assoc, hJ, Category.comp_id])
  let a₀ : selfModule q ⟶ V := selfModule.arrow q ≫ arrowEnd V 0
  let W : NMarked.{u} Unit ⟶ NFin.{u} := nerveMap MarkedFin.withMarked
  have hW : W.app _ (NMarked.pt.{u} (ι := Unit) 0) = NFin.pt 1 := ComposableArrows.ext₀ rfl
  have ha₀ : a₀ ≫ q = selfModule.toBase q ≫ W := by
    rw [show a₀ = ι₀ ≫ selfModule.homotopy q from
      (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked).symm, Category.assoc]
    exact (congrArg (ι₀ ≫ ·) (TransformationArrows.homotopy_comp q MarkedFin.forgetMarked)).trans
      ((ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₀_nerveHomotopy _)))
  let Y : selfModule q ⟶ M := a₀ ≫ j ≫ X
  have hYs : Y ≫ s = selfModule.toBase q ≫ nerveMap (MarkedFin.withMarked ⋙ MarkedFin.unmarked) := by
    calc Y ≫ s = a₀ ≫ j ≫ pullback.snd _ _ ≫ NMarked.relabel MarkedFin.keepNone := by
          simp only [Y, Category.assoc, hXs]
      _ = a₀ ≫ q ≫ J := congrArg (a₀ ≫ ·) ((pullback.lift_snd_assoc _ _ _ _).trans
          ((Category.assoc _ _ _).trans (congrArg (q ≫ ·) hJk)))
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ J) ha₀).trans
          (Category.assoc _ _ _))
  have hYr : Y ≫ r = a₀ := by
    simp only [Y, Category.assoc, hXr, j, pullback.lift_fst, Category.comp_id]
  obtain ⟨H, hHs, hHr, hH₀, hHc⟩ := h.exists_homotopy_lift Y
    (selfModule.toBase q ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergeKept) (selfModule.homotopy q)
    (by
      exact (TransformationArrows.homotopy_comp q MarkedFin.forgetMarked).trans
        ((congrArg (selfModule.toBase q ▷ Δ[1] ≫ ·) NMarked.mergeKept_collapse.symm).trans
          (Category.assoc _ _ _).symm))
    (((ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₀_nerveHomotopy _))).trans hYs.symm)
    ((TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked).trans hYr.symm)
    (fun k => TransformationArrows.isCoCartesianEdge_homotopy q _ k)
  have hΦ : (ι₁ ≫ H) ≫ s = selfModule.toBase q := by
    exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hHs).trans ((ι₁_comp_assoc _ _).trans
      ((congrArg (_ ≫ ·) (ι₁_nerveHomotopy _)).trans (Category.comp_id _))))
  refine ⟨ι₁ ≫ H, hΦ, by rw [Category.assoc, hHr, selfModule.ι₁_homotopy], fun e he => ?_, ?_⟩
  · refine isCoCartesianEdge_app_end hs.1 H e ?_ hHc
    rw [hH₀]
    have he₀ : IsCoCartesianEdge q (a₀.app _ e) :=
      (selfModule.isCoCartesianEdge_toBase_iff hq e).1 he
    have hje : IsCoCartesianEdge (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
        (j.app _ (a₀.app _ e)) := by
      refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact he₀
    exact hXc _ hje
  let ι := (fibre (selfModule.toBase q) (NMarked.pt.{u} (ι := Unit) 0)).ι
  let L : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 1) :=
    Subcomplex.lift (ι ≫ Y) (range_le_fibre _ _ _ (by
      exact (Category.assoc _ _ _).trans ((congrArg (ι ≫ ·) hYs).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibre_ι_comp _ _)).trans
          ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))))) 
  have hL : L ≫ (fibre s _).ι = ι ≫ Y := Subcomplex.lift_ι _ _
  refine ⟨L, by rw [← Category.assoc, hL, Category.assoc, hYr], fun {G} hG => ?_, fun {D} hD => ?_⟩
  · let j₁ : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶
        fibre (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
          (NMarked.pt.{u} (ι := Unit) 1) :=
      Subcomplex.lift (ι ≫ a₀ ≫ j) (range_le_fibre _ _ _ (by
        simp only [Category.assoc, j, pullback.lift_snd]
        exact (congrArg (ι ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ J) ha₀).trans
          (Category.assoc _ _ _)))).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ W ≫ J) (fibre_ι_comp _ _)).trans ((const_comp _ _).trans
              (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))))
    refine (congrArg (fun φ => AreNaturallyEquivalent φ (SSet.const x)) ?_).mp
      ((hXx 1 hG).comp_left j₁ |>.trans ?_)
    · refine (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ G) ((cancel_mono (fibre s (NMarked.pt 1)).ι).1 ?_))
      refine (Category.assoc _ _ _).trans ((congrArg (j₁ ≫ ·) (fibreMapOver_ι _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X) (Subcomplex.lift_ι _ _)).trans ?_)))
      rw [hL]
      simp only [Y, Category.assoc]
    · rw [comp_const]
      exact areNaturallyEquivalent_refl _
  · obtain ⟨g, hg, hg₀, hg₁⟩ := hD
    refine hs.areNaturallyEquivalent_transport
      (nerve.edgeMk (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
      (h := L ▷ Δ[1] ≫ g) (h' := ι ▷ Δ[1] ≫ H) ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩ ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg.1).trans
        (whiskerRight_snd_assoc _ _ _))
    · refine Set.mem_of_eq_of_mem (s := {e | IsCoCartesianEdge s e}) ?_ (hg.2 (L.app _ z))
      refine congrArg SSet.yonedaEquiv ((lift_whiskerRight_assoc _ _ _ _).trans ?_)
      exact congrArg (fun φ => CartesianMonoidalCategory.lift φ (𝟙 (Δ[1] : SSet.{u})) ≫ g)
        (const_comp _ _)
    · refine ((Category.assoc _ _ _).trans (congrArg (ι ▷ Δ[1] ≫ ·) hHs)).trans ?_
      refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
      refine (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergeKept)
        (fibre_ι_comp _ _)).trans ((const_whiskerRight_nerveHomotopy _ _ _).trans ?_)
      refine congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) ?_
      refine congrArg ComposableArrows.mk₁ (funext fun (i : Fin 1) => ?_)
      obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
      rfl
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hHc _
    · exact ((ι₀_comp_assoc _ _).trans (congrArg (L ≫ ·) hg₀)).trans
        (hL.trans ((ι₀_comp_assoc _ _).trans (congrArg (ι ≫ ·) hH₀)).symm)
    · exact ((ι₁_comp_assoc _ _).trans (congrArg (L ≫ ·) hg₁)).trans (Category.assoc _ _ _).symm
    · exact (ι₁_comp_assoc _ _).trans (Subcomplex.lift_ι _ _).symm

end InfinityCat
