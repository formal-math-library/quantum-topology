import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Transport of coCartesian sections along an equivalence of maps to the base

A coCartesian section over a map to the base moves along a natural equivalence to a coCartesian
section over the other map, with equivalent values at the vertices.

## Main results

* `InfinityCat.MarkedPair.exists_transported_section`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {X S C : SSet.{u}} {q : X ⟶ S} {w w' : C ⟶ S}

/-- **A coCartesian section moves along an equivalence of maps to the base.** -/
theorem exists_transported_section [Quasicategory S] (hq : IsCoCartesianFibration q)
    (h : AreNaturallyEquivalent w w') (σ : C ⟶ X) (hσ : σ ≫ q = w)
    (he : ∀ e : C _⦋1⦌, IsCoCartesianEdge q (σ.app _ e)) :
    ∃ σ' : C ⟶ X, σ' ≫ q = w' ∧ (∀ e : C _⦋1⦌, IsCoCartesianEdge q (σ'.app _ e)) ∧
      ∀ c : C _⦋0⦌, ∃ i : Edge (σ.app _ c) (σ'.app _ c), IsInvertibleEdge i := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let H' : (Δ[1] : SSet.{u}) ⊗ C ⟶ S := lift (snd _ _) (fst _ _) ≫ H
  have hH₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ H' = σ ≫ q := by
    rw [hσ, ← h₀, ← Category.assoc]
    congr 1
  obtain ⟨l, hl, -, hl₀, hle⟩ := hq.exists_transport_of_mono (⊥ : C.Subcomplex).ι σ H'
    ((MonoidalClosed.uncurry (SSet.Subcomplex.isInitialBot.to _)))
    hH₀ (MonoidalClosed.curry_injective (SSet.Subcomplex.isInitialBot.hom_ext _ _))
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    (fun k => False.elim k.2)
  let σ' : C ⟶ X := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ l
  have hσ' : σ' ≫ q = w' := by
    rw [Category.assoc, hl, ← h₁, ← Category.assoc]
    congr 1
  have hvert : ∀ c : C _⦋0⦌,
      IsCoCartesianEdge q (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), C.σ 0 c)) := fun c => by
    have := hle c
    rwa [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at this
  refine ⟨σ', hσ', fun e => ?_, fun c => ?_⟩
  · have hb : IsCoCartesianEdge q
        (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
      refine (congrArg (IsCoCartesianEdge q) ?_).mp (he e)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ (op ⦋1⦌)) e).symm.trans ?_
      exact congrArg (fun z => l.app (op ⦋1⦌) z) (Prod.ext
        (SSet.const_app_one_eq_σ (K := C) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e) rfl)
    refine (congrArg (IsCoCartesianEdge q) ?_).mp
      (isCoCartesianEdge_end_one hq.1 l e (fun _ => hvert _) hb)
    exact congrArg (fun z => l.app (op ⦋1⦌) z) (Prod.ext
      (SSet.const_app_one_eq_σ (K := C) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm rfl)
  · let L : C ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
    have hL₀ : ι₀ ≫ L = σ := by
      rw [← hl₀, ← Category.assoc]
      congr 1
    have hL₁ : ι₁ ≫ L = σ' := by
      rw [← Category.assoc]
      congr 1
    refine ⟨MapEdge.component L hL₀ hL₁ c, (isInvertibleEdge_iff_edge _).2 ?_⟩
    have hedge : (MapEdge.component L hL₀ hL₁ c).edge =
        SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ L) := rfl
    have hflip : lift (SSet.const c) (𝟙 Δ[1]) ≫ L = lift (𝟙 Δ[1]) (SSet.const c) ≫ l := by
      rw [← Category.assoc]
      congr 1
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 _ (by rw [hedge, hflip]; exact hle c) ?_
    have hbase : lift (SSet.const c) (𝟙 Δ[1]) ≫ L ≫ q = lift (SSet.const c) (𝟙 Δ[1]) ≫ H := by
      rw [Category.assoc, hl, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [hedge, ← SSet.yonedaEquiv_comp, Category.assoc, hbase]
    exact (isInvertibleEdge_iff_edge _).1 (hH c)

end InfinityCat.MarkedPair
