import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The core of an isofibration is a Kan fibration

An isofibration of quasicategories lifts horns with invertible edges, the outer ones by Joyal's
theorem. So it is a Kan fibration on cores. A trivial fibration is a trivial fibration on cores.

See more: Joyal, *Quasi-categories and Kan complexes*.

## Main results

* `AdditionalLemmas.InfinityTwo.fibration_coreMap`
* `AdditionalLemmas.InfinityTwo.rlp_coreMap`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HomotopicalAlgebra modelCategoryQuillen
open InfinityCat (core coreMap)

namespace AdditionalLemmas.InfinityTwo

variable {X Y : SSet.{u}} {q : X ⟶ Y}

/-- An isofibration lifts simplices of dimension at least two from a horn in the core. -/
theorem exists_lift_horn_core (hq : InfinityCat.IsIsofibration q) {k : ℕ} (i : Fin (k + 3))
    (t : (Λ[k + 2, i] : SSet.{u}) ⟶ (core X : SSet.{u})) (v : Δ[k + 2] ⟶ Y)
    (w : (t ≫ (core X).ι) ≫ q = Λ[k + 2, i].ι ≫ v) :
    ∃ σ : Δ[k + 2] ⟶ X, Λ[k + 2, i].ι ≫ σ = t ≫ (core X).ι ∧ σ ≫ q = v := by
  obtain ⟨_, _, _, -⟩ := hq
  by_cases h₀ : i = 0
  · subst h₀
    exact JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge (F := q) (t ≫ (core X).ι) v w
      (horn.edge (k + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega))) rfl rfl
      (InfinityCat.CoreKan.nonempty_invStruct_app t _)
  · by_cases hl : i = Fin.last (k + 2)
    · subst hl
      exact JoyalHorn.exists_lift_horn_last_of_isEquivalenceEdge (F := q) (t ≫ (core X).ι) v w
        (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
          (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (by omega))) rfl rfl
        (InfinityCat.CoreKan.nonempty_invStruct_app t _)
    · have := mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions.{u} (Fin.pos_of_ne_zero h₀)
        (lt_of_le_of_ne (Fin.le_last i) hl))
      have sq : CommSq (t ≫ (core X).ι) Λ[k + 2, i].ι q v := ⟨w⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- An isofibration lifts edges of the core from either end. -/
theorem exists_lift_edge_core (hq : InfinityCat.IsIsofibration q) (k : Fin 2)
    (x : (core X : SSet.{u}) _⦋0⦌) (e : (core Y : SSet.{u}) _⦋1⦌)
    (h : (core Y : SSet.{u}).δ k e = (coreMap q).app _ x) :
    ∃ e' : (core X : SSet.{u}) _⦋1⦌, (core X : SSet.{u}).δ k e' = x ∧ (coreMap q).app _ e' = e := by
  have h' := congrArg Subtype.val h
  have := hq.1
  have := hq.2.1
  have he : Nonempty (Edge.mk' e.1).InvStruct := by
    have := e.2 (𝟙 _)
    exact (InfinityCat.isInvertibleEdge_of_edge_eq (f' := Edge.mk' e.1)
      (Functor.map_id_apply Y _ _) this).nonempty_invStruct
  obtain ⟨I⟩ := he
  obtain rfl | rfl : k = 1 ∨ k = 0 := by omega
  · obtain ⟨x', e', ⟨J⟩, he'⟩ := hq.2.2.2 x.1 _ (Edge.mk e.1 h' rfl) ⟨I.ofEq rfl⟩
    exact ⟨⟨e'.edge, InfinityCat.mem_core_of_isInvertibleEdge e'
      (InfinityCat.CoreKan.isInvertibleEdge_of_invStruct J)⟩, Subtype.ext e'.src_eq,
        Subtype.ext he'⟩
  · obtain ⟨x', e', ⟨J⟩, he'⟩ := hq.exists_lift_to x.1 (Edge.mk e.1 rfl h') ⟨I.ofEq rfl⟩
    exact ⟨⟨e'.edge, InfinityCat.mem_core_of_isInvertibleEdge e'
      (InfinityCat.CoreKan.isInvertibleEdge_of_invStruct J)⟩, Subtype.ext e'.tgt_eq,
        Subtype.ext he'⟩

/-- **The core of an isofibration is a Kan fibration.** -/
theorem fibration_coreMap (hq : InfinityCat.IsIsofibration q) : Fibration (coreMap q) := by
  have := hq.1
  have key : ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty Λ[n + 1, i].ι (coreMap q) := by
    refine fun n i => ⟨fun {t v} sq => ?_⟩
    cases n with
    | zero =>
      have h : 1 - i ≠ i := by fin_cases i <;> decide
      obtain ⟨e, he, he'⟩ := exists_lift_edge_core hq (1 - i)
        (SSet.yonedaEquiv (horn.ι i (1 - i) h ≫ t)) (SSet.yonedaEquiv v) (by
          rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, horn.ι_ι_assoc]
          exact SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 - i)) v)
      refine ⟨⟨⟨SSet.yonedaEquiv.symm e, ?_, ?_⟩⟩⟩
      · refine horn.hom_ext' fun j hj => ?_
        obtain rfl : j = 1 - i := by
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj
        rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, he, Equiv.symm_apply_apply]
      · rw [SSet.yonedaEquiv_symm_comp, he', Equiv.symm_apply_apply]
    | succ k =>
      obtain ⟨σ, hσ, hσ'⟩ := exists_lift_horn_core hq i t (v ≫ (core Y).ι) (by
        rw [Category.assoc, ← InfinityCat.coreMap_ι, reassoc_of% sq.w])
      let l : Δ[_] ⟶ (core X : SSet.{u}) :=
        SSet.yonedaEquiv.symm ⟨_, InfinityCat.CoreKan.mem_core_of_horn t σ hσ⟩
      have hl : l ≫ (core X).ι = σ := SSet.yonedaEquiv.injective
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
      refine ⟨⟨⟨l, (cancel_mono (core X).ι).1 ?_, (cancel_mono (core Y).ι).1 ?_⟩⟩⟩
      · rw [Category.assoc, hl, hσ]
      · rw [Category.assoc, InfinityCat.coreMap_ι, reassoc_of% hl, hσ']
  rw [fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact key n i

/-- The core of a trivial fibration of quasicategories is a trivial fibration. -/
theorem rlp_coreMap [Quasicategory X] [Quasicategory Y]
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap q) := by
  intro A B j hj
  have := hq j hj
  have h := InfinityCat.isEquivalence_of_trivialFibration q fun n =>
    hq _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨fun {a b} sq => ?_⟩
  have sq' : CommSq (a ≫ (core X).ι) j q (b ≫ (core Y).ι) := ⟨by
    rw [Category.assoc, ← InfinityCat.coreMap_ι, reassoc_of% sq.w]⟩
  have hl : Subcomplex.range sq'.lift ≤ core X := by
    rintro d _ ⟨x, rfl⟩ e
    refine (InfinityCat.isInvertibleEdge_iff_edge _).2 (h.isInvertibleEdge_of_app
      ((InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).1 ?_))
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ ((b.app d x).2 e)
    have hx : (b.app d x).1 = q.app d (sq'.lift.app d x) :=
      (congrArg (fun t : B ⟶ Y => t.app d x) sq'.fac_right).symm
    exact (congrArg (Y.map e.op) hx).trans (NatTrans.naturality_apply q e.op _).symm
  refine ⟨⟨⟨Subcomplex.lift sq'.lift hl, (cancel_mono (core X).ι).1 ?_,
    (cancel_mono (core Y).ι).1 ?_⟩⟩⟩
  · rw [Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [Category.assoc, InfinityCat.coreMap_ι, Subcomplex.lift_ι_assoc, sq'.fac_right]

end AdditionalLemmas.InfinityTwo
