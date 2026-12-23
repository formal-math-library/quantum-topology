import Mathlib.Data.Set.Card
import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.CoherentExtension

/-!
# Diagrams of infinity-categories in presentable infinity-categories

A diagram of infinity-categories with presentable values whose edges act by cocontinuous functors
is a diagram in `PrL`: every morphism of the simplicial thickening of a simplex is a composite of
morphisms without intermediate vertex, and the mapping spaces of `PrL` are the unions of the
components of the mapping spaces of `CatInfty` at the cocontinuous functors.

See more: Lurie, *Higher topos theory*, Definition 5.5.3.1.

## Main results

* `InfinityCat.exists_lift_prL_inclusion`
-/

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

section Paths

variable {J : Type u} [LinearOrder J] [Finite J]
  (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})

/-- A coherent diagram with cocontinuous values at the paths without intermediate vertex has
them at all paths. -/
theorem preservesSmallColimits_underlying_map
    (h : ∀ (i j : J) (hij : i ≤ j),
      PreservesSmallColimits.{w} (show (S.obj ⟨i⟩).carrier ⟶ (S.obj ⟨j⟩).carrier from
        (underlying S).map (edgePath i j hij)))
    {x y : SimplicialThickening J} (f : x ⟶ y) :
    PreservesSmallColimits.{w}
      (show (S.obj x).carrier ⟶ (S.obj y).carrier from (underlying S).map f) := by
  suffices ∀ n, ∀ {x y : SimplicialThickening J} (f : x ⟶ y), Set.ncard f.I ≤ n →
      PreservesSmallColimits.{w}
        (show (S.obj x).carrier ⟶ (S.obj y).carrier from (underlying S).map f) from
    this _ f le_rfl
  intro n
  induction n with
  | zero =>
    intro x y f hf
    exact absurd hf (Nat.not_le.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, f.left⟩))
  | succ n ih =>
    intro x y f hf
    obtain ⟨i⟩ := x
    obtain ⟨j⟩ := y
    by_cases h2 : f.I = {i, j}
    · have hij : i ≤ j := SimplicialThickening.Path.le f
      have e : f = edgePath i j hij := SimplicialThickening.Path.ext h2
      rw [e]
      exact h i j hij
    obtain ⟨c, hc, hci, hcj⟩ : ∃ c ∈ f.I, c ≠ i ∧ c ≠ j := by
      by_contra hne
      push Not at hne
      refine h2 (Set.Subset.antisymm (fun c hc => ?_) ?_)
      · by_cases hc' : c = i
        · exact Or.inl hc'
        · exact Or.inr (hne c hc hc')
      · rintro c (rfl | rfl)
        exacts [f.left, f.right]
    have hic := f.left_le c hc
    have hcj' := f.le_right c hc
    let a : SimplicialThickening.mk i ⟶ SimplicialThickening.mk c :=
      { I := {t | t ∈ f.I ∧ t ≤ c}
        left := ⟨f.left, hic⟩
        right := ⟨hc, le_rfl⟩
        left_le := fun t ht => f.left_le t ht.1
        le_right := fun t ht => ht.2 }
    let b : SimplicialThickening.mk c ⟶ SimplicialThickening.mk j :=
      { I := {t | t ∈ f.I ∧ c ≤ t}
        left := ⟨hc, le_rfl⟩
        right := ⟨f.right, hcj'⟩
        left_le := fun t ht => ht.2
        le_right := fun t ht => f.le_right t ht.1 }
    have e : f = a ≫ b := by
      refine SimplicialThickening.Path.ext (Set.ext fun t => ⟨fun ht => ?_, ?_⟩)
      · rcases le_total t c with h' | h'
        exacts [Or.inl ⟨ht, h'⟩, Or.inr ⟨ht, h'⟩]
      · rintro (ht | ht) <;> exact ht.1
    have ha : Set.ncard a.I ≤ n := by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) hf)
      exact (Set.ssubset_iff_of_subset fun t ht => ht.1).2
        ⟨j, f.right, fun hj => hcj (le_antisymm hcj' hj.2)⟩
    have hb : Set.ncard b.I ≤ n := by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ (Set.toFinite _)) hf)
      exact (Set.ssubset_iff_of_subset fun t ht => ht.1).2
        ⟨i, f.left, fun hi => hci (le_antisymm hi.2 hic)⟩
    rw [e, Functor.map_comp]
    exact PresentableObj.preservesSmallColimits_comp (ih a ha) (ih b hb)

/-- The simplices of the mapping objects of a coherent diagram with cocontinuous values have
cocontinuous vertices. -/
theorem map_mem_fullSubcomplex
    (h : ∀ (i j : J) (hij : i ≤ j),
      PreservesSmallColimits.{w} (show (S.obj ⟨i⟩).carrier ⟶ (S.obj ⟨j⟩).carrier from
        (underlying S).map (edgePath i j hij)))
    (x y : SimplicialThickening J) {d : SimplexCategoryᵒᵖ} (s : (sHom x y).obj d) :
    ((S.map x y).app d s).1 ∈ (fullSubcomplex (sHom (S.obj x).carrier (S.obj y).carrier)
      {v | PreservesSmallColimits.{w} ((homEquiv' _ _).symm v)}).obj d := fun v => by
  have hv := preservesSmallColimits_underlying_map S h ((homEquiv' x y).symm ((sHom x y).map v.op s))
  rw [underlying_map, Equiv.apply_symm_apply, NatTrans.naturality_apply] at hv
  exact hv

end Paths

/-- A coherent diagram with presentable values and cocontinuous values at the paths without
intermediate vertex, as one in presentable infinity-categories. -/
def liftPresentable {J : Type u} [LinearOrder J] [Finite J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})
    (hobj : ∀ x, IsPresentable.{w} (S.obj x).carrier)
    (h : ∀ (i j : J) (hij : i ≤ j),
      PreservesSmallColimits.{w} (show (S.obj ⟨i⟩).carrier ⟶ (S.obj ⟨j⟩).carrier from
        (underlying S).map (edgePath i j hij))) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) PresentableObj.{w, u} where
  obj x := ⟨(S.obj x).carrier, inferInstance, hobj x⟩
  map x y :=
    { app := fun d => ↾fun s => ⟨((S.map x y).app d s).1,
        ((S.map x y).app d s).2, map_mem_fullSubcomplex S h x y s⟩
      naturality := fun d d' θ => by
        ext s
        exact Subtype.ext (congrArg Subtype.val (NatTrans.naturality_apply (S.map x y) θ s) :) }
  map_id x := by
    ext d s
    exact Subtype.ext
      (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id x) d) s) :)
  map_comp x y z := by
    ext d s
    exact Subtype.ext
      (congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_comp x y z) d) s) :)

variable {L : SSet.{u + 1}} (p : L ⟶ CatInfty.{u})

/-- **A diagram with presentable values and cocontinuous edges is a diagram in `PrL`.** -/
theorem exists_lift_prL_inclusion
    (hobj : ∀ v : L _⦋0⦌, ∃ _ : Quasicategory (CatInfty.obj (p.app _ v)).obj,
      IsPresentable.{w} (CatInfty.obj (p.app _ v)).obj)
    (hmap : ∀ s : L _⦋1⦌, PreservesSmallColimits.{w} (CatInfty.mapOf (p.app _ s)).hom) :
    ∃ p' : L ⟶ PrL.{w, u}, p' ≫ PrL.inclusion = p := by
  have hobj' : ∀ {d : SimplexCategoryᵒᵖ} (σ : L.obj d) (x : SimplicialThickening _),
      IsPresentable.{w} ((EnrichedFunctor.obj (p.app d σ) x : CatObj.{u})).carrier := by
    intro d σ x
    obtain ⟨⟨i⟩⟩ := x
    have e := hobj (L.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
    rw [NatTrans.naturality_apply] at e
    obtain ⟨_, e⟩ := e
    exact e
  have hedge : ∀ {d : SimplexCategoryᵒᵖ} (σ : L.obj d) (i j : ULift.{u} (Fin (d.unop.len + 1)))
      (hij : i ≤ j), PreservesSmallColimits.{w}
        (show (EnrichedFunctor.obj (p.app d σ) ⟨i⟩ : CatObj.{u}).carrier ⟶
            (EnrichedFunctor.obj (p.app d σ) ⟨j⟩ : CatObj.{u}).carrier from
          (underlying (show EnrichedFunctor SSet.{u} (SimplicialThickening _) CatObj.{u} from
            p.app d σ)).map (edgePath i j hij)) := by
    intro d σ i j hij
    have e := hmap (L.map (SimplexCategory.mkOfLe i.down j.down hij).op σ)
    rw [NatTrans.naturality_apply] at e
    change PreservesSmallColimits.{w}
      ((underlying ((SimplicialThickening.functor
          (SimplexCategory.mkOfLe i.down j.down hij).toOrderHom.uliftMap).comp SSet
        (show EnrichedFunctor SSet.{u} (SimplicialThickening _) CatObj.{u} from p.app d σ))).map
          (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) at e
    rw [underlying_comp_map, underlying_functor_map_edgePath] at e
    exact e
  refine ⟨{ app := fun d => ↾fun σ => liftPresentable (p.app d σ) (hobj' σ) (hedge σ)
            naturality := fun d d' θ => ?_ }, rfl⟩
  ext σ
  have key : ∀ (S S' : EnrichedFunctor SSet.{u} (SimplicialThickening _) CatObj.{u}), S = S' →
      ∀ h₀ h₁ h₀' h₁', liftPresentable.{w} (J := ULift.{u} (Fin (d'.unop.len + 1))) S h₀ h₁ =
        liftPresentable.{w} S' h₀' h₁' := by
    rintro S _ rfl _ _ _ _
    rfl
  change liftPresentable.{w} (p.app d' (L.map θ σ)) (hobj' _) (hedge _) =
    PrL.map θ (liftPresentable.{w} (p.app d σ) (hobj' σ) (hedge σ))
  refine Eq.trans (key _ _ (NatTrans.naturality_apply p θ σ) (hobj' _) (hedge _)
    (fun _ => hobj' σ _) fun i j hij => ?_) rfl
  change PreservesSmallColimits.{w}
    ((underlying ((SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
      (show EnrichedFunctor SSet.{u} (SimplicialThickening _) CatObj.{u} from p.app d σ))).map
        (edgePath i j hij))
  rw [underlying_comp_map, underlying_functor_map_edgePath]
  exact hedge σ _ _ _

end InfinityCat
